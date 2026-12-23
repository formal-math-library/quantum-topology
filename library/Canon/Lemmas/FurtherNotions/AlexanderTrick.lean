import Canon.Lemmas.StatementNotions.PLFields.Isotopy
import Canon.Lemmas.StatementNotions.PLManifold.Maps

/-!
# Alexander's trick

A piecewise-linear homeomorphism of a ball that fixes the boundary is isotopic to the identity
relative to the boundary: at time `s` it acts on a concentric ball of radius `s`.

## Main results

* `FurtherNotions.AlexanderTrick.isIsotopicToId`: Alexander's trick.
-/

open Set Filter Topology Metric PLBlob PLTopology PiecewiseLinear

noncomputable section

namespace FurtherNotions.AlexanderTrick

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → E} {s : ℝ} {x : E}

/-- The map `f` of the unit ball, acting on the ball of radius `s`. -/
def shrink (f : E → E) (s : ℝ) (x : E) : E :=
  open scoped Classical in if ‖x‖ ≤ s then s • f (s⁻¹ • x) else x

/-- Scaling takes the ball of radius `s` to the unit ball. -/
theorem norm_inv_smul_le (h : ‖x‖ ≤ s) : ‖s⁻¹ • x‖ ≤ 1 := by
  have hs := (norm_nonneg x).trans h
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hs]
  exact inv_mul_le_one_of_le₀ h hs

/-- The ball of radius `s` is taken to itself. -/
theorem norm_shrink_le (hf : ∀ x, ‖x‖ ≤ 1 → ‖f x‖ ≤ 1) (h : ‖x‖ ≤ s) : ‖shrink f s x‖ ≤ s := by
  have hs := (norm_nonneg x).trans h
  rw [shrink, if_pos h, norm_smul, Real.norm_of_nonneg hs]
  exact mul_le_of_le_one_right hs (hf _ (norm_inv_smul_le h))

/-- At time `0` no point moves. -/
theorem shrink_zero (f : E → E) (x : E) : shrink f 0 x = x := by
  rw [shrink, zero_smul]
  exact ite_eq_right_iff.2 fun h => (norm_le_zero_iff.1 h).symm

/-- At time `1` the map is `f`. -/
theorem shrink_one (h : ‖x‖ ≤ 1) : shrink f 1 x = f x := by
  rw [shrink, if_pos h, inv_one, one_smul, one_smul]

/-- Outside the ball of radius `s` no point moves. -/
theorem shrink_eq_self (hf : ∀ x, ‖x‖ = 1 → f x = x) (hs : 0 ≤ s) (h : s ≤ ‖x‖) :
    shrink f s x = x := by
  rcases hs.eq_or_lt with rfl | hs
  · exact shrink_zero f x
  · refine ite_eq_right_iff.2 fun h' => ?_
    rw [hf _ (by rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le, ← h'.antisymm h,
      inv_mul_cancel₀ (h'.antisymm h ▸ hs.ne')]), smul_inv_smul₀ hs.ne']

/-- A left inverse of `f` gives a left inverse at all times. -/
theorem shrink_shrink (hf : ∀ x, ‖x‖ ≤ 1 → ‖f x‖ ≤ 1) (hg : ∀ x, ‖x‖ ≤ 1 → g (f x) = x) (s : ℝ)
    (x : E) : shrink g s (shrink f s x) = x := by
  by_cases h : ‖x‖ ≤ s
  · rcases ((norm_nonneg x).trans h).eq_or_lt with rfl | hs
    · rw [shrink_zero, shrink_zero]
    · rw [shrink, if_pos (norm_shrink_le hf h), shrink, if_pos h, inv_smul_smul₀ hs.ne',
        hg _ (norm_inv_smul_le h), smul_inv_smul₀ hs.ne']
  · rw [show shrink f s x = x from if_neg h]
    exact if_neg h

/-- The maps `shrink f s` form a piecewise-linear family. -/
theorem isPLOn_shrink [FiniteDimensional ℝ E] (hf : IsPLOn f (closedBall 0 1))
    (hf₁ : ∀ x, ‖x‖ ≤ 1 → ‖f x‖ ≤ 1) (hf₂ : ∀ x, ‖x‖ = 1 → f x = x) :
    IsPLOn (fun p : E × ℝ => shrink f p.2 p.1) {p | 0 ≤ p.2} := by
  classical
  have hS : IsClosed {p : E × ℝ | ‖p.1‖ ≤ p.2} := isClosed_le (by fun_prop) (by fun_prop)
  have hT : IsClosed {p : E × ℝ | 0 ≤ p.2 ∧ p.2 ≤ ‖p.1‖} :=
    (isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd continuous_fst.norm)
  have h1 : IsPLOn (fun p : E × ℝ => shrink f p.2 p.1) {p | ‖p.1‖ ≤ p.2} := by
    refine ⟨fun p (hp : ‖p.1‖ ≤ p.2) => ?_, ?_⟩
    · rcases ((norm_nonneg p.1).trans hp).eq_or_lt with h0 | h0
      · have hp0 : shrink f p.2 p.1 = 0 := by
          rw [← h0, shrink_zero]
          exact norm_le_zero_iff.1 (h0 ▸ hp)
        refine (squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun q hq =>
          norm_shrink_le hf₁ hq) ?_).trans_eq (congrArg 𝓝 hp0.symm)
        exact h0 ▸ continuousWithinAt_snd
      · have hc : ContinuousWithinAt (fun q : E × ℝ => q.2⁻¹ • q.1) {q | ‖q.1‖ ≤ q.2} p :=
          (continuousWithinAt_snd.inv₀ h0.ne').smul continuousWithinAt_fst
        have hc' : ContinuousWithinAt (f ∘ fun q : E × ℝ => q.2⁻¹ • q.1) {q | ‖q.1‖ ≤ q.2} p :=
          .comp (x := p) (hf.1 _ (mem_closedBall_zero_iff.2 (norm_inv_smul_le hp))) hc
            fun q hq => mem_closedBall_zero_iff.2 (norm_inv_smul_le hq)
        have h (q : E × ℝ) (hq : ‖q.1‖ ≤ q.2) : shrink f q.2 q.1 = q.2 • f (q.2⁻¹ • q.1) :=
          if_pos hq
        exact (continuousWithinAt_snd.smul hc').congr h (h p hp)
    · obtain ⟨A, hA⟩ := hf.2
      refine ⟨A.image fun a => ((a.linear.comp (LinearMap.fst ℝ E ℝ)) +
        (LinearMap.snd ℝ E ℝ).smulRight (a 0)).toAffineMap, fun p (hp : ‖p.1‖ ≤ p.2) => ?_⟩
      obtain ⟨a, ha, h⟩ := hA (p.2⁻¹ • p.1) (mem_closedBall_zero_iff.2 (norm_inv_smul_le hp))
      refine ⟨_, Finset.mem_image_of_mem _ ha, ?_⟩
      show shrink f p.2 p.1 = a.linear p.1 + p.2 • a 0
      rw [shrink, if_pos hp, h, congrFun a.decomp, Pi.add_apply, smul_add, ← map_smul]
      rcases ((norm_nonneg p.1).trans hp).eq_or_lt with h0 | h0
      · have hp0 : p.1 = 0 := norm_le_zero_iff.1 (hp.trans h0.ge)
        rw [← h0, zero_smul, hp0]
      · rw [smul_inv_smul₀ h0.ne']
  have h2 : IsPLOn (fun p : E × ℝ => shrink f p.2 p.1) {p | 0 ≤ p.2 ∧ p.2 ≤ ‖p.1‖} :=
    (isPLOn_of_isLinearMap (LinearMap.fst ℝ E ℝ).isLinear _).congr fun p hp =>
      shrink_eq_self hf₂ hp.1 hp.2
  exact (h1.union hS hT h2).mono fun p hp => (le_total ‖p.1‖ p.2).imp id fun h => ⟨hp, h⟩

variable {k : ℕ}

/-- The cube is the unit ball of the maximum norm. -/
theorem mem_Icc_iff {x : Fin k → ℝ} : x ∈ Icc (-1) 1 ↔ ‖x‖ ≤ 1 := by
  simp only [pi_norm_le_iff_of_nonneg zero_le_one, Real.norm_eq_abs, abs_le, forall_and]
  rfl

/-- The unit ball of the maximum norm. -/
abbrev unitBall (k : ℕ) : Manifold k where
  ambientDim := k
  carrier := Icc (-1) 1
  isCompact := isCompact_Icc
  isLocallyCube _ _ := ⟨_, subset_rfl, self_mem_nhdsWithin, ⟨boxToCube fun _ => by norm_num⟩⟩

/-- The boundary of the unit ball is the unit sphere. -/
theorem mem_rim_iff {x : unitBall k} : x ∈ (unitBall k).rim ↔ ‖x.1‖ = 1 := by
  cases k with
  | zero =>
    have h : ‖x.1‖ = 0 := norm_eq_zero.2 (Subsingleton.elim (α := Fin 0 → ℝ) _ _)
    exact iff_of_false id (h.trans_ne zero_ne_one)
  | succ k =>
    have h : x.1 ∈ boundarySet (k + 1) (Icc (-1 : Fin (k + 1) → ℝ) 1) ↔
        ∃ i : Fin (k + 1), x.1 i = -1 ∨ x.1 i = 1 :=
      mem_boundarySet_Icc_iff (fun _ => neg_lt_self one_pos) x.2
    refine (show _ ↔ _ from ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun h => ⟨⟨x.1, h⟩, rfl⟩⟩).trans (h.trans ?_)
    rw [← (mem_Icc_iff.1 x.2).not_lt_iff_eq, pi_norm_lt_iff one_pos, not_forall]
    refine exists_congr fun i => ?_
    have hi : |x.1 i| ≤ 1 := abs_le.2 ⟨x.2.1 i, x.2.2 i⟩
    rw [Real.norm_eq_abs, hi.not_lt_iff_eq, abs_eq zero_le_one, or_comm]

variable {f g : (Fin k → ℝ) → Fin k → ℝ}

/-- The map `f` of the unit ball, acting on the ball of radius `s`. -/
def shrinkBall (f : (Fin k → ℝ) → Fin k → ℝ) (hf : ∀ x, ‖x‖ ≤ 1 → ‖f x‖ ≤ 1) (s : Icc (0 : ℝ) 1)
    (x : unitBall k) : unitBall k :=
  ⟨shrink f s x.1, mem_Icc_iff.2 <| by
    by_cases h : ‖x.1‖ ≤ s
    · exact (norm_shrink_le hf h).trans s.2.2
    · rw [shrink, if_neg h]
      exact mem_Icc_iff.1 x.2⟩

/-- The maps `shrinkBall f` form a piecewise-linear family. -/
theorem isPL_shrinkBall (hf : IsPLOn f (Icc (-1) 1)) (hf₁ : ∀ x, ‖x‖ ≤ 1 → ‖f x‖ ≤ 1)
    (hf₂ : ∀ x, ‖x‖ = 1 → f x = x) :
    IsPL fun p : ((unitBall k).carrier ×ˢ Icc (0 : ℝ) 1 : Set _) =>
      shrinkBall f hf₁ ⟨p.1.2, p.2.2⟩ ⟨p.1.1, p.2.1⟩ := by
  have h : closedBall (0 : Fin k → ℝ) 1 = Icc (-1) 1 :=
    Set.ext fun x => mem_closedBall_zero_iff.trans mem_Icc_iff.symm
  have h' := isPLOn_shrink (by rwa [h]) hf₁ hf₂
  refine (isPL_iff_isPLOn (f' := fun p => shrink f p.2 p.1) fun _ => rfl).2 fun p _ => ?_
  refine ⟨_, self_mem_nhdsWithin, h'.mono fun q hq => ?_⟩
  exact hq.2.1

/-- If `f` is a homeomorphism, so are the maps `shrinkBall f`. -/
theorem exists_homeo_shrinkBall (hf : IsPLOn f (Icc (-1) 1)) (hf₁ : ∀ x, ‖x‖ ≤ 1 → ‖f x‖ ≤ 1)
    (hf₂ : ∀ x, ‖x‖ = 1 → f x = x) (hg₁ : ∀ x, ‖x‖ ≤ 1 → ‖g x‖ ≤ 1)
    (hgf : ∀ x, ‖x‖ ≤ 1 → g (f x) = x) (hfg : ∀ x, ‖x‖ ≤ 1 → f (g x) = x) (s : Icc (0 : ℝ) 1) :
    ∃ e : (unitBall k).Homeo (unitBall k), ⇑e = shrinkBall f hf₁ s := by
  have hs : IsPL fun _ : unitBall k => s :=
    isPL_of_affine continuous_const (AffineMap.const ℝ _ (s : ℝ)) fun _ => rfl
  refine exists_homeo_of_bijective ((isPL_shrinkBall hf hf₁ hf₂).comp (isPL_id.prodMk hs))
    ⟨fun x y h => Subtype.ext ?_, fun y => ⟨shrinkBall g hg₁ s y,
      Subtype.ext (shrink_shrink hg₁ hfg s y.1)⟩⟩
  have h := congrArg (fun z : unitBall k => shrink g s z.1) h
  exact (shrink_shrink hf₁ hgf s x.1).symm.trans (h.trans (shrink_shrink hf₁ hgf s y.1))

/-- Alexander's trick for the unit ball. -/
theorem isIsotopicToId_unitBall {e : (unitBall k).Homeo (unitBall k)}
    (he : ∀ x ∈ (unitBall k).rim, e x = x) : IsIsotopicToId e := by
  obtain ⟨f, hf⟩ : ∃ f : (Fin k → ℝ) → Fin k → ℝ, ∀ x : unitBall k, f x.1 = (e x).1 :=
    exists_extension e
  obtain ⟨g, hg⟩ : ∃ g : (Fin k → ℝ) → Fin k → ℝ, ∀ x : unitBall k, g x.1 = (e.symm x).1 :=
    exists_extension e.symm
  have hf₁ (x : Fin k → ℝ) (hx : ‖x‖ ≤ 1) : ‖f x‖ ≤ 1 :=
    (hf ⟨x, mem_Icc_iff.2 hx⟩).symm ▸ mem_Icc_iff.1 (e ⟨x, mem_Icc_iff.2 hx⟩).2
  have hg₁ (x : Fin k → ℝ) (hx : ‖x‖ ≤ 1) : ‖g x‖ ≤ 1 :=
    (hg ⟨x, mem_Icc_iff.2 hx⟩).symm ▸ mem_Icc_iff.1 (e.symm ⟨x, mem_Icc_iff.2 hx⟩).2
  have hgf (x : Fin k → ℝ) (hx : ‖x‖ ≤ 1) : g (f x) = x := by
    have h := hf ⟨x, mem_Icc_iff.2 hx⟩
    rw [show f x = _ from h, hg, e.symm_apply_apply]
  have hfg (x : Fin k → ℝ) (hx : ‖x‖ ≤ 1) : f (g x) = x := by
    have h := hg ⟨x, mem_Icc_iff.2 hx⟩
    rw [show g x = _ from h, hf, e.apply_symm_apply]
  have hf₂ (x : Fin k → ℝ) (hx : ‖x‖ = 1) : f x = x :=
    (hf ⟨x, mem_Icc_iff.2 hx.le⟩).trans (congrArg Subtype.val (he _ (mem_rim_iff.2 hx)))
  have hfPL : IsPLOn f (Icc (-1) 1) :=
    isPLOn_of_isCompact isCompact_Icc ((isPL_iff_isPLOn hf).1 e.isPL)
  choose H hH using exists_homeo_shrinkBall hfPL hf₁ hf₂ hg₁ hgf hfg
  refine ⟨H, ?_, fun x => ?_, fun x => ?_, fun s x hx => ?_⟩
  · simp only [hH]
    exact isPL_shrinkBall hfPL hf₁ hf₂
  · rw [hH]
    exact Subtype.ext (shrink_zero f x.1)
  · rw [hH]
    exact Subtype.ext ((shrink_one (mem_Icc_iff.1 x.2)).trans (hf x))
  · rw [hH]
    exact Subtype.ext (shrink_eq_self hf₂ s.2.1 (s.2.2.trans (mem_rim_iff.1 hx).ge))

/-- Isotopies to the identity are transported along homeomorphisms. -/
theorem isIsotopicToId_conj {X Y : Manifold k} {e : Y.Homeo Y} (h : IsIsotopicToId e)
    (u : X.Homeo Y) : IsIsotopicToId ((u.trans e).trans u.symm : X.Homeo X) := by
  obtain ⟨H, hH, h0, h1, hb⟩ := h
  refine ⟨fun s => (u.trans (H s)).trans u.symm,
    u.symm.isPL.comp (hH.comp ((u.isPL.comp isPL_prod_fst).prodMk isPL_prod_snd)), fun x => ?_,
    fun x => ?_, fun s x hx => ?_⟩
  · simp [h0]
  · simp [h1]
  · simp [hb s _ ((Manifold.mem_rim_homeo u).2 hx)]

/-- **Alexander's trick**: a homeomorphism of a ball that fixes the boundary is isotopic to the
identity relative to the boundary. -/
theorem isIsotopicToId {B : Manifold k} (hB : B.IsBall) {e : B.Homeo B}
    (he : ∀ x ∈ B.rim, e x = x) : IsIsotopicToId e := by
  obtain ⟨u⟩ := hB
  let v : B.Homeo (unitBall k) := u.trans (boxToCube fun _ => by norm_num).symm
  have h := isIsotopicToId_conj (isIsotopicToId_unitBall (e := (v.symm.trans e).trans v)
    fun x hx => ?_) v
  · convert h using 1
    ext x
    simp
  · have hx' : v.symm x ∈ B.rim := (Manifold.mem_rim_homeo v.symm).2 hx
    simp [he _ hx']

end FurtherNotions.AlexanderTrick

end
