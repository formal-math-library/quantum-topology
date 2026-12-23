import Canon.Bridge.Proofs.Surgery.Linking
import Canon.Lemmas.Knot.SeifertNormal
import Canon.Published2.SeifertPairing
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.LevelPairing

/-!
# The linking pairing of a collar and the Seifert pairing

The proofs about the Birman–Craggs homomorphisms take a surface without boundary whose product with
the line is embedded in space, and pair the classes of two loops by the linking number of the first
loop at one level with the second loop at a higher level. A compact surface in the level zero is a
Seifert surface of its boundary, and its Seifert pairing has the same values.

## Main definitions

* `Published2.Links.BirmanCraggs.IsPositiveCollar`: a Seifert surface lies in the level zero of a
  collar, which leaves it on the positive side.

## Main results

* `Published2.Links.BirmanCraggs.apply_eq_levelPairing`: the two pairings agree.
-/

open Set Filter Topology Function StableMappingClass
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.BirmanCraggs

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  (c : Canon.LayerCollar F) {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {S : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- The Seifert surface `S` lies in the level zero of the collar, and the collar leaves it on the
side of the normal field `ν`. -/
def IsPositiveCollar (S : Set (EuclideanSpace ℝ (Fin 3)))
    (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ p ∈ S, ∃ q : F, c.toFun (q, 0) = p ∧ 0 < inner ℝ (ν p) (deriv (fun z => c.toFun (q, z)) 0)

variable {c}

/-- Near a point of the surface the level is a differentiable function with positive derivative
along the normal field. -/
theorem IsPositiveCollar.exists_level (hc : IsPositiveCollar c S ν)
    (hS : Knot.IsSeifertMatrix.IsOrientedSurface L S ν) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ S) :
    ∃ (ψ : EuclideanSpace ℝ (Fin 3) → F × ℝ) (D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ),
      HasStrictFDerivAt (fun x => (ψ x).2) D p ∧ (∀ᶠ x in 𝓝 p, c.toFun (ψ x) = x) ∧
        0 < D (ν p) := by
  obtain ⟨q, rfl, hq⟩ := hc p hp
  obtain ⟨Φ, hΦ, hΦc⟩ := c.isLocalDiffeomorph (q, 0)
  have hcΦ : ∀ x ∈ Φ.source, c.toFun x = Φ x := fun x hx => hΦc hx
  have ht : c.toFun (q, 0) ∈ Φ.target := hcΦ _ hΦ ▸ Φ.map_source hΦ
  have hψ : ∀ᶠ x in 𝓝 (c.toFun (q, 0)), c.toFun (Φ.invFun x) = x := by
    filter_upwards [Φ.open_target.mem_nhds ht] with x hx
    exact (hcΦ _ (Φ.map_target hx)).trans (Φ.right_inv hx)
  have hζ : ContDiffAt ℝ ∞ (fun x => (Φ.invFun x).2) (c.toFun (q, 0)) :=
    contMDiffAt_iff_contDiffAt.1 (contMDiffAt_snd.comp _
      (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds ht)))
  have hD := hζ.hasStrictFDerivAt (by simp)
  set D := fderiv ℝ (fun x => (Φ.invFun x).2) (c.toFun (q, 0))
  set v := deriv (fun z => c.toFun (q, z)) 0
  refine ⟨Φ.invFun, D, hD, hψ, ?_⟩
  have hv : D v = 1 := by
    have h1 : ContDiff ℝ ∞ fun z : ℝ => c.toFun (q, z) := contMDiff_iff_contDiff.1
      (c.isLocalDiffeomorph.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
    have h2 := hD.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (h1.differentiable (by simp) 0).hasDerivAt
    refine h2.unique ((hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [(by fun_prop : Continuous fun z : ℝ => (q, z)).continuousAt.preimage_mem_nhds
      (Φ.open_source.mem_nhds hΦ)] with z hz
    exact congrArg Prod.snd ((congrArg Φ.invFun (hcΦ _ hz)).trans (Φ.left_inv hz))
  have h0 : ∀ x ∈ S, c.toFun (Φ.invFun x) = x → (Φ.invFun x).2 = 0 := fun x hx h => by
    obtain ⟨q', hq', -⟩ := hc x hx
    exact congrArg Prod.snd (c.injective (h.trans hq'.symm))
  have hw : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ S) → γ 0 = c.toFun (q, 0) → HasDerivWithinAt γ w (Ici 0) 0 →
        D w = 0 := fun γ w hγ hγ0 hγw => by
    have hγt : Tendsto γ (𝓝[≥] 0) (𝓝 (c.toFun (q, 0))) := hγ0 ▸ hγw.continuousWithinAt
    refine (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _
      (HasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) (hγ0 ▸ hD.hasFDerivAt) hγw)
      ((hasDerivWithinAt_const (0 : ℝ) _ (0 : ℝ)).congr_of_eventuallyEq ?_ ?_)
    · filter_upwards [hγt.eventually hψ, self_mem_nhdsWithin] with s hs hs0
      exact h0 _ (hγ s hs0) hs
    · exact h0 _ (hγ 0 le_rfl) (hγ0 ▸ hψ.self_of_nhds)
  -- the gradient of the level is a positive multiple of the normal vector
  set a := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm D
  have ha : ∀ x, inner ℝ a x = D x := fun x => InnerProductSpace.toDual_symm_apply
  have ha0 : a ≠ 0 := fun h => by simpa [h, hv] using ha v
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha0
  have hb : ∀ x, inner ℝ (‖a‖⁻¹ • a) x = ‖a‖⁻¹ * D x := fun x => by
    rw [real_inner_smul_left, ha]
  have hchart : Knot.IsSurfaceAt S (c.toFun (q, 0)) ∨
      Knot.IsSurfaceWithEdgeAt S L.carrier (c.toFun (q, 0)) := by
    by_cases hL : c.toFun (q, 0) ∈ L.carrier
    · exact .inr (hS.2.2.1 _ hL)
    · exact .inl (hS.2.1 _ ⟨hp, hL⟩)
  rcases Knot.normal_eq_or_eq_neg hp hchart (hS.2.2.2.2.1 _ hp) (b := ‖a‖⁻¹ • a)
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hna.ne'])
    (fun γ w hγ hγ0 hγw => hγ0 ▸ (hS.2.2.2.2.2 γ w hγ hγw).1)
    (fun γ w hγ hγ0 hγw => by rw [hb, hw γ w hγ hγ0 hγw, mul_zero]) with h | h
  · rw [← h, map_smul, ← ha, real_inner_self_eq_norm_sq]
    positivity
  · have := hb v
    rw [h, inner_neg_left, hv, mul_one] at this
    linarith [inv_pos.2 hna]

/-- The points of a compact part of the surface, pushed off a little along the normal field, have
positive levels. -/
theorem IsPositiveCollar.eventually_exists_eq (hc : IsPositiveCollar c S ν)
    (hS : Knot.IsSeifertMatrix.IsOrientedSurface L S ν) {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsCompact K) (hKS : K ⊆ S) : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ p ∈ K, p ∈ S → 0 < ε →
      ∃ y : F × ℝ, 0 < y.2 ∧ c.toFun y = p + ε • ν p := by
  refine hK.eventually_forall_of_forall_eventually fun p hp => ?_
  obtain ⟨ψ, D, hD, hψ, hDν⟩ := hc.exists_level hS (hKS hp)
  have hν := hS.2.2.2.1.continuous
  have h1 : Tendsto (fun z : ℝ × EuclideanSpace ℝ (Fin 3) => (z.2 + z.1 • ν z.2, z.2))
      (𝓝 (0, p)) (𝓝 (p, p)) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have h2 : Tendsto (fun z : ℝ × EuclideanSpace ℝ (Fin 3) => D (ν z.2)) (𝓝 (0, p))
      (𝓝 (D (ν p))) := Continuous.tendsto' (by fun_prop) _ _ rfl
  filter_upwards [h1.eventually (hD.isLittleO.def (half_pos (half_pos hDν))),
    h2.eventually (lt_mem_nhds (half_lt_self hDν)), h1.fst_nhds.eventually hψ,
    h1.snd_nhds.eventually hψ] with z hz1 hz2 hz3 hz4 hzS hε
  refine ⟨_, ?_, hz3⟩
  obtain ⟨q, hq, -⟩ := hc _ hzS
  have h0 : (ψ z.2).2 = 0 := congrArg Prod.snd (c.injective (hz4.trans hq.symm))
  rw [h0, sub_zero, add_sub_cancel_left, map_smul, norm_smul, hS.2.2.2.2.1 _ hzS, mul_one,
    Real.norm_of_nonneg hε.le, smul_eq_mul] at hz1
  nlinarith [(abs_le.1 hz1).1, mul_pos hε hDν]

/-- The linking number of a smooth loop of the surface with a second one, pushed off a little along
the normal field, is the linking pairing of the two loops. -/
theorem IsPositiveCollar.eventually_curveLinkingNumber_eq (hc : IsPositiveCollar c S ν)
    (hS : Knot.IsSeifertMatrix.IsOrientedSurface L S ν) {γ δ : SmoothLoop F}
    {a b : C(Circle, S)} (hγ : ∀ t, c.toFun (γ.toFun t, 0) = a (Circle.exp (2 * Real.pi * t)))
    (hδ : ∀ t, c.toFun (δ.toFun t, 0) = b (Circle.exp (2 * Real.pi * t)))
    (ha : ContDiff ℝ ∞ fun t : ℝ => (a (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (hb : ContDiff ℝ ∞ fun t : ℝ => (b (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Knot.curveLinkingNumber (fun t => a (Circle.exp t))
      (Knot.IsSeifertMatrix.pushOff ν ε fun t => b (Circle.exp t)) =
        levelPairing c γ.latticeClass δ.latticeClass := by
  have hν := hS.2.2.2.1
  have hce : IsEmbedding c.toFun := (IsLocalHomeomorph.isOpenEmbedding_of_injective
    c.isLocalDiffeomorph.isLocalHomeomorph c.injective).isEmbedding
  -- the second loop pushed off along the normal field
  let B : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun r s =>
    b (Circle.exp (2 * Real.pi * s)) + r • ν (b (Circle.exp (2 * Real.pi * s)))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hc.eventually_exists_eq hS
    (isCompact_range (f := fun z => (b z : EuclideanSpace ℝ (Fin 3))) (by fun_prop))
      (range_subset_iff.2 fun z => (b z).2))
  filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
  have hB : ∀ x ∈ Icc 0 ε, ∀ s, ∃ y : F × ℝ, c.toFun y = B x s ∧ 0 ≤ y.2 ∧ (0 < x → 0 < y.2) :=
    fun x hx s => by
      rcases hx.1.eq_or_lt with rfl | h0
      · exact ⟨(δ.toFun s, 0), by simp [B, hδ], le_rfl, fun h => absurd h (lt_irrefl _)⟩
      · obtain ⟨y, hy, hyB⟩ := hball x (by
          rw [mem_ball_zero_iff, Real.norm_of_nonneg hx.1]; exact hx.2.trans_lt hε.2)
            _ (mem_range_self (Circle.exp (2 * Real.pi * s))) (b _).2 h0
        exact ⟨y, hyB, hy.le, fun _ => hy⟩
  choose y hyB hy0 hy using hB
  let κ : ℝ → ℝ := fun u => max 0 (min u 1)
  have hκ0 : ∀ u, 0 ≤ κ u := fun u => le_max_left _ _
  have hκ1 : ∀ u, κ u ≤ 1 := fun u => max_le zero_le_one (min_le_right _ _)
  have hm : ∀ u, (1 - κ u) * ε ∈ Icc 0 ε := fun u =>
    ⟨mul_nonneg (sub_nonneg.2 (hκ1 u)) hε.1.le, by nlinarith [hκ0 u, hε.1]⟩
  let Y : ℝ × ℝ → F × ℝ := fun p => y _ (hm p.1) p.2
  have hYB : ∀ p, c.toFun (Y p) = B ((1 - κ p.1) * ε) p.2 := fun p => hyB _ _ _
  have hY : Continuous Y :=
    hce.continuous_iff.2 (Continuous.congr (by fun_prop) fun p => (hYB p).symm)
  -- the pushed-off loop moves to the level one
  let Δ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun u s =>
    c.toFun ((Y (u, s)).1, (1 - κ u) * (Y (u, s)).2 + κ u)
  have hΔ0 : Δ 0 = fun s => Knot.IsSeifertMatrix.pushOff ν ε (fun t => b (Circle.exp t))
      (2 * Real.pi * s) := funext fun s => by
    have hκ : κ 0 = 0 := by simp [κ]
    simp only [Δ, hκ, sub_zero, one_mul, add_zero]
    exact (hYB _).trans (by simp only [hκ, sub_zero, one_mul, B, Knot.IsSeifertMatrix.pushOff])
  have hΔ1 : Δ 1 = levelLoop c δ 1 := funext fun s => by
    have hκ : κ 1 = 1 := by simp [κ]
    have h1 : Y (1, s) = (δ.toFun s, 0) := c.injective ((hYB _).trans (by simp [hκ, B, hδ]))
    simp only [Δ, hκ, h1, sub_self, zero_mul, zero_add, levelLoop]
  have hne : ∀ u s t, levelLoop c γ 0 s ≠ Δ u t := fun u s t e => by
    have e' : 0 = (1 - κ u) * (Y (u, t)).2 + κ u := congrArg Prod.snd (c.injective e)
    have h1 : 0 ≤ (1 - κ u) * (Y (u, t)).2 := mul_nonneg (sub_nonneg.2 (hκ1 u)) (hy0 _ _ _)
    have h2 : κ u = 0 := le_antisymm (by linarith) (hκ0 u)
    have h3 : 0 < (Y (u, t)).2 := hy _ _ _ (by simpa [h2] using hε.1)
    rw [h2, sub_zero, one_mul, add_zero] at e'
    exact h3.ne e'
  have hΔY : ∀ u s, Y (u, s + 1) = Y (u, s) := fun u s => c.injective ((hYB _).trans
    (Eq.trans (by simp only [B, mul_add, mul_one, Circle.periodic_exp _]) (hYB _).symm))
  have hcont := c.isLocalDiffeomorph.contMDiff.continuous
  have key := Canon.loopLinking_eq_of_homotopy (Γ := fun _ => levelLoop c γ 0) (Δ := Δ)
    ((contDiff_levelLoop c γ 0).continuous.comp continuous_snd) (by fun_prop)
    (fun _ => periodic_levelLoop c γ 0) (fun u s => by simp only [Δ, hΔY]) fun u _ => hne u
  rw [levelPairing_class c γ δ zero_lt_one, ← hΔ1, ← key, hΔ0]
  have hγa : levelLoop c γ 0 = fun s => (a (Circle.exp (2 * Real.pi * s))).1 := funext hγ
  have hβ : ContDiff ℝ ∞
      (Knot.IsSeifertMatrix.pushOff ν ε fun t => (b (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) :=
    hb.add ((hν.comp hb).const_smul ε)
  have hne' : ∀ s t, (a (Circle.exp s)).1 ≠ Knot.IsSeifertMatrix.pushOff ν ε
      (fun t => (b (Circle.exp t)).1) t := fun s t e => hne 0 ((2 * Real.pi)⁻¹ * s)
    ((2 * Real.pi)⁻¹ * t) (by
      simpa only [hγa, hΔ0, mul_inv_cancel_left₀ Real.two_pi_pos.ne'] using e)
  have hα1 := ha.of_le (m := 1) (by simp)
  have hβ1 := hβ.of_le (m := 1) (by simp)
  have pα : Periodic (fun t => (a (Circle.exp t)).1) (2 * Real.pi) := fun t => by
    simp only [Circle.periodic_exp t]
  have pβ : Periodic (Knot.IsSeifertMatrix.pushOff ν ε fun t => (b (Circle.exp t)).1)
      (2 * Real.pi) := fun t => by
    simp only [Knot.IsSeifertMatrix.pushOff, Circle.periodic_exp t]
  have hD := Knot.areDisjointLoops_comp_two_pi hα1 hβ1 pα pβ hne'
  rw [hγa, Canon.loopLinking_eq_linkingNumber hD,
    Knot.linkingNumber_comp_two_pi hα1 hβ1 pα pβ hne']

/-- **The linking pairing of a collar is the Seifert pairing of each Seifert surface in its level
zero**, on the classes of smooth loops. -/
theorem apply_eq_levelPairing {x₀ : S}
    {V : LinearMap.BilinForm ℤ (Additive (Abelianization (FundamentalGroup S x₀)))}
    (hV : IsSeifertPairing L S ν V) (hc : IsPositiveCollar c S ν) {γ δ : SmoothLoop F}
    {a b : C(Circle, S)} (hγ : ∀ t, c.toFun (γ.toFun t, 0) = a (Circle.exp (2 * Real.pi * t)))
    (hδ : ∀ t, c.toFun (δ.toFun t, 0) = b (Circle.exp (2 * Real.pi * t)))
    (ha : ContDiff ℝ ∞ fun t : ℝ => (a (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (hb : ContDiff ℝ ∞ fun t : ℝ => (b (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    {g h : FundamentalGroup S x₀} (hg : FundamentalGroup.RepresentsLoop g a)
    (hh : FundamentalGroup.RepresentsLoop h b) :
    V (Additive.ofMul (Abelianization.of g)) (Additive.ofMul (Abelianization.of h)) =
      levelPairing c γ.latticeClass δ.latticeClass := by
  obtain ⟨ε, h1, h2⟩ := ((hV.apply_eq a b g h ha hb hg hh).and
    (hc.eventually_curveLinkingNumber_eq hV.isOrientedSurface hγ hδ ha hb)).exists
  exact h1.trans h2

end Published2.Links.BirmanCraggs

end
