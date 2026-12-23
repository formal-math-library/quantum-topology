/-
The lower sides of two heights with one maximum on one bordism have common bends.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.Confluence
import Canon.Bridge.Proofs.Sutured.Moves.Endpoint
import Canon.Bridge.Proofs.Sutured.Moves.RelativeFlat
import Canon.Bridge.Proofs.Sutured.Moves.RelativeJoined
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.TopColumns

/-!
# Middle sides of heights with one maximum

A height with one maximum on a bordism to the empty surface, reparametrised so that it is the
collar coordinate minus one near the boundary and vanishes at a middle level, is a relative height
of the boundary pair of the collar.  The part below the middle level is then a splitting set, so
the lower sides of two such heights on one bordism are joined by moves with compact support and
bends, and have bends which are moved into one another.

## Main definitions

* `FloerTheory.BorderedSides.levelShift`: the reparametrisation of the values.

## Main results

* `FloerTheory.BorderedSides.exists_bends_middleSides`: the common bends.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.BorderedSides

open BorderedFloer Canon Sutured.Moves Sutured.EndFlow

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The values with the level `c` moved to zero, those below `c / 2` being only lowered by one. -/
def levelShift (c t : ℝ) : ℝ :=
  t - 1 + (1 - c) * Real.smoothTransition ((t - c / 2) / (c / 2))

variable {c t : ℝ}

theorem contDiff_levelShift (c : ℝ) : ContDiff ℝ ∞ (levelShift c) :=
  (contDiff_id.sub contDiff_const).add
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _)))

theorem levelShift_of_le (hc : 0 < c) (ht : t ≤ c / 2) : levelShift c t = t - 1 := by
  rw [levelShift, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero, add_zero]

theorem levelShift_self (hc : 0 < c) : levelShift c c = 0 := by
  rw [levelShift, show (c - c / 2) / (c / 2) = 1 from by field_simp; ring,
    Real.smoothTransition.one]
  ring

theorem monotone_transition : Monotone Real.smoothTransition :=
  Real.smoothTransition.monotone

theorem strictMono_levelShift (hc : c ∈ Ioo (0 : ℝ) 1) : StrictMono (levelShift c) :=
  fun a b hab => by
    have hd : (a - c / 2) / (c / 2) ≤ (b - c / 2) / (c / 2) :=
      div_le_div_of_nonneg_right (by linarith) (by linarith [hc.1])
    have := mul_le_mul_of_nonneg_left (monotone_transition hd) (sub_nonneg.2 hc.2.le)
    simp only [levelShift]
    linarith

theorem levelShift_lt_zero_iff (hc : c ∈ Ioo (0 : ℝ) 1) : levelShift c t < 0 ↔ t < c := by
  rw [← levelShift_self hc.1, (strictMono_levelShift hc).lt_iff_lt]

theorem abs_levelShift_lt_one (hc : c ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    |levelShift c t| < 1 := by
  have h0 := Real.smoothTransition.nonneg ((t - c / 2) / (c / 2))
  have h1 := Real.smoothTransition.le_one ((t - c / 2) / (c / 2))
  rw [abs_lt, levelShift]
  constructor <;> nlinarith [hc.1, hc.2, ht.1, ht.2]

theorem deriv_levelShift_pos (hc : c ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    0 < deriv (levelShift c) t := by
  have hd : HasDerivAt (fun s => Real.smoothTransition ((s - c / 2) / (c / 2)))
      (deriv Real.smoothTransition ((t - c / 2) / (c / 2)) * (1 / (c / 2))) t :=
    (Real.smoothTransition.contDiffAt (n := 1).differentiableAt (by simp)).hasDerivAt.comp t
      (((hasDerivAt_id' t).sub_const _).div_const _)
  have h : HasDerivAt (levelShift c) (1 + (1 - c) *
      (deriv Real.smoothTransition ((t - c / 2) / (c / 2)) * (1 / (c / 2)))) t :=
    ((hasDerivAt_id' t).sub_const _).add (hd.const_mul _)
  rw [h.deriv]
  have h2 : 0 ≤ deriv Real.smoothTransition ((t - c / 2) / (c / 2)) := monotone_transition.deriv_nonneg
  have := mul_nonneg (sub_nonneg.2 hc.2.le) (mul_nonneg h2 (one_div_nonneg.2 (half_pos hc.1).le))
  linarith

/-- A reparametrised height increases where the height does. -/
theorem mfderiv_levelShift_comp_pos {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, ℝ) f x) (hc : c ∈ Ioo (0 : ℝ) 1)
    {w : TangentSpace (𝓡∂ n) x}
    (hw : 0 < (show ℝ from mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f x w)) :
    0 < (show ℝ from mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) (levelShift c ∘ f) x w) := by
  have hs : HasDerivAt (levelShift c) (deriv (levelShift c) (f x)) (f x) :=
    ((contDiff_levelShift c).differentiable (by simp) _).hasDerivAt
  rw [(hs.hasFDerivAt.hasMFDerivAt.comp x hf.hasMFDerivAt).mfderiv]
  show (0 : ℝ) < (show ℝ from mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f x w) * deriv (levelShift c) (f x)
  exact mul_pos hw (deriv_levelShift_pos hc _)

variable {M N : BordismB.ClosedOrientedManifold 2} {W : BordismB M N} [IsEmpty N.carrier]
  {f f' : W.carrier → ℝ} {v v' : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q}
  {δ δ' low low' high high' c c' : ℝ} {top top' : W.carrier}
  {P : Type} [TopologicalSpace P] [ChartedSpace E3 P] [IsManifold (𝓡 3) ∞ P]
  {ι : P → W.carrier}

omit [IsEmpty N.carrier] in
theorem mem_Ioo_of_middle (h : IsTopHeight W f v δ low high top) (hc : c ∈ Ioo low high) :
    c ∈ Ioo (0 : ℝ) 1 :=
  ⟨(h.pos.trans h.lt_low).trans hc.1, (hc.2.trans h.high_lt).trans h.top_lt_one⟩

omit [IsManifold (𝓡 3) ∞ P] in
/-- In the interior the values are strictly between zero and one. -/
theorem mem_Ioo_apply (h : IsTopHeight W f v δ low high top)
    (hι : IsInteriorModel (n := 3) ι) (y : P) : f (ι y) ∈ Ioo (0 : ℝ) 1 :=
  ⟨(h.isInteriorPoint_iff _).1 (hι.mem_interior y), h.lt_one _⟩

/-- Two shifted heights on one bordism agree near the boundary: both are the coordinate of the
collar lowered by one. -/
theorem levelShift_comp_eventuallyEq (h : IsTopHeight W f v δ low high top)
    (h' : IsTopHeight W f' v' δ' low' high' top') (hc : c ∈ Ioo low high)
    (hc' : c' ∈ Ioo low' high') :
    levelShift c' ∘ f' =ᶠ[𝓝ˢ ((𝓡∂ 3).boundary W.carrier)] levelShift c ∘ f := by
  obtain ⟨hc0, -⟩ := mem_Ioo_of_middle h hc
  obtain ⟨hc0', -⟩ := mem_Ioo_of_middle h' hc'
  set m := min (min δ δ') (min (c / 2) (c' / 2))
  have hm : 0 < m := lt_min (lt_min h.pos h'.pos) (lt_min (half_pos hc0) (half_pos hc0'))
  have hO : IsOpen (W.inCollar '' {q | q.1.1 0 < m}) :=
    W.isLocalDiffeomorph_inCollar.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)
  have hsub : (𝓡∂ 3).boundary W.carrier ⊆ W.inCollar '' {q | q.1.1 0 < m} := fun x hx => by
    rw [W.boundary_eq] at hx
    rcases hx with ⟨p, hp, rfl⟩ | ⟨p, -, rfl⟩
    · exact ⟨p, (show p.1.1 0 = 0 from hp).trans_lt hm, rfl⟩
    · exact isEmptyElim p.2
  refine Filter.eventually_of_mem ((IsOpen.mem_nhdsSet hO).2 hsub) ?_
  rintro _ ⟨q, hq, rfl⟩
  have hq' : q.1.1 0 < m := hq
  simp only [m, lt_min_iff] at hq'
  show levelShift c' (f' (W.inCollar q)) = levelShift c (f (W.inCollar q))
  rw [h.inCollar q hq'.1.1, h'.inCollar q hq'.1.2, levelShift_of_le hc0' hq'.2.2.le,
    levelShift_of_le hc0 hq'.2.1.le]

omit [IsManifold (𝓡 3) ∞ P] in
/-- The shifted height and the field slowed by the height make a boundary pair. -/
theorem isBoundaryPair_levelShift (h : IsTopHeight W f v δ low high top) (hc : c ∈ Ioo low high)
    (hι : IsInteriorModel (n := 3) ι) :
    IsBoundaryPair ι (fun q => f q • (show E3 from v q)) (levelShift c ∘ f) := by
  have := W.compactSpace
  have hc' := mem_Ioo_of_middle h hc
  have hb : ∀ q, (𝓡∂ 3).IsBoundaryPoint q → f q • (show E3 from v q) = 0 := fun q hq => by
    rw [(h.isBoundaryPoint_iff q).1 hq, zero_smul]
  have habs : ∀ q, (𝓡∂ 3).IsBoundaryPoint q → |levelShift c (f q)| = 1 := fun q hq => by
    rw [(h.isBoundaryPoint_iff q).1 hq, levelShift_of_le hc'.1 (by linarith [hc'.1])]
    norm_num
  refine ⟨hι, h.contMDiff.smul_section h.contMDiff_field,
    (contDiff_levelShift c).contMDiff.comp h.contMDiff, fun q => ?_,
    fun q hq => by rw [hb q hq]; rfl, fun q hq => iff_of_true (hb q hq) (habs q hq),
    fun q hq hne => absurd (hb q hq) hne, ?_⟩
  · rcases (h.nonneg q).eq_or_lt with h0 | h0
    · exact (habs q ((h.isBoundaryPoint_iff q).2 h0.symm)).le
    · exact (abs_levelShift_lt_one hc' ⟨h0, h.lt_one q⟩).le
  · have hK : IsCompact (ι ⁻¹' {q | δ ≤ f q}) :=
      hι.isOpenEmbedding.isInducing.isCompact_preimage'
        (isClosed_le continuous_const h.contMDiff.continuous).isCompact fun q hq => by
          rw [hι.range_eq]
          exact (h.isInteriorPoint_iff q).2 (h.pos.trans_le hq)
    refine mem_cocompact.2 ⟨_, hK, fun y hy => ?_⟩
    have hlt : f (ι y) < δ := not_le.1 hy
    show 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) (levelShift c ∘ f ∘ ι) y _
    rw [differential, ← Function.comp_assoc,
      mfderiv_comp y (((contDiff_levelShift c).contMDiff.comp h.contMDiff).mdifferentiableAt
        (by simp)) (hι.contMDiff.mdifferentiableAt (by simp))]
    show 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (levelShift c ∘ f) (ι y)
      (mfderiv (𝓡 3) (𝓡∂ 3) ι y (pullField ι (fun q => f q • (show E3 from v q)) y)))
    rw [hι.mfderiv_pullField]
    refine mfderiv_levelShift_comp_pos (h.contMDiff.mdifferentiableAt (by simp)) hc' ?_
    show 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (ι y) (f (ι y) • v (ι y)))
    rw [map_smul]
    exact mul_pos (mem_Ioo_apply h hι y).1
      (h.mfderiv_pos _ fun hcr => (h.critical _ hcr).2.1.not_gt hlt)

omit [IsEmpty N.carrier] in
/-- On the model of the interior a critical point is a linear zero of the field, of index at most
one exactly below a middle level. -/
theorem exists_linearZero (h : IsTopHeight W f v δ low high top) (hc : c ∈ Ioo low high)
    (hι : IsInteriorModel (n := 3) ι) {y : P} (hy : Canon.IsCriticalPoint (𝓡∂ 3) f (ι y)) :
    ∃ i, IsLinearZero (pullField ι fun q => (show E3 from v q)) y i ∧ (f (ι y) < c ↔ i ≤ 1) ∧
      f (ι y) ≠ c := by
  obtain ⟨-, -, i, hi, Φ, hxΦ, hΦ0, hΦs, hΦs', hread⟩ := h.critical _ hy
  have : Nonempty P := ⟨y⟩
  have hιo := hι.isOpenEmbedding
  have hi3 : i ≤ 3 := by rcases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  have hsymm : ContMDiffOn (𝓡∂ 3) (𝓡 3) ∞ (hιo.toOpenPartialHomeomorph ι).symm (range ι) := by
    rintro _ ⟨z, rfl⟩
    have hl := hι.isLocalDiffeomorph z
    refine (hl.localInverse_contMDiffAt.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source] with r hr
    conv_lhs => rw [← hl.localInverse_right_inv hr]
    exact hιo.toOpenPartialHomeomorph_left_inv ι
  let φ := (hιo.toOpenPartialHomeomorph ι).trans Φ
  refine ⟨i, ⟨hi3, φ, φ.mem_maximalAtlas_of_contMDiffOn ?_ ?_, ⟨mem_univ _, hxΦ⟩, hΦ0,
    fun z hz l => ?_⟩, ?_⟩
  · exact hΦs.comp hι.contMDiff.contMDiffOn fun z hz => hz.2
  · exact hsymm.comp (hΦs'.mono fun r hr => hr.1) fun r hr => by simpa using hr.2
  · have hz' : ι z ∈ Φ.source := hz.2
    have hd : MDifferentiableAt (𝓡∂ 3) (𝓡 3) Φ (ι z) :=
      (hΦs.contMDiffAt (Φ.open_source.mem_nhds hz')).mdifferentiableAt (by simp)
    show differential (𝓡 3) (𝓡 3) (Φ ∘ ι) z _ l = morseSign i l * Φ (ι z) l
    rw [differential, mfderiv_comp z hd (hι.contMDiff.mdifferentiableAt (by simp))]
    show (show E3 from mfderiv (𝓡∂ 3) (𝓡 3) Φ (ι z) (mfderiv (𝓡 3) (𝓡∂ 3) ι z
      (pullField ι (fun q => (show E3 from v q)) z))) l = _
    rw [hι.mfderiv_pullField]
    exact (hread _ hz').2 l
  · rcases hi with ⟨rfl, htop⟩ | ⟨rfl, hlow⟩ | ⟨rfl, hhigh, -⟩
    · rw [htop]
      exact ⟨iff_of_false (hc.2.trans h.high_lt).not_gt (by norm_num), (hc.2.trans h.high_lt).ne'⟩
    · rw [hlow]
      exact ⟨iff_of_true hc.1 le_rfl, hc.1.ne⟩
    · rw [hhigh]
      exact ⟨iff_of_false hc.2.not_gt (by norm_num), hc.2.ne'⟩

variable [T2Space P]

/-- **The part below a middle level is a splitting set** of any boundary pair whose height has
the germ of the shifted one. -/
theorem exists_isRelSplittingSet_middle (h : IsTopHeight W f v δ low high top)
    (hc : c ∈ Ioo low high) {v₀ : W.carrier → E3} {g : W.carrier → ℝ}
    (hB : IsBoundaryPair ι v₀ g)
    (hg : levelShift c ∘ f =ᶠ[𝓝ˢ ((𝓡∂ 3).boundary W.carrier)] g) :
    ∃ f₁, IsRelFunction ι g f₁ ∧ IsRelSplittingSet ι v₀ g f₁ {y | f (ι y) < c} := by
  have := W.compactSpace
  have hι := hB.isInteriorModel
  have hc' := mem_Ioo_of_middle h hc
  obtain ⟨w, Θ, F⟩ := h.exists_isMiddleFlow hc
  have hfin : {y | pullField ι (fun q => (show E3 from v q)) y = 0}.Finite := by
    refine ((F.finite_zeros h.pos).preimage hι.isOpenEmbedding.injective.injOn).subset
      fun y hy => ?_
    have hcr := (h.field_eq_zero_iff _).1 ((hι.pullField_eq_zero_iff _ y).1 hy)
    exact ⟨(F.eq_zero_iff _).2 (.inr hcr), (h.critical _ hcr).2.1.le⟩
  have hlow : lowerSide ι (levelShift c ∘ f) = {y | f (ι y) < c} :=
    Set.ext fun _ => levelShift_lt_zero_iff hc'
  rw [← hlow]
  refine exists_isRelSplittingSet_endpoint hB ((contDiff_levelShift c).contMDiff.comp h.contMDiff)
    hg (fun y => abs_levelShift_lt_one hc' (mem_Ioo_apply h hι y)) (v := fun q => (show E3 from v q))
    h.contMDiff_field hfin (fun y hy => ?_) fun y hy => ?_
  · obtain ⟨i, hlin, hiff, hne⟩ := exists_linearZero h hc hι
      ((h.field_eq_zero_iff _).1 ((hι.pullField_eq_zero_iff _ y).1 hy))
    exact ⟨fun h0 => hne ((strictMono_levelShift hc').injective
      (h0.trans (levelShift_self hc'.1).symm)), i, hlin, (levelShift_lt_zero_iff hc').trans hiff⟩
  · rw [Canon.differential, mfderiv_comp y
      (((contDiff_levelShift c).contMDiff.comp h.contMDiff).mdifferentiableAt (by simp))
      (hι.contMDiff.mdifferentiableAt (by simp))]
    show 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (levelShift c ∘ f) (ι y)
      (mfderiv (𝓡 3) (𝓡∂ 3) ι y (pullField ι (fun q => (show E3 from v q)) y)))
    rw [hι.mfderiv_pullField]
    exact mfderiv_levelShift_comp_pos (h.contMDiff.mdifferentiableAt (by simp)) hc'
      (h.mfderiv_pos _ fun hcr => hy ((hι.pullField_eq_zero_iff _ y).2
        ((h.field_eq_zero_iff _).2 hcr)))

/-- **Common bends.** The parts below middle levels of two heights with one maximum on one bordism
have bends which are moved into one another with compact support. -/
theorem exists_bends_middleSides (h : IsTopHeight W f v δ low high top)
    (h' : IsTopHeight W f' v' δ' low' high' top') (hc : c ∈ Ioo low high)
    (hc' : c' ∈ Ioo low' high') (hι : IsInteriorModel (n := 3) ι) :
    ∃ A B, Relation.ReflTransGen Bridge.Stable.IsBend {y | f (ι y) < c} A ∧
      Relation.ReflTransGen Bridge.Stable.IsBend {y | f' (ι y) < c'} B ∧
      IsCompactlyMovable A B := by
  have := W.compactSpace
  have hB := isBoundaryPair_levelShift h hc hι
  obtain ⟨f₀, hf₀, hU⟩ := exists_isRelSplittingSet_middle h hc hB EventuallyEq.rfl
  obtain ⟨f₁, hf₁, hV⟩ := exists_isRelSplittingSet_middle h' hc' hB
    (levelShift_comp_eventuallyEq h h' hc hc')
  exact Bridge.Stable.exists_bends_of_eqvGen hU.isLocallyFlat
    (eqvGen_of_isRelSplittingSet hB hf₀ hf₁ hU hV)

end FloerTheory.BorderedSides

end
