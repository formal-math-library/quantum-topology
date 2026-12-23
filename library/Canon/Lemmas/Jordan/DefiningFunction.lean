/-
A defining function of a smooth Jordan curve.
-/
import Canon.Lemmas.Jordan.CurveTheorem
import Canon.Lemmas.Jordan.PlaneCurve
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A defining function of a smooth Jordan curve

A Jordan curve of the plane which is, near each of its points, the zero set of a smooth function
with non-zero differential (`PlaneCurve.IsCurveAt`) is the zero set of one smooth function on a
neighbourhood of its closed inside, negative inside, positive outside near the curve, and with
non-zero differential along the curve (`PlaneCurve.exists_definingFunction`).

The local functions are given a common sign by the Jordan curve theorem: near a point of the
curve the two sides of the zero set are connected (`PlaneCurve.exists_isPreconnected_sides`),
so one of them lies inside and the other outside (`PlaneCurve.exists_local_definingFunction`).
They are then added up with bump functions, and a smooth function which vanishes off the inside
is subtracted to make the sum negative on the whole inside.
-/

open Set Filter Topology Metric
open scoped ContDiff Manifold

noncomputable section

namespace PlaneCurve

/-- **The two sides of a regular zero set are connected.**  Near a point where its differential
is not zero, a smooth real function of the plane has an open neighbourhood on which the
differential does not vanish and in which the set where the function is positive and the set
where it is negative are both preconnected. -/
theorem exists_isPreconnected_sides {U : Set ℂ} {f : ℂ → ℝ} {p : ℂ} (hU : IsOpen U) (hp : p ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (hdf : fderiv ℝ f p ≠ 0) :
    ∃ R : Set ℂ, IsOpen R ∧ p ∈ R ∧ R ⊆ U ∧ (∀ z ∈ R, fderiv ℝ f z ≠ 0) ∧
      IsPreconnected (R ∩ {z | 0 < f z}) ∧ IsPreconnected (R ∩ {z | f z < 0}) := by
  set L : ℂ →L[ℝ] ℝ := fderiv ℝ f p with hL
  set ℓ : ℂ →L[ℝ] ℝ := L.comp (ContinuousLinearMap.mul ℝ ℂ Complex.I) with hℓ
  have hℓapp : ∀ w, ℓ w = L (Complex.I * w) := fun w => rfl
  set A : ℂ →L[ℝ] ℝ × ℝ := L.prod ℓ with hA
  -- the pair of `L` and of `L` after a quarter turn is an isomorphism
  have hinj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    by_contra hw0
    have h1 : L w = 0 := congrArg Prod.fst hw
    have h2 : L (Complex.I * w) = 0 := congrArg Prod.snd hw
    apply hdf
    ext z
    have hz : z = (z / w).re • w + (z / w).im • (Complex.I * w) := by
      have h3 : (z / w) * w = z := div_mul_cancel₀ z hw0
      conv_lhs => rw [← h3, ← Complex.re_add_im (z / w)]
      simp only [Complex.real_smul]
      ring
    rw [hz, map_add, map_smul, map_smul, h1, h2]
    simp
  have hsurj : Function.Surjective A := by
    have hfin : Module.finrank ℝ ℂ = Module.finrank ℝ (ℝ × ℝ) := by
      rw [Complex.finrank_real_complex, Module.finrank_prod, Module.finrank_self]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A.toLinearMap)
      hfin).1 hinj
  set A' : ℂ ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.2 hinj)
    (LinearMap.range_eq_top.2 hsurj) with hA'
  set Φ : ℂ → ℝ × ℝ := fun z => (f z, ℓ z) with hΦ
  have hfs : HasStrictFDerivAt f L p :=
    (hf.contDiffAt (hU.mem_nhds hp)).hasStrictFDerivAt (by simp)
  have hΦs : HasStrictFDerivAt Φ (A' : ℂ →L[ℝ] ℝ × ℝ) p := by
    have h1 : HasStrictFDerivAt Φ A p := hfs.prodMk ℓ.hasStrictFDerivAt
    have h2 : (A' : ℂ →L[ℝ] ℝ × ℝ) = A := by
      ext w <;> rfl
    rw [h2]
    exact h1
  set e : OpenPartialHomeomorph ℂ (ℝ × ℝ) := hΦs.toOpenPartialHomeomorph Φ with he
  have hpe : p ∈ e.source := hΦs.mem_toOpenPartialHomeomorph_source
  have hecoe : ∀ z, e z = Φ z := fun z => rfl
  -- the open set on which everything is good
  set O : Set ℂ := (U ∩ fderiv ℝ f ⁻¹' {M : ℂ →L[ℝ] ℝ | M ≠ 0}) ∩ e.source with hO
  have hOo : IsOpen O :=
    ((hf.continuousOn_fderiv_of_isOpen hU (by simp)).isOpen_inter_preimage hU
      isOpen_compl_singleton).inter e.open_source
  have hpO : p ∈ O := ⟨⟨hp, hdf⟩, hpe⟩
  have hopen : IsOpen (e.target ∩ e.symm ⁻¹' O) := e.isOpen_inter_preimage_symm hOo
  have hmem : e p ∈ e.target ∩ e.symm ⁻¹' O := by
    refine ⟨e.map_source hpe, ?_⟩
    rw [mem_preimage, e.left_inv hpe]
    exact hpO
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen _ hmem
  set Q : Set (ℝ × ℝ) := ball (e p) ε with hQ
  have hQt : Q ⊆ e.target := fun q hq => (hball hq).1
  have hQO : ∀ q ∈ Q, e.symm q ∈ O := fun q hq => (hball hq).2
  have hfq : ∀ q ∈ Q, f (e.symm q) = q.1 := fun q hq => by
    have h1 : e (e.symm q) = q := e.right_inv (hQt hq)
    rw [hecoe] at h1
    exact congrArg Prod.fst h1
  have hcont : ContinuousOn e.symm Q := e.symm.continuousOn.mono hQt
  refine ⟨e.symm '' Q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact e.symm.isOpen_image_of_subset_source isOpen_ball hQt
  · exact ⟨e p, mem_ball_self hε, e.left_inv hpe⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact (hQO q hq).1.1
  · rintro _ ⟨q, hq, rfl⟩
    exact (hQO q hq).1.2
  · have hset : e.symm '' Q ∩ {z | 0 < f z} = e.symm '' (Q ∩ {q | 0 < q.1}) := by
      ext z
      constructor
      · rintro ⟨⟨q, hq, rfl⟩, hz⟩
        exact ⟨q, ⟨hq, by rwa [mem_ofPred_eq, hfq q hq] at hz⟩, rfl⟩
      · rintro ⟨q, ⟨hq, hq1⟩, rfl⟩
        exact ⟨⟨q, hq, rfl⟩, by rw [mem_ofPred_eq, hfq q hq]; exact hq1⟩
    rw [hset]
    have hconv : Convex ℝ (Q ∩ {q : ℝ × ℝ | 0 < q.1}) :=
      (convex_ball _ _).inter ((convex_Ioi (0 : ℝ)).is_linear_preimage
        (LinearMap.fst ℝ ℝ ℝ).isLinear)
    exact hconv.isPreconnected.image _ (hcont.mono inter_subset_left)
  · have hset : e.symm '' Q ∩ {z | f z < 0} = e.symm '' (Q ∩ {q | q.1 < 0}) := by
      ext z
      constructor
      · rintro ⟨⟨q, hq, rfl⟩, hz⟩
        exact ⟨q, ⟨hq, by rwa [mem_ofPred_eq, hfq q hq] at hz⟩, rfl⟩
      · rintro ⟨q, ⟨hq, hq1⟩, rfl⟩
        exact ⟨⟨q, hq, rfl⟩, by rw [mem_ofPred_eq, hfq q hq]; exact hq1⟩
    rw [hset]
    have hconv : Convex ℝ (Q ∩ {q : ℝ × ℝ | q.1 < 0}) :=
      (convex_ball _ _).inter ((convex_Iio (0 : ℝ)).is_linear_preimage
        (LinearMap.fst ℝ ℝ ℝ).isLinear)
    exact hconv.isPreconnected.image _ (hcont.mono inter_subset_left)

/-- **Comparing the differentials of two local defining functions.**  Let `f` and `f₀` vanish
at `z` and be differentiable there, and let `f` be positive wherever `f₀` is, near `z`.  Then
the differential of `f` at `z` is non-negative on every vector on which the differential of
`f₀` is positive. -/
theorem fderiv_apply_nonneg_of_eventually_pos {f f₀ : ℂ → ℝ} {z v : ℂ}
    (hf : DifferentiableAt ℝ f z) (hf₀ : DifferentiableAt ℝ f₀ z) (hz : f z = 0)
    (hz₀ : f₀ z = 0) (hv : 0 < fderiv ℝ f₀ z v) (h : ∀ᶠ w in 𝓝 z, 0 < f₀ w → 0 < f w) :
    0 ≤ fderiv ℝ f z v := by
  have hline : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
    simpa using this
  have hz0 : z + (0 : ℝ) • v = z := by simp
  have hφ₀ : HasDerivAt (fun t : ℝ => f₀ (z + t • v)) (fderiv ℝ f₀ z v) 0 := by
    have h1 : HasFDerivAt f₀ (fderiv ℝ f₀ z) (z + (0 : ℝ) • v) := by
      rw [hz0]
      exact hf₀.hasFDerivAt
    exact h1.comp_hasDerivAt (0 : ℝ) hline
  have hφ : HasDerivAt (fun t : ℝ => f (z + t • v)) (fderiv ℝ f z v) 0 := by
    have h1 : HasFDerivAt f (fderiv ℝ f z) (z + (0 : ℝ) • v) := by
      rw [hz0]
      exact hf.hasFDerivAt
    exact h1.comp_hasDerivAt (0 : ℝ) hline
  have hs₀ := hφ₀.tendsto_slope_zero_right
  have hs := hφ.tendsto_slope_zero_right
  simp only [zero_add, hz0, hz₀, hz, sub_zero, smul_eq_mul] at hs₀ hs
  have hcont : Tendsto (fun t : ℝ => z + t • v) (𝓝[>] 0) (𝓝 z) := by
    have h1 : Tendsto (fun t : ℝ => z + t • v) (𝓝 0) (𝓝 (z + (0 : ℝ) • v)) :=
      hline.continuousAt.tendsto
    rw [hz0] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hev₀ : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t⁻¹ * f₀ (z + t • v) := hs₀.eventually (lt_mem_nhds hv)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ t⁻¹ * f (z + t • v) := by
    filter_upwards [hev₀, hcont.eventually h, self_mem_nhdsWithin] with t ht₀ ht htpos
    have htpos' : (0 : ℝ) < t := htpos
    have h1 : 0 < f₀ (z + t • v) := by
      have := mul_pos htpos' ht₀
      rwa [mul_inv_cancel_left₀ htpos'.ne'] at this
    exact mul_nonneg (inv_nonneg.2 htpos'.le) (ht h1).le
  exact ge_of_tendsto hs hev

open Jordan in
/-- **A local defining function with the right signs.**  Near a point of a Jordan curve at which
the curve is a smooth regular curve there is a smooth function with non-vanishing differential
whose zero set is the curve, which is negative inside the curve and positive outside. -/
theorem exists_local_definingFunction {γ : Circle → ℂ} (hγ : Continuous γ)
    (hinj : Function.Injective γ) {p : ℂ} (hp : p ∈ range γ) (hsm : IsCurveAt (range γ) p) :
    ∃ (R : Set ℂ) (f : ℂ → ℝ), IsOpen R ∧ p ∈ R ∧ ContDiffOn ℝ ∞ f R ∧
      (∀ z ∈ R, fderiv ℝ f z ≠ 0) ∧ (∀ z ∈ R, z ∈ range γ ↔ f z = 0) ∧
      (∀ z ∈ R, z ∈ inside (range γ) → f z < 0) ∧
      ∀ z ∈ R, z ∈ outside (range γ) → 0 < f z := by
  obtain ⟨U, f, hU, hpU, hf, hdf, hX⟩ := hsm
  obtain ⟨R, hR, hpR, hRU, hne, hpos, hneg⟩ := exists_isPreconnected_sides hU hpU hf hdf
  have hK : IsCompact (range γ) := isCompact_range hγ
  have hIo : IsOpen (inside (range γ)) := isOpen_inside hK.isClosed
  have hOo : IsOpen (outside (range γ)) := isOpen_outside hK.isClosed
  have hd : Disjoint (inside (range γ)) (outside (range γ)) := disjoint_inside_outside _
  have hzero : ∀ z ∈ R, z ∈ range γ ↔ f z = 0 := fun z hz => by
    have h1 := Set.ext_iff.1 hX z
    simp only [mem_inter_iff, mem_ofPred_eq] at h1
    have hzU : z ∈ U := hRU hz
    tauto
  -- the general step: a function whose positive side is outside and negative side inside
  have key : ∀ g : ℂ → ℝ, ContDiffOn ℝ ∞ g R → (∀ z ∈ R, fderiv ℝ g z ≠ 0) →
      (∀ z ∈ R, z ∈ range γ ↔ g z = 0) → R ∩ {z | 0 < g z} ⊆ outside (range γ) →
      R ∩ {z | g z < 0} ⊆ inside (range γ) →
      ∃ (R : Set ℂ) (f : ℂ → ℝ), IsOpen R ∧ p ∈ R ∧ ContDiffOn ℝ ∞ f R ∧
        (∀ z ∈ R, fderiv ℝ f z ≠ 0) ∧ (∀ z ∈ R, z ∈ range γ ↔ f z = 0) ∧
        (∀ z ∈ R, z ∈ inside (range γ) → f z < 0) ∧
        ∀ z ∈ R, z ∈ outside (range γ) → 0 < f z := by
    intro g hg hgne hgzero hgpos hgneg
    refine ⟨R, g, hR, hpR, hg, hgne, hgzero, fun z hz hzi => ?_, fun z hz hzo => ?_⟩
    · have h0 : g z ≠ 0 := fun h0 => inside_subset_compl hzi ((hgzero z hz).2 h0)
      rcases lt_or_gt_of_ne h0 with h1 | h1
      · exact h1
      · exact absurd (hgpos ⟨hz, h1⟩) (Set.disjoint_left.1 hd hzi)
    · have h0 : g z ≠ 0 := fun h0 => outside_subset_compl hzo ((hgzero z hz).2 h0)
      rcases lt_or_gt_of_ne h0 with h1 | h1
      · exact absurd hzo (Set.disjoint_left.1 hd (hgneg ⟨hz, h1⟩))
      · exact h1
  -- each side lies in one of the two domains
  have hcov : ∀ S : Set ℂ, S ⊆ R → (∀ z ∈ S, f z ≠ 0) →
      S ⊆ inside (range γ) ∪ outside (range γ) := fun S hSR hS z hz => by
    rw [inside_union_outside]
    exact fun hzJ => hS z hz ((hzero z (hSR hz)).1 hzJ)
  have hpos' := hpos.subset_or_subset hIo hOo hd
    (hcov _ inter_subset_left fun z hz => (ne_of_gt hz.2))
  have hneg' := hneg.subset_or_subset hIo hOo hd
    (hcov _ inter_subset_left fun z hz => (ne_of_lt hz.2))
  -- both domains come arbitrarily close to `p`
  have hpi : p ∈ closure (inside (range γ)) := by
    have h1 : p ∈ frontier (inside (range γ)) := by rw [frontier_inside_range hγ hinj]; exact hp
    exact frontier_subset_closure h1
  have hpo : p ∈ closure (outside (range γ)) := by
    have h1 : p ∈ frontier (outside (range γ)) := by
      rw [frontier_outside_range hγ hinj]; exact hp
    exact frontier_subset_closure h1
  obtain ⟨a, haR, hai⟩ := mem_closure_iff.1 hpi R hR hpR
  obtain ⟨b, hbR, hbo⟩ := mem_closure_iff.1 hpo R hR hpR
  have ha0 : f a ≠ 0 := fun h0 => inside_subset_compl hai ((hzero a haR).2 h0)
  have hb0 : f b ≠ 0 := fun h0 => outside_subset_compl hbo ((hzero b hbR).2 h0)
  have hai' : a ∉ outside (range γ) := Set.disjoint_left.1 hd hai
  have hbo' : b ∉ inside (range γ) := Set.disjoint_right.1 hd hbo
  rcases hpos' with hpi' | hpo'
  · rcases hneg' with hni | hno
    · -- both sides inside: no room for the outside
      exfalso
      rcases lt_or_gt_of_ne hb0 with h1 | h1
      · exact hbo' (hni ⟨hbR, h1⟩)
      · exact hbo' (hpi' ⟨hbR, h1⟩)
    · -- the positive side is inside: change the sign
      refine key (fun z => -f z) (hf.neg.mono hRU) (fun z hz => ?_) (fun z hz => ?_) ?_ ?_
      · rw [fderiv_fun_neg]
        exact neg_ne_zero.2 (hne z hz)
      · rw [hzero z hz, neg_eq_zero]
      · rintro z ⟨hz, hz1⟩
        have hz2 : f z < 0 := neg_pos.1 hz1
        exact hno ⟨hz, hz2⟩
      · rintro z ⟨hz, hz1⟩
        have hz2 : 0 < f z := neg_neg_iff_pos.1 hz1
        exact hpi' ⟨hz, hz2⟩
  · rcases hneg' with hni | hno
    · exact key f (hf.mono hRU) hne hzero hpo' hni
    · -- both sides outside: no room for the inside
      exfalso
      rcases lt_or_gt_of_ne ha0 with h1 | h1
      · exact hai' (hno ⟨haR, h1⟩)
      · exact hai' (hpo' ⟨haR, h1⟩)

open Jordan in
/-- **A defining function of a smooth Jordan curve.**  A Jordan curve which is a smooth regular
curve near each of its points has a smooth defining function on a neighbourhood `W` of its
closed inside: the function vanishes in `W` exactly on the curve, is negative inside the curve,
non-negative at the other points of `W`, and its differential does not vanish on the curve. -/
theorem exists_definingFunction {γ : Circle → ℂ} (hγ : Continuous γ)
    (hinj : Function.Injective γ) (hsm : ∀ p ∈ range γ, IsCurveAt (range γ) p) :
    ∃ (W : Set ℂ) (f : ℂ → ℝ), IsOpen W ∧ Jordan.inside (range γ) ∪ range γ ⊆ W ∧
      ContDiff ℝ ∞ f ∧ (∀ z ∈ W, f z = 0 ↔ z ∈ range γ) ∧
      (∀ z ∈ Jordan.inside (range γ), f z < 0) ∧
      (∀ z ∈ W, z ∉ Jordan.inside (range γ) → 0 ≤ f z) ∧
      ∀ z ∈ range γ, fderiv ℝ f z ≠ 0 := by
  classical
  have hK : IsCompact (range γ) := isCompact_range hγ
  have hIo : IsOpen (inside (range γ)) := isOpen_inside hK.isClosed
  have hOo : IsOpen (outside (range γ)) := isOpen_outside hK.isClosed
  have hd : Disjoint (inside (range γ)) (outside (range γ)) := disjoint_inside_outside _
  have htri : ∀ z, z ∈ range γ ∨ z ∈ inside (range γ) ∨ z ∈ outside (range γ) := fun z => by
    by_cases hz : z ∈ range γ
    · exact Or.inl hz
    · exact Or.inr (mem_inside_or_mem_outside hz)
  -- the local defining functions, each on a neighbourhood of a closed ball
  have hloc : ∀ p : ↥(range γ), ∃ (R : Set ℂ) (f : ℂ → ℝ) (r : ℝ), 0 < r ∧
      closedBall (p : ℂ) r ⊆ R ∧ IsOpen R ∧ ContDiffOn ℝ ∞ f R ∧ (∀ z ∈ R, fderiv ℝ f z ≠ 0) ∧
      (∀ z ∈ R, z ∈ range γ ↔ f z = 0) ∧ (∀ z ∈ R, z ∈ inside (range γ) → f z < 0) ∧
      ∀ z ∈ R, z ∈ outside (range γ) → 0 < f z := by
    intro p
    obtain ⟨R, f, hR, hpR, hf, hne, hz, hi, ho⟩ :=
      exists_local_definingFunction hγ hinj p.2 (hsm p p.2)
    obtain ⟨r, hr, hrR⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hR.mem_nhds hpR)
    exact ⟨R, f, r, hr, hrR, hR, hf, hne, hz, hi, ho⟩
  choose R f r hr hrR hRo hf hne hzero hin hout using hloc
  let χ : ∀ p : ↥(range γ), ContDiffBump (p : ℂ) := fun p =>
    ⟨r p / 2, r p, half_pos (hr p), half_lt_self (hr p)⟩
  have hχR : ∀ (q : ↥(range γ)) (z : ℂ), z ∈ ball (q : ℂ) (r q) → z ∈ R q := fun q z hz =>
    hrR q (ball_subset_closedBall hz)
  have hχ0 : ∀ (q : ↥(range γ)) (z : ℂ), z ∉ ball (q : ℂ) (r q) → χ q z = 0 := fun q z hz =>
    (χ q).zero_of_le_dist (not_lt.1 fun h => hz (mem_ball.2 h))
  have hχpos : ∀ (q : ↥(range γ)) (z : ℂ), z ∈ ball (q : ℂ) (r q) → 0 < χ q z := fun q z hz =>
    (χ q).pos_of_mem_ball hz
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun x hx => ball x (r ⟨x, hx⟩))
    (fun x hx => ball_mem_nhds x (hr ⟨x, hx⟩))
  have hcover : ∀ z ∈ range γ, ∃ q ∈ t, z ∈ ball (q : ℂ) (r q) := fun z hz => by
    have := ht hz
    simp only [mem_iUnion, exists_prop] at this
    exact this
  -- the local functions cut off
  set F : ↥(range γ) → ℂ → ℝ := fun q z => χ q z * f q z with hF
  have hFaway : ∀ (q : ↥(range γ)) (z : ℂ), z ∉ R q → F q =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
    intro q z hz
    have hz' : z ∈ (closedBall (q : ℂ) (r q))ᶜ := fun h => hz (hrR q h)
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz'] with w hw
    have h0 : χ q w = 0 := hχ0 q w fun h => hw (ball_subset_closedBall h)
    simp only [hF, h0, zero_mul]
  have hFsm : ∀ q, ContDiff ℝ ∞ (F q) := by
    intro q
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ R q
    · exact (χ q).contDiffAt.mul ((hf q).contDiffAt ((hRo q).mem_nhds hz))
    · exact contDiffAt_const.congr_of_eventuallyEq (hFaway q z hz)
  have hFJ : ∀ q, ∀ z ∈ range γ, F q z = 0 := by
    intro q z hzJ
    by_cases hz : z ∈ ball (q : ℂ) (r q)
    · simp only [hF, (hzero q z (hχR q z hz)).1 hzJ, mul_zero]
    · simp only [hF, hχ0 q z hz, zero_mul]
  have hFin : ∀ q, ∀ z ∈ inside (range γ), F q z ≤ 0 ∧ (z ∈ ball (q : ℂ) (r q) → F q z < 0) := by
    intro q z hzi
    by_cases hz : z ∈ ball (q : ℂ) (r q)
    · have h1 : F q z < 0 := mul_neg_of_pos_of_neg (hχpos q z hz) (hin q z (hχR q z hz) hzi)
      exact ⟨h1.le, fun _ => h1⟩
    · have h0 : F q z = 0 := by simp only [hF, hχ0 q z hz, zero_mul]
      exact ⟨h0.le, fun h => absurd h hz⟩
  have hFout : ∀ q, ∀ z ∈ outside (range γ),
      0 ≤ F q z ∧ (z ∈ ball (q : ℂ) (r q) → 0 < F q z) := by
    intro q z hzo
    by_cases hz : z ∈ ball (q : ℂ) (r q)
    · have h1 : 0 < F q z := mul_pos (hχpos q z hz) (hout q z (hχR q z hz) hzo)
      exact ⟨h1.le, fun _ => h1⟩
    · have h0 : F q z = 0 := by simp only [hF, hχ0 q z hz, zero_mul]
      exact ⟨h0.ge, fun h => absurd h hz⟩
  have hFd : ∀ q, ∀ z ∈ range γ, fderiv ℝ (F q) z = χ q z • fderiv ℝ (f q) z := by
    intro q z hzJ
    by_cases hz : z ∈ R q
    · have h1 : HasFDerivAt (χ q) (fderiv ℝ (χ q) z) z :=
        (((χ q).contDiffAt (n := 1)).differentiableAt (by simp)).hasFDerivAt
      have h2 : HasFDerivAt (f q) (fderiv ℝ (f q) z) z :=
        (((hf q).contDiffAt ((hRo q).mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
      have h3 : fderiv ℝ (F q) z = χ q z • fderiv ℝ (f q) z + f q z • fderiv ℝ (χ q) z :=
        (h1.mul h2).fderiv
      rw [h3, (hzero q z hz).1 hzJ, zero_smul, add_zero]
    · have h0 : χ q z = 0 := hχ0 q z fun h => hz (hχR q z h)
      rw [(hFaway q z hz).fderiv_eq, h0, zero_smul]
      simp
  -- their sum
  set g : ℂ → ℝ := fun z => ∑ q ∈ t, F q z with hg
  have hgsm : ContDiff ℝ ∞ g := ContDiff.sum fun q _ => hFsm q
  set N : Set ℂ := ⋃ q ∈ t, ball ((q : ↥(range γ)) : ℂ) (r q) with hN
  have hNo : IsOpen N := isOpen_biUnion fun q _ => isOpen_ball
  have hJN : range γ ⊆ N := fun z hz => by
    obtain ⟨q, hq, hzq⟩ := hcover z hz
    exact mem_biUnion hq hzq
  have hgJ : ∀ z ∈ range γ, g z = 0 := fun z hz =>
    Finset.sum_eq_zero fun q _ => hFJ q z hz
  have hgin : ∀ z ∈ inside (range γ), g z ≤ 0 ∧ (z ∈ N → g z < 0) := by
    intro z hzi
    refine ⟨Finset.sum_nonpos fun q _ => (hFin q z hzi).1, fun hzN => ?_⟩
    simp only [hN, mem_iUnion, exists_prop] at hzN
    obtain ⟨q, hq, hzq⟩ := hzN
    exact Finset.sum_neg' (fun q _ => (hFin q z hzi).1) ⟨q, hq, (hFin q z hzi).2 hzq⟩
  have hgout : ∀ z ∈ outside (range γ), 0 ≤ g z ∧ (z ∈ N → 0 < g z) := by
    intro z hzo
    refine ⟨Finset.sum_nonneg fun q _ => (hFout q z hzo).1, fun hzN => ?_⟩
    simp only [hN, mem_iUnion, exists_prop] at hzN
    obtain ⟨q, hq, hzq⟩ := hzN
    exact Finset.sum_pos' (fun q _ => (hFout q z hzo).1) ⟨q, hq, (hFout q z hzo).2 hzq⟩
  -- a smooth function which vanishes off the inside and is `1` on the inside away from the curve
  have hsc : IsClosed (inside (range γ))ᶜ := hIo.isClosed_compl
  have hTc : IsClosed (Nᶜ ∩ (outside (range γ))ᶜ) := hNo.isClosed_compl.inter hOo.isClosed_compl
  have hdisj : Disjoint (inside (range γ))ᶜ (Nᶜ ∩ (outside (range γ))ᶜ) := by
    rw [Set.disjoint_left]
    rintro z hz1 ⟨hz2, hz3⟩
    rcases htri z with h | h | h
    · exact hz2 (hJN h)
    · exact hz1 h
    · exact hz3 h
  obtain ⟨u, hu0, hu1, hu01⟩ :=
    exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) 𝓘(ℝ, ℂ) hsc hTc hdisj
  have husm : ContDiff ℝ ∞ u := contMDiff_iff_contDiff.1 u.contMDiff
  have hu0' : ∀ z, z ∉ inside (range γ) → u z = 0 := fun z hz => hu0 hz
  have hunn : ∀ z, 0 ≤ u z := fun z => (hu01 z).1
  refine ⟨inside (range γ) ∪ N, fun z => g z - u z, hIo.union hNo,
    union_subset_union_right _ hJN, hgsm.sub husm, ?_, ?_, ?_, ?_⟩
  · -- the zero set
    intro z hzW
    constructor
    · intro h0
      rcases htri z with h | h | h
      · exact h
      · exfalso
        by_cases hzN : z ∈ N
        · have := (hgin z h).2 hzN
          have := hunn z
          linarith
        · have h1 : u z = 1 := hu1 ⟨hzN, Set.disjoint_left.1 hd h⟩
          have := (hgin z h).1
          linarith
      · exfalso
        have hzN : z ∈ N := hzW.resolve_left (Set.disjoint_right.1 hd h)
        have := (hgout z h).2 hzN
        have h1 : u z = 0 := hu0' z (Set.disjoint_right.1 hd h)
        linarith
    · intro h
      have h1 : u z = 0 := hu0' z fun hi => inside_subset_compl hi h
      simp only [hgJ z h, h1, sub_zero]
  · -- negative inside
    intro z h
    by_cases hzN : z ∈ N
    · have := (hgin z h).2 hzN
      have := hunn z
      linarith
    · have h1 : u z = 1 := hu1 ⟨hzN, Set.disjoint_left.1 hd h⟩
      have := (hgin z h).1
      linarith
  · -- non-negative at the other points of `W`
    intro z _ hzi
    have h1 : u z = 0 := hu0' z hzi
    rcases htri z with h | h | h
    · simp only [hgJ z h, h1, sub_zero, le_refl]
    · exact absurd h hzi
    · have := (hgout z h).1
      linarith
  · -- the differential on the curve
    intro z hzJ
    obtain ⟨q₀, hq₀, hzq₀⟩ := hcover z hzJ
    have hzR₀ : z ∈ R q₀ := hχR q₀ z hzq₀
    have hL₀ : fderiv ℝ (f q₀) z ≠ 0 := hne q₀ z hzR₀
    -- a direction in which the function of the ball `q₀` grows
    obtain ⟨v, hv⟩ : ∃ v : ℂ, 0 < fderiv ℝ (f q₀) z v := by
      by_contra hcon
      push Not at hcon
      apply hL₀
      ext w
      have h1 := hcon w
      have h2 := hcon (-w)
      rw [map_neg] at h2
      simp only [zero_apply]
      linarith
    have hdiff₀ : DifferentiableAt ℝ (f q₀) z :=
      ((hf q₀).contDiffAt ((hRo q₀).mem_nhds hzR₀)).differentiableAt (by simp)
    have hterm : ∀ q ∈ t, 0 ≤ χ q z * fderiv ℝ (f q) z v := by
      intro q _
      by_cases hz : z ∈ ball (q : ℂ) (r q)
      · have hzR : z ∈ R q := hχR q z hz
        have hdiff : DifferentiableAt ℝ (f q) z :=
          ((hf q).contDiffAt ((hRo q).mem_nhds hzR)).differentiableAt (by simp)
        have hev : ∀ᶠ w in 𝓝 z, 0 < f q₀ w → 0 < f q w := by
          filter_upwards [(hRo q₀).mem_nhds hzR₀, (hRo q).mem_nhds hzR] with w hw₀ hw hpos
          rcases htri w with h | h | h
          · exact absurd ((hzero q₀ w hw₀).1 h) (ne_of_gt hpos)
          · exact absurd (hin q₀ w hw₀ h) (not_lt.2 hpos.le)
          · exact hout q w hw h
        exact mul_nonneg (χ q).nonneg (fderiv_apply_nonneg_of_eventually_pos hdiff hdiff₀
          ((hzero q z hzR).1 hzJ) ((hzero q₀ z hzR₀).1 hzJ) hv hev)
      · rw [hχ0 q z hz, zero_mul]
    have hmin : IsLocalMin u z := Filter.Eventually.of_forall fun w => by
      rw [hu0' z fun hi => inside_subset_compl hi hzJ]
      exact hunn w
    have hdg : fderiv ℝ (fun z => g z - u z) z = ∑ q ∈ t, χ q z • fderiv ℝ (f q) z := by
      rw [fderiv_fun_sub (hgsm.differentiable (by simp)).differentiableAt
        (husm.differentiable (by simp)).differentiableAt, hmin.fderiv_eq_zero, sub_zero]
      rw [show g = fun z => ∑ q ∈ t, F q z from rfl,
        fderiv_fun_sum fun q _ => ((hFsm q).differentiable (by simp)).differentiableAt]
      exact Finset.sum_congr rfl fun q _ => hFd q z hzJ
    intro h0
    have h1 : (∑ q ∈ t, χ q z • fderiv ℝ (f q) z) v = 0 := by
      rw [← hdg, h0]
      rfl
    rw [sum_apply] at h1
    have h2 : 0 < ∑ q ∈ t, (χ q z • fderiv ℝ (f q) z) v :=
      Finset.sum_pos' (fun q hq => by
        simpa using hterm q hq) ⟨q₀, hq₀, by
        simpa using mul_pos (hχpos q₀ z hzq₀) hv⟩
    exact h2.ne' h1

end PlaneCurve
