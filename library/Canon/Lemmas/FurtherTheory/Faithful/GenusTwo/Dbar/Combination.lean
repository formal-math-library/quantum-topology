/-
Linear combinations of meromorphic automorphic functions.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.PoleForm
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Singular

/-!
# Linear combinations of test functions with poles

The test functions with poles at given points whose averages are meromorphic form a module over the
algebra, which acts from the right.

## Main results

* `FurtherTheory.Faithful.IsMeromorphicData.add`
* `FurtherTheory.Faithful.IsMeromorphicData.mul_const`
-/

open Complex Set Filter Topology LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff MatrixGroups Real

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {A σ : Type} [NormedRing A] [NormedAlgebra ℂ A] [Fintype σ]
  {ι : Γ →* SL(2, ℝ)} {j : Γ → ℂ → A} {V W : ℂ → A} {p : σ → ℂ} {a b : σ → A} {z : ℂ}

omit [NormedAlgebra ℂ A] in
/-- The average of a multiple from the right. -/
theorem average_mul_const (h : IsProperCocompact ι) {L : Set ℂ} (hL : IsCompact L)
    (hLU : L ⊆ upperHalfPlaneSet) {g : ℂ → A} (hg : Function.support g ⊆ L)
    (hz : z ∈ upperHalfPlaneSet) (c : A) :
    average ι j (fun y => g y * c) z = average ι j g z * c := by
  obtain ⟨S, hS⟩ := exists_finset_nhds h hL hLU hz
  rw [average_eq_sum hS.self_of_nhds hg, average_eq_sum hS.self_of_nhds
    fun y hy => hg fun h0 => hy (by simp only [h0, zero_mul]), Finset.sum_mul]
  simp only [mul_assoc]

/-- Test functions form a module over the algebra. -/
theorem IsTestFunction.add (hV : IsTestFunction V) (hW : IsTestFunction W) :
    IsTestFunction fun y => V y + W y where
  contDiff := hV.contDiff.add hW.contDiff
  hasCompactSupport := hV.hasCompactSupport.add hW.hasCompactSupport
  tsupport_subset := (tsupport_add V W).trans (union_subset hV.tsupport_subset hW.tsupport_subset)

/-- Test functions form a module over the algebra. -/
theorem IsTestFunction.mul_const (hV : IsTestFunction V) (c : A) :
    IsTestFunction fun y => V y * c where
  contDiff := hV.contDiff.mul contDiff_const
  hasCompactSupport := hV.hasCompactSupport.mul_right
  tsupport_subset := tsupport_mul_subset_left.trans hV.tsupport_subset

namespace IsMeromorphicData

/-- The test function and its derivative have support in a compact set. -/
theorem exists_support (hV : IsMeromorphicData ι j V p a) : ∃ L, IsCompact L ∧
    L ⊆ upperHalfPlaneSet ∧ Function.support (poleFunction V p a) ⊆ L ∧
      Function.support (poleFunctionBar V p a) ⊆ L := by
  obtain ⟨L, hL, hLU, hs⟩ := (hV.isTestFunction.isPoleFamily (a := a) hV.mem).exists_support
  refine ⟨L, hL, hLU, fun y hy => by_contra fun hn => hy ?_, fun y hy => by_contra fun hn =>
    hy (hs.self_of_nhds y hn).2.2⟩
  have h1 := hs.self_of_nhds y hn
  simp [poleFunction, h1.1, h1.2.1]

/-- The sum. -/
theorem add (hV : IsMeromorphicData ι j V p a) (hW : IsMeromorphicData ι j W p b)
    (h : IsProperCocompact ι) :
    IsMeromorphicData ι j (fun y => V y + W y) p (fun i => a i + b i) ∧
      ∀ z ∈ upperHalfPlaneSet,
        average ι j (poleFunction (fun y => V y + W y) p fun i => a i + b i) z =
          average ι j (poleFunction V p a) z + average ι j (poleFunction W p b) z := by
  obtain ⟨L, hL, hLU, hs, hs'⟩ := hV.exists_support
  obtain ⟨M, hM, hMU, ht, ht'⟩ := hW.exists_support
  have hLM := hL.union hM
  have hLMU := union_subset hLU hMU
  refine ⟨⟨hV.isTestFunction.add hW.isTestFunction, hV.mem, fun z hz => ?_⟩, fun z hz => ?_⟩
  · rw [show poleFunctionBar (fun y => V y + W y) p (fun i => a i + b i) = fun y =>
      poleFunctionBar V p a y + poleFunctionBar W p b y from funext fun y => ?_,
      average_add h hLM hLMU (hs'.trans subset_union_left) (ht'.trans subset_union_right) hz,
      hV.average_eq_zero z hz, hW.average_eq_zero z hz, add_zero]
    have h1 : dzbar (fun y => V y + W y) y = dzbar V y + dzbar W y := by
      have h2 := (hV.isTestFunction.contDiff.differentiable (by simp) y)
      have h3 := (hW.isTestFunction.contDiff.differentiable (by simp) y)
      rw [dzbar, fderiv_fun_add h2 h3, dzbar, dzbar]
      simp only [add_apply, smul_add]
      abel
    simp only [poleFunctionBar, h1, smul_add, Finset.sum_add_distrib]
    abel
  · rw [← average_add h hLM hLMU (hs.trans subset_union_left) (ht.trans subset_union_right) hz]
    congr 1
    funext y
    simp only [poleFunction, smul_add, Finset.sum_add_distrib]
    abel

/-- The multiple from the right. -/
theorem mul_const (hV : IsMeromorphicData ι j V p a) (h : IsProperCocompact ι) (c : A) :
    IsMeromorphicData ι j (fun y => V y * c) p (fun i => a i * c) ∧
      ∀ z ∈ upperHalfPlaneSet, average ι j (poleFunction (fun y => V y * c) p fun i => a i * c) z =
        average ι j (poleFunction V p a) z * c := by
  obtain ⟨L, hL, hLU, hs, hs'⟩ := hV.exists_support
  refine ⟨⟨hV.isTestFunction.mul_const c, hV.mem, fun z hz => ?_⟩, fun z hz => ?_⟩
  · rw [show poleFunctionBar (fun y => V y * c) p (fun i => a i * c) = fun y =>
      poleFunctionBar V p a y * c from funext fun y => ?_, average_mul_const h hL hLU hs' hz,
      hV.average_eq_zero z hz, zero_mul]
    have h1 : dzbar (fun y => V y * c) y = dzbar V y * c :=
      (dz_clm ((ContinuousLinearMap.mul ℂ A).flip c)
        (hV.isTestFunction.contDiff.differentiable (by simp) y)).2
    simp only [poleFunctionBar, h1, add_mul, Finset.sum_mul, smul_mul_assoc]
  · rw [← average_mul_const h hL hLU hs hz]
    congr 1
    funext y
    simp only [poleFunction, add_mul, Finset.sum_mul, smul_mul_assoc]

end IsMeromorphicData

/-- A holomorphic automorphic function is the average of a test function. -/
theorem IsAutomorphic.exists_isMeromorphicData [CompleteSpace A] {u : ℂ → A}
    (hu : IsAutomorphic ι j u) (hud : DifferentiableOn ℂ u upperHalfPlaneSet) (hj : IsFactor ι j)
    (hjh : ∀ γ, DifferentiableOn ℂ (j γ) upperHalfPlaneSet) (h : IsProperCocompact ι)
    (hp : ∀ i, p i ∈ upperHalfPlaneSet) :
    ∃ V, IsMeromorphicData ι j V p (fun _ => 0) ∧
      ∀ z ∈ upperHalfPlaneSet, average ι j (poleFunction V p fun _ => 0) z = u z := by
  obtain ⟨χ, K, hK, hKU, hχK, -, hχ⟩ := (hj.isFactorFamily hjh h).exists_cutoff
  obtain ⟨hχ1, hχ2⟩ := hχ.self_of_nhdsWithin (mem_univ 0)
  have hus : ContDiffOn ℝ ∞ u upperHalfPlaneSet :=
    (hud.contDiffOn isOpen_upperHalfPlaneSet).restrict_scalars ℝ
  have h0 : ∀ y ∉ K, χ 0 y • u y = 0 := fun y hy => by rw [hχK 0 y hy, zero_smul]
  have hs : tsupport (fun y => χ 0 y • u y) ⊆ K :=
    closure_minimal (fun y hy => by_contra fun hn => hy (h0 y hn)) hK.isClosed
  have hV : IsTestFunction fun y => χ 0 y • u y := by
    refine ⟨contDiff_iff_contDiffAt.2 fun y => ?_, HasCompactSupport.intro hK h0, hs.trans hKU⟩
    by_cases hy : y ∈ K
    · exact hχ1.contDiffAt.smul (hus.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds (hKU hy)))
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hy] with w hw using h0 w hw
  have h1 : ∀ z ∈ upperHalfPlaneSet, average ι j (fun y => χ 0 y • u y) z = u z := fun z hz =>
    hu.average_smul hz (hχ2 z hz)
  have e1 : ∀ V : ℂ → A, poleFunction V p (fun _ => 0) = V ∧
      poleFunctionBar V p (fun _ => 0) = dzbar V := fun V =>
    ⟨funext fun y => by simp [poleFunction], funext fun y => by simp [poleFunctionBar]⟩
  refine ⟨fun y => χ 0 y • u y, ⟨hV, hp, fun z hz => ?_⟩, fun z hz => ?_⟩
  · have hn := isOpen_upperHalfPlaneSet.mem_nhds hz
    rw [(e1 _).2, ← dzbar_average h hK hKU hs hjh hz fun γ =>
      hV.contDiff.differentiable (by simp) _,
      (dz_congr (g := u) (by filter_upwards [hn] using h1)).2]
    exact dzbar_eq_zero_of_differentiableAt (hud.differentiableAt hn)
  · rw [(e1 _).1, h1 z hz]

end FurtherTheory.Faithful

end
