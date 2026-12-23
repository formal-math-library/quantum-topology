/-
The deck action of a covering by the upper half-plane, marked by a base point.
-/
import Canon.Lemmas.Covering.Classification
import Canon.Lemmas.Kleinian.Uniformisation.Unique.SphereMaps
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology

/-!
# The marked deck action

Let `q` be a covering of a space by the upper half-plane whose fibres are the orbits of a subgroup
of `PSL(2, ℝ)`, and `z₀` a point over the base point.  A loop class `γ` gives a real matrix `α γ`
that takes `z₀` to the start of the lift of a representing loop that ends at `z₀`.  Every element
of the subgroup acts as one of them.  Read on the sphere, they are complex matrices with real
entries preserving both halves.

## Main definitions

* `Kleinian.Uniformisation.complexMatrix`: a real matrix as a complex one.

## Main results

* `Kleinian.Uniformisation.exists_markedAction`: the action.
* `Kleinian.Uniformisation.mapsTo_complexMatrix_upper`, `mapsTo_complexMatrix_lower`.
* `Kleinian.Uniformisation.moebiusAtInfinity_complexMatrix_congr`: real matrices are determined on
  the sphere by their action on the half-plane.
-/

open Set Topology Complex Hyperbolic
open UpperHalfPlane hiding I continuous_im
open scoped MatrixGroups unitInterval ComplexConjugate

noncomputable section

namespace Kleinian.Uniformisation

/-- A real matrix of determinant one as a complex one. -/
abbrev complexMatrix (A : SL(2, ℝ)) : SL(2, ℂ) :=
  Matrix.SpecialLinearGroup.map (algebraMap ℝ ℂ) A

/-- The entries of the complex matrix are real. -/
theorem conj_complexMatrix (A : SL(2, ℝ)) (i j : Fin 2) :
    conj (complexMatrix A i j) = complexMatrix A i j := by
  simp [complexMatrix]

/-- Above the line the Möbius transformation of the complex matrix is the action on `ℍ`. -/
theorem moebiusAtInfinity_complexMatrix (A : SL(2, ℝ)) (w : ℍ) :
    moebiusAtInfinity (complexMatrix A) ((w : ℂ) : OnePoint ℂ) =
      (((A • w : ℍ) : ℂ) : OnePoint ℂ) := by
  have h := UpperHalfPlane.denom_ne_zero (A : GL (Fin 2) ℝ) w
  rw [moebiusAtInfinity_coe_div (by simpa [complexMatrix, denom] using h),
    UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [complexMatrix]

/-- A real matrix preserves the upper half of the sphere. -/
theorem mapsTo_complexMatrix_upper (A : SL(2, ℝ)) :
    MapsTo (moebiusAtInfinity (complexMatrix A)) upperSphere upperSphere := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨_, (A • (⟨z, hz⟩ : ℍ)).im_pos, (moebiusAtInfinity_complexMatrix A ⟨z, hz⟩).symm⟩

/-- A real matrix preserves the lower half of the sphere. -/
theorem mapsTo_complexMatrix_lower (A : SL(2, ℝ)) :
    MapsTo (moebiusAtInfinity (complexMatrix A)) lowerSphere lowerSphere := fun p hp => by
  have h := mapsTo_conjSphere_upper
    (mapsTo_complexMatrix_upper A (mapsTo_conjSphere_lower hp))
  rwa [conjSphere_moebiusAtInfinity (conj_complexMatrix A), conjSphere_conjSphere] at h

/-- A real matrix maps each half of the sphere onto itself. -/
theorem image_complexMatrix_half (A : SL(2, ℝ)) :
    moebiusAtInfinity (complexMatrix A) '' upperSphere = upperSphere ∧
      moebiusAtInfinity (complexMatrix A) '' lowerSphere = lowerSphere := by
  have hinv : ∀ p, moebiusAtInfinity (complexMatrix A)
      (moebiusAtInfinity (complexMatrix A⁻¹) p) = p := fun p => by
    rw [← moebiusAtInfinity_mul, ← map_mul, mul_inv_cancel, map_one, moebiusAtInfinity_one]
  exact ⟨Subset.antisymm (mapsTo_complexMatrix_upper A).image_subset fun p hp =>
      ⟨_, mapsTo_complexMatrix_upper A⁻¹ hp, hinv p⟩,
    Subset.antisymm (mapsTo_complexMatrix_lower A).image_subset fun p hp =>
      ⟨_, mapsTo_complexMatrix_lower A⁻¹ hp, hinv p⟩⟩

/-- Real matrices that act alike on the half-plane act alike on the sphere. -/
theorem moebiusAtInfinity_complexMatrix_congr {A B : SL(2, ℝ)} (h : ∀ u : ℍ, A • u = B • u)
    (x : OnePoint ℂ) :
    moebiusAtInfinity (complexMatrix A) x = moebiusAtInfinity (complexMatrix B) x := by
  have hup : ∀ p ∈ upperSphere,
      moebiusAtInfinity (complexMatrix A) p = moebiusAtInfinity (complexMatrix B) p := by
    rintro _ ⟨z, hz, rfl⟩
    exact (moebiusAtInfinity_complexMatrix A ⟨z, hz⟩).trans ((congrArg (fun u : ℍ =>
      ((u : ℂ) : OnePoint ℂ)) (h _)).trans (moebiusAtInfinity_complexMatrix B ⟨z, hz⟩).symm)
  refine congrFun (Continuous.ext_on dense_upperSphere_union_lowerSphere
    (continuous_moebiusAtInfinity _) (continuous_moebiusAtInfinity _) fun p hp => ?_) x
  rcases hp with hp | hp
  · exact hup p hp
  · rw [← conjSphere_conjSphere p, ← conjSphere_moebiusAtInfinity (conj_complexMatrix A),
      ← conjSphere_moebiusAtInfinity (conj_complexMatrix B), hup _ (mapsTo_conjSphere_lower hp)]

/-- **The marked deck action.**  Matrices indexed by the loop classes at the base point preserve
the fibres and take `z₀` to the starts of the lifts ending at it; they exhaust the group. -/
theorem exists_markedAction {S : Type*} [TopologicalSpace S] {q : ℍ → S} (hq : IsCoveringMap q)
    {Γ : Subgroup PSL(2, ℝ)}
    (hΓ : ∀ z w, q z = q w ↔ ∃ M : SL(2, ℝ), (M : PSL(2, ℝ)) ∈ Γ ∧ M • z = w)
    {s₀ : S} {z₀ : ℍ} (hz₀ : q z₀ = s₀) :
    ∃ α : FundamentalGroup S s₀ → SL(2, ℝ), (∀ γ u, q (α γ • u) = q u) ∧
      (∀ (lp : Path s₀ s₀) (L : I → ℍ), Continuous L → (∀ t, q (L t) = lp t) → L 1 = z₀ →
        α (FundamentalGroup.fromPath ⟦lp⟧) • z₀ = L 0) ∧
      ∀ M : SL(2, ℝ), (M : PSL(2, ℝ)) ∈ Γ → ∃ γ, ∀ u : ℍ, α γ • u = M • u := by
  choose α hαΓ hα using fun γ : FundamentalGroup S s₀ =>
    (hΓ z₀ (hq.monodromy (γ⁻¹ : FundamentalGroup S s₀) ⟨z₀, hz₀⟩)).1
      (hz₀.trans (hq.monodromy (γ⁻¹ : FundamentalGroup S s₀) ⟨z₀, hz₀⟩).2.symm)
  have hdeck : ∀ (M : SL(2, ℝ)), (M : PSL(2, ℝ)) ∈ Γ → ∀ u : ℍ, q (M • u) = q u := fun M hM u =>
    ((hΓ u (M • u)).2 ⟨M, hM, rfl⟩).symm
  have hend : ∀ (lp : Path s₀ s₀) (L : I → ℍ), Continuous L → (∀ t, q (L t) = lp t) → L 1 = z₀ →
      α (FundamentalGroup.fromPath ⟦lp⟧) • z₀ = L 0 := by
    intro lp L hL hLp hL1
    rw [hα]
    have h := hq.monodromy_mk_eq_of_lift lp.symm ⟨z₀, hz₀⟩ (Γ := L ∘ unitInterval.symm)
      (hL.comp unitInterval.continuous_symm) (fun t => by simp [hLp]) (by simpa using hL1)
    refine Eq.trans ?_ (h.trans (by simp))
    rfl
  refine ⟨α, fun γ => hdeck _ (hαΓ γ), hend, fun M hM => ?_⟩
  let c : Path (M • z₀) z₀ := PathConnectedSpace.somePath _ _
  let lp : Path s₀ s₀ :=
    (c.map hq.continuous).cast ((hdeck M hM z₀).trans hz₀).symm hz₀.symm
  refine ⟨FundamentalGroup.fromPath ⟦lp⟧, fun u => congrFun (hq.eq_of_comp_eq
    (continuous_const_smul _) (continuous_const_smul M) (funext fun v => ?_) z₀ ?_) u⟩
  · simp only [Function.comp_apply, hdeck _ (hαΓ _), hdeck M hM]
  · rw [hend lp c c.continuous (fun t => rfl) c.target, c.source]

end Kleinian.Uniformisation
