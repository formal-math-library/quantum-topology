/-
The orientation of a real vector space with a complex structure.
-/
import Canon.Geometry.Manifold.AlmostComplex
import Canon.Lemmas.Manifold.AlmostComplexShear
import Canon.Lemmas.Manifold.CoordChangeOrientation
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# The orientation of a complex structure

A basis `v₀, Jv₀, v₁, Jv₁, …` of a real vector space with a complex structure `J` has an
orientation that does not depend on the vectors, since complex linear automorphisms have positive
real determinant.  On an almost complex manifold these orientations are constant in charts.

## Main results

* `SkeinCount.AlmostComplex.exists_isComplexFrame`, `SkeinCount.AlmostComplex.exists_frame`: bases
  of this form exist.
* `SkeinCount.AlmostComplex.orientation_eq`, `SkeinCount.AlmostComplex.frame_orientation_eq`: they
  have one orientation.
* `SkeinCount.AlmostComplex.eventually_orientation_eq`: it is locally constant.
-/

noncomputable section

open Module
open scoped Manifold ContDiff Topology

namespace SkeinCount.AlmostComplex

section Linear

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The family `b` is of the form `v₀, Jv₀, v₁, Jv₁, …`. -/
def IsComplexFrame (J : V →ₗ[ℝ] V) {n : ℕ} (b : Fin n → V) : Prop :=
  ∀ k l : Fin n, Even (k : ℕ) → (l : ℕ) = k + 1 → b l = J (b k)

/-- The complex vector space given by `J`. -/
abbrev toModule {J : V →ₗ[ℝ] V} (hJ : J ∘ₗ J = -LinearMap.id) : Module ℂ V :=
  Module.compHom V (Complex.lift (⟨J, hJ⟩ : {I' : Module.End ℝ V // I' * I' = -1})).toRingHom

/-- Multiplication by a complex number in the complex vector space given by `J`. -/
theorem smul_eq {J : V →ₗ[ℝ] V} (hJ : J ∘ₗ J = -LinearMap.id) (c : ℂ) (v : V) :
    letI := toModule hJ
    c • v = c.re • v + c.im • J v :=
  rfl

/-- The real and the complex multiplication given by `J` agree. -/
theorem isScalarTower {J : V →ₗ[ℝ] V} (hJ : J ∘ₗ J = -LinearMap.id) :
    letI := toModule hJ
    IsScalarTower ℝ ℂ V :=
  letI := toModule hJ
  ⟨fun r c v => LinearMap.congr_fun ((Complex.lift
    (⟨J, hJ⟩ : {I' : Module.End ℝ V // I' * I' = -1})).map_smul_of_tower r c) v⟩

/-- In the real basis `c₀, i c₀, c₁, i c₁, …` of a complex basis `c` every second vector is `i`
times the one before. -/
theorem smulTower_succ [Module ℂ V] [IsScalarTower ℝ ℂ V] {m n : ℕ} (c : Basis (Fin m) ℂ V)
    (h : m * 2 = n) {k l : Fin n} (hk : Even (k : ℕ)) (hl : (l : ℕ) = k + 1) :
    (Complex.basisOneI.smulTower c).reindex
        (((Equiv.prodComm (Fin 2) (Fin m)).trans finProdFinEquiv).trans (finCongr h)) l =
      Complex.I • (Complex.basisOneI.smulTower c).reindex
        (((Equiv.prodComm (Fin 2) (Fin m)).trans finProdFinEquiv).trans (finCongr h)) k := by
  obtain ⟨r, hr⟩ := hk
  have hk0 : (finProdFinEquiv.symm ((finCongr h).symm k)).2 = 0 := Fin.ext (by
    simp [finProdFinEquiv, Fin.modNat]; omega)
  have hl1 : (finProdFinEquiv.symm ((finCongr h).symm l)).2 = 1 := Fin.ext (by
    simp [finProdFinEquiv, Fin.modNat]; omega)
  have hkl : (finProdFinEquiv.symm ((finCongr h).symm l)).1 =
      (finProdFinEquiv.symm ((finCongr h).symm k)).1 := Fin.ext (by
    simp [finProdFinEquiv, Fin.divNat]; omega)
  rw [Basis.reindex_apply, Basis.reindex_apply, Basis.smulTower_apply, Basis.smulTower_apply]
  show Complex.basisOneI (finProdFinEquiv.symm ((finCongr h).symm l)).2 •
      c (finProdFinEquiv.symm ((finCongr h).symm l)).1 =
    Complex.I • Complex.basisOneI (finProdFinEquiv.symm ((finCongr h).symm k)).2 •
      c (finProdFinEquiv.symm ((finCongr h).symm k)).1
  rw [hk0, hl1, hkl, Complex.coe_basisOneI]
  simp

/-- A vector space with a complex structure has a complex frame. -/
theorem exists_isComplexFrame [FiniteDimensional ℝ V] {J : V →ₗ[ℝ] V}
    (hJ : J ∘ₗ J = -LinearMap.id) :
    ∃ b : Basis (Fin (finrank ℝ V)) ℝ V, IsComplexFrame J b := by
  let := toModule hJ
  have := isScalarTower hJ
  have : FiniteDimensional ℂ V := FiniteDimensional.right ℝ ℂ V
  have h2 : finrank ℂ V * 2 = finrank ℝ V := by
    rw [← finrank_mul_finrank ℝ ℂ V, Complex.finrank_real_complex, mul_comm]
  refine ⟨_, fun k l hk hl => (smulTower_succ (finBasis ℂ V) h2 hk hl).trans ?_⟩
  simp [smul_eq hJ]

/-- Two complex frames have the same orientation. -/
theorem orientation_eq [FiniteDimensional ℝ V] {J : V →ₗ[ℝ] V}
    (hJ : J ∘ₗ J = -LinearMap.id) {b b' : Basis (Fin (finrank ℝ V)) ℝ V}
    (hb : IsComplexFrame J b) (hb' : IsComplexFrame J b') : b.orientation = b'.orientation := by
  let := toModule hJ
  have := isScalarTower hJ
  have : FiniteDimensional ℂ V := FiniteDimensional.right ℝ ℂ V
  have hE := LinearMap.even_finrank_of_comp_self_eq_neg_id J hJ
  have hJJ : ∀ v, J (J v) = -v := LinearMap.congr_fun hJ
  let A : V ≃ₗ[ℝ] V := b.equiv b' (Equiv.refl _)
  have hA : ∀ k, A (b k) = b' k := fun k => b.equiv_apply k b' _
  have hJA : ∀ v, A (J v) = J (A v) := by
    have h : A.toLinearMap ∘ₗ J = J ∘ₗ A.toLinearMap := b.ext fun k => by
      show A (J (b k)) = J (A (b k))
      rcases Nat.even_or_odd (k : ℕ) with hk | ⟨r, hr⟩
      · have hlt : (k : ℕ) + 1 < finrank ℝ V := by
          obtain ⟨r, hr⟩ := hk
          obtain ⟨s, hs⟩ := hE
          have := k.2
          omega
        rw [← hb k ⟨k + 1, hlt⟩ hk rfl, hA, hA, hb' k ⟨k + 1, hlt⟩ hk rfl]
      · have hlt : 2 * r < finrank ℝ V := by have := k.2; omega
        have he : Even ((⟨2 * r, hlt⟩ : Fin (finrank ℝ V)) : ℕ) := even_two_mul r
        have hk : (k : ℕ) = ((⟨2 * r, hlt⟩ : Fin (finrank ℝ V)) : ℕ) + 1 := hr
        rw [hb _ k he hk, hJJ, map_neg, hA, ← hb _ k he hk, hA, hb' _ k he hk, hJJ]
    exact LinearMap.congr_fun h
  let A' : V ≃ₗ[ℂ] V := { A with
    map_smul' := fun c v => by
      show A (c • v) = c • A v
      rw [smul_eq hJ, smul_eq hJ, map_add, map_smul, map_smul, hJA] }
  rw [Basis.orientation_eq_iff_det_pos]
  have h1 : (b' : Fin (finrank ℝ V) → V) = A.toLinearMap ∘ b := funext fun k => (hA k).symm
  have h2 : A.toLinearMap = A'.toLinearMap.restrictScalars ℝ := rfl
  rw [h1, Basis.det_comp, Basis.det_self, mul_one, h2, LinearMap.det_restrictScalars,
    Algebra.norm_complex_apply]
  exact Complex.normSq_pos.2 (LinearEquiv.isUnit_det' A').ne_zero

end Linear

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

omit [FiniteDimensional ℝ E] in
/-- An almost complex structure has the square `-1` at every point. -/
theorem toLinearMap_comp_self (hJ : IsAlmostComplexStructure J) (x : X) :
    (J x).toLinearMap ∘ₗ (J x).toLinearMap = -LinearMap.id :=
  congrArg ContinuousLinearMap.toLinearMap (hJ.comp_self x)

/-- Every tangent space has a complex frame. -/
theorem exists_frame (hJ : IsAlmostComplexStructure J) (x : X) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace 𝓘(ℝ, E) x),
      IsComplexFrame (J x).toLinearMap b :=
  exists_isComplexFrame (V := E) (toLinearMap_comp_self hJ x)

/-- All complex frames of a tangent space have one orientation. -/
theorem frame_orientation_eq (hJ : IsAlmostComplexStructure J) {x : X}
    {b b' : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace 𝓘(ℝ, E) x)}
    (hb : IsComplexFrame (J x).toLinearMap b) (hb' : IsComplexFrame (J x).toLinearMap b') :
    b.orientation = b'.orientation :=
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) x) := inferInstanceAs (FiniteDimensional ℝ E)
  orientation_eq (toLinearMap_comp_self hJ x) hb hb'

/-- The structure `J` read in the chart at `x₀`. -/
def inChart (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (x₀ x : X) :
    E →L[ℝ] E :=
  (tangentCoordChange 𝓘(ℝ, E) x x₀ x).comp
    ((show E →L[ℝ] E from J x).comp (tangentCoordChange 𝓘(ℝ, E) x₀ x x))

omit [FiniteDimensional ℝ E] in
/-- In a chart an almost complex structure is continuous. -/
theorem continuousAt_inChart (hJ : IsAlmostComplexStructure J) (x₀ : X) :
    ContinuousAt (inChart J x₀) x₀ := by
  have h := ((contMDiffAt_hom_bundle _).1 (hJ.contMDiff x₀)).2.continuousAt
  refine h.congr ?_
  filter_upwards [chart_source_mem_nhds E x₀] with x hx
  exact (tangentBundleCore 𝓘(ℝ, E) X).inCoordinates_eq (tangentBundleCore 𝓘(ℝ, E) X)
    (show E →L[ℝ] E from J x) hx hx

/-- Complex frames at nearby points have one orientation in a chart. -/
theorem eventually_orientation_eq (hJ : IsAlmostComplexStructure J) (x₀ : X)
    (b₀ : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace 𝓘(ℝ, E) x₀))
    (hb₀ : IsComplexFrame (J x₀).toLinearMap b₀) :
    ∀ᶠ x in 𝓝 x₀, ∃ (A : TangentSpace 𝓘(ℝ, E) x ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x₀)
      (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace 𝓘(ℝ, E) x)),
      (∀ v, A v = tangentCoordChange 𝓘(ℝ, E) x x₀ x v) ∧ IsComplexFrame (J x).toLinearMap b ∧
        Orientation.map (Fin (finrank ℝ E)) A b.orientation = b₀.orientation := by
  let c₀ : Basis (Fin (finrank ℝ E)) ℝ E := b₀
  let w : X → Fin (finrank ℝ E) → E := fun x k =>
    if Even (k : ℕ) then c₀ k else inChart J x₀ x (c₀ ⟨(k : ℕ) - 1, by omega⟩)
  have hw : ContinuousAt w x₀ := by
    refine continuousAt_pi.2 fun k => ?_
    by_cases hk : Even (k : ℕ)
    · simp only [w, if_pos hk]
      exact continuousAt_const
    · simp only [w, if_neg hk]
      exact (continuousAt_inChart hJ x₀).clm_apply continuousAt_const
  have hself : inChart J x₀ x₀ = J x₀ := by
    have h : ∀ v : E, tangentCoordChange 𝓘(ℝ, E) x₀ x₀ x₀ v = v := fun v =>
      tangentCoordChange_self (mem_extChartAt_source x₀)
    ext v
    show tangentCoordChange 𝓘(ℝ, E) x₀ x₀ x₀
      (J x₀ (tangentCoordChange 𝓘(ℝ, E) x₀ x₀ x₀ v)) = J x₀ v
    rw [h v]
    exact h _
  have hw₀ : w x₀ = c₀ := funext fun k => by
    by_cases hk : Even (k : ℕ)
    · exact if_pos hk
    · obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.1 hk
      refine (if_neg hk).trans ?_
      rw [hself]
      exact (hb₀ ⟨(k : ℕ) - 1, by omega⟩ k ⟨r, by simp; omega⟩ (by simp; omega)).symm
  have hdet : ∀ᶠ x in 𝓝 x₀, 0 < c₀.det (w x) := by
    have hc : Continuous fun v : Fin (finrank ℝ E) → E => c₀.det v := by
      simp only [Basis.det_apply]
      exact Continuous.matrix_det (continuous_matrix fun i j =>
        (c₀.coord i).continuous_of_finiteDimensional.comp (continuous_apply j))
    refine (ContinuousAt.comp (g := fun v => c₀.det v) hc.continuousAt hw).eventually
      (lt_mem_nhds ?_)
    show 0 < c₀.det (w x₀)
    rw [hw₀, c₀.det_self]
    exact one_pos
  filter_upwards [hdet, chart_source_mem_nhds E x₀] with x hx hxs
  let A : E ≃ₗ[ℝ] E := Manifold.coordChangeEquiv (I := 𝓘(ℝ, E)) (mem_chart_source E x) hxs
  have hwb := (c₀.is_basis_iff_det (v := w x)).2 (isUnit_iff_ne_zero.2 hx.ne')
  let d : Basis (Fin (finrank ℝ E)) ℝ E := Basis.mk hwb.1 hwb.2.ge
  have hd : ∀ k, d k = w x k := fun k => Basis.mk_apply hwb.1 hwb.2.ge k
  refine ⟨A, d.map A.symm, fun _ => rfl, fun k l hk hl => ?_, ?_⟩
  · have hl' : ¬ Even (l : ℕ) := by rw [hl]; exact fun h => (Nat.even_add_one.1 h) hk
    have e : (⟨(l : ℕ) - 1, by omega⟩ : Fin (finrank ℝ E)) = k := Fin.ext (by simp [hl])
    show A.symm (d l) = J x (A.symm (d k))
    rw [hd, hd]
    simp only [w, if_neg hl', if_pos hk, e]
    refine A.injective ?_
    rw [A.apply_symm_apply]
    rfl
  · have h1 : Orientation.map (Fin (finrank ℝ E)) A (d.map A.symm).orientation = d.orientation := by
      rw [← Basis.orientation_map]
      congr 1
      ext k
      simp
    refine h1.trans ((c₀.orientation_eq_iff_det_pos d).2 ?_).symm
    rwa [show (d : Fin (finrank ℝ E) → E) = w x from funext hd]

end Manifold

end SkeinCount.AlmostComplex
