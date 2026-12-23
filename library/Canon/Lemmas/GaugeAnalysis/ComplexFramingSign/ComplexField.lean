/-
The complex structures of an almost complex bifold on 1-forms and on self-dual 2-forms.
-/
import Canon.TopologicalTheories.Excision.CylindricalEnd
import Canon.Lemmas.GaugeAnalysis.ComplexFramingSign.PositiveStructure

/-!
# The complex structures of an almost complex bifold

An almost complex structure of a bifold squares to `-1` on 1-forms, and on pairs of a function and
a self-dual 2-form.  It carries bifold 1-forms to bifold 1-forms.  On a cylindrical end it is
determined by the field `J(∂/∂t)`, so it does not depend on the time.

## Main results

* `GaugeAnalysis.ComplexField.selfDual_selfDual`: the self-dual part is a projection on 2-forms.
* `GaugeAnalysis.ComplexField.valueI_valueI`: the structure squares to `-1` on self-dual pairs.
* `GaugeAnalysis.ComplexField.isOneForm_oneFormI`: it carries 1-forms to 1-forms.
* `GaugeAnalysis.ComplexField.toFun_eq_of_column`: one column determines it on a product piece.
-/

noncomputable section

namespace GaugeAnalysis.ComplexField

open scoped Manifold ContDiff Matrix
open Set InstantonWeb FarTopology.Excision GaugeAnalysis.FourComplex

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S₄ : Set W}
  {A : BifoldAtlas 4 (𝓡 4) W S₄} {g : BifoldMetric A} (J : FarTopology.Excision.ComplexField g)

/-- Endomorphisms of three-space with equal matrix entries are equal. -/
theorem end3_ext {a b : End3} (h : ∀ c : End3 →ₗ[ℝ] ℝ, c a = c b) : a = b := by
  refine ContinuousLinearMap.ext fun v => PiLp.ext fun k => ?_
  exact h (((EuclideanSpace.proj (𝕜 := ℝ) k).comp
    (ContinuousLinearMap.apply ℝ _ v)).toLinearMap)

/-- The real 2-form read by a functional on the coefficients. -/
def component (c : End3 →ₗ[ℝ] ℝ) (β : FrameTwoForm A) (i : A.Index) (z : Coord 4) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => c (β i z μ ν)

variable {i : A.Index} {z : Coord 4}

/-- The self-dual part is half the form and its Hodge star. -/
theorem component_selfDual (c : End3 →ₗ[ℝ] ℝ) (β : FrameTwoForm A) :
    component c (selfDual g β) i z =
      (2 : ℝ)⁻¹ • (component c β i z + hodge (g.gram i z) (component c β i z)) := by
  ext μ ν
  simp [component, selfDual, hodge_apply]
  ring

/-- An adapted frame at a point of a chart. -/
theorem exists_adapted_at (hz : z ∈ A.domain i) :
    ∃ P, IsAdapted (g.gram i z) (J.toFun i z) P := by
  have hG := g.posDef_gram i z hz
  have hpos : 0 < g.gram i z 0 0 := hG.diag_pos
  obtain ⟨P, hP, -⟩ := exists_adapted hG (J.square i z hz) (J.orthogonal i z hz)
    (J.positive i z hz) (v := (Real.sqrt (g.gram i z 0 0))⁻¹ • unitVec 0) (by
      simp [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt hpos.le, hpos.ne'])
  exact ⟨P, hP⟩

/-- The self-dual part is a projection on the 2-forms of an almost complex bifold. -/
theorem selfDual_selfDual (J : FarTopology.Excision.ComplexField g) (hz : z ∈ A.domain i) {β : FrameTwoForm A}
    (hβ : ∀ μ ν, β i z ν μ = -β i z μ ν) (μ ν : Fin 4) :
    selfDual g (selfDual g β) i z μ ν = selfDual g β i z μ ν := by
  obtain ⟨P, hP⟩ := exists_adapted_at J hz
  refine end3_ext fun c => ?_
  have hs : (component c β i z)ᵀ = -component c β i z :=
    Matrix.ext fun k l => by simp [component, hβ k l]
  have hh := hodge_hodge hP hs
  have hlin : ∀ (r : ℝ) (X Y : Matrix (Fin 4) (Fin 4) ℝ),
      hodge (g.gram i z) (r • (X + Y)) = r • (hodge (g.gram i z) X + hodge (g.gram i z) Y) :=
    fun r X Y => by
      ext k l
      simp only [hodge, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have key : component c (selfDual g (selfDual g β)) i z = component c (selfDual g β) i z := by
    rw [component_selfDual, component_selfDual, hlin, hh]
    module
  exact congrFun (congrFun key μ) ν

/-- The self-dual part of a 2-form is a 2-form. -/
theorem selfDual_antisymm {β : FrameTwoForm A} (hβ : ∀ μ ν, β i z ν μ = -β i z μ ν)
    (μ ν : Fin 4) : selfDual g β i z ν μ = -selfDual g β i z μ ν := by
  refine end3_ext fun c => ?_
  have h := congrFun (congrFun (transpose_hodge (g.gram i z) (component c β i z)) μ) ν
  have e : ∀ μ ν, c (selfDual g β i z μ ν) =
      (2 : ℝ)⁻¹ * (c (β i z μ ν) + hodge (g.gram i z) (component c β i z) μ ν) := fun μ ν =>
    congrFun (congrFun (component_selfDual c β) μ) ν
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
  rw [map_neg, e, e, h, hβ μ ν, map_neg]
  ring

/-- The first part of the action on pairs, read by a functional. -/
theorem map_valueI_fst (c : End3 →ₗ[ℝ] ℝ) (v : FrameZeroForm A × FrameTwoForm A) :
    c ((J.valueI v).1 i z) =
      valueFst (g.gram i z) (J.toFun i z) (component c v.2 i z) := by
  simp [FarTopology.Excision.ComplexField.valueI, valueFst, component, Matrix.trace,
    Matrix.mul_apply, Fin.sum_univ_four]
  ring

/-- The second part of the action on pairs, read by a functional. -/
theorem component_valueI_snd (c : End3 →ₗ[ℝ] ℝ) (v : FrameZeroForm A × FrameTwoForm A) :
    component c (J.valueI v).2 i z =
      valueSnd (g.gram i z) (J.toFun i z) (c (v.1 i z)) (component c v.2 i z) := by
  ext μ ν
  simp [FarTopology.Excision.ComplexField.valueI, valueSnd, component, Matrix.mul_apply,
    Fin.sum_univ_four, mul_comm]
  ring

/-- The structure squares to `-1` on a function and a self-dual 2-form. -/
theorem valueI_valueI (hz : z ∈ A.domain i) {v : FrameZeroForm A × FrameTwoForm A}
    (hanti : ∀ μ ν, v.2 i z ν μ = -v.2 i z μ ν)
    (hsd : ∀ μ ν, selfDual g v.2 i z μ ν = v.2 i z μ ν) :
    (J.valueI (J.valueI v)).1 i z = -v.1 i z ∧
      ∀ μ ν, (J.valueI (J.valueI v)).2 i z μ ν = -v.2 i z μ ν := by
  obtain ⟨P, hP⟩ := exists_adapted_at J hz
  have hanti' : ∀ c : End3 →ₗ[ℝ] ℝ, (component c v.2 i z)ᵀ = -component c v.2 i z := fun c =>
    Matrix.ext fun k l => by simp [component, hanti k l]
  refine ⟨end3_ext fun c => ?_, fun μ ν => end3_ext fun c => ?_⟩
  · rw [map_valueI_fst, component_valueI_snd, valueFst_value hP _ (hanti' c), map_neg]
  · have hh : hodge (g.gram i z) (component c v.2 i z) = component c v.2 i z := by
      ext k l
      have h : c (selfDual g v.2 i z k l) = _ :=
        congrFun (congrFun (component_selfDual c v.2) k) l
      rw [hsd k l] at h
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] at h
      change component c v.2 i z k l = _ at h
      linarith
    have h : c ((J.valueI (J.valueI v)).2 i z μ ν) = _ :=
      congrFun (congrFun (component_valueI_snd J c (J.valueI v)) μ) ν
    rw [h, map_valueI_fst, component_valueI_snd, valueSnd_value hP _ (hanti' c) hh, map_neg]
    rfl

/-- The action on pairs is additive. -/
theorem valueI_add (v v' : FrameZeroForm A × FrameTwoForm A) :
    J.valueI (v + v') = J.valueI v + J.valueI v' := by
  refine Prod.ext ?_ ?_
  · funext i z
    simp [FarTopology.Excision.ComplexField.valueI, Finset.sum_add_distrib, smul_add]
    abel
  · funext i z μ ν
    simp [FarTopology.Excision.ComplexField.valueI, Finset.sum_add_distrib, smul_add]
    abel

/-- The action on pairs is homogeneous. -/
theorem valueI_smul (r : ℝ) (v : FrameZeroForm A × FrameTwoForm A) :
    J.valueI (r • v) = r • J.valueI v := by
  refine Prod.ext ?_ ?_
  · funext i z
    simp [FarTopology.Excision.ComplexField.valueI, Finset.smul_sum, smul_comm r]
  · funext i z μ ν
    simp [FarTopology.Excision.ComplexField.valueI, Finset.smul_sum, smul_comm r, smul_sub]

/-- The action on 1-forms squares to `-1` on the charts. -/
theorem oneFormI_oneFormI (hz : z ∈ A.domain i) (u : FrameOneForm A) (μ : Fin 4) :
    J.oneFormI (J.oneFormI u) i z μ = -u i z μ := by
  refine end3_ext fun c => ?_
  have h := fun k => congrFun (congrFun (J.square i z hz) k) μ
  simp only [Matrix.mul_apply, Fin.sum_univ_four] at h
  have hI : ∀ (v : FrameOneForm A) ν, c (J.oneFormI v i z ν) =
      -∑ k, J.toFun i z k ν * c (v i z k) := fun v ν => by
    simp [FarTopology.Excision.ComplexField.oneFormI]
  simp only [hI, map_neg, Fin.sum_univ_four]
  have e : ∀ k, (-1 : Matrix (Fin 4) (Fin 4) ℝ) k μ = -(1 : Matrix (Fin 4) (Fin 4) ℝ) k μ :=
    fun k => rfl
  have s : c (u i z μ) = ∑ k, (1 : Matrix (Fin 4) (Fin 4) ℝ) k μ * c (u i z k) := by
    simp [Matrix.one_apply]
  rw [s, Fin.sum_univ_four]
  simp only [e] at h
  linear_combination c (u i z 0) * h 0 + c (u i z 1) * h 1 + c (u i z 2) * h 2 + c (u i z 3) * h 3

/-- The action on 1-forms carries bifold 1-forms to bifold 1-forms. -/
theorem isOneForm_oneFormI {P : BifoldBundle A} {u : FrameOneForm A} (hu : P.IsOneForm u) :
    P.IsOneForm (J.oneFormI u) := by
  obtain ⟨hs, hzero, hstar, hlift⟩ := hu
  refine ⟨fun i μ => ?_, fun i x hx => ?_, fun i x μ => ?_, fun i j U ψ hl r hr hf μ => ?_⟩
  · exact (ContDiffOn.sum fun ν _ => (J.contDiffOn_toFun i ν μ).smul (hs i ν)).neg
  · funext μ
    simp [FarTopology.Excision.ComplexField.oneFormI, hzero i x hx, -smul_zero]
    exact Finset.sum_eq_zero fun k _ => end3_ext fun c => by simp
  · let S : End3 →ₗ⋆[ℝ] End3 := ContinuousLinearMap.adjoint.toLinearEquiv.toLinearMap
    show S (-∑ ν, J.toFun i x ν μ • u i x ν) = -(-∑ ν, J.toFun i x ν μ • u i x ν)
    have hS : ∀ k, S (u i x k) = -u i x k := hstar i x
    simp only [map_neg, map_sum, LinearMap.map_smulₛₗ, hS, smul_neg, Finset.sum_neg_distrib]
    rfl
  · have h := fun k l => congrFun (congrFun (J.comm_lift i j U ψ hl r hr) k) l
    simp only [Matrix.mul_apply] at h
    let C := ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3))
    let R : End3 →ₗ[ℝ] End3 := (C.flip (P.transition i j r (ψ r))).toLinearMap
    let L : End3 →ₗ[ℝ] End3 := (C (P.transition i j r (ψ r))).toLinearMap
    have hu : ∀ k, R (∑ ν, jacobian ψ r ν k • u j (ψ r) ν) = L (u i r k) :=
      hlift i j U ψ hl r hr hf
    have ss : ∀ (f : Fin 4 → ℝ) (X : End3), (∑ k, f k) • X = ∑ k, f k • X := fun f X => by
      exact Finset.sum_smul (R := ℝ) (M := End3)
    show R (∑ ν, jacobian ψ r ν μ • -∑ σ, J.toFun j (ψ r) σ ν • u j (ψ r) σ) =
      L (-∑ ρ, J.toFun i r ρ μ • u i r ρ)
    calc R (∑ ν, jacobian ψ r ν μ • -∑ σ, J.toFun j (ψ r) σ ν • u j (ψ r) σ)
        = -∑ σ, (∑ ν, J.toFun j (ψ r) σ ν * jacobian ψ r ν μ) • R (u j (ψ r) σ) := by
          simp only [map_sum, map_smul, map_neg, ss, Finset.smul_sum, smul_neg,
            smul_smul, Finset.sum_neg_distrib]
          rw [Finset.sum_comm]
          exact congrArg Neg.neg (Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ν _ => by
            rw [mul_comm])
      _ = -∑ ρ, J.toFun i r ρ μ • R (∑ σ, jacobian ψ r σ ρ • u j (ψ r) σ) := by
          simp only [← h, map_sum, map_smul, ss, Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          exact congrArg Neg.neg (Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by
            rw [mul_comm])
      _ = L (-∑ ρ, J.toFun i r ρ μ • u i r ρ) := by
          simp only [hu, map_neg, map_sum, map_smul]

/-- At two points with one product Gram matrix and one column `J(∂/∂t)` the structures agree. -/
theorem toFun_eq_of_column {i' : A.Index} {z' : Coord 4} (hz : z ∈ A.domain i)
    (hz' : z' ∈ A.domain i') (hg : g.gram i z = g.gram i' z') (h00 : g.gram i z 0 0 = 1)
    (hcol : ∀ k, J.toFun i z k 0 = J.toFun i' z' k 0) : J.toFun i z = J.toFun i' z' :=
  eq_of_mulVec_eq (g.posDef_gram i z hz) (J.square i z hz) (J.orthogonal i z hz)
    (J.positive i z hz) (J.square i' z' hz') (hg ▸ J.orthogonal i' z' hz')
    (J.positive i' z' hz') (v := unitVec 0) (by simpa using h00) (funext fun k => by simpa using hcol k)

end GaugeAnalysis.ComplexField

end
