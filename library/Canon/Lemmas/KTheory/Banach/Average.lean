/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.RelativeClass
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral

/-!
# Averaging matrices over a compact group

For a compact group acting continuously on a Banach algebra and two continuous matrix
representations, the average over the group of `g ↦ ρ'(g) α_g(a) ρ(g)⁻¹` turns a matrix `a` over
the algebra into an intertwiner, fixes intertwiners, commutes with equivariant maps and moves
`a` no further than the supremum of the moves by the elements of the group.  So intertwiners
lift along surjective equivariant maps.

## Main results

* `KTheory.AlgAction.twist`: the transform of a matrix by a group element.
* `KTheory.AlgAction.average`: the average.
* `KTheory.AlgAction.exists_intertwiner_map_eq`: intertwiners lift.
-/

open Matrix MeasureTheory

namespace KTheory

namespace AlgAction

variable {G : Type*} [Group G] [TopologicalSpace G] {A B : Type*}
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  (α : AlgAction G A) {β : AlgAction G B}
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (π : G →* Matrix κ κ ℂ) (ρ : G →* Matrix ι ι ℂ)

/-- The transform `π(g) α_g(a) ρ(g)⁻¹` of a matrix over the algebra by an element of the group. -/
def twist (g : G) (a : Matrix κ ι A) : Matrix κ ι A :=
  Matrix.of fun i j => ∑ k, ∑ l, (π g i k * ρ g⁻¹ l j) • α.toFun g (a k l)

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The entries of the transform. -/
theorem twist_apply (g : G) (a : Matrix κ ι A) (i : κ) (j : ι) :
    α.twist π ρ g a i j = ∑ k, ∑ l, (π g i k * ρ g⁻¹ l j) • α.toFun g (a k l) := rfl

omit [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The scalar part of a finite sum is the sum of the scalar parts. -/
theorem fst_finsetSum {m : Type*} (t : Finset m) (F : m → Unitization ℂ A) :
    (∑ k ∈ t, F k).fst = ∑ k ∈ t, (F k).fst := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert k t hk ih => simp [Finset.sum_insert hk, ih]

omit [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The part in the algebra of a finite sum is the sum of these parts. -/
theorem snd_finsetSum {m : Type*} (t : Finset m) (F : m → Unitization ℂ A) :
    (∑ k ∈ t, F k).snd = ∑ k ∈ t, (F k).snd := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert k t hk ih => simp [Finset.sum_insert hk, ih]

/-- The transform is given by matrix products over the algebra with a unit adjoined. -/
theorem map_inr_twist (g : G) (a : Matrix κ ι A) :
    (α.twist π ρ g a).map (fun x => (x : Unitization ℂ A)) =
      (π g).map (algebraMap ℂ (Unitization ℂ A)) *
        (a.map (fun x => (x : Unitization ℂ A))).map (α.unitAction g) *
        (ρ g⁻¹).map (algebraMap ℂ (Unitization ℂ A)) := by
  ext i j
  · simp [Matrix.mul_apply, Unitization.algebraMap_eq_inl, unitAction_apply, fst_finsetSum]
  · simp only [Matrix.map_apply, twist_apply, Matrix.mul_apply, Unitization.snd_inr,
      Unitization.algebraMap_eq_inl, unitAction_apply, Finset.sum_mul, snd_finsetSum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    simp [smul_smul, mul_comm (π g i k)]

/-- A matrix over the algebra is an intertwiner exactly when the transforms fix it. -/
theorem intertwines_map_inr_iff (a : Matrix κ ι A) :
    Intertwines α.unitAction π ρ (a.map fun x => (x : Unitization ℂ A)) ↔
      ∀ g, α.twist π ρ g a = a := by
  have hinj : Function.Injective fun M : Matrix κ ι A =>
      M.map fun x => (x : Unitization ℂ A) := fun M N h => by
    ext i j
    exact Unitization.inr_injective (congrFun (congrFun h i) j)
  have hρ : ∀ g, (ρ g).map (algebraMap ℂ (Unitization ℂ A)) *
      (ρ g⁻¹).map (algebraMap ℂ (Unitization ℂ A)) = 1 := fun g => by
    rw [← Matrix.map_mul, ← map_mul, mul_inv_cancel, map_one,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hρ' : ∀ g, (ρ g⁻¹).map (algebraMap ℂ (Unitization ℂ A)) *
      (ρ g).map (algebraMap ℂ (Unitization ℂ A)) = 1 := fun g => by
    rw [← Matrix.map_mul, ← map_mul, inv_mul_cancel, map_one,
      Matrix.map_one _ (map_zero _) (map_one _)]
  refine forall_congr' fun g => ?_
  rw [← hinj.eq_iff, map_inr_twist]
  constructor
  · intro h
    rw [h, Matrix.mul_assoc, hρ, Matrix.mul_one]
  · intro h
    conv_rhs => rw [← h]
    rw [Matrix.mul_assoc, hρ', Matrix.mul_one]

/-- The transforms form an action. -/
theorem twist_twist (g h : G) (a : Matrix κ ι A) :
    α.twist π ρ g (α.twist π ρ h a) = α.twist π ρ (g * h) a := by
  have hc : ((π h).map (algebraMap ℂ (Unitization ℂ A))).map (α.unitAction g) =
      (π h).map (algebraMap ℂ (Unitization ℂ A)) := Matrix.ext fun i j => by simp
  have hd : ((ρ h⁻¹).map (algebraMap ℂ (Unitization ℂ A))).map (α.unitAction g) =
      (ρ h⁻¹).map (algebraMap ℂ (Unitization ℂ A)) := Matrix.ext fun i j => by simp
  refine Matrix.map_injective (f := fun x : A => (x : Unitization ℂ A))
    Unitization.inr_injective ?_
  beta_reduce
  rw [map_inr_twist, map_inr_twist, map_inr_twist, Matrix.map_mul, Matrix.map_mul, map_mul π,
    _root_.mul_inv_rev, map_mul ρ, Matrix.map_mul, Matrix.map_mul]
  have hσ : (a.map fun x => (x : Unitization ℂ A)).map (α.unitAction (g * h)) =
      ((a.map fun x => (x : Unitization ℂ A)).map (α.unitAction h)).map (α.unitAction g) := by
    ext i j <;> simp [map_mul α.unitAction]
  simp only [hc, hd, hσ, Matrix.mul_assoc]

variable {α π ρ}

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [IsScalarTower ℂ B B]
  [SMulCommClass ℂ B B] in
/-- The transforms commute with equivariant maps. -/
theorem IsEquivariant.map_twist {f : A →ₙₐ[ℂ] B} (hf : α.IsEquivariant β f) (g : G)
    (a : Matrix κ ι A) : (α.twist π ρ g a).map f = β.twist π ρ g (a.map f) := by
  ext i j
  simp [twist_apply, hf g]

variable [IsTopologicalGroup G]

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The transform depends continuously on the group element and the matrix. -/
theorem continuous_twist (hπ : Continuous π) (hρ : Continuous ρ) :
    Continuous fun q : G × Matrix κ ι A => α.twist π ρ q.1 q.2 :=
  continuous_matrix fun i j => by
    simp only [twist_apply]
    exact continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ =>
      (((hπ.comp continuous_fst).matrix_elem i k).mul
        ((hρ.comp (continuous_inv.comp continuous_fst)).matrix_elem l j)).smul
        (α.continuous.comp (continuous_fst.prodMk (continuous_snd.matrix_elem k l)))

variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

variable (G) in
/-- The invariant probability measure of the compact group. -/
noncomputable def probHaar : Measure G :=
  Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)

instance : IsProbabilityMeasure (probHaar G) :=
  ⟨by simpa [probHaar] using
    Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts G))⟩

instance : Measure.IsMulLeftInvariant (probHaar G) :=
  Measure.isMulLeftInvariant_haarMeasure _

variable (α π ρ) in
/-- The average of the transforms of a matrix over the group. -/
noncomputable def average (a : Matrix κ ι A) : Matrix κ ι A :=
  Matrix.of fun i j => ∫ g, α.twist π ρ g a i j ∂probHaar G

variable [CompleteSpace A]

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A] in
/-- The entries of the transforms are integrable. -/
theorem integrable_twist (hπ : Continuous π) (hρ : Continuous ρ) (a : Matrix κ ι A) (i : κ)
    (j : ι) : Integrable (fun g => α.twist π ρ g a i j) (probHaar G) :=
  (((continuous_twist hπ hρ).comp (continuous_id.prodMk continuous_const)).matrix_elem i
    j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The transforms fix the average. -/
theorem twist_average (hπ : Continuous π) (hρ : Continuous ρ) (h : G) (a : Matrix κ ι A) :
    α.twist π ρ h (α.average π ρ a) = α.average π ρ a := by
  ext i j
  have hL : ∀ k l, α.toFun h (α.average π ρ a k l) =
      ∫ g, α.toFun h (α.twist π ρ g a k l) ∂probHaar G := fun k l =>
    (ContinuousLinearMap.integral_comp_comm (⟨(α.toFun h : A →ₗ[ℂ] A),
      α.continuous.comp (continuous_const.prodMk continuous_id)⟩ : A →L[ℂ] A)
      (integrable_twist hπ hρ a k l)).symm
  have hint : ∀ k l, Integrable
      (fun g => (π h i k * ρ h⁻¹ l j) • α.toFun h (α.twist π ρ g a k l)) (probHaar G) :=
    fun k l => (ContinuousLinearMap.integrable_comp (⟨(α.toFun h : A →ₗ[ℂ] A),
      α.continuous.comp (continuous_const.prodMk continuous_id)⟩ : A →L[ℂ] A)
      (integrable_twist hπ hρ a k l)).smul _
  rw [twist_apply]
  simp only [hL, ← integral_smul]
  rw [average, Matrix.of_apply, ← integral_mul_left_eq_self (fun g => α.twist π ρ g a i j) h]
  rw [Finset.sum_congr rfl fun k _ => (integral_finsetSum _ fun l _ => hint k l).symm,
    ← integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint k l]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  beta_reduce
  rw [← twist_twist α π ρ h g a]
  rfl

/-- The average is an intertwiner. -/
theorem intertwines_average (hπ : Continuous π) (hρ : Continuous ρ) (a : Matrix κ ι A) :
    Intertwines α.unitAction π ρ ((α.average π ρ a).map fun x => (x : Unitization ℂ A)) :=
  (intertwines_map_inr_iff α π ρ _).2 fun h => twist_average hπ hρ h a

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- A fixed matrix is its own average. -/
theorem average_eq_self {a : Matrix κ ι A} (ha : ∀ g, α.twist π ρ g a = a) :
    α.average π ρ a = a := by
  ext i j
  simp [average, ha]

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The average is no further from a matrix than the transforms are, entry by entry. -/
theorem norm_average_sub_le (hπ : Continuous π) (hρ : Continuous ρ) (a : Matrix κ ι A) (i : κ)
    (j : ι) {C : ℝ} (hC : ∀ g, ‖α.twist π ρ g a i j - a i j‖ ≤ C) :
    ‖α.average π ρ a i j - a i j‖ ≤ C := by
  have h : α.average π ρ a i j - a i j = ∫ g, (α.twist π ρ g a i j - a i j) ∂probHaar G := by
    rw [integral_sub (integrable_twist hπ hρ a i j) (integrable_const _)]
    simp [average]
  rw [h]
  simpa using norm_integral_le_of_norm_le_const (μ := probHaar G)
    (Filter.Eventually.of_forall hC)

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [IsScalarTower ℂ B B]
  [SMulCommClass ℂ B B] in
/-- Equivariant continuous maps commute with the averages. -/
theorem IsEquivariant.map_average [CompleteSpace B] {f : A →ₙₐ[ℂ] B}
    (hf : α.IsEquivariant β f) (hfc : Continuous f) (hπ : Continuous π) (hρ : Continuous ρ)
    (a : Matrix κ ι A) : (α.average π ρ a).map f = β.average π ρ (a.map f) := by
  ext i j
  simp only [Matrix.map_apply, average, Matrix.of_apply, ← hf.map_twist]
  exact ((⟨(f : A →ₗ[ℂ] B), hfc⟩ : A →L[ℂ] B).integral_comp_comm
    (integrable_twist hπ hρ a i j)).symm

/-- An intertwiner over the target of a continuous equivariant map lifts when its part in the
algebra lifts. -/
theorem exists_intertwiner_map_eq [CompleteSpace B] {f : A →ₙₐ[ℂ] B}
    (hf : α.IsEquivariant β f) (hfc : Continuous f) (hπ : Continuous π) (hρ : Continuous ρ)
    {u : Matrix κ ι (Unitization ℂ B)} (hu : Intertwines β.unitAction π ρ u)
    (hlift : ∀ i j, ∃ a, f a = (u i j).snd) :
    ∃ U : Matrix κ ι (Unitization ℂ A),
      Intertwines α.unitAction π ρ U ∧ U.map (unitMap f) = u := by
  choose a ha using hlift
  let s : Matrix κ ι ℂ := u.map (Unitization.fstHom ℂ B)
  have hs : ∀ g, π g * s = s * ρ g := fun g => by
    have := (hu.map_algHom (τ := (1 : G →* (ℂ →ₐ[ℂ] ℂ))) _ β.fstHom_unitAction) g
    have h1 : (u.map (Unitization.fstHom ℂ B)).map ((1 : G →* (ℂ →ₐ[ℂ] ℂ)) g) = s :=
      Matrix.ext fun i j => by simp [s]
    rw [h1] at this
    simpa [s] using this
  have hb : Intertwines β.unitAction π ρ
      ((Matrix.of fun i j => (u i j).snd).map fun x => (x : Unitization ℂ B)) := fun g => by
    have hsub : ((Matrix.of fun i j => (u i j).snd).map fun x => (x : Unitization ℂ B)) =
        u - s.map (algebraMap ℂ (Unitization ℂ B)) := by
      ext i j <;> simp [s, Unitization.algebraMap_eq_inl, sub_eq_add_neg]
    rw [hsub, Matrix.map_sub _ (map_sub (β.unitAction g)), Matrix.mul_sub, Matrix.sub_mul, hu g,
      intertwines_map_algebraMap (σ := β.unitAction) hs g]
  refine ⟨s.map (algebraMap ℂ (Unitization ℂ A)) +
    (α.average π ρ (Matrix.of a)).map (fun x => (x : Unitization ℂ A)),
    (intertwines_map_algebraMap hs).add (intertwines_average hπ hρ _), ?_⟩
  have hm : (α.average π ρ (Matrix.of a)).map f = Matrix.of fun i j => (u i j).snd := by
    rw [hf.map_average hfc hπ hρ]
    have : (Matrix.of a).map f = Matrix.of fun i j => (u i j).snd := by
      ext i j
      simp [ha]
    rw [this]
    exact average_eq_self ((intertwines_map_inr_iff β π ρ _).1 hb)
  ext i j
  · simp [s, Unitization.algebraMap_eq_inl]
  · simpa [s, Unitization.algebraMap_eq_inl] using congrFun (congrFun hm i) j

end AlgAction

end KTheory
