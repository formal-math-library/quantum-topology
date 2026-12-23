/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ConjugationTwisting
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Lie.MatrixGroup.ExpChart

/-!
# Exponential charts of a compact group of matrices

A compact group `G` of unitary matrices is locally homeomorphic to its Lie algebra by translated
exponentials.

## Main results

* `KTheory.ConjugationTwisting.mem_lieSubmodule`: the Lie algebra is a real subspace.
* `KTheory.ConjugationTwisting.expGroup`: the exponential with values in the group.
* `KTheory.ConjugationTwisting.exists_groupChart`: a chart at each element.
-/

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace KTheory.ConjugationTwisting

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}

variable (G) in
/-- The Lie algebra of the group as a subspace of the normed space of matrices. -/
abbrev lieSubmodule : Submodule ℝ (Matrix n n ℂ) :=
  Submodule.span ℝ (Gauge.lieAlgebra (matrixSubmonoid G))

/-- The matrix of a product. -/
theorem toMatrix_mul (g h : G) : toMatrix G (g * h) = toMatrix G g * toMatrix G h :=
  rfl

/-- The matrix of the inverse is the conjugate transpose. -/
theorem toMatrix_inv (g : G) : toMatrix G g⁻¹ = star (toMatrix G g) :=
  rfl

/-- The matrices of the group are unitary. -/
theorem star_toMatrix_mul (g : G) : star (toMatrix G g) * toMatrix G g = 1 :=
  Matrix.mem_unitaryGroup_iff'.1 (g : Matrix.unitaryGroup n ℂ).2

/-- The matrices of the group are unitary. -/
theorem toMatrix_mul_star (g : G) : toMatrix G g * star (toMatrix G g) = 1 :=
  Matrix.mem_unitaryGroup_iff.1 (g : Matrix.unitaryGroup n ℂ).2

/-- The matrix of an element of the group depends continuously on it. -/
theorem continuous_toMatrix : Continuous (toMatrix G) :=
  continuous_subtype_val.comp continuous_subtype_val

/-- An element of the group is determined by its matrix. -/
theorem injective_toMatrix : Function.Injective (toMatrix G) := fun _ _ h =>
  Subtype.ext (Subtype.ext h)

/-- A matrix in the set of matrices of the group is the matrix of an element. -/
theorem exists_toMatrix_eq {A : Matrix n n ℂ} (hA : A ∈ matrixSubmonoid G) :
    ∃ g : G, toMatrix G g = A := by
  obtain ⟨b, hb, rfl⟩ := Submonoid.mem_map.1 hA
  exact ⟨⟨b, hb⟩, rfl⟩

variable [CompactSpace G]

/-- The matrices of a compact group form a closed set. -/
theorem isClosed_matrixSubmonoid : IsClosed (matrixSubmonoid G : Set (Matrix n n ℂ)) := by
  have h : (matrixSubmonoid G : Set (Matrix n n ℂ)) = Set.range (toMatrix G) := by
    ext A
    exact ⟨fun hA => exists_toMatrix_eq hA, fun ⟨g, hg⟩ =>
      Submonoid.mem_map.2 ⟨(g : Matrix.unitaryGroup n ℂ), g.2, hg⟩⟩
  rw [h]
  exact (isCompact_range continuous_toMatrix).isClosed

omit [CompactSpace G] in
/-- The matrices of the group have inverses among them. -/
theorem exists_inv_matrixSubmonoid :
    ∀ A ∈ matrixSubmonoid G, ∃ B ∈ matrixSubmonoid G, A * B = 1 := by
  intro A hA
  obtain ⟨g, rfl⟩ := exists_toMatrix_eq hA
  exact ⟨toMatrix G g⁻¹, Submonoid.mem_map.2
    ⟨((g⁻¹ : G) : Matrix.unitaryGroup n ℂ), (g⁻¹).2, rfl⟩, toMatrix_mul_star g⟩

/-- The Lie algebra of a compact group is the span of itself. -/
theorem mem_lieSubmodule {A : Matrix n n ℂ} :
    A ∈ lieSubmodule G ↔ A ∈ Gauge.lieAlgebra (matrixSubmonoid G) := by
  refine ⟨fun hA => ?_, fun hA => Submodule.subset_span hA⟩
  obtain ⟨𝔤, h𝔤⟩ := Gauge.exists_submodule_lieAlgebra (isClosed_matrixSubmonoid (G := G))
  exact (h𝔤 A).1 (Submodule.span_le.2 (fun B hB => (h𝔤 B).2 hB) hA)

/-- The exponential of an element of the Lie algebra is in the matrices of the group. -/
theorem exp_mem_matrixSubmonoid (X : lieSubmodule G) :
    exp (X : Matrix n n ℂ) ∈ matrixSubmonoid G := by
  simpa using mem_lieSubmodule.1 X.2 1

/-- The exponential of an element of the Lie algebra, in the group. -/
def expGroup (X : lieSubmodule G) : G :=
  (exists_toMatrix_eq (exp_mem_matrixSubmonoid X)).choose

/-- The matrix of the exponential. -/
@[simp]
theorem toMatrix_expGroup (X : lieSubmodule G) :
    toMatrix G (expGroup X) = exp (X : Matrix n n ℂ) :=
  (exists_toMatrix_eq (exp_mem_matrixSubmonoid X)).choose_spec

/-- The exponential is continuous. -/
theorem continuous_expGroup : Continuous (expGroup : lieSubmodule G → G) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  refine (IsInducing.subtypeVal.comp IsInducing.subtypeVal).continuous_iff.2 ?_
  exact (show Continuous fun X : lieSubmodule G => exp (X : Matrix n n ℂ) from
    exp_continuous.comp continuous_subtype_val).congr fun X => (toMatrix_expGroup X).symm

/-- Near `0` the exponential has a left inverse on the Lie algebra. -/
theorem exists_injOn_expGroup :
    ∃ U : Set (lieSubmodule G), U ∈ 𝓝 0 ∧ Set.InjOn expGroup U := by
  obtain ⟨log, -, -, hlog, -, -⟩ := Gauge.exists_log isClosed_matrixSubmonoid
    exists_inv_matrixSubmonoid (lieSubmodule G) fun _ => mem_lieSubmodule
  refine ⟨_, (continuous_subtype_val.tendsto' (0 : lieSubmodule G) _ rfl).eventually hlog,
    fun X hX Y hY h => Subtype.ext ?_⟩
  have h' := congrArg (fun g => log (toMatrix G g)) h
  simp only [toMatrix_expGroup] at h'
  rwa [hX X.2, hY Y.2] at h'

/-- **A chart at each element**: translated exponentials. -/
theorem exists_groupChart (g : G) :
    ∃ φ : OpenPartialHomeomorph G (lieSubmodule G), g ∈ φ.source := by
  obtain ⟨log, hmem, hlog1, hlog, hexp, hdiff⟩ := Gauge.exists_log isClosed_matrixSubmonoid
    exists_inv_matrixSubmonoid (lieSubmodule G) fun _ => mem_lieSubmodule
  obtain ⟨V, hV, hVo, hV1⟩ := mem_nhds_iff.1 (hexp.and hdiff)
  obtain ⟨U, hU, hUo, hU0⟩ := mem_nhds_iff.1
    ((continuous_subtype_val.tendsto' (0 : lieSubmodule G) _ rfl).eventually hlog)
  let L : G → lieSubmodule G := fun u => ⟨log (star (toMatrix G g) * toMatrix G u), hmem _⟩
  let E : lieSubmodule G → G := fun X => g * expGroup X
  have hleft : Continuous fun u : G => star (toMatrix G g) * toMatrix G u :=
    continuous_const.mul continuous_toMatrix
  have hLc : ContinuousOn L {u | star (toMatrix G g) * toMatrix G u ∈ V} := by
    refine continuousOn_iff_continuous_domRestrict.2 (Continuous.subtype_mk ?_ _)
    refine continuous_iff_continuousAt.2 fun u => ?_
    exact ContinuousAt.comp (g := log) (hV u.2).2.continuousAt
      (f := fun w : {u : G | star (toMatrix G g) * toMatrix G u ∈ V} =>
        star (toMatrix G g) * toMatrix G (w : G))
      (hleft.comp continuous_subtype_val).continuousAt
  have hEc : Continuous E := continuous_const.mul continuous_expGroup
  have hmulE : ∀ X, star (toMatrix G g) * toMatrix G (E X) = exp (X : Matrix n n ℂ) := fun X => by
    rw [toMatrix_mul, ← mul_assoc, star_toMatrix_mul, one_mul, toMatrix_expGroup]
  have hEL : ∀ u, star (toMatrix G g) * toMatrix G u ∈ V → E (L u) = u := fun u hu => by
    refine injective_toMatrix ?_
    show toMatrix G (g * expGroup (L u)) = _
    rw [toMatrix_mul, toMatrix_expGroup, (hV hu).1, ← mul_assoc, toMatrix_mul_star, one_mul]
    exact Submonoid.mem_map.2 ⟨((g⁻¹ * u : G) : Matrix.unitaryGroup n ℂ), (g⁻¹ * u).2, rfl⟩
  have hLE : ∀ X ∈ U, L (E X) = X := fun X hX => Subtype.ext <| by
    show log (star (toMatrix G g) * toMatrix G (E X)) = _
    rw [hmulE, hU hX X.2]
  let S : Set G := {u | star (toMatrix G g) * toMatrix G u ∈ V} ∩ L ⁻¹' U
  let Tg : Set (lieSubmodule G) := U ∩ E ⁻¹' {u | star (toMatrix G g) * toMatrix G u ∈ V}
  let φ : OpenPartialHomeomorph G (lieSubmodule G) :=
    { toFun := L
      invFun := E
      source := S
      target := Tg
      map_source' := fun u hu => ⟨hu.2, by
        show star (toMatrix G g) * toMatrix G (E (L u)) ∈ V
        rw [hEL u hu.1]
        exact hu.1⟩
      map_target' := fun X hX => ⟨hX.2, by
        show L (E X) ∈ U
        rw [hLE X hX.1]
        exact hX.1⟩
      left_inv' := fun u hu => hEL u hu.1
      right_inv' := fun X hX => hLE X hX.1
      open_source := hLc.isOpen_inter_preimage (hVo.preimage hleft) hUo
      open_target := hUo.inter ((hVo.preimage hleft).preimage hEc)
      continuousOn_toFun := hLc.mono Set.inter_subset_left
      continuousOn_invFun := hEc.continuousOn }
  refine ⟨φ, ?_, ?_⟩
  · show star (toMatrix G g) * toMatrix G g ∈ V
    rwa [star_toMatrix_mul]
  · show L g ∈ U
    have : L g = 0 := Subtype.ext <| by
      show log (star (toMatrix G g) * toMatrix G g) = _
      rw [star_toMatrix_mul, hlog1]
      rfl
    rwa [this]

end KTheory.ConjugationTwisting
