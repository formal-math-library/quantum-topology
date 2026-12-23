/-
First properties of Deligne's weight filtration on cohomology with compact supports.
-/
import Canon.FurtherTheory.CompactSupportWeights
import Canon.Lemmas.RelativeCohomology.TripleExact
import Canon.Lemmas.SingularCohomology.Basic

/-!
# First properties of the weight filtration on cohomology with compact supports

## Main results

* `FurtherTheory.mem_compactSupportWeightFiltration_iff`: membership in `W k`.
* `FurtherTheory.compactSupportWeightFiltration_eq_top`: the weights of `H_c^i` are at most `i`.
* `FurtherTheory.exists_compactSupportToOnePoint_eq`: a class of the one-point compactification
  that vanishes outside a compact set comes from a class with compact supports.
-/

open CategoryTheory AlgebraicTopology AlgebraicGeometry Module Set

namespace FurtherTheory

attribute [local instance] Grassmannian.classicalTopology

/-- A class relative to the empty set, read absolutely, and its restrictions agree. -/
theorem forget_map_restrict {Y : Type} [TopologicalSpace Y] (S : Set Y) (i : ℕ)
    (h : MapsTo ((ContinuousMap.id Y).restrict S) (Subtype.val ⁻¹' (∅ : Set Y)) (∅ : Set Y))
    (a : relativeCohomology ℚ Y ℚ (∅ : Set Y) i) :
    relativeCohomology.forget ℚ ↥S ℚ (Subtype.val ⁻¹' (∅ : Set Y)) i
        (relativeCohomology.map ℚ ℚ i ((ContinuousMap.id Y).restrict S) h a) =
      singularCohomologyB.map ℚ ℚ i ((ContinuousMap.id Y).restrict S)
        (relativeCohomology.forget ℚ Y ℚ (∅ : Set Y) i a) := by
  induction a using Submodule.Quotient.induction_on with
  | _ φ => rfl

/-- A class of a space whose restriction to a subset vanishes comes from a relative class. -/
theorem exists_forget_eq {Y : Type} [TopologicalSpace Y] (S : Set Y) (i : ℕ)
    (d : singularCohomologyB ℚ Y ℚ i)
    (h : singularCohomologyB.map ℚ ℚ i ((ContinuousMap.id Y).restrict S) d = 0) :
    ∃ c, relativeCohomology.forget ℚ Y ℚ S i c = d := by
  obtain ⟨a, rfl⟩ := (relativeCohomology.forget_empty_bijective ℚ ℚ rfl i).2 d
  have hid : MapsTo (ContinuousMap.id Y) (∅ : Set Y) S := mapsTo_empty _ _
  obtain ⟨c, rfl⟩ := relativeCohomology.exists_map_id_eq_of_map_restrict_eq_zero ℚ ℚ i hid
    (fun _ hx => hx) a
    ((relativeCohomology.forget_empty_bijective ℚ ℚ preimage_empty i).1
      ((forget_map_restrict S i (fun _ hx => hx) a).trans (h.trans (map_zero _).symm)))
  exact ⟨c, (relativeCohomology.forget_map_id ℚ ℚ i hid c).symm⟩

open Classical in
/-- The map to the one-point compactification on a class from a compact set. -/
theorem compactSupportToOnePoint_ι {M : Type} [TopologicalSpace M] [T2Space M] (i : ℕ)
    (K : TopologicalSpace.Compacts M) (c : relativeCohomology ℚ M ℚ (K : Set M)ᶜ i) :
    compactSupportToOnePoint M i (compactSupportCohomology.ι ℚ ℚ i K c) = onePointClass i K c :=
  Module.DirectLimit.lift_of (ι := TopologicalSpace.Compacts M) (i := K) (onePointClass i)
    (onePointClass_complRestrict i) c

/-- A class of the one-point compactification whose restriction to the complement of a compact
set vanishes comes from a class with compact supports. -/
theorem exists_compactSupportToOnePoint_eq {M : Type} [TopologicalSpace M] [T2Space M] (i : ℕ)
    (K : TopologicalSpace.Compacts M) (d : singularCohomologyB ℚ (OnePoint M) ℚ i)
    (h : singularCohomologyB.map ℚ ℚ i
      ((ContinuousMap.id (OnePoint M)).restrict (OnePoint.some '' (K : Set M))ᶜ) d = 0) :
    ∃ c, compactSupportToOnePoint M i c = d := by
  obtain ⟨a, rfl⟩ := exists_forget_eq _ i d h
  refine ⟨compactSupportCohomology.ι ℚ ℚ i K (relativeCohomology.map ℚ ℚ i OnePointExcision.coe
    (OnePointExcision.mapsTo_coe (K : Set M)) a), ?_⟩
  rw [compactSupportToOnePoint_ι, onePointClass_map_coe]

variable {X : Scheme.{0}} (π : X ⟶ Spec (.of ℂ)) [IsSeparated π] [LocallyOfFiniteType π]
  [QuasiCompact π]

/-- A class has weight at most `k` iff its image in the cohomology of the one-point
compactification vanishes on every regular augmented truncation with at most `i - k` levels. -/
theorem mem_compactSupportWeightFiltration_iff [T2Space (analyticPoints (Over.mk π))] {i k : ℕ}
    {c : compactSupportCohomology ℚ (analyticPoints (Over.mk π)) ℚ i} :
    c ∈ compactSupportWeightFiltration π i k ↔
      ∀ r ≤ i - k, ∀ (D : Grassmannian.SmoothTruncation pointPair r)
        (g : C(D.Realisation, OnePoint (analyticPoints (Over.mk π)))),
        IsRegularAugmentation π D g →
          singularCohomologyB.map ℚ ℚ i g (compactSupportToOnePoint _ i c) = 0 := by
  change c ∈ ⨅ _, _ ↔ _
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply]

/-- The cohomology of an empty space vanishes. -/
theorem subsingleton_singularCohomology_of_isEmpty (Y : Type) [TopologicalSpace Y] [IsEmpty Y]
    (n : ℕ) : Subsingleton (singularCohomologyB ℚ Y ℚ n) := by
  have : IsEmpty ((TopCat.toSSet.obj (TopCat.of Y)).obj (.op (SimplexCategory.mk n))) :=
    ⟨fun σ => isEmptyElim (α := Y)
      ((TopCat.toSSetObjEquiv (TopCat.of Y) _ σ) (stdSimplex.vertex 0))⟩
  refine ⟨fun c d => ?_⟩
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
  obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq d
  exact congrArg _ (Subtype.ext (funext fun σ => this.elim σ))

/-- The weights of `H_c^i` are at most `i`. -/
theorem compactSupportWeightFiltration_eq_top {i k : ℕ} (h : i ≤ k) :
    compactSupportWeightFiltration π i k = ⊤ := by
  refine eq_top_iff.2 fun c _ => ?_
  have : IsSeparated (Over.mk π).hom := ‹IsSeparated π›
  have := StatementNotions.SchemePoints.t2Space_analyticPoints (X := Over.mk π)
  refine (mem_compactSupportWeightFiltration_iff π).2 fun r hr D g _ => ?_
  obtain rfl : r = 0 := by omega
  have : IsEmpty D.Realisation := ⟨Quot.ind fun u => u.1.elim0⟩
  exact @Subsingleton.elim _ (subsingleton_singularCohomology_of_isEmpty _ i) _ _

end FurtherTheory
