/-
The graded grid complex with the variables of some marked columns identified, and the operators
that count the rectangles with one `X` in a set of columns.
-/
import Canon.Grid.MinusHomology
import Canon.Lemmas.Grid.CountOpHomotopy
import Canon.Lemmas.Homology.MonomialGenerators
import Mathlib.Data.ZMod.Basic

/-!
# The collapsed complex of a marked grid diagram

For marked columns `m 0, …, m l` the collapsed complex is the quotient of the associated graded
grid complex over the field with two elements by the relations `U_(m t) = U_(m 0)`.  On it act the
common variable and, for every set `D` of columns, the count of the empty rectangles containing
exactly one `X`, lying in a column of `D`.

## Main definitions

* `Grid.Diagram.collapseRel`: the relations.
* `Grid.Diagram.collapsedBoundary`, `Grid.Diagram.collapsedHomology`: the complex and its
  homology.
* `Grid.Diagram.oneXOp`: the count of the rectangles with one `X`.
* `Grid.Diagram.IsInduced`: a map of homologies is induced by a map of the free modules.
* `Grid.Diagram.collapsedVar`: the common variable on the homology.
-/

open MonomialGenerators

namespace Grid

/-- The free module over the field with two elements on the generators `U^a x`. -/
abbrev Gens (n : ℕ) : Type :=
  (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ZMod 2

namespace Diagram

variable {n n' l l' : ℕ}

/-- The relations identifying the variables of the marked columns with the first. -/
noncomputable def collapseRel (m : Fin (l + 1) → Fin n) : Submodule (ZMod 2) (Gens n) :=
  ⨆ t, LinearMap.range
    (mulVar (ZMod 2) (Equiv.Perm (Fin n)) (m t) + mulVar (ZMod 2) (Equiv.Perm (Fin n)) (m 0))

/-- A map commuting with the marked variables carries relations to relations. -/
theorem collapseRel_le_comap {m : Fin (l + 1) → Fin n} {m' : Fin (l + 1) → Fin n'}
    (φ : Gens n →ₗ[ZMod 2] Gens n')
    (h : ∀ t, φ ∘ₗ mulVar (ZMod 2) (Equiv.Perm (Fin n)) (m t) =
      mulVar (ZMod 2) (Equiv.Perm (Fin n')) (m' t) ∘ₗ φ) :
    collapseRel m ≤ (collapseRel m').comap φ := by
  refine iSup_le fun t => ?_
  rintro _ ⟨z, rfl⟩
  refine Submodule.mem_iSup_of_mem t ⟨φ z, ?_⟩
  have h1 := LinearMap.congr_fun (h t) z
  have h2 := LinearMap.congr_fun (h 0) z
  simp only [LinearMap.comp_apply] at h1 h2
  simp only [LinearMap.add_apply, map_add, h1, h2]

theorem collapseRel_le_comap_countOp (G : Diagram n) (m : Fin (l + 1) → Fin n)
    (v : Fin n → ℤ) : collapseRel m ≤ (collapseRel m).comap (G.countOp (ZMod 2) ∅ v) :=
  collapseRel_le_comap _ fun t => (G.mulVar_comp_countOp ∅ v (m t)).symm

/-- The differential of the collapsed complex. -/
noncomputable def collapsedBoundary (G : Diagram n) (m : Fin (l + 1) → Fin n) :
    (Gens n ⧸ collapseRel m) →ₗ[ZMod 2] (Gens n ⧸ collapseRel m) :=
  (collapseRel m).mapQ _ (G.countOp (ZMod 2) ∅ 0) (G.collapseRel_le_comap_countOp m 0)

/-- The homology of the collapsed complex. -/
abbrev collapsedHomology (G : Diagram n) (m : Fin (l + 1) → Fin n) : Type :=
  endHomology (G.collapsedBoundary m)

/-- The count of the empty rectangles containing exactly one `X`, in a column of `D`. -/
noncomputable def oneXOp (G : Diagram n) (D : Finset (Fin n)) : Gens n →ₗ[ZMod 2] Gens n :=
  ∑ c ∈ D, G.countOp (ZMod 2) ∅ (Pi.single c 1)

theorem collapseRel_le_comap_oneXOp (G : Diagram n) (m : Fin (l + 1) → Fin n)
    (D : Finset (Fin n)) : collapseRel m ≤ (collapseRel m).comap (G.oneXOp D) := by
  refine collapseRel_le_comap _ fun t => ?_
  refine LinearMap.ext fun z => ?_
  simp only [oneXOp, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun c _ =>
    (LinearMap.congr_fun (G.mulVar_comp_countOp (k := ZMod 2) ∅ (Pi.single c 1) (m t)) z).symm

/-- The map `F` of collapsed homologies is induced by the map `φ` of the free modules: it sends
the class of every cycle to the class of its image, which is a cycle. -/
def IsInduced (G : Diagram n) (m : Fin (l + 1) → Fin n) (G' : Diagram n')
    (m' : Fin (l' + 1) → Fin n') (φ : Gens n →ₗ[ZMod 2] Gens n')
    (F : G.collapsedHomology m →ₗ[ZMod 2] G'.collapsedHomology m') : Prop :=
  ∀ (z : Gens n) (hz : G.collapsedBoundary m (Submodule.Quotient.mk z) = 0),
    ∃ hz' : G'.collapsedBoundary m' (Submodule.Quotient.mk (φ z)) = 0,
      F (Submodule.Quotient.mk ⟨Submodule.Quotient.mk z, hz⟩) =
        Submodule.Quotient.mk ⟨Submodule.Quotient.mk (φ z), hz'⟩

/-- A chain map of the collapsed complexes induces exactly one map of the homologies. -/
theorem existsUnique_isInduced (G : Diagram n) (m : Fin (l + 1) → Fin n) (G' : Diagram n')
    (m' : Fin (l' + 1) → Fin n') (φ : Gens n →ₗ[ZMod 2] Gens n')
    (hR : collapseRel m ≤ (collapseRel m').comap φ)
    (hd : ∀ z, φ (G.countOp (ZMod 2) ∅ 0 z) - G'.countOp (ZMod 2) ∅ 0 (φ z) ∈ collapseRel m') :
    ∃! F, IsInduced G m G' m' φ F := by
  set q := (collapseRel m).mapQ (collapseRel m') φ hR
  have hq : ∀ x, q (G.collapsedBoundary m x) = G'.collapsedBoundary m' (q x) := by
    intro x
    induction x using Submodule.Quotient.induction_on with
    | _ z =>
      simp only [q, collapsedBoundary, Submodule.mapQ_apply]
      exact (Submodule.Quotient.eq _).2 (hd z)
  have hker : ∀ x ∈ LinearMap.ker (G.collapsedBoundary m),
      q x ∈ LinearMap.ker (G'.collapsedBoundary m') := fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← hq, hx, map_zero]
  refine ⟨Submodule.mapQ _ _ (q.restrict hker) ?_, fun z hz => ?_, fun F hF => ?_⟩
  · rintro ⟨x, hx⟩ ⟨y, rfl⟩
    exact ⟨q y, (hq y).symm⟩
  · exact ⟨hker _ hz, rfl⟩
  · refine LinearMap.ext fun x => ?_
    induction x using Submodule.Quotient.induction_on with
    | _ x =>
      obtain ⟨x, hx⟩ := x
      induction x using Submodule.Quotient.induction_on with
      | _ z => exact (hF z hx).2

/-- The common variable on the collapsed homology. -/
noncomputable def collapsedVar (G : Diagram n) (m : Fin (l + 1) → Fin n) :
    Module.End (ZMod 2) (G.collapsedHomology m) :=
  (G.existsUnique_isInduced m G m (mulVar (ZMod 2) (Equiv.Perm (Fin n)) (m 0))
    (collapseRel_le_comap _ fun t => by
      ext g : 2
      simp [mulVar, Finsupp.lmapDomain_apply, add_right_comm])
    fun z => by
      have h := LinearMap.congr_fun (G.mulVar_comp_countOp (k := ZMod 2) ∅ 0 (m 0)) z
      simp only [LinearMap.comp_apply] at h
      rw [h, sub_self]
      exact zero_mem _).exists.choose

end Diagram

end Grid
