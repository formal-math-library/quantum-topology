/-
The duals of the simple objects of a semisimple rigid category.
-/
import Canon.Lemmas.Center.Coend
import Canon.Lemmas.Pivotal.DualFamily
import Canon.Lemmas.Semisimple.FullImage
import Canon.Lemmas.TensorCat.SemisimpleSpherical

/-!
# The duals of a splitting family

* `Published3.isSplitSemisimple_of_isSplittingFamily`: a splitting family is a split semisimple
  family.
* `Published3.isSplitSemisimple_dual`: the duals of a split semisimple family are one as well.
-/

noncomputable section

namespace Published3

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple CenterInduction Pivotal

universe w v u

/-- A splitting family is split semisimple: every object is a sum of members of it. -/
theorem isSplitSemisimple_of_isSplittingFamily {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] {ι : Type*} {S : ι → C} (hS : IsSplittingFamily k S) :
    IsSplitSemisimple k S := by
  have o : HomOrthogonal S := fun i j hij =>
    ⟨fun f g => (hS.eq_zero_of_ne hij f).trans (hS.eq_zero_of_ne hij g).symm⟩
  have hs : ∀ i (f : S i ⟶ S i), ∃ c : k, f = c • 𝟙 (S i) := fun i f =>
    (hS.exists_smul_id_eq i f).imp fun _ h => h.symm
  refine ⟨o, hs, fun Z => ?_⟩
  obtain ⟨n, a, ha⟩ := hS.exists_sum_comp_eq_id Z
  exact Decomposition.nonempty_of_sum_comp_eq_id o hs (fun m => (a m).1) (fun m => (a m).2.1)
    (fun m => (a m).2.2) ha

/-- The right duals of a split semisimple family are a split semisimple family. -/
theorem isSplitSemisimple_dual {k : Type*} [Semiring k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [LeftRigidCategory C] {ι : Type*} {X X' : ι → C} [∀ i, ExactPairing (X i) (X' i)]
    (h : IsSplitSemisimple k X) : IsSplitSemisimple k X' := by
  refine ⟨homOrthogonal_dual h.orth, fun i => scalarEnd_dual _ _ (h.scalar i), fun Z => ?_⟩
  obtain ⟨E⟩ := h.decomp (ᘁZ)
  exact ⟨{ n := E.n
           idx := E.idx
           ι := fun j => rightMate (ᘁZ) Z (X (E.idx j)) (X' (E.idx j)) (E.π j)
           π := fun j => rightMate (X (E.idx j)) (X' (E.idx j)) (ᘁZ) Z (E.ι j)
           ι_π := fun j => by rw [← rightMate_comp, E.ι_π, rightMate_id]
           ι_π_ne := fun j j' hj => by rw [← rightMate_comp, E.ι_π_ne j' j hj.symm, rightMate_zero]
           total := by
            simp_rw [← rightMate_comp]
            rw [← rightMate_sum, E.total, rightMate_id] }⟩

end Published3

end
