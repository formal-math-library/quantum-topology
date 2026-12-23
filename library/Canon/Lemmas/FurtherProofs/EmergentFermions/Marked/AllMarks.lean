/-
Marks on all objects.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Components
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.Sums

/-!
# Marks on all objects

Marks pass from the simple summands of an object to the object.

* `FurtherProofs.EmergentFermions.nonempty_mark`: all objects have marks if the simple ones do.
-/

universe w₀ w v u

open CategoryTheory Bicategory Limits HigherFusion FarTopology.Fusion
open scoped Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D} {k : Type w₀} [Field k]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)] {X : HalfBraided MD}
  {s : X.obj ⟶ X.obj} {μ : s ≫ s ≅ 𝟙 X.obj}

/-- All objects of a finite semisimple 2-category have marks if the simple ones do. -/
theorem nonempty_mark [IsAlgClosed k] (hD : IsFusionTwoCategory k MD)
    (h : ∀ x : D, Simple (𝟙 x) → Nonempty ((marked μ).Mark x)) (y : D) :
    Nonempty ((marked μ).Mark y) := by
  have := hD.isLinear.toLocallyLinear
  obtain ⟨S⟩ := exists_simpleSummands hD.isFiniteSemisimpleTwoCategory y
  let q (i : Fin S.n) := (h _ (S.simple i)).some
  let c : ObjectCover S.obj y :=
    { index := Fin S.n
      obj := id
      point := S.ι
      back := S.ρ
      sec i := (S.retract i).r
      ret i := (S.retract i).i }
  have hc : ∑ i, c.part i = 𝟙 (𝟙 y) := by
    have h := congr(S.ptIso.inv ≫ $(IsBilimit.total S.isBilimit) ≫ S.ptIso.hom)
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.id_comp, Category.assoc,
      Iso.inv_hom_id] at h
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
    simp [c, ObjectCover.part, SimpleSummands.retract]
  obtain ⟨r, hr⟩ := exists_cellAt_of_cover hD.isLinear c hc (fun i => (q i).1) fun i j => by
    by_cases h : i = j
    · subst h
      exact CellsCommute.of_iso (S.unit i).symm (cellsCommute_id _)
    · exact cellsCommute_of_isZero hD.isLinear (S.orth _ _ h) _ _
  exact ⟨r, .of_cover hD.isLinear c hc fun i => ⟨_, (q i).2, (hr i).1⟩⟩

end FurtherProofs.EmergentFermions
