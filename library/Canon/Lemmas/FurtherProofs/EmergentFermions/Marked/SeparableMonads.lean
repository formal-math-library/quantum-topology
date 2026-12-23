/-
Separable monads on marked objects.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.Basic
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.CoveredCell
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.InvolutiveCover
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.SpanLinear

/-!
# Separable monads on marked objects

A separable monad on a marked object splits below. The object through which it splits is covered by
the marked object, so it has a mark with which both 1-morphisms of the splitting commute.

## Main result

* `FurtherProofs.EmergentFermions.separableMonadsSplit_marked`
-/

universe w₀ w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D} {k : Type w₀} [Field k]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)] {X : HalfBraided MD}
  {s : X.obj ⟶ X.obj} (μ : s ≫ s ≅ 𝟙 X.obj)

/-- **Separable monads on marked objects split.** -/
theorem separableMonadsSplit_marked (hD : IsFusionTwoCategory k MD) :
    SeparableMonadsSplit (marked μ).Obj := by
  intro Y p hp ⟨c, h₁, h₂, h₃⟩
  have := hD.isLinear.toLocallyLinear
  let := Restriction.monObjHom Y p
  obtain ⟨b, l, r, S, hS⟩ := hD.isFiniteSemisimpleTwoCategory.separableMonadsSplit Y.obj
    (Restriction.Hom.hom p) ⟨Restriction.Cell.val c, congrArg Restriction.Cell.val h₁,
      congrArg Restriction.Cell.val h₂, congrArg Restriction.Cell.val h₃⟩
  let d : ObjectCover (fun _ : Unit => Y.obj) b :=
    { index := Unit
      obj := id
      point := fun _ => l
      back := fun _ => r
      sec := fun _ => section_ S.adj.counit
      ret := fun _ => S.adj.counit }
  have hd : ∑ i, d.part i = 𝟙 (𝟙 b) := by simp [d, ObjectCover.part]
  have hp : CellsCommute X.braiding.squares X.braiding.squares (Restriction.Hom.hom p) Y.mark.1
    Y.mark.1 := Restriction.Hom.mem p
  obtain ⟨t, ht⟩ := exists_cellAt_of_cover hD.isLinear d hd (fun _ => Y.mark.1) fun _ _ =>
    hp.of_iso S.ψ.symm
  let Z : (marked μ).Obj :=
    ⟨b, t, .of_cover hD.isLinear d hd fun i => ⟨Y.mark.1, Y.mark.2, (ht i).1⟩⟩
  let L : Y ⟶ Z := ⟨l, (ht ()).1⟩
  let R : Z ⟶ Y := ⟨r, (ht ()).2⟩
  refine ⟨Z, L, R, ⟨⟨⟨S.adj.unit⟩, ⟨S.adj.counit⟩, Restriction.Cell.ext S.adj.left_triangle,
    Restriction.Cell.ext S.adj.right_triangle⟩, Restriction.iso S.ψ, Restriction.Cell.ext S.unit_ψ,
    Restriction.Cell.ext S.mul_ψ⟩, ?_⟩
  exact IsSplitEpi.mk' ⟨⟨section_ S.adj.counit⟩, Restriction.Cell.ext (IsSplitEpi.id S.adj.counit)⟩

end FurtherProofs.EmergentFermions
