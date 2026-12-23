/-
Neutral objects along monoidal equivalences.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.Neutral
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.TrivialisationTransfer

/-!
# Neutral objects along monoidal equivalences

Let an odd pair be the image of another one along a monoidal equivalence. Images of neutral objects
are neutral, and 1-morphisms commute with the trivialisations of the images exactly if the
1-morphisms under them commute with those of the objects. If a central homomorphism into the target
is neutral, then so is its lift.

* `FurtherProofs.EmergentFermions.OddPair.Neutral.exists_over`
* `FurtherProofs.EmergentFermions.OddPair.Neutral.Over.commutes_iff`
* `FurtherProofs.EmergentFermions.OddPair.NeutralHomomorphism.exists_under`
-/

universe w₀ w₁ w₂ v₀ v₁ v₂ u₀ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData
open FarTopology.Fusion.CentralHomomorphism (toHalfBraided)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions.OddPair

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {MB : MonoidalBicategory B}
  {B' : Type u₂} [Bicategory.{w₂, v₂} B'] {MB' : MonoidalBicategory B'}
  {H : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit} {L : TensorLaws MB}
  {L' : TensorLaws MB'} {N : OddPair L} {N' : OddPair L'}
  (E : N.cells.unitCells.ImageData H N'.cells.unitCells)
  (E' : N.cells.oddCells.ImageData H N'.cells.oddCells) {W W₁ : HalfBraided MB}
  {W' W₁' : HalfBraided MB'} {e : W'.obj ⟶ H.obj W.obj} {e₁ : W₁'.obj ⟶ H.obj W₁.obj}
  (sW : BraidSquares H e W.braiding.app W'.braiding.app)
  (sW₁ : BraidSquares H e₁ W₁.braiding.app W₁'.braiding.app)

/-- Trivialisations for an image of an odd pair **lie over** some for the odd pair. -/
def Neutral.Over (t' : N'.Neutral W') (t : N.Neutral W) : Prop :=
  IsTrivialisationOver (Y := N.unit) (Y' := N'.unit) sW E.squares t'.unit t.unit ∧
    IsTrivialisationOver (Y := N.odd) (Y' := N'.odd) sW E'.squares t'.odd t.odd

variable {E E' sW sW₁} [∀ a b : B, (H.toPseudofunctor.mapFunctor a b).IsEquivalence]

/-- 1-morphisms over one another commute with trivialisations over one another. -/
theorem Neutral.Over.commutes_iff (he : Bicategory.IsEquivalence e)
    (he₁ : Bicategory.IsEquivalence e₁) {f : W ⟶ W₁} {f' : W' ⟶ W₁'}
    {n : TwoHalfBraiding.Hom.hom f' ≫ e₁ ≅ e ≫ H.map (TwoHalfBraiding.Hom.hom f)}
    (hf : CellsOver sW sW₁ n (TwoHalfBraiding.Hom.cell f) (TwoHalfBraiding.Hom.cell f'))
    {t' : N'.Neutral W'} {t : N.Neutral W} {u' : N'.Neutral W₁'} {u : N.Neutral W₁}
    (h : Over E E' sW t' t) (h₁ : Over E E' sW₁ u' u) : t'.Commutes u' f' ↔ t.Commutes u f :=
  and_congr (h.1.squareComm_doubleSquare_iff hf h₁.1 he he₁ E.isEquivalence E.natural)
    (h.2.squareComm_doubleSquare_iff hf h₁.2 he he₁ E'.isEquivalence E'.natural)

variable {na : N'.cells.act ≫ E'.hom ≅ H.tensorEnd E.hom E'.hom ≫ H.map N.cells.act}
  {nm : N'.cells.mul ≫ E.hom ≅ H.tensorEnd E'.hom E'.hom ≫ H.map N.cells.mul}
  {nl : N'.cells.loop ≫ E'.hom ≅ E'.hom ≫ H.map N.cells.loop}
  (ha : CellsOver (tensorBraidSquares E.squares E'.squares) E'.squares na N.cells.actCell
    N'.cells.actCell)
  (hm : CellsOver (tensorBraidSquares E'.squares E'.squares) E.squares nm N.cells.mulCell
    N'.cells.mulCell)
  (hl : CellsOver E'.squares E'.squares nl N.cells.loopCell N'.cells.loopCell)
  (I : Pseudofunctor.Ends H.toPseudofunctor (Pseudofunctor.id B')) (he : Bicategory.IsEquivalence e)
  (nW : SquaresNatural sW W.braiding.squares W'.braiding.squares)
  (mW : SquaresMonoidal sW W.braiding.monoidality W'.braiding.monoidality)
include ha hm hl I he nW mW

/-- 2-isomorphisms over given ones make an object neutral iff those do. -/
theorem Neutral.exists_iff {a' : W'.braiding.app N'.unit.obj ≫ N'.unit.braiding.app W'.obj ≅ 𝟙 _}
    {o' : W'.braiding.app N'.odd.obj ≫ N'.odd.braiding.app W'.obj ≅ 𝟙 _}
    {a : W.braiding.app N.unit.obj ≫ N.unit.braiding.app W.obj ≅ 𝟙 _}
    {o : W.braiding.app N.odd.obj ≫ N.odd.braiding.app W.obj ≅ 𝟙 _}
    (h : IsTrivialisationOver (Y := N.unit) (Y' := N'.unit) sW E.squares a' a)
    (h' : IsTrivialisationOver (Y := N.odd) (Y' := N'.odd) sW E'.squares o' o) :
    (∃ t' : N'.Neutral W', t'.unit = a' ∧ t'.odd = o') ↔
      ∃ t : N.Neutral W, t.unit = a ∧ t.odd = o := by
  have hu := E.isEquivalence
  have ho := E'.isEquivalence
  have k₁ := h.isCentralTrivialisation_iff I he hu nW mW E.natural E.monoidal
  have k₂ := h'.isCentralTrivialisation_iff I he ho nW mW E'.natural E'.monoidal
  have k₃ := multiply_iff (ha e he) h h' h' he hu ho ho nW mW
  have k₄ := multiply_iff (hm e he) h' h' h he ho ho hu nW mW
  have k₅ := h'.squareComm_squareAfter_iff (g := N.loop) (g' := N'.loop) hl h' he ho ho nW
  constructor
  · rintro ⟨t', rfl, rfl⟩
    exact ⟨⟨a, o, k₁.1 t'.central_unit, k₂.1 t'.central_odd, k₃.1 t'.act, k₄.1 t'.mul,
      k₅.1 t'.loop⟩, rfl, rfl⟩
  · rintro ⟨t, rfl, rfl⟩
    exact ⟨⟨a', o', k₁.2 t.central_unit, k₂.2 t.central_odd, k₃.2 t.act, k₄.2 t.mul, k₅.2 t.loop⟩,
      rfl, rfl⟩

/-- **Images of neutral objects are neutral.** -/
theorem Neutral.exists_over (t : N.Neutral W) : ∃ t' : N'.Neutral W', Over E E' sW t' t := by
  obtain ⟨a, h⟩ := exists_isTrivialisationOver (Y := N.unit) (Y' := N'.unit) he E.isEquivalence sW
    E.squares t.unit
  obtain ⟨o, h'⟩ := exists_isTrivialisationOver (Y := N.odd) (Y' := N'.odd) he E'.isEquivalence sW
    E'.squares t.odd
  obtain ⟨t', rfl, rfl⟩ := (exists_iff ha hm hl I he nW mW h h').2 ⟨t, rfl, rfl⟩
  exact ⟨t', h, h'⟩

omit he nW mW in
/-- **Lifts of neutral central homomorphisms are neutral.** -/
theorem NeutralHomomorphism.exists_under {Z : Type u₀} [Bicategory.{w₀, v₀} Z]
    {MZ : MonoidalBicategory Z} {Br : BraidedMonoidalBicategory MZ.toTensorAssociator
      MZ.pentagonator MZ.associahedron MZ.tensorUnit MZ.twoUnitors} {K : CentralHomomorphism Br MB'}
    (hH : H.HTA1 MB MB') (hH' : H.HTA2 MB MB')
    (J : Pseudofunctor.Ends H.toPseudofunctor (Descent.hom K).toPseudofunctor)
    (t' : N'.NeutralHomomorphism K) :
    ∃ t : N.NeutralHomomorphism (liftCentralHomomorphism hH hH' J), ∀ b,
      Neutral.Over (W := (toHalfBraided (liftCentralHomomorphism hH hH' J)).obj b)
        (W' := (toHalfBraided K).obj b) E E' (liftBraidSquares hH J b) (t'.neutral b)
        (t.neutral b) := by
  obtain ⟨a, h⟩ := t'.unit.exists_under hH hH' J I E.isEquivalence E.natural E.monoidal
  obtain ⟨o, h'⟩ := t'.odd.exists_under hH hH' J I E'.isEquivalence E'.natural E'.monoidal
  have k (b : Z) := (Neutral.exists_iff ha hm hl I (J.isEquivalence b) (squaresNatural_lift hH J b)
    (squaresMonoidal_lift hH J b) (h b) (h' b)).1 ⟨t'.neutral b, rfl, rfl⟩
  choose n hu ho using k
  refine ⟨⟨a, o, fun b => ?_, fun b => ?_, fun b => ?_⟩, fun b => ⟨h b, h' b⟩⟩
  · rw [← hu, ← ho]
    exact (n b).act
  · rw [← hu, ← ho]
    exact (n b).mul
  · rw [← ho]
    exact (n b).loop

end FurtherProofs.EmergentFermions.OddPair
