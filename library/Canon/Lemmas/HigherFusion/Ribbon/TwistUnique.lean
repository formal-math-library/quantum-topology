/-
The braided structure and the twist induced on the truncation of a ribbon category are unique.
-/
import Canon.HigherFusion.Ribbon.Truncation
import Canon.Lemmas.HigherFusion.Ribbon.TruncationUnique
import Canon.Lemmas.Supplements.HigherCat.ArrowPaths

/-!
# The induced braided structure and twist are unique

A ribbon category induces a braided monoidal structure on the truncation of its delooping, and the
loop of the full turn induces a twist.  Every object of the truncation is isomorphic to a value on
the cell of one point, where the full turn determines the twist.

## Main results

* `HigherFusion.RotatedPictureExtension.exists_iso_objectClass`: all objects are values up to
  isomorphism.
* `HigherFusion.RotatedPictureExtension.FullTurnTwistComparisons.nonempty_braided_and_eq`:
  uniqueness.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherBord
  HigherCat

namespace HigherFusion.RotatedPictureExtension

/-- Every object of the truncation is isomorphic to a value on the cell of one point, as the
comparison with the delooping is a weak equivalence there. -/
theorem exists_iso_objectClass (C : RotatedPictureExtension) (p : BraidedTruncation C.Y) :
    ∃ a, Nonempty (C.objectClass a ≅ p) := by
  let J : BoxCell := squareBox 0
  let w := (C.Y.map (eqToHom toIndex_squareBox).op).app (op ⦋0⦌) p.as
  have : SSet.KanComplex ((BoxCell.toPicture.op ⋙ C.G).obj (op J)) := C.kanComplex _
  have : SSet.KanComplex ((BoxCell.toIndex.op ⋙ C.Y).obj (op J)) :=
    C.isPresentation.1.1.kanComplex_obj 0 (BoxCell.toIndex.obj J)
  obtain ⟨g, -, hg⟩ := (C.isWeakEquivalence_comparison (op J)).exists_homotopyInverse
  let r (h : C.Y.obj (op (BoxCell.toIndex.obj J)) ⟶ C.Y.obj (op (BoxCell.toIndex.obj J))) :
      BraidedTruncation C.Y := hoCat.mk (C.squareObjects.app (op ⦋0⦌) (h.app (op ⦋0⦌) w))
  have key : ∀ h h', Relation.EqvGen (fun h h' => Nonempty (SSet.Homotopy h h')) h h' →
      Nonempty (r h ≅ r h') := by
    intro h h' e
    induction e with
    | refl => exact ⟨Iso.refl _⟩
    | symm _ _ _ ih => exact ih.map Iso.symm
    | trans _ _ _ _ _ ih ih' => exact ⟨ih.some ≪≫ ih'.some⟩
    | rel h h' e =>
      obtain ⟨H⟩ := e
      let q : Δ[1] ⟶ C.truncationSpace.zeroSlice _⦋0⦌ :=
        lift (SSet.const w) (𝟙 _) ≫ H.h ≫ C.squareObjects ≫
          C.truncationSpace.map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op
      have hv : ∀ (v : Fin 2) (u : C.Y.obj (op (BoxCell.toIndex.obj J)) ⟶
          C.Y.obj (op (BoxCell.toIndex.obj J))),
          lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v)) ≫ H.h = u →
            intervalVertex v ≫ q = SSet.const (C.truncationSpace.objZero
              (C.squareObjects.app (op ⦋0⦌) (u.app (op ⦋0⦌) w))) := by
        rintro v u rfl
        simp only [q, comp_lift_assoc, SSet.comp_const, Category.comp_id]
        rw [show lift (SSet.const w) (intervalVertex v) =
          SSet.const (w, SSet.stdSimplex.obj₀Equiv.symm v) from rfl]
        exact SSet.const_comp _ _
      have := Supplements.isIso_homOfPath q (hv 0 h H.h₀) (hv 1 h' H.h₁)
      exact ⟨@asIso _ _ (r h) (r h') (hoCat.homOfPath q (hv 0 h H.h₀) (hv 1 h' H.h₁)) this⟩
  have e : C.Y.map (eqToHom toIndex_squareBox).op ≫ C.squareObjects = 𝟙 _ :=
    (C.Y.map_comp _ _).symm.trans
      ((congrArg C.Y.map (show _ = 𝟙 _ by simp [eqToHom_op])).trans (C.Y.map_id _))
  have hr : r (𝟙 _) = p := congrArg (fun φ => hoCat.mk (φ.app (op ⦋0⦌) p.as)) e
  obtain ⟨i⟩ := key (g ≫ coherentNat.component C.comparison (op J)) (𝟙 _) (Quot.eqvGen_exact hg)
  -- the value of the component at a vertex
  have hx (x) : (coherentNat.component C.comparison (op J)).app (op ⦋0⦌) x =
      (coherentNat.evalAt (op J) x).app (op ⦋0⦌) C.comparison := by
    refine congrArg (fun a => (C.comparison.1 0 (ComposableArrows.mk₀ (op J))).app (op ⦋0⦌) a)
      (Prod.ext ?_ (Prod.ext ?_ ?_))
    · change x = (SSet.const (X := Δ[0]) x).app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 _))
      simp
    · exact SSet.stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))
    · exact SSet.stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))
  exact ⟨g.app (op ⦋0⦌) w, ⟨eqToIso (congrArg (fun y => hoCat.mk (C.squareObjects.app (op ⦋0⦌) y))
    (hx _).symm) ≪≫ i ≪≫ eqToIso hr⟩⟩

/-- **The induced structure and twist are unique**: two braided monoidal structures with twists
that one ribbon category induces are braided equivalent by the identity functor, and the twists
are equal. -/
theorem FullTurnTwistComparisons.nonempty_braided_and_eq (C : RotatedPictureExtension)
    {m m' : MonoidalCategory (BraidedTruncation C.Y)}
    {b : @BraidedCategory _ _ m} {b' : @BraidedCategory _ _ m'}
    {θ θ' : 𝟭 (BraidedTruncation C.Y) ≅ 𝟭 (BraidedTruncation C.Y)}
    (h : @FullTurnTwistComparisons C m b θ) (h' : @FullTurnTwistComparisons C m' b' θ') :
    Nonempty (@Functor.Braided (BraidedTruncation C.Y) _ m b (BraidedTruncation C.Y) _ m' b'
      (𝟭 (BraidedTruncation C.Y))) ∧ θ = θ' := by
  refine ⟨BraidedTruncationComparisons.exists_braided_id C.isPresentation.1 C.isPresentation.2.1
    (@FullTurnTwistComparisons.braided C m b θ h) (@FullTurnTwistComparisons.braided C m' b' θ' h'),
    Iso.ext (NatTrans.ext (funext fun p => ?_))⟩
  obtain ⟨a, ⟨i⟩⟩ := exists_iso_objectClass C p
  have : IsIso (C.endHom a 0) := Supplements.isIso_homOfPath _ _ _
  have ha : θ.hom.app (C.objectClass a) = θ'.hom.app (C.objectClass a) :=
    (cancel_epi (C.endHom a 0)).1 ((@FullTurnTwistComparisons.twist_eq C m b θ h a).trans
      (@FullTurnTwistComparisons.twist_eq C m' b' θ' h' a).symm)
  have e := θ.hom.naturality i.hom
  have e' := θ'.hom.naturality i.hom
  rw [ha, ← e'] at e
  exact (cancel_epi i.hom).1 e

end HigherFusion.RotatedPictureExtension

end
