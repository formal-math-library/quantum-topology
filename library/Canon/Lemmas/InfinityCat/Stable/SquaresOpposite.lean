import Canon.Lemmas.InfinityCat.Stable.IndOfRightExact

/-!
# Squares of the opposite

Reversing simplices and exchanging the two coordinates identifies the squares of the opposite
quasicategory with the opposite of the squares, and a full part of the one with a full part of the
other.

## Main definitions and results

* `InfinityCat.squaresOpIso`: the identification.
* `InfinityCat.exists_isIso_opFullSubcomplex`: the opposite of a full part is a full part.
* `InfinityCat.homOfVertex_squaresOpIso`: it reverses each square.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

attribute [local instance] SSet.opFunctor_isEquivalence SSet.opFunctor_monoidalClosedFunctor

variable {C X Y : SSet.{u}}

/-- An isomorphism from an opposite restricts to one from the opposite of a full part onto the
corresponding full part. -/
theorem exists_isIso_opFullSubcomplex (Ψ : X.op ≅ Y) {P : Set (X _⦋0⦌)} {Q : Set (Y _⦋0⦌)}
    (h : ∀ v, v ∈ P ↔ Ψ.hom.app _ (opObjEquiv.symm v) ∈ Q) :
    ∃ e : (fullSubcomplex X P : SSet.{u}).op ⟶ (fullSubcomplex Y Q : SSet.{u}),
      IsIso e ∧ e ≫ (fullSubcomplex Y Q).ι =
        opFunctor.map (fullSubcomplex X P).ι ≫ Ψ.hom := by
  let f := opFunctor.map (fullSubcomplex X P).ι ≫ Ψ.hom
  have hf : Subcomplex.range f ≤ fullSubcomplex Y Q := range_le_fullSubcomplex f fun x =>
    (h (opObjEquiv x).1).1 ((vertex_mem_fullSubcomplex_iff _).1 (opObjEquiv x).2)
  have hinj : ∀ d, Function.Injective (f.app d) := fun d a b e =>
    opObjEquiv.injective (Subtype.ext (opObjEquiv.symm.injective
      (((mono_iff_injective _).1 (inferInstance : Mono (Ψ.hom.app d))) e)))
  refine ⟨Subcomplex.lift f hf, ?_, Subcomplex.lift_ι _ _⟩
  have : ∀ d, IsIso ((Subcomplex.lift f hf).app d) := fun d => by
    rw [isIso_iff_bijective]
    refine ⟨fun a b e => hinj d (congrArg Subtype.val e), fun y => ?_⟩
    let x := opObjEquiv (Ψ.inv.app d y.1)
    have hx : x ∈ (fullSubcomplex X P).obj d := fun v => by
      let v' : ⦋0⦌ ⟶ d.unop := SimplexCategory.rev.map v
      have e : opObjEquiv.symm (X.map v.op x) = Ψ.inv.app _ (Y.map v'.op y.1) := by
        rw [NatTrans.naturality_apply, SSet.op_map, Quiver.Hom.unop_op,
          SimplexCategory.rev_map_rev_map]
      refine (h _).2 ?_
      rw [e, Iso.inv_hom_id_app_apply]
      exact y.2 _
    refine ⟨opObjEquiv.symm (⟨x, hx⟩ : (fullSubcomplex X P : SSet.{u}).obj d), Subtype.ext ?_⟩
    change Ψ.hom.app d (Ψ.inv.app d y.1) = y.1
    exact Iso.inv_hom_id_app_apply Ψ d y.1
  exact NatIso.isIso_of_isIso_app _

/-- The reversal of the square onto its opposite, exchanging the coordinates. -/
def squareReverse : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ (Δ[1] ⊗ Δ[1] : SSet.{u}).op :=
  lift (snd _ _ ≫ intervalReverse) (fst _ _ ≫ intervalReverse) ≫ opPair _ _

instance : IsIso squareReverse.{u} := by
  have e : lift (snd (Δ[1] : SSet.{u}) Δ[1] ≫ intervalReverse) (fst _ _ ≫ intervalReverse) =
      (β_ _ _).hom ≫ (intervalReverse ⊗ₘ intervalReverse) := by ext : 1 <;> simp
  rw [squareReverse, e, ← inv_prodComparison_opFunctor_eq_opPair]
  infer_instance

/-- Squares of the opposite as opposites of squares. -/
def squaresOpIso (C : SSet.{u}) :
    ((ihom (Δ[1] ⊗ Δ[1] : SSet.{u})).obj C).op ≅ (ihom (Δ[1] ⊗ Δ[1] : SSet.{u})).obj C.op :=
  have : IsIso ((MonoidalClosed.pre squareReverse.{u}).app C.op) :=
    ⟨(MonoidalClosed.pre (inv squareReverse.{u})).app C.op,
      by rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, IsIso.inv_hom_id,
        MonoidalClosed.pre_id, NatTrans.id_app],
      by rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, IsIso.hom_inv_id,
        MonoidalClosed.pre_id, NatTrans.id_app]⟩
  ihomOpIso _ C ≪≫ asIso ((MonoidalClosed.pre squareReverse.{u}).app C.op)

/-- A square read in the opposite is the reversed square. -/
theorem homOfVertex_squaresOpIso (v : ((ihom (Δ[1] ⊗ Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    homOfVertex ((squaresOpIso C).hom.app _ (opObjEquiv.symm v)) = opSquare (homOfVertex v) := by
  change homOfVertex (((MonoidalClosed.pre squareReverse.{u}).app C.op).app _
    ((ihomOpIso _ C).hom.app _ (opObjEquiv.symm v))) = _
  rw [homOfVertex_pre_app_vertex, homOfVertex_ihomOpIso, squareReverse, opSquare, Category.assoc]

end InfinityCat
