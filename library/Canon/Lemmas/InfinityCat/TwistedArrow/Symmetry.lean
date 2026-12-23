import Canon.Lemmas.InfinityCat.MappingSpaces.Opposite
import Canon.Lemmas.InfinityCat.TwistedArrow.InitialVertex
import Mathlib.AlgebraicTopology.SimplicialSet.Op

/-!
# Exchanging sources and targets of twisted arrows

The twisted arrows of the opposite of `X` are those of `X` with source and target exchanged.  For
a Kan complex both projections from the twisted arrows are trivial fibrations: for the target this
is the comparison for the right fibration to a point.

## Main definitions and results

* `SSet.TwistedArrow.flipIso`: the isomorphism.
* `SSet.TwistedArrow.flipIso_hom_source`, `SSet.TwistedArrow.flipIso_hom_target`: the target in the
  opposite is the source, and the source is the target.
* `SSet.TwistedArrow.rlp_target`, `SSet.TwistedArrow.rlp_source`: the trivial fibrations.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace SimplexCategory

/-- The reversal of the doubled simplex exchanges the two copies. -/
lemma rev_rightCopy {m : SimplexCategory} (a : Fin (m.len + 1)) :
    (rightCopy a).rev = leftCopy a := by
  refine Fin.ext ?_
  rw [Fin.val_rev, leftCopy_val, rightCopy_val]
  have e : (edgewise.obj m).len = m.len + m.len + 1 := rfl
  have := a.is_lt
  omega

/-- A map of doubled simplices commutes with their reversal. -/
lemma rev_map_edgewise_map {d m : SimplexCategory} (f : d ⟶ m) :
    rev.map (edgewise.map f) = edgewise.map f := by
  ext p : 3
  change ((edgewise.map f).toOrderHom p.rev).rev = (edgewise.map f).toOrderHom p
  rcases exists_copy p with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · rw [show (leftCopy a).rev = rightCopy a from by rw [← rev_rightCopy, Fin.rev_rev],
      edgewise_map_rightCopy, edgewise_map_leftCopy, rev_rightCopy]
  · rw [rev_rightCopy, edgewise_map_leftCopy, edgewise_map_rightCopy, ← rev_rightCopy,
      Fin.rev_rev]

/-- Reversal carries the second half to the first. -/
lemma rev_map_inr' (m : SimplexCategory) :
    rev.map (AugmentedSimplexCategory.inr' m m) = AugmentedSimplexCategory.inl' (rev.obj m) m := by
  ext p : 3
  change (rightCopy p.rev).rev = _
  rw [rev_rightCopy]
  exact congrArg _ (Fin.rev_rev p)

end SimplexCategory

namespace SSet.TwistedArrow

open SimplexCategory

/-- The twisted arrows of the opposite are the twisted arrows. -/
def flipIso (X : SSet.{u}) : edgewiseSubdivision.obj X.op ≅ edgewiseSubdivision.obj X :=
  NatIso.ofComponents (fun d => (opObjEquiv (X := X) (n := op (edgewise.obj d.unop))).toIso)
    fun {d d'} f => by
      apply ConcreteCategory.hom_ext
      intro x
      change X.map (rev.map (edgewise.map f.unop)).op _ = X.map (edgewise.map f.unop).op _
      rw [rev_map_edgewise_map]

/-- The target in the opposite is the source. -/
lemma flipIso_hom_source (X : SSet.{u}) :
    (flipIso X).hom ≫ X.twistedDiagonal ≫ fst _ _ = X.op.twistedDiagonal ≫ snd _ _ := by
  ext d x
  change X.map (AugmentedSimplexCategory.inl' (rev.obj d.unop) d.unop).op _ =
    X.map (rev.map (AugmentedSimplexCategory.inr' d.unop d.unop)).op _
  rw [rev_map_inr']

/-- The source in the opposite is the target. -/
lemma flipIso_hom_target (X : SSet.{u}) :
    (flipIso X).hom ≫ X.twistedDiagonal ≫ snd _ _ =
      X.op.twistedDiagonal ≫ fst _ _ ≫ (opFunctorCompOpFunctorIso.app X).hom := by
  ext d x
  change X.map (AugmentedSimplexCategory.inr' d.unop d.unop).op _ =
    X.map (rev.map (AugmentedSimplexCategory.inl' (rev.obj d.unop) d.unop)).op _
  rw [← rev_map_inr', rev_map_rev_map]

/-- An identity of the opposite is the identity. -/
lemma flipIso_hom_idArrow {X : SSet.{u}} (c : X.op _⦋0⦌) :
    (flipIso X).hom.app (op ⦋0⦌) (idArrow c) = idArrow (opObjEquiv c) :=
  congrArg (fun g => X.map g (opObjEquiv c))
    (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

/-- For a Kan complex the target projection from the twisted arrows is a trivial fibration. -/
theorem rlp_target (K : SSet.{u}) [KanComplex K] :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (K.twistedDiagonal ≫ snd _ _) := by
  let r : K ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from K
  have hr : InfinityCat.IsRightFibration r := fun n i _ σ₀ τ _ => by
    obtain ⟨σ, hσ⟩ := KanComplex.hornFilling σ₀
    exact ⟨σ, hσ.symm, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  let g : edgewiseSubdivision.obj (Δ[0] : SSet.{u}) ⟶ Δ[0] :=
    (Δ[0] : SSet.{u}).twistedDiagonal ≫ snd _ _
  have hsub : ∀ d, Subsingleton ((Δ[0] : SSet.{u}).obj d) := fun d =>
    ⟨fun x y => stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)⟩
  have : ∀ d, IsIso (g.app d) := fun d => (isIso_iff_bijective _).2
    ⟨fun x y _ => (hsub (op (edgewise.obj d.unop))).elim x y, fun y =>
      ⟨stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0), (hsub d).elim _ _⟩⟩
  have : IsIso g := NatIso.isIso_of_isIso_app g
  exact rlp_comparison hr (IsPullback.of_horiz_isIso (fst := 𝟙 K) (snd := r ≫ inv g)
    ⟨by rw [Category.id_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩)
    (K.twistedDiagonal ≫ snd _ _) (Category.comp_id _) ((cancel_mono g).1
      (stdSimplex.isTerminalObj₀.hom_ext _ _))

/-- For a Kan complex the source projection from the twisted arrows is a trivial fibration. -/
theorem rlp_source (K : SSet.{u}) [KanComplex K] :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (K.twistedDiagonal ≫ fst _ _) := by
  have : KanComplex K.op := InfinityCat.kanComplex_op
  rw [← (MorphismProperty.monomorphisms SSet.{u}).rlp.cancel_left_of_respectsIso
    (flipIso K).hom, flipIso_hom_source]
  exact rlp_target K.op

end SSet.TwistedArrow
