import Canon.InfinityCat.OppositeEdge
import Canon.Lemmas.InfinityCat.AdjointLifting.Proofs.LiftingSquares
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Opposite
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.UniversalSquares

/-!
# Lifting right adjoints in commutative squares

Let `G : D ⟶ C` be a conservative functor with a right adjoint which preserves totalisations, and
let `U : X ⟶ D` be a functor.  If `U` followed by `G` has a right adjoint, so has `U`, and its
counits are natural.

See more: Lurie, *Higher algebra*, Corollary 4.7.3.16, for the opposite categories.

## Main definitions and results

* `InfinityCat.IsCouniversalArrow G e`
* `InfinityCat.exists_isCouniversalArrow_of_squares`
-/

universe u

open CategoryTheory SSet Simplicial

noncomputable section

namespace InfinityCat

/-- An edge `e : G d ⟶ x` is a *couniversal arrow* from `G` to `x` if it is a universal arrow of the
opposite functor. -/
abbrev IsCouniversalArrow {C D : SSet.{u}} (G : D ⟶ C) {d : D _⦋0⦌} {x : C _⦋0⦌}
    (e : Edge (G.app _ d) x) : Prop :=
  IsUniversalArrow (d := opObjEquiv.symm d) (opFunctor.map G) (opEdge e)

variable {X X' C C' D D' : SSet.{u}} [Quasicategory X] [Quasicategory X'] [Quasicategory C]
  [Quasicategory C'] [Quasicategory D] [Quasicategory D'] {U : X ⟶ D} {U' : X' ⟶ D'} {G : D ⟶ C}
  {G' : D' ⟶ C'} {v : X ⟶ X'} {w : D ⟶ D'} {c : C ⟶ C'}

/-- **Lifting of right adjoints is natural.** -/
theorem exists_isCouniversalArrow_of_squares
    (hG₀ : ∀ x, ∃ (d : D _⦋0⦌) (e : Edge (G.app _ d) x), IsCouniversalArrow G e)
    (hcons : IsConservative G) (hD : HasColimitsOfShape (NDelta.{u} 1) (opFunctor.obj D))
    (hG : PreservesColimitsOfShape (NDelta.{u} 1) (opFunctor.map G))
    (hX : HasColimitsOfShape (NDelta.{u} 1) (opFunctor.obj X))
    (hw : PreservesColimitsOfShape (NDelta.{u} 1) (opFunctor.map w))
    (hv : PreservesColimitsOfShape (NDelta.{u} 1) (opFunctor.map v)) (hU : U ≫ w = v ≫ U')
    (hc : G ≫ c = w ≫ G')
    (h₁ : ∀ {x y} (e : Edge (G.app _ y) x) (e' : Edge (G'.app _ (w.app _ y)) (c.app _ x)),
      e'.edge = c.app _ e.edge → IsCouniversalArrow G e → IsCouniversalArrow G' e')
    (h₂ : ∀ x, ∃ (m : X _⦋0⦌) (e : Edge ((U ≫ G).app _ m) x), IsCouniversalArrow (U ≫ G) e ∧
      ∀ e' : Edge ((U' ≫ G').app _ (v.app _ m)) (c.app _ x), e'.edge = c.app _ e.edge →
        IsCouniversalArrow (U' ≫ G') e') (y : D _⦋0⦌) :
    ∃ (m : X _⦋0⦌) (e : Edge (U.app _ m) y), IsCouniversalArrow U e ∧
      ∀ e' : Edge (U'.app _ (v.app _ m)) (w.app _ y), e'.edge = w.app _ e.edge →
        IsCouniversalArrow U' e' := by
  have q (Z : SSet.{u}) [Quasicategory Z] : Quasicategory (opFunctor.obj Z) :=
    JoyalHorn.quasicategory_op
  have := q X
  have := q X'
  have := q C'
  have := q D'
  let C₁ : SSet.QCat.{u} := ⟨opFunctor.obj C, q C⟩
  let D₁ : SSet.QCat.{u} := ⟨opFunctor.obj D, q D⟩
  let G₁ : D₁ ⟶ C₁ := ObjectProperty.homMk (opFunctor.map G)
  obtain ⟨F, hF⟩ := exists_isLeftAdjoint_of_underObjects G₁ fun x => by
    obtain ⟨d, e, he⟩ := hG₀ (opObjEquiv x)
    exact ⟨_, underObjects.isStronglyInitial_of_isUniversalArrow he⟩
  obtain ⟨adj⟩ := hF.nonempty_adjunction
  have hU' : opFunctor.map U ≫ opFunctor.map w = opFunctor.map v ≫ opFunctor.map U' := by
    rw [← Functor.map_comp, ← Functor.map_comp, hU]
  have hc' : G₁.hom ≫ opFunctor.map c = opFunctor.map w ≫ opFunctor.map G' :=
    (opFunctor.map_comp _ _).symm.trans ((congrArg opFunctor.map hc).trans (opFunctor.map_comp _ _))
  obtain ⟨m, e, he, he'⟩ := adj.exists_isUniversalArrow_of_squares
    ((isConservative_opFunctor_map_iff G).2 hcons) hD hG hX hw hv hU' hc' (fun {x y} e e' h he => by
      obtain ⟨e, rfl⟩ := exists_opEdge_eq e
      obtain ⟨e', rfl⟩ := exists_opEdge_eq e'
      exact h₁ e e' h he) (fun x => by
      obtain ⟨m, e, he, he'⟩ := h₂ (opObjEquiv x)
      refine ⟨opObjEquiv.symm m, opEdge e, he, fun e' h => ?_⟩
      obtain ⟨e', rfl⟩ := exists_opEdge_eq e'
      exact he' e' h) (opObjEquiv.symm y)
  obtain ⟨e, rfl⟩ := exists_opEdge_eq e
  exact ⟨opObjEquiv m, e, he, fun e' h => he' (opEdge e') h⟩

section

variable {z : D ⟶ D'} {q : C ⟶ C'} (h : G ≫ q = z ≫ G') (hz : IsEquivalence z)
  (hq : IsEquivalence q)
include h hz hq

/-- **Couniversal arrows along a square** whose sides are equivalences. -/
theorem isCouniversalArrow_iff_of_square {d : D _⦋0⦌} {x : C _⦋0⦌} {e : Edge (G.app _ d) x}
    {e' : Edge (G'.app _ (z.app _ d)) (q.app _ x)} (he : e'.edge = q.app _ e.edge) :
    IsCouniversalArrow G' e' ↔ IsCouniversalArrow G e := by
  have o (Z : SSet.{u}) [Quasicategory Z] : Quasicategory (opFunctor.obj Z) :=
    JoyalHorn.quasicategory_op
  have := o C
  have := o C'
  have := o D
  have := o D'
  have h' : opFunctor.map G ≫ opFunctor.map q = opFunctor.map z ≫ opFunctor.map G' := by
    rw [← Functor.map_comp, ← Functor.map_comp, h]
  have key := FurtherTheorems.PerfectTransforms.isUniversalArrow_carriedEdge_iff h' hz.op
    hq.op.isFullyFaithful (d := opObjEquiv.symm d) (opEdge e)
  rw [show carriedEdge h' (d := opObjEquiv.symm d) (opEdge e) = opEdge e' from
    Edge.ext he.symm] at key
  exact key

/-- **A couniversal arrow to an image** comes from a couniversal arrow. -/
theorem exists_isCouniversalArrow_of_square {x : C _⦋0⦌} {d' : D' _⦋0⦌}
    {e' : Edge (G'.app _ d') (q.app _ x)} (he' : IsCouniversalArrow G' e') :
    ∃ (d : D _⦋0⦌) (e : Edge (G.app _ d) x), IsCouniversalArrow G e := by
  have o (Z : SSet.{u}) [Quasicategory Z] : Quasicategory (opFunctor.obj Z) :=
    JoyalHorn.quasicategory_op
  have := o C
  have := o C'
  have := o D
  have := o D'
  have h' : opFunctor.map G ≫ opFunctor.map q = opFunctor.map z ≫ opFunctor.map G' := by
    rw [← Functor.map_comp, ← Functor.map_comp, h]
  obtain ⟨d, e, he⟩ := FurtherTheorems.PerfectTransforms.exists_isUniversalArrow_of_square h' hz.op
    hq.op.isFullyFaithful (c := opObjEquiv.symm x) he'
  obtain ⟨e, rfl⟩ := exists_opEdge_eq e
  exact ⟨opObjEquiv d, e, he⟩

end

end InfinityCat
