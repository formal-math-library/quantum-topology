import Canon.Lemmas.InfinityCat.FamilyColimitExistence.Colimit
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.EvaluationAdjoint
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.Proofs.RightTransport
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# A family of presentable infinity-categories has a colimit in `Pr^L`

If the Cartesian sections of a family of presentable infinity-categories are presentable and
their values have left adjoints, they are a colimit of the family in `Pr^L`: evaluation has a left
adjoint over the base, and a cocone has a right adjoint over the base with Cartesian values by
the adjoint functor theorem on the fibres (Lurie, *Higher topos theory*, Corollary 5.5.3.4 and
Theorem 5.5.3.18).

## Main results

* `InfinityCat.exists_isFamilyColimit`: existence.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

open TwoCells (timesQCat)

/-- The underlying simplicial set of a quasicategory is a quasicategory. -/
local instance quasicategory_qcatObjExistence (C : SSet.QCat.{u}) : Quasicategory C.obj :=
  C.property

/-- A pair of an edge and a degenerate edge has invertible second component. -/
private theorem isInvertibleEdge_snd_lift_const {S : SSet.{u}} {E : SSet.QCat.{u}}
    (y : E.obj _⦋0⦌) (e : S _⦋1⦌) :
    E.obj.IsInvertibleEdge ((lift (𝟙 S) (SSet.const y)).app _ e).2 := by
  refine (isInvertibleEdge_iff_edge (Edge.mk' ((SSet.const y : S ⟶ E.obj).app _ e))).1 ?_
  exact isInvertibleEdge_of_edge_eq (f := Edge.id y) (const_app_one y e).symm
    (isInvertibleEdge_id y)

/-- **A family of presentable infinity-categories has a colimit in `Pr^L`**, once its Cartesian
sections are presentable with right adjoint values. -/
theorem exists_isFamilyColimit {S R : SSet.QCat.{u}} {p : R.obj ⟶ S.obj} [InnerFibration p]
    (hS : ∀ ⦃Z : SSet.{u}⦄ ⦃f g : Z ⟶ S.obj⦄, (∀ z : Z _⦋1⦌, f.app _ z = g.app _ z) → f = g)
    (hp : IsCoCartesianFibration p)
    (hfib : ∀ s : S.obj _⦋0⦌, ∃ _ : (fibre p s : SSet.{u}).Quasicategory,
      IsPresentable.{w} (fibre p s : SSet.{u}))
    (htr : ∀ (s t : S.obj _⦋0⦌) (f : Edge s t) (T : (fibre p s : SSet.{u}) ⟶ fibre p t),
      IsAssociatedFunctor p f T → SSet.PreservesSmallColimits.{w} T)
    (hC : IsPresentable.{w} (cartesianSectionsQCat p).obj)
    (hval : ∀ s, ∃ (hD : Quasicategory (fibre p s : SSet.{u}))
      (L : (⟨_, hD⟩ : SSet.QCat.{u}) ⟶ cartesianSectionsQCat p),
      Nonempty (Adjunction L (ObjectProperty.homMk (cartesianSectionsValue p s))))
    (hshape : ∀ E : SSet.QCat.{u}, IsPresentable.{w} E.obj → HasColimitsOfShape S.obj E.obj)
    (hpres : ∀ E : SSet.QCat.{u}, IsPresentable.{w} E.obj →
      ∀ L : cartesianSectionsQCat p ⟶ E, SSet.PreservesSmallColimits.{w} L.hom →
        PreservesColimitsOfShape S.obj L.hom) :
    ∃ (C : SSet.QCat.{u}) (j : R.obj ⟶ C.obj), IsFamilyColimit.{w} p j := by
  obtain ⟨j, adj, hu, hc, hinv, hfa⟩ := exists_leftAdjoint_cartesianSectionsEval hp
    (hasRightAdjointTransport_of_presentable hp hfib htr) hval
  have hj : IsFamilyCocone.{w} p j.hom := by
    refine ⟨fun s => ?_, fun e he => (isInvertibleEdge_iff_edge _).2 (hinv e he)⟩
    obtain ⟨hD, -⟩ := hfib s
    obtain ⟨a⟩ := hfa s hD
    exact fun K _ q c hq => a.mapsToColimit hq
  refine ⟨_, j.hom, isFamilyColimit_cartesianSections hS hp hfib htr hC hj adj rfl
    uncurry_cartesianSections_comp hu hc hshape hpres fun E F hE hF => ?_⟩
  obtain ⟨G, adjF, hG, hu', hc', hcart⟩ := exists_rightAdjoint_over_of_fibres hp F
    (fun e he => (isInvertibleEdge_iff_edge _).1 (hF.2 e he)) fun s => by
      obtain ⟨hD, hs⟩ := hfib s
      obtain ⟨σ, -, ha⟩ := exists_section_terminalPart
        (hasTerminalArrows_of_preservesSmallColimits hs hE (hF.1 s))
      exact ⟨hD, _, ha⟩
  exact ⟨G, adjF, hG, hu', hc', fun y e =>
    hcart ((lift (𝟙 S.obj) (SSet.const y)).app _ e) (isInvertibleEdge_snd_lift_const y e)⟩

end InfinityCat
