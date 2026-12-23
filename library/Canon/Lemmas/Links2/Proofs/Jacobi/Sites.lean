/-
Jacobi diagrams whose sites are named in another way.
-/
import Canon.Lemmas.Jacobi.MixedSites
import Canon.Lemmas.Jacobi.SetLegs
import Canon.Lemmas.Links2.Proofs.Jacobi.Spaces
import Canon.Other.Proofs.FiniteType.Jacobi.MapColour

/-!
# Spaces of open and of closed diagrams

The official diagrams may have their legs at any set of sites, and the diagrams of the proofs have
them on the components of a skeleton and at colours. For any names of the sites the spaces agree. In
particular the space of open diagrams with one colour and the space of closed diagrams on a circle
are the official spaces `Jacobi.OpenSpace` and `Jacobi.ClosedSpace`.

## Main statements

* `Published2.Links.Jacobi.spaceEquiv`: the isomorphism for any names of the sites.
* `Published2.Links.Jacobi.openSpaceEquiv`: the isomorphism for open diagrams with one colour.
* `Published2.Links.Jacobi.closedSpaceEquiv`: the isomorphism for closed diagrams on a circle.
-/

noncomputable section

open Function Jacobi Jacobi.TangleSpace Canon.FiniteType Canon.FiniteType.JacobiDiagram

namespace Published2.Links.Jacobi

/-- A bijection has its inverse as a partial inverse. -/
theorem isPartialInv_equiv {S S' : Type*} (e : S ≃ S') : IsPartialInv e fun s => some (e.symm s) :=
  fun _ _ => Option.some_inj.trans ((Equiv.symm_apply_eq e).trans eq_comm)

variable (R : Type*) [CommRing R] {S : Type} {X : Skeleton} {C : Type} (e : S ≃ X.Component ⊕ C)
  {κ : S → SiteKind} (hκ : ∀ s, kinds X C false (e s) = κ s)

/-- The space of diagrams of the proofs as an official space, whose sites are named in another
way. -/
def spaceEquiv : StarredSpace R X C ≃ₗ[R] TangleSpace R κ :=
  (tangleSpaceEquiv R X C).trans (LinearEquiv.ofBijective (embedSites R κ (kinds X C false)
    (isPartialInv_equiv e) hκ) (embedSites_bijective R κ _ hκ _ e.surjective)).symm

/-- Naming the sites as in the proofs gives the isomorphism of `tangleSpaceEquiv`. -/
theorem embedSites_spaceEquiv (x : StarredSpace R X C) :
    embedSites R κ (kinds X C false) (isPartialInv_equiv e) hκ (spaceEquiv R e hκ x) =
      tangleSpaceEquiv R X C x :=
  LinearEquiv.apply_symm_apply (.ofBijective _ (embedSites_bijective R κ _ hκ _ e.surjective)) _

variable {e} {T : TangleDiagram S} {D : JacobiDiagram X C}

theorem spaceEquiv_mk (m : Matching (T.embedSites (isPartialInv_equiv e)) D)
    (h : D.HasNoClosedComponent) :
    spaceEquiv R e hκ (JacobiModule.mk D h) = TangleSpace.of R κ T := by
  refine (LinearEquiv.symm_apply_eq _).2 ((tangleSpaceEquiv_mk R m h).trans ?_)
  exact (embedSites_of R κ (kinds X C false) (isPartialInv_equiv e) hκ T).symm

/-- Every numbered diagram without closed components is a diagram on the given sites. -/
theorem exists_matching_embedSites (e : S ≃ X.Component ⊕ C) (D : JacobiDiagram X C)
    (h : D.HasNoClosedComponent) :
    ∃ T : TangleDiagram S, Nonempty (Matching (T.embedSites (isPartialInv_equiv e)) D) := by
  refine ⟨(toTangle D h).embedSites (isPartialInv_equiv e.symm), ?_⟩
  have key : ((toTangle D h).embedSites (isPartialInv_equiv e.symm)).embedSites
      (isPartialInv_equiv e) = toTangle D h :=
    TangleDiagram.mk_legs_congr _ (funext fun s => congrArg (toTangle D h).legs
      (e.apply_symm_apply s)) ..
  rw [key]
  exact ⟨matchingToTangle D h⟩

/-- Renaming the colours. -/
def Matching.mapColour {C' : Type} (g : C ≃ C')
    (m : Matching (T.embedSites (isPartialInv_equiv e)) D) :
    Matching (T.embedSites (isPartialInv_equiv (e.trans ((Equiv.refl X.Component).sumCongr g))))
      (D.mapColour g) where
  vertex := m.vertex
  leg := m.leg
  mate_apply := m.mate_apply
  point := m.point
  mem_colour j := by
    refine (congrArg (fun c => m.leg.symm (.inr j) ∈ T.legs (e.symm (.inr c)))
      (g.symm_apply_apply (D.colour j))).mpr (m.mem_colour j)

/-- The only site of an open diagram with legs of one colour. -/
def openSites : Unit ≃ (Skeleton.circles 0).Component ⊕ Unit :=
  (Equiv.emptySum _ Unit).symm

/-- The only site of a closed diagram on a circle. -/
def circleSites : Unit ≃ Skeleton.circle.Component ⊕ Empty where
  toFun _ := .inl (.inl 0)
  invFun _ := ()
  left_inv _ := rfl
  right_inv := by
    rintro ((x | x) | x)
    exacts [congrArg (Sum.inl ∘ Sum.inl) (Subsingleton.elim 0 x), x.elim0, x.elim]

/-- The space of open diagrams with legs of one colour. -/
def openSpaceEquiv : OpenJacobiSpace R Unit ≃ₗ[R] OpenSpace R :=
  spaceEquiv R openSites fun _ => rfl

/-- The space of closed diagrams on a circle. -/
def closedSpaceEquiv : ClosedJacobiSpace R Skeleton.circle ≃ₗ[R] ClosedSpace R :=
  spaceEquiv R circleSites fun _ => rfl

/-- Each open diagram goes to itself. -/
theorem openSpaceEquiv_mk {T : TangleDiagram Unit} {D : JacobiDiagram (Skeleton.circles 0) Unit}
    (m : Matching (T.embedSites (isPartialInv_equiv openSites)) D) (h : D.HasNoClosedComponent) :
    openSpaceEquiv R (JacobiModule.mk D h) = TangleSpace.of R _ T :=
  spaceEquiv_mk R _ m h

/-- Each closed diagram goes to itself. -/
theorem closedSpaceEquiv_mk {T : TangleDiagram Unit} {D : JacobiDiagram Skeleton.circle Empty}
    (m : Matching (T.embedSites (isPartialInv_equiv circleSites)) D)
    (h : D.HasNoClosedComponent) :
    closedSpaceEquiv R (JacobiModule.mk D h) = TangleSpace.of R _ T :=
  spaceEquiv_mk R _ m h

end Published2.Links.Jacobi
