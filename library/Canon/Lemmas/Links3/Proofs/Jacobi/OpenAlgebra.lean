import Canon.Jacobi.Algebra
import Canon.Jacobi.WheelDiagram
import Canon.Lemmas.SharedLemmasB.JacobiReading.TangleSpaces
import Canon.Lemmas.Jacobi.CompletedSymmetrization
import Canon.Lemmas.Links3.Proofs.Jacobi.TangleSpace
import Canon.Other.Proofs.FiniteType.Jacobi.Product
import Canon.Other.Proofs.FiniteType.Wheeling.Wheel

/-!
# The algebra of open Jacobi diagrams

The proofs about finite type invariants have the space `Canon.FiniteType.OpenJacobiSpace R Unit` of
the open Jacobi diagrams with legs of one colour.  It is the official space `Jacobi.OpenSpace R`,
diagram by diagram, and the disjoint union of diagrams is the product of both.

## Main definitions and results

* `Published3.Links.Jacobi.openEquiv`: the isomorphism of the spaces.
* `Published3.Links.Jacobi.openAlgEquiv`: it is an isomorphism of algebras.
* `Published3.Links.Jacobi.map_degreePart_openAlgEquiv`: it respects the degrees.
* `Published3.Links.Jacobi.openEquiv_wheel`: it sends wheels to wheels.
-/

noncomputable section

open Canon.FiniteType (Skeleton JacobiModule OpenJacobiSpace)
open SharedLemmasB.JacobiReading (isPartialInv sitesEquiv)
open Jacobi (OpenSpace TangleDiagram TangleSpace SiteKind)
open Jacobi.TangleDiagram (halfEdgeEquiv)

namespace Published3.Links.Jacobi

/-- The empty skeleton has no components. -/
instance : IsEmpty (Skeleton.circles 0).Component :=
  ⟨fun c => c.elim (fun i => i.elim0) fun i => i.elim0⟩

/-- Without a skeleton and with one colour, there is one place for the univalent vertices. -/
def legSite : Place (Skeleton.circles 0) Unit ≃ Unit :=
  Equiv.emptySum _ _

variable {D D' : Canon.FiniteType.JacobiDiagram (Skeleton.circles 0) Unit}

/-- An open diagram as an official one. -/
def openTangle (D : Canon.FiniteType.JacobiDiagram (Skeleton.circles 0) Unit)
    (h : D.HasNoClosedComponent) : TangleDiagram Unit :=
  (tangle D h).embedSites (isPartialInv legSite)

/-- Open diagrams with legs of one colour are the same as soon as their graphs are. -/
theorem iso_of_pair {D E : TangleDiagram Unit} (f : D.V ≃ E.V) (g : D.L ≃ E.L)
    (h : ∀ x, E.graph.pair (halfEdgeEquiv f g x) = halfEdgeEquiv f g (D.graph.pair x)) :
    TangleDiagram.Iso (fun _ => SiteKind.asterisk) D E :=
  .of_pair f g h fun s =>
    (List.perm_ext_iff_of_nodup (E.legs_nodup s) ((D.legs_nodup s).map g.injective)).2 fun a => by
      obtain ⟨a, rfl⟩ := g.surjective a
      obtain ⟨_, hD⟩ := D.legs_cover a
      obtain ⟨_, hE⟩ := E.legs_cover (g a)
      exact ⟨fun _ => List.mem_map_of_mem hD, fun _ => hE⟩

/-- The only place carries free legs. -/
theorem asterisk_eq : ∀ s, SiteKind.asterisk = starredKinds (Skeleton.circles 0) Unit s
  | .inl c => isEmptyElim c
  | .inr _ => rfl

variable (R : Type*) [CommRing R]

/-- **The two spaces of open Jacobi diagrams are isomorphic.** -/
def openEquiv : OpenJacobiSpace R Unit ≃ₗ[R] OpenSpace R :=
  (tangleEquiv R (Skeleton.circles 0) Unit).trans (sitesEquiv R legSite asterisk_eq)

/-- The isomorphism carries a diagram to the same diagram. -/
@[simp]
theorem openEquiv_mk (h : D.HasNoClosedComponent) :
    openEquiv R (JacobiModule.mk D h) = TangleSpace.of R _ (openTangle D h) := by
  refine (LinearEquiv.trans_apply _).trans ?_
  rw [tangleEquiv_mk]
  exact TangleSpace.embedSites_of _ _ _ _ asterisk_eq _

/-- The bijection between the univalent vertices of two diagrams side by side and those of their
disjoint union. -/
def sumUnivalent (D D' : Canon.FiniteType.JacobiDiagram (Skeleton.circles 0) Unit) :
    Univalent D ⊕ Univalent D' ≃ Univalent (D.stack D') :=
  (Equiv.sumCongr (Equiv.emptySum _ _) (Equiv.emptySum _ _)).trans
    (finSumFinEquiv.trans (Equiv.emptySum _ _).symm)

/-- The half-edges of two diagrams side by side are those of their disjoint union. -/
theorem halfEdgeEquiv_sumEquiv (x : D.Ends ⊕ D'.Ends) :
    halfEdgeEquiv (finSumFinEquiv (m := D.numVertices) (n := D'.numVertices)) (sumUnivalent D D')
      (_root_.Jacobi.Diagram.sumEquiv _ _ _ _ x) = D.stackEnd D' x := by
  rcases x with (⟨v, i⟩ | ⟨c, _⟩ | j) | (⟨v, i⟩ | ⟨c, _⟩ | j)
  exacts [rfl, (IsEmpty.false c).elim, rfl, rfl, (IsEmpty.false c).elim, rfl]

/-- The disjoint union of two diagrams is the official one. -/
theorem iso_openTangle_stack (h : D.HasNoClosedComponent) (h' : D'.HasNoClosedComponent) :
    TangleDiagram.Iso (fun _ => SiteKind.asterisk)
      (TangleDiagram.unionAt () (openTangle D h) (openTangle D' h'))
      (openTangle (D.stack D') (h.stack h')) := by
  refine iso_of_pair (finSumFinEquiv (m := D.numVertices) (n := D'.numVertices))
    (sumUnivalent D D') fun x => ?_
  obtain ⟨x, rfl⟩ := (_root_.Jacobi.Diagram.sumEquiv _ _ _ _).surjective x
  refine (congrArg (D.stack D').mate (halfEdgeEquiv_sumEquiv x)).trans ?_
  refine (D.mate_stack D' x).trans ((halfEdgeEquiv_sumEquiv _).symm.trans ?_)
  refine congrArg _ (Eq.symm ?_)
  rcases x with x | x
  exacts [_root_.Jacobi.Diagram.sum_pair_inl (graph D) (graph D') x,
    _root_.Jacobi.Diagram.sum_pair_inr (graph D) (graph D') x]

/-- The diagram without vertices is the official one. -/
theorem openEquiv_one [Invertible (2 : R)] : openEquiv R 1 = 1 := by
  have hL : IsEmpty (Univalent (Canon.FiniteType.JacobiDiagram.bare 0 Unit)) :=
    inferInstanceAs (IsEmpty ((Σ _ : (Skeleton.circles 0).Component, Fin 0) ⊕ Fin 0))
  refine (openEquiv_mk R Canon.FiniteType.JacobiSpace.hasNoClosedComponent_bare).trans ?_
  refine TangleSpace.of_iso (iso_of_pair (Equiv.equivOfIsEmpty Empty (Fin 0))
    (Equiv.equivOfIsEmpty Empty (Univalent _)) ?_)
  rintro (⟨v, _⟩ | a)
  exacts [v.elim, a.elim]

/-- The disjoint union is the official product. -/
theorem openEquiv_mul [Invertible (2 : R)] (a b : OpenJacobiSpace R Unit) :
    openEquiv R (a * b) = openEquiv R a * openEquiv R b := by
  refine LinearMap.congr_fun₂
    (f := Canon.FiniteType.JacobiSpace.stackProduct.compr₂ (openEquiv R).toLinearMap)
    (g := (LinearMap.mul R (OpenSpace R)).compl₁₂ (openEquiv R).toLinearMap
      (openEquiv R).toLinearMap)
    (JacobiModule.linearMap_ext fun D h => JacobiModule.linearMap_ext fun D' h' => ?_) a b
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
    LinearEquiv.coe_coe]
  rw [Canon.FiniteType.JacobiSpace.stackProduct_mk, openEquiv_mk, openEquiv_mk, openEquiv_mk,
    OpenSpace.of_mul_of]
  exact TangleSpace.of_iso (iso_openTangle_stack h h')

/-- **The two algebras of open Jacobi diagrams are isomorphic.** -/
def openAlgEquiv [Invertible (2 : R)] : OpenJacobiSpace R Unit ≃ₐ[R] OpenSpace R :=
  .ofLinearEquiv (openEquiv R) (openEquiv_one R) (openEquiv_mul R)

/-- The wheels are the official ones. -/
theorem openEquiv_wheel (n : ℕ) :
    openEquiv R (JacobiModule.mk (Canon.FiniteType.JacobiDiagram.wheel n)
      (Canon.FiniteType.JacobiDiagram.hasNoClosedComponent_wheel n)) = _root_.Jacobi.wheel R n := by
  rw [openEquiv_mk, _root_.Jacobi.wheel]
  refine TangleSpace.of_iso (iso_of_pair (.refl _) (Equiv.emptySum _ _).symm ?_)
  rintro (⟨v, i⟩ | a)
  · fin_cases i <;> rfl
  · rfl

/-- Every official open diagram is one of the proofs. -/
theorem exists_openTangle (T : TangleDiagram Unit) :
    ∃ (D : Canon.FiniteType.JacobiDiagram (Skeleton.circles 0) Unit) (h : D.HasNoClosedComponent),
      TangleDiagram.Iso (fun _ => SiteKind.asterisk) (openTangle D h) T := by
  obtain ⟨D, φ₀, g₀, hD⟩ :=
    exists_isListing (T.embedSites (isPartialInv legSite.symm)).toSupport 0
  let φ : Fin D.numVertices ≃ T.V := φ₀
  let g : Univalent D ≃ T.L := g₀
  have hpair (x) : T.graph.pair (halfEdgeEquiv φ g x) = halfEdgeEquiv φ g ((graph D).pair x) :=
    (congrArg T.graph.pair (TangleDiagram.turnMap_zero φ g x).symm).trans
      ((hD.pair x).trans (TangleDiagram.turnMap_zero φ g _))
  have hT : T.graph = (graph D).map (halfEdgeEquiv φ g) := by
    ext y
    obtain ⟨x, rfl⟩ := (halfEdgeEquiv φ g).surjective y
    rw [hpair, Jacobi.Diagram.map_pair_apply]
  have h : D.HasNoClosedComponent := isBoundaryConnected_listed.1
    ((Jacobi.Diagram.forall_exists_linked_map_iff (graph D) φ g).1 (hT ▸ T.linked_leg))
  exact ⟨D, h, iso_of_pair φ g hpair⟩

/-- The degree of an open diagram is the official one. -/
theorem degree_openTangle (h : D.HasNoClosedComponent) : (openTangle D h).degree = D.degree := by
  change (Fintype.card (Fin D.numVertices) + Fintype.card (Univalent D)) / 2 = _
  simp [Canon.FiniteType.JacobiDiagram.degree]

/-- The open diagrams of the proofs. -/
abbrev IsOpen (D : Canon.FiniteType.JacobiDiagram (Skeleton.circles 0) Unit) : Prop :=
  D.HasNoClosedComponent

/-- **The isomorphism respects the degrees.** -/
theorem map_degreePart_openAlgEquiv [Invertible (2 : R)] (n : ℕ) :
    (JacobiModule.degreePart R IsOpen n).map (openAlgEquiv R).toLinearMap =
      TangleSpace.degreePart R (fun _ : Unit => SiteKind.asterisk) n := by
  rw [JacobiModule.degreePart, Submodule.map_span, TangleSpace.degreePart]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨D, h, rfl, rfl⟩, rfl⟩
    exact ⟨openTangle D h, degree_openTangle h, openEquiv_mk R h⟩
  · rintro ⟨T, rfl, rfl⟩
    obtain ⟨D, h, hT⟩ := exists_openTangle T
    have hn := (degree_openTangle h).symm.trans (TangleDiagram.degree_eq_of_iso hT).symm
    exact ⟨_, ⟨D, h, hn, rfl⟩, (openEquiv_mk R h).trans (TangleSpace.of_iso hT).symm⟩

end Published3.Links.Jacobi
