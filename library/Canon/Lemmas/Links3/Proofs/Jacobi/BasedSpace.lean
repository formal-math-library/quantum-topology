import Canon.Lemmas.Links3.Proofs.Jacobi.Moves
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Invariance

/-!
# The modules of Jacobi diagrams of the proofs and the official space

The proofs about finite type invariants have the module `Canon.FiniteType.JacobiModule R P` of the
Jacobi diagrams with the property `P` on a skeleton, with coloured legs. If `P` holds for all
diagrams, then it is the official space `Jacobi.BasedSpace`, diagram by diagram.

## Main definitions

* `Published3.Links.Jacobi.basedEquiv`: the isomorphism.
-/

noncomputable section

open Canon.FiniteType (Skeleton JacobiModule)
open SharedLemmasB.JacobiReading (Same RespectsAS basedIso_iff)
open SharedLemmasB.JacobiReading.IsAlternating (ihxPerm)
open Jacobi (ListedDiagram BasedSpace)
open Jacobi.TangleDiagram (turnMap)

namespace Published3.Links.Jacobi

variable (R : Type*) [CommRing R] {X : Skeleton} {C : Type}

/-- The class of a diagram with numbered vertices in the official space. -/
abbrev officialClass (D : Canon.FiniteType.JacobiDiagram X C) :
    BasedSpace R (Sum.isLeft : X.Component → Bool) C :=
  BasedSpace.of R _ C (listed D)

/-- The official classes respect the identification of diagrams and the relation AS. -/
theorem respectsAS_of : RespectsAS (X := skeleton X) (Y := C) (BasedSpace.of R Sum.isLeft C) where
  iso _ _ h := BasedSpace.of_iso h
  swap E v _ _ hij := BasedSpace.of_swapSlots E v hij

variable {R}

/-- A diagram with numbered vertices has the official class of each diagram that it numbers. -/
theorem IsListing.of_eq {D : Canon.FiniteType.JacobiDiagram X C} {E : ListedDiagram (Place X C)}
    {φ : Fin D.numVertices ≃ E.V} {g : Univalent D ≃ E.L} {r : Fin D.numVertices → Fin 3}
    (h : IsListing D E φ g r) : officialClass R D = BasedSpace.of R _ C E :=
  ((respectsAS_of R).eq_of_same h.same).symm

section Cycle

variable {D : Canon.FiniteType.JacobiDiagram X C} {E : ListedDiagram (Place X C)}
  {φ : Fin D.numVertices ≃ E.V} {g : Univalent D ≃ E.L} {r : Fin D.numVertices → Fin 3}

/-- The cyclic permutation of three half-edges next to an edge is the same on both sides, if the
edge goes from the first half-edge of a vertex to the first of the other. -/
theorem IsListing.turnMap_ihxCycle {u w : Fin D.numVertices} {i j : Fin 3} (hu : r u = -i)
    (hw : r w = -j) (x : D.Ends) : turnMap φ g r (D.ihxCycle u i w j x) =
      ihxPerm (L := E.L) (φ u) (φ w) (turnMap φ g r x) := by
  have hinj : Function.Injective (turnMap φ g r) := (turnEquiv φ g r).injective
  have hu' (k : Fin 3) : turnMap φ g r (.inl (u, i + k)) = .inl (φ u, k) := by simp [turnMap, hu]
  have hw' (k : Fin 3) : turnMap φ g r (.inl (w, j + k)) = .inl (φ w, k) := by simp [turnMap, hw]
  refine (hinj.swap_apply _ _ _).symm.trans ?_
  rw [hu', hu']
  refine congrArg _ ((hinj.swap_apply _ _ _).symm.trans ?_)
  rw [hu', hw']

/-- The square of a permutation permutes twice. -/
theorem conj_mul_self (E : ListedDiagram (Place X C)) (τ : Equiv.Perm (Jacobi.HalfEdge E.V E.L)) :
    E.conj (τ * τ) = (E.conj τ).conj τ :=
  congrArg (SharedLemmasB.JacobiReading.withGraph (X := skeleton X) E)
    (Jacobi.Diagram.conj_mul _ _ E.graph)

/-- The relation IHX of the proofs holds for the official classes. -/
theorem IsListing.ihx (h : IsListing D E φ g r) {u w : Fin D.numVertices} {i j : Fin 3}
    (hu : r u = -i) (hw : r w = -j) (huw : u ≠ w) (he : D.mate (.inl (u, i)) = .inl (w, j)) :
    officialClass R D + officialClass R (D.rewire (D.ihxCycle u i w j)) +
      officialClass R (D.rewire (D.ihxCycle u i w j * D.ihxCycle u i w j)) = 0 := by
  have h₁ := (h.rewire (turnMap_ihxCycle hu hw)).of_eq (R := R)
  have h₂ := (h.rewire (σ := D.ihxCycle u i w j * D.ihxCycle u i w j)
    (τ := ihxPerm (φ u) (φ w) * ihxPerm (φ u) (φ w)) fun x => (turnMap_ihxCycle hu hw _).trans
      (congrArg _ (turnMap_ihxCycle hu hw x))).of_eq (R := R)
  have hp : E.graph.pair (.inl (φ u, 0)) = .inl (φ w, 0) := by
    have := (h.pair (.inl (u, i))).trans (congrArg _ he)
    simpa [turnMap, hu, hw] using this
  have h₃ := (respectsAS_of R).ihx E (φ.injective.ne huw) hp
  rw [h₁, h₂, h.of_eq, conj_mul_self, h₃.1, h₃.2,
    BasedSpace.of_ihx (k := R) (closed := Sum.isLeft) E (φ.injective.ne huw) hp]
  abel

end Cycle

/-- Two neighbouring points of the skeleton follow each other in the list of their component. -/
theorem exists_placed_eq (D : Canon.FiniteType.JacobiDiagram X C) {x : X.Component} {i : ℕ}
    (hi : i + 1 < D.numPoints x) : ∃ l₁ l₂, placed D (.inl x) =
      l₁ ++ .inl ⟨x, ⟨i, by omega⟩⟩ :: .inl ⟨x, ⟨i + 1, hi⟩⟩ :: l₂ := by
  have h (L : List (Univalent D)) (hL : i + 1 < L.length) :
      L = L.take i ++ L[i] :: L[i + 1] :: L.drop (i + 2) := by
    rw [← List.drop_eq_getElem_cons, ← List.drop_eq_getElem_cons, List.take_append_drop]
  have hl : (placed D (.inl x)).length = D.numPoints x := by simp [placed]
  refine ⟨(placed D (.inl x)).take i, (placed D (.inl x)).drop (i + 2),
    (h (placed D (.inl x)) (by omega)).trans ?_⟩
  simp [placed]

/-- The relation STU of the proofs holds for the official classes. -/
theorem officialClass_mergePoints (D : Canon.FiniteType.JacobiDiagram X C) {x : X.Component} {i : ℕ}
    (hi : i + 1 < D.numPoints x) : officialClass R (D.mergePoints x i hi) =
      officialClass R D - officialClass R (D.swapPoints x i hi) := by
  have h := IsListing.self D
  have hne : (.inl ⟨x, ⟨i, by omega⟩⟩ : Univalent D) ≠ .inl ⟨x, ⟨i + 1, hi⟩⟩ := by simp
  obtain ⟨φ, g, r, h₁⟩ := h.mergePoints hi rfl rfl hne
  obtain ⟨l₁, l₂, hl⟩ := exists_placed_eq D hi
  rw [h₁.of_eq, (h.swapPoints hi rfl rfl).of_eq]
  exact BasedSpace.of_stu (listed D) hne hl

variable (R)

/-- The official classes of diagrams with numbered vertices respect the relations. -/
theorem linearCombination_officialClass {s : Canon.FiniteType.JacobiDiagram X C →₀ R}
    (hs : s ∈ Canon.FiniteType.jacobiRelations R) :
    Finsupp.linearCombination R (officialClass R) s = 0 := by
  rcases hs with ((⟨D, D', ⟨e⟩, rfl⟩ | ⟨D, w, rfl⟩) | ⟨D, u, i, w, j, huw, h, rfl⟩) |
    ⟨D, x, i, hi, rfl⟩
  · obtain ⟨φ, g, r, h⟩ := exists_same_of_iso e
    have := (respectsAS_of R).eq_of_same h
    simp [officialClass, this]
  · have h : officialClass R (D.flipVertex w) = -officialClass R D :=
      ((IsListing.self D).rewire_swap (.inl (w, 1)) (.inl (w, 2))).of_eq.trans
        (BasedSpace.of_swapSlots (listed D) w (i := 1) (j := 2) (by decide))
    simp [h]
  · simp only [map_add, Finsupp.linearCombination_single, one_smul]
    exact (IsListing.turn D fun v => if v = u then -i else -j).ihx (if_pos rfl)
      (if_neg huw.symm) huw h
  · simp [officialClass_mergePoints]

/-- The class of a diagram with the property `P` goes to its class in the official space. -/
def toBased (P : Canon.FiniteType.JacobiDiagram X C → Prop) :
    JacobiModule R P →ₗ[R] BasedSpace R (Sum.isLeft : X.Component → Bool) C :=
  JacobiModule.lift (fun D => officialClass R D.1) fun s hs => by
    rw [← linearCombination_officialClass R hs, Finsupp.linearCombination_mapDomain]
    rfl

@[simp]
theorem toBased_mk {P : Canon.FiniteType.JacobiDiagram X C → Prop}
    (D : Canon.FiniteType.JacobiDiagram X C) (h : P D) :
    toBased R P (JacobiModule.mk D h) = officialClass R D :=
  JacobiModule.lift_mk _ _ D h

/-- The module of the proofs spanned by all diagrams. -/
abbrev FullModule (X : Skeleton) (C : Type) : Type _ :=
  JacobiModule R fun _ : Canon.FiniteType.JacobiDiagram X C => True

/-- The class of a numbering of a diagram. -/
def numberedClass (E : ListedDiagram (Place X C)) : FullModule R X C :=
  JacobiModule.mk (exists_isListing E 0).choose trivial

variable {R}

/-- All numberings of a diagram have the same class. -/
theorem numberedClass_eq {D : Canon.FiniteType.JacobiDiagram X C} {E : ListedDiagram (Place X C)}
    {φ : Fin D.numVertices ≃ E.V} {g : Univalent D ≃ E.L} {r : Fin D.numVertices → Fin 3}
    (h : Same (X := skeleton X) (listed D) E φ g r) :
    numberedClass R E = JacobiModule.mk D trivial := by
  obtain ⟨φ', g', h'⟩ := (exists_isListing E 0).choose_spec
  obtain ⟨e⟩ := nonempty_iso_of_same (same_trans h'.same (same_symm h))
  exact JacobiModule.mk_eq_of_iso trivial trivial e

/-- The classes of the numberings respect the identification of diagrams and the relation AS. -/
theorem respectsAS_numberedClass :
    RespectsAS (X := skeleton X) (Y := C) (numberedClass R (X := X) (C := C)) where
  iso E E' h := by
    obtain ⟨φ, g, h⟩ := basedIso_iff.1 h
    obtain ⟨D, φ', g', h'⟩ := exists_isListing E 0
    rw [numberedClass_eq h'.same, numberedClass_eq (same_trans h'.same h)]
  swap E v i j hij := by
    obtain ⟨r, hr⟩ : ∃ r : Fin 3, 1 + r = i ∧ 2 + r = j ∨ 1 + r = j ∧ 2 + r = i := by
      revert i j
      decide
    obtain ⟨D, φ, g, h⟩ := exists_isListing E fun _ => r
    have h₁ : numberedClass R (E.swapSlots v i j) =
        JacobiModule.mk (D.flipVertex (φ.symm v)) trivial := by
      refine Eq.trans ?_ (numberedClass_eq
        (h.rewire_swap (.inl (φ.symm v, 1)) (.inl (φ.symm v, 2))).same)
      have hv (k : Fin 3) : turnMap φ g (fun _ => r) (.inl (φ.symm v, k)) = .inl (v, k + r) := by
        simp [turnMap]
      rw [hv, hv]
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hr
      · rfl
      · rw [Equiv.swap_comm]
    rw [h₁, numberedClass_eq h.same, eq_neg_iff_add_eq_zero, add_comm]
    exact JacobiModule.mk_add_mk_flipVertex _ trivial trivial

/-- The classes of the numberings respect the relation IHX. -/
theorem numberedClass_ihx (E : ListedDiagram (Place X C)) {v w : E.V} (hvw : v ≠ w)
    (hE : E.graph.pair (.inl (v, 0)) = .inl (w, 0)) :
    numberedClass R E = numberedClass R (E.ihxH v w) - numberedClass R (E.ihxX v w) := by
  obtain ⟨D, φ, g, h⟩ := exists_isListing E 0
  obtain ⟨u, rfl⟩ := φ.surjective v
  obtain ⟨u', rfl⟩ := φ.surjective w
  have h₀ := respectsAS_numberedClass.ihx (M := FullModule R X C) E hvw hE
  have he : D.mate (.inl (u, 0)) = .inl (u', 0) :=
    (turnEquiv φ g fun _ => 0).injective ((h.pair (.inl (u, 0))).symm.trans hE)
  have h₁ := JacobiModule.mk_add_mk_ihxCycle (R := R) (P := fun _ => True)
    (fun h => hvw (congrArg φ h)) he trivial trivial trivial
  have hσ := IsListing.turnMap_ihxCycle (φ := φ) (g := g) (r := fun _ => 0) (u := u) (w := u')
    (i := 0) (j := 0) neg_zero.symm neg_zero.symm
  have h₂ := numberedClass_eq (R := R) (h.rewire hσ).same
  have h₃ := numberedClass_eq (R := R) (h.rewire (σ := D.ihxCycle u 0 u' 0 * D.ihxCycle u 0 u' 0)
    (τ := ihxPerm (φ u) (φ u') * ihxPerm (φ u) (φ u')) fun x =>
      (hσ _).trans (congrArg _ (hσ x))).same
  rw [← h₂, ← h₃, ← numberedClass_eq h.same, conj_mul_self, h₀.1, h₀.2] at h₁
  rw [← sub_eq_zero, ← h₁]
  abel

/-- The classes of the numberings respect the relation STU. -/
theorem numberedClass_stu (E : ListedDiagram (Place X C)) {x : X.Component} {l₁ l₂ : List E.L}
    {p q : E.L} (hpq : p ≠ q) (hl : E.legs (.inl x) = l₁ ++ p :: q :: l₂) :
    numberedClass R (E.fuse p q hpq) =
      numberedClass R E - numberedClass R (E.permLegs (Equiv.swap p q)) := by
  obtain ⟨D, φ, g, h⟩ := exists_isListing E 0
  have hL := hl.symm.trans (h.onSkeleton x)
  have hlen := congrArg List.length hL
  simp only [List.length_append, List.length_cons, List.length_map, placed, List.length_finRange]
    at hlen
  have hi : l₁.length + 1 < D.numPoints x := by omega
  have hp : g (.inl ⟨x, ⟨l₁.length, by omega⟩⟩) = p := by
    have := congrArg (·[l₁.length]?) hL
    simpa [placed, show l₁.length < D.numPoints x by omega] using this.symm
  have hq : g (.inl ⟨x, ⟨l₁.length + 1, hi⟩⟩) = q := by
    have := congrArg (·[l₁.length + 1]?) hL
    simpa [placed, hi] using this.symm
  obtain ⟨φ', g', r', h₁⟩ := h.mergePoints hi hp hq hpq
  rw [numberedClass_eq h₁.same, numberedClass_eq h.same,
    numberedClass_eq (h.swapPoints hi hp hq).same, ← sub_eq_zero, sub_sub_eq_add_sub,
    add_sub_right_comm]
  rw [JacobiModule.mk, JacobiModule.mk, JacobiModule.mk, ← map_sub, ← map_add]
  refine JacobiModule.ofCombination_eq_zero (Or.inr ⟨D, x, _, hi, ?_⟩)
  simp [Finsupp.mapDomain_add, Finsupp.mapDomain_sub, Finsupp.mapDomain_single]

variable (R X C)

/-- A diagram with lists of univalent vertices goes to the class of its numberings. -/
def ofBased : BasedSpace R (Sum.isLeft : X.Component → Bool) C →ₗ[R] FullModule R X C :=
  BasedSpace.lift R Sum.isLeft C (numberedClass R)
    (fun E E' h => respectsAS_numberedClass.iso E E' h)
    (fun E v i j hij => respectsAS_numberedClass.swap E v i j hij)
    (fun E _ _ hvw hE => numberedClass_ihx E hvw hE)
    fun E _ _ _ _ _ hpq hl => numberedClass_stu E hpq hl

/-- The module of the proofs spanned by all Jacobi diagrams on the skeleton `X` with legs coloured
by `C` is the official space of the diagrams based on the skeleton and the colours. -/
def basedEquiv : JacobiModule R (fun _ : Canon.FiniteType.JacobiDiagram X C => True) ≃ₗ[R]
    BasedSpace R (Sum.isLeft : X.Component → Bool) C :=
  LinearEquiv.ofLinearMap (toBased R _) (ofBased R X C)
    (BasedSpace.hom_ext fun E => by
      obtain ⟨D, φ, g, h⟩ := exists_isListing E 0
      rw [LinearMap.comp_apply, LinearMap.id_apply, ofBased, BasedSpace.lift_of,
        numberedClass_eq h.same, toBased_mk, h.of_eq])
    (JacobiModule.linearMap_ext fun D _ => by
      rw [LinearMap.comp_apply, LinearMap.id_apply, toBased_mk, ofBased]
      exact (BasedSpace.lift_of _ _ _ _ _ _).trans (numberedClass_eq (IsListing.self D).same))

variable {R X C}

/-- The isomorphism carries a diagram to the same diagram. -/
@[simp]
theorem basedEquiv_mk (D : Canon.FiniteType.JacobiDiagram X C) :
    basedEquiv R X C (JacobiModule.mk D trivial) = BasedSpace.of R _ C (listed D) :=
  toBased_mk R D trivial

end Published3.Links.Jacobi
