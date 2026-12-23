/-
The spaces of Jacobi diagrams on a skeleton with coloured legs.
-/
import Canon.Lemmas.Jacobi.BasedSpace
import Canon.Lemmas.Links2.Proofs.Jacobi.Relations
import Canon.Lemmas.Links2.Proofs.Jacobi.Stu

/-!
# The spaces of Jacobi diagrams of the proofs are the official ones

The space `Canon.FiniteType.StarredSpace R X C` of the proofs, of the Jacobi diagrams without closed
components on the skeleton `X` with legs coloured by `C`, is the official space `Jacobi.TangleSpace`
for the components of `X` and plain colours. On an empty skeleton the space of the proofs is called
`Canon.FiniteType.OpenJacobiSpace`, without colours `Canon.FiniteType.ClosedJacobiSpace`, so these
are official spaces as well.

## Main statements

* `Published2.Links.Jacobi.tangleSpaceEquiv`: the isomorphism of the two spaces.
* `Published2.Links.Jacobi.tangleSpaceEquiv_mk`: it takes each diagram to the same diagram.
-/

noncomputable section

open Jacobi Jacobi.TangleDiagram Canon.FiniteType Canon.FiniteType.JacobiDiagram

namespace Published2.Links.Jacobi

variable {X : Skeleton} {C : Type}

variable {T : TangleDiagram (X.Component ⊕ C)} {D : JacobiDiagram X C}

/-- Exchanging the partners of two half-edges at trivalent vertices. -/
def Matching.swap (m : Matching T D) (a b : T.V × Fin 3) (h) :
    Matching { T with
      graph := T.graph.conj (Equiv.swap (.inl a) (.inl b))
      linked_leg := h } (D.rewire (Equiv.swap (vertexEnd (m.vertex a.1) a.2)
        (vertexEnd (m.vertex b.1) b.2))) where
  vertex := m.vertex
  leg := m.leg
  mate_apply x := by
    have key : ∀ x, halfEdgeEquiv m.vertex m.leg (Equiv.swap (.inl a) (.inl b) x) =
        Equiv.swap (vertexEnd (m.vertex a.1) a.2) (vertexEnd (m.vertex b.1) b.2)
          (halfEdgeEquiv m.vertex m.leg x) := fun x =>
      ((halfEdgeEquiv m.vertex m.leg).injective.swap_apply (.inl a) (.inl b) x).symm
    obtain ⟨x, rfl⟩ := (Equiv.swap (.inl a) (.inl b) : Equiv.Perm (HalfEdge T.V T.L)).surjective x
    refine (congrArg _ (key x)).trans ((rewire_mate D _ _).trans ?_)
    refine (congrArg _ (m.mate_apply x)).trans ((key _).symm.trans (congrArg _ ?_))
    exact (Diagram.map_pair_apply ..).symm
  point := m.point
  mem_colour := m.mem_colour

variable {T' : TangleDiagram (X.Component ⊕ C)} (R : Type*) [CommRing R] (b : Bool)

/-- The official class of a diagram depends only on the numbered diagram. -/
theorem of_eq (m : Matching T D) (m' : Matching T' D) :
    TangleSpace.of R (kinds X C b) T' = TangleSpace.of R (kinds X C b) T :=
  m.of_eq_of_iso m' (.refl D) R b

open Classical in
/-- The official class of a numbered diagram, zero if it has a closed component. -/
def tangleClass (D : JacobiDiagram X C) : TangleSpace R (kinds X C b) :=
  if h : D.HasNoClosedComponent then TangleSpace.of R _ (toTangle D h) else 0

theorem tangleClass_eq (m : Matching T D) :
    tangleClass R b D = TangleSpace.of R (kinds X C b) T :=
  (dif_pos m.hasNoClosedComponent).trans (of_eq R b m (matchingToTangle D _))

variable {b}

theorem tangleClass_of_not (h : ¬D.HasNoClosedComponent) : tangleClass R b D = 0 :=
  dif_neg h

theorem hasNoClosedComponent_ihxSwap_iff {u w : Fin D.numVertices}
    (h : D.mate (vertexEnd u 0) = vertexEnd w 0) {j : Fin 3} (hj : j ≠ 0) :
    (D.rewire (Equiv.swap (vertexEnd u 2) (vertexEnd w j))).HasNoClosedComponent ↔
      D.HasNoClosedComponent := by
  have key : ∀ (D : JacobiDiagram X C) (u w : Fin D.numVertices),
      D.mate (vertexEnd u 0) = vertexEnd w 0 → D.HasNoClosedComponent →
      (D.rewire (Equiv.swap (vertexEnd u 2) (vertexEnd w j))).HasNoClosedComponent :=
    fun D u w h hD => ((matchingToTangle D hD).swap (u, 2) (w, j)
      ((toTangle D hD).ihxSwap u w j h hj).linked_leg).hasNoClosedComponent
  refine ⟨fun h' => ?_, key D u w h⟩
  have hu : Equiv.swap (vertexEnd u 2) (vertexEnd w j) (vertexEnd u 0) = (vertexEnd u 0 : D.Ends) :=
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hj.symm])
  have hw : Equiv.swap (vertexEnd u 2) (vertexEnd w j) (vertexEnd w 0) = (vertexEnd w 0 : D.Ends) :=
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hj.symm])
  have h₀ := rewire_mate D (Equiv.swap (vertexEnd u 2) (vertexEnd w j)) (vertexEnd u 0)
  rw [h, hu, hw] at h₀
  have := key (D.rewire (Equiv.swap (vertexEnd u 2) (vertexEnd w j))) u w h₀ h'
  exact (congrArg (fun g => (D.rewire g).HasNoClosedComponent)
    (Equiv.swap_mul_self (vertexEnd u 2 : D.Ends) (vertexEnd w j))).mp this

theorem exists_eq_append_cons_cons {α : Type*} {l : List α} {i : ℕ} (h : i + 1 < l.length) :
    ∃ l₁ l₂ a a', l = l₁ ++ a :: a' :: l₂ ∧ l₁.length = i :=
  ⟨l.take i, l.drop (i + 2), l[i], l[i + 1], by simp, by simp; omega⟩

variable (b) in
/-- The diagrams of the proofs as official diagrams. -/
def toTangleSpace : StarredSpace R X C →ₗ[R] TangleSpace R (kinds X C b) :=
  lift R (tangleClass R b)
    (fun D D' e => by
      by_cases h : D.HasNoClosedComponent
      · have h' := e.hasNoClosedComponent_iff.2 h
        rw [tangleClass_eq R b (matchingToTangle D h), tangleClass_eq R b (matchingToTangle D' h'),
          (matchingToTangle D h).of_eq_of_iso (matchingToTangle D' h') e R b]
      · rw [tangleClass_of_not R h, tangleClass_of_not R (mt e.hasNoClosedComponent_iff.1 h)])
    (fun D w => by
      by_cases h : D.HasNoClosedComponent
      · rw [tangleClass_eq R b (matchingToTangle D h), ← TangleSpace.of_swapSlots (toTangle D h) w
          (show (1 : Fin 3) ≠ 2 by decide)]
        exact tangleClass_eq R b ((matchingToTangle D h).swap (w, 1) (w, 2)
          ((toTangle D h).swapSlots w 1 2).linked_leg)
      · rw [tangleClass_of_not R h,
          tangleClass_of_not R (mt (hasNoClosedComponent_flipVertex D w).1 h), neg_zero])
    (fun D u w huw h => by
      by_cases hD : D.HasNoClosedComponent
      · rw [tangleClass_eq R b (matchingToTangle D hD),
          TangleSpace.of_ihx (toTangle D hD) (v := u) (w := w) h huw]
        exact (congrArg₂ (· + ·)
          (tangleClass_eq R b ((matchingToTangle D hD).swap (u, 2) (w, 1) ((toTangle D hD).ihxSwap
            u w 1 h (by decide)).linked_leg))
          (tangleClass_eq R b ((matchingToTangle D hD).swap (u, 2) (w, 2) ((toTangle D hD).ihxSwap
            u w 2 h (by decide)).linked_leg))).symm
      · rw [tangleClass_of_not R hD,
          tangleClass_of_not R (mt (hasNoClosedComponent_ihxSwap_iff h (by decide)).1 hD),
          tangleClass_of_not R (mt (hasNoClosedComponent_ihxSwap_iff h (by decide)).1 hD),
          add_zero])
    (fun D x p hp => by
      by_cases h : D.HasNoClosedComponent
      · obtain ⟨l₁, l₂, a, a', hl, rfl⟩ := exists_eq_append_cons_cons
          (l := (toTangle D h).legs (.inl x)) (i := p) (by simpa [toTangle] using hp)
        have haa' : a ≠ a' := by
          have := (toTangle D h).legs_nodup (.inl x)
          rw [hl] at this
          exact fun e => by simp [e, List.nodup_append] at this
        obtain ⟨m₁⟩ := (matchingToTangle D h).mergePoints hl haa'
        obtain ⟨m₂⟩ := (matchingToTangle D h).swapPoints hl
        rw [tangleClass_eq R b m₁, tangleClass_eq R b m₂, tangleClass_eq R b (matchingToTangle D h)]
        refine TangleSpace.of_stu (toTangle D h) haa' ?_ hl
        rcases x with x | x
        exacts [.inr rfl, .inl rfl]
      · rw [tangleClass_of_not R h,
          tangleClass_of_not R (mt (hasNoClosedComponent_mergePoints D x p hp).1 h),
          tangleClass_of_not R (mt (hasNoClosedComponent_swapPoints D x p hp).1 h), sub_zero])

theorem toTangleSpace_mk (m : Matching T D) (h : D.HasNoClosedComponent) :
    toTangleSpace R b (JacobiModule.mk D h) = TangleSpace.of R (kinds X C b) T :=
  (lift_mk ..).trans (tangleClass_eq R b m)

/-- The class in the space of the proofs of a diagram with lists of legs. -/
def numberedClass (T : TangleDiagram (X.Component ⊕ C)) : StarredSpace R X C :=
  JacobiSpace.cls R (exists_matching T).choose

variable {R}

theorem numberedClass_eq (m : Matching T D) : numberedClass R T = JacobiSpace.cls R D :=
  JacobiSpace.cls_eq_of_iso ((exists_matching T).choose_spec.some.nonempty_iso m (b := false)
    (Iso.refl _ T)).some

theorem numberedClass_of_iso (h : Iso (kinds X C b) T T') :
    numberedClass R T' = numberedClass R T := by
  obtain ⟨D, ⟨m⟩⟩ := exists_matching T
  obtain ⟨D', ⟨m'⟩⟩ := exists_matching T'
  rw [numberedClass_eq m, numberedClass_eq m', JacobiSpace.cls_eq_of_iso (m.nonempty_iso m' h).some]

theorem numberedClass_swapSlots (T : TangleDiagram (X.Component ⊕ C)) (v : T.V) {i j : Fin 3}
    (hij : i ≠ j) : numberedClass R (T.swapSlots v i j) = -numberedClass R T := by
  obtain ⟨D, ⟨m⟩⟩ := exists_matching T
  rw [numberedClass_eq m, ← JacobiSpace.cls_rewire_swap D (m.vertex v) hij]
  exact numberedClass_eq (m.swap (v, i) (v, j) (T.swapSlots v i j).linked_leg)

theorem numberedClass_ihx (T : TangleDiagram (X.Component ⊕ C)) {v w : T.V}
    (h : T.graph.pair (.inl (v, 0)) = .inl (w, 0)) (hvw : v ≠ w) :
    numberedClass R T = numberedClass R (T.ihxSwap v w 1 h (by decide)) +
      numberedClass R (T.ihxSwap v w 2 h (by decide)) := by
  obtain ⟨D, ⟨m⟩⟩ := exists_matching T
  have hD : D.mate (vertexEnd (m.vertex v) 0) = vertexEnd (m.vertex w) 0 := by
    have := m.mate_apply (.inl (v, 0))
    rwa [h] at this
  have hvw' := m.vertex.injective.ne hvw
  have key := JacobiSpace.cls_ihx (R := R) D hvw' hD
  have h' := ihx_terms (F := JacobiSpace.cls R) (fun _ _ e => JacobiSpace.cls_eq_of_iso e)
    JacobiSpace.cls_flipVertex D hvw' hD
  rw [h'.1, h'.2] at key
  have e {j} (hj : j ≠ 0) : numberedClass R (T.ihxSwap v w j h hj) = JacobiSpace.cls R
      (D.rewire (Equiv.swap (vertexEnd (m.vertex v) 2) (vertexEnd (m.vertex w) j))) :=
    numberedClass_eq (m.swap (v, 2) (w, j) (T.ihxSwap v w j h hj).linked_leg)
  rw [numberedClass_eq m, e, e, ← sub_eq_zero, ← key]
  abel

theorem numberedClass_fuse (T : TangleDiagram (X.Component ⊕ C)) {x : X.Component}
    {l₁ l₂ : List T.L} {p q : T.L} (hpq : p ≠ q) (hl : T.legs (.inl x) = l₁ ++ p :: q :: l₂) :
    numberedClass R (T.fuse p q hpq) =
      numberedClass R T - numberedClass R (T.permLegs (Equiv.swap p q)) := by
  obtain ⟨D, ⟨m⟩⟩ := exists_matching T
  obtain ⟨m₁⟩ := m.mergePoints hl hpq
  obtain ⟨m₂⟩ := m.swapPoints hl
  rw [numberedClass_eq m, numberedClass_eq m₁, numberedClass_eq m₂]
  exact JacobiSpace.cls_stu D x _ _

variable (R)

/-- The official diagrams as diagrams of the proofs. -/
def ofTangleSpace : TangleSpace R (kinds X C false) →ₗ[R] StarredSpace R X C :=
  TangleSpace.lift (numberedClass R) (fun _ _ h => numberedClass_of_iso h)
    (fun T v _ _ hij => numberedClass_swapSlots T v hij)
    (fun T _ _ h hvw => numberedClass_ihx T h hvw)
    (fun T s _ _ _ _ hpq hs hl => by
      rcases s with x | c
      · exact numberedClass_fuse T hpq hl
      · rcases hs with hs | hs <;> cases hs)
    fun T s l hs _ => by
      rcases s with (x | x) | c <;> cases hs

theorem ofTangleSpace_of (m : Matching T D) :
    ofTangleSpace R (TangleSpace.of R (kinds X C false) T) =
      JacobiModule.mk D m.hasNoClosedComponent :=
  (TangleSpace.lift_of ..).trans ((numberedClass_eq m).trans (JacobiSpace.cls_of _))

/-- The space of the diagrams on a skeleton with coloured legs. -/
def tangleSpaceEquiv (R : Type*) [CommRing R] (X : Skeleton) (C : Type) : StarredSpace R X C ≃ₗ[R]
    TangleSpace R (BasedSpace.basedKinds (X := X.Component) Sum.isLeft C) :=
  .ofLinearMap (toTangleSpace R false) (ofTangleSpace R)
    (TangleSpace.hom_ext fun T => by
      obtain ⟨D, ⟨m⟩⟩ := exists_matching T
      exact (congrArg _ (ofTangleSpace_of R m)).trans (toTangleSpace_mk R m _))
    (JacobiModule.linearMap_ext fun D h => by
      exact (congrArg _ (toTangleSpace_mk R (matchingToTangle D h) h)).trans
        (ofTangleSpace_of R (matchingToTangle D h)))

/-- Each diagram goes to itself. -/
theorem tangleSpaceEquiv_mk (m : Matching T D) (h : D.HasNoClosedComponent) :
    tangleSpaceEquiv R X C (JacobiModule.mk D h) = TangleSpace.of R _ T :=
  toTangleSpace_mk R m h

theorem tangleSpaceEquiv_symm_of (m : Matching T D) :
    (tangleSpaceEquiv R X C).symm (TangleSpace.of R _ T) =
      JacobiModule.mk D m.hasNoClosedComponent :=
  ofTangleSpace_of R m

end Published2.Links.Jacobi
