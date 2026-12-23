/-
The STU relation for a series in the edges of a diagram.
-/
import Canon.Lemmas.Jacobi.EdgeSubstitution.SeriesRelations
import Canon.Lemmas.Jacobi.Forest.Components

/-!
# The STU relation for a series in the edges of a diagram

When two legs are merged at a new trivalent vertex, their components become one, and its degree is
the sum of the two.  So the cuts of the diagram are good for the new one.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram Diagram

namespace Diagram

variable {V L : Type*}

/-- A half-edge of a graph when two legs are merged. -/
abbrev fuseHalf [DecidableEq L] {p q : L} (hpq : p ≠ q) (x : HalfEdge V L) :
    HalfEdge (Option V) {l : L // l ≠ q} :=
  fuseEquiv p q hpq (Sum.inl x)

theorem fuseHalf_injective [DecidableEq L] {p q : L} (hpq : p ≠ q) :
    Function.Injective (fuseHalf (V := V) hpq) :=
  (Equiv.injective _).comp Sum.inl_injective

end Diagram

variable {S : Type} {n : ℕ}

/-- The legs of a cut diagram without one old leg. -/
def fuseLegs {L : Type} (q : L) (n : ℕ) :
    {x : L ⊕ Fin n × Fin 2 // x ≠ Sum.inl q} ≃ {l : L // l ≠ q} ⊕ Fin n × Fin 2 :=
  Equiv.subtypeSum.trans (Equiv.sumCongr
    (Equiv.subtypeEquivRight fun _ => Sum.inl_injective.ne_iff)
    (Equiv.subtypeUnivEquiv fun _ => Sum.inr_ne_inl))

/-- The legs of a cut diagram with one old leg removed. -/
theorem map_fuseLegs {L : Type} [DecidableEq L] (q : L) (n : ℕ) (m : List L) :
    ((m.map (Sum.inl : L → L ⊕ Fin n × Fin 2)).filterMap fun x =>
        if h : x ≠ Sum.inl q then some (⟨x, h⟩ : {x // x ≠ Sum.inl q}) else none).map
          (fuseLegs q n) =
      (m.filterMap fun l =>
        if h : l ≠ q then some (⟨l, h⟩ : {l // l ≠ q}) else none).map Sum.inl := by
  induction m with
  | nil => rfl
  | cons l m ih =>
    by_cases h : l = q
    · subst h
      simpa using ih
    · have h' : (Sum.inl l : L ⊕ Fin n × Fin 2) ≠ Sum.inl q := Sum.inl_injective.ne h
      rw [List.map_cons, List.filterMap_cons, List.filterMap_cons, dif_pos h, dif_pos h',
        List.map_cons, List.map_cons, ih]
      rfl

/-- Legs are merged before or after the cuts. -/
theorem iso_fuse_cutDiagram {κ : S → SiteKind} {t : SiteKind} (D : TangleDiagram S)
    (c : Fin n → HalfEdge D.V D.L) {l : List (Fin n)} (hl : l.Nodup) {p q : D.L} (hpq : p ≠ q) :
    TangleDiagram.Iso (cutKinds κ n t)
      ((D.cutDiagram c hl).fuse (Sum.inl p) (Sum.inl q) (Sum.inl_injective.ne hpq))
      ((D.fuse p q hpq).cutDiagram (fuseHalf hpq ∘ c) hl) := by
  have hJ : ∀ x : HalfEdge D.V (D.L ⊕ Fin n × Fin 2),
      halfEdgeEquiv (Equiv.refl _) (fuseLegs q n)
        (fuseEquiv (Sum.inl p) (Sum.inl q) (Sum.inl_injective.ne hpq) (Sum.inl x)) =
      cutMap (fuseHalf hpq) id x := by
    rintro (⟨v, i⟩ | l | y)
    · rfl
    · refine Eq.trans ?_ (cutMap_old (fuseHalf hpq) id (Sum.inr l)).symm
      by_cases hq : l = q
      · subst hq
        rw [fuseEquiv_inl_inr_right, fuseHalf, fuseEquiv_inl_inr_right]
        rfl
      · by_cases hp : l = p
        · subst hp
          rw [fuseEquiv_inl_inr_left, fuseHalf, fuseEquiv_inl_inr_left]
          rfl
        · rw [fuseEquiv_inl_inr_of_ne _ _ _ (Sum.inl_injective.ne hq) (Sum.inl_injective.ne hp),
            fuseHalf, fuseEquiv_inl_inr_of_ne _ _ _ hq hp]
          rfl
    · rw [fuseEquiv_inl_inr_of_ne _ _ _ Sum.inr_ne_inl Sum.inr_ne_inl]
      rfl
  refine Iso.of_fuse (D := D.cutDiagram c hl) _ (Equiv.refl _) (fuseLegs q n) (fun x => ?_) ?_ ?_
  · refine (congrArg _ (hJ x)).trans (Eq.trans ?_ (hJ _).symm)
    have h := D.graph.cut_pair_cutMap c (fuseHalf_injective hpq) (ι := id) (r := some)
      (fun _ _ => Option.some_inj.trans eq_comm) (fuse_pair_emb D hpq) (C := fuseHalf hpq ∘ c)
      (fun _ => rfl) (fun _ h => by cases h) l x
    rwa [List.filterMap_some] at h
  · have h0 : ∀ y, fuseHalf (V := D.V) hpq y ≠ Sum.inl (none, 0) := fun y e => by
      rw [← fuseEquiv_inr_zero p q hpq] at e
      exact Sum.inl_ne_inr ((fuseEquiv p q hpq).injective e)
    have h1 : ∀ y, fuseHalf (V := D.V) hpq y ≠ Sum.inr ⟨p, hpq⟩ := fun y e => by
      rw [← fuseEquiv_inr_one p q hpq] at e
      exact Sum.inl_ne_inr ((fuseEquiv p q hpq).injective e)
    have e := (D.fuse p q hpq).graph.cut_pair_of_ne (fuseHalf hpq ∘ c) (l := l)
      (x := Sum.inl (none, 0)) (fun i _ => h0 _) (fun i _ => by
        rw [fuse_pair_none_zero]
        exact h1 _)
    rw [fuse_pair_none_zero] at e
    exact e
  · rintro (s | i)
    · exact SiteKind.SameLegs.of_eq _ (map_fuseLegs q n (D.legs s)).symm
    · exact SiteKind.SameLegs.of_eq _ rfl

variable {k : Type*} [Field k] [CharZero k] {κ : S → SiteKind} {D : TangleDiagram S}

/-- The `STU` relation for what is glued at the cuts. -/
theorem cutValue_stu (c : Fin n → HalfEdge D.V D.L) {l : List (Fin n)} (hl : l.Nodup)
    (z : TangleSpace k (colourKinds n)) {s : S} {l₁ l₂ : List D.L} {p q : D.L} (hpq : p ≠ q)
    (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle) (h : D.legs s = l₁ ++ p :: q :: l₂) :
    cutValue k κ (D.fuse p q hpq) (fuseHalf hpq ∘ c) hl z =
      cutValue k κ D c hl z - cutValue k κ (D.permLegs (Equiv.swap p q)) c hl z := by
  have e := of_stu (k := k) (κ := cutKinds κ n SiteKind.asterisk) (D.cutDiagram c hl)
    (p := Sum.inl p) (q := Sum.inl q) (Sum.inl_injective.ne hpq) (s := Sum.inl s) hs
    (l₁ := l₁.map Sum.inl) (l₂ := l₂.map Sum.inl) (by
      change (D.legs s).map Sum.inl = _
      rw [h, List.map_append]
      rfl)
  have e' : of k (cutKinds κ n SiteKind.asterisk)
      ((D.permLegs (Equiv.swap p q)).cutDiagram c hl) = of k (cutKinds κ n SiteKind.asterisk)
        ((D.cutDiagram c hl).permLegs (Equiv.swap (Sum.inl p) (Sum.inl q))) := by
    refine of_iso ⟨Equiv.refl _, Equiv.refl _, Diagram.eq_map_sumCongr_refl _, ?_⟩
    rintro (t | i)
    · refine SiteKind.SameLegs.of_eq _ ?_
      have e : ∀ m : List D.L, ((m.map (Equiv.swap p q)).map Sum.inl : List (D.L ⊕ Fin n × Fin 2)) =
          ((m.map Sum.inl).map (Equiv.swap (Sum.inl p) (Sum.inl q))).map (Equiv.refl _) := by
        intro m
        rw [List.map_map, List.map_map, List.map_map]
        exact List.map_congr_left fun x _ => (Sum.inl_injective.swap_apply p q x).symm
      exact e (D.legs t)
    · refine SiteKind.SameLegs.of_eq _ ?_
      have e : ([Sum.inr (i, 0), Sum.inr (i, 1)] : List (D.L ⊕ Fin n × Fin 2)) =
          ([Sum.inr (i, 0), Sum.inr (i, 1)].map (Equiv.swap (Sum.inl p) (Sum.inl q))).map
            (Equiv.refl _) := by
        simp [Equiv.swap_apply_of_ne_of_ne]
      exact e
  refine (congrArg (fun x => cutPairing k κ x z) ((of_iso (iso_fuse_cutDiagram D c hl hpq)).trans
    e)).trans ((LinearMap.map_sub₂ _ _ _ _).trans (congrArg₂ _ rfl ?_))
  exact congrArg (fun x => cutPairing k κ x z) e'.symm

/-- The vertices of the diagram with two legs merged take the places of those of the diagram. -/
theorem fuseVertex_bijective (D : TangleDiagram S) (q : D.L) :
    Function.Bijective (D.fuseVertex q) := by
  classical
  have hinl : ∀ v, D.fuseVertex q (Sum.inl v) = Sum.inl (some v) := fun _ => rfl
  constructor
  · rintro (v | l) (w | m) h
    · exact congrArg Sum.inl (Option.some_injective _ (Sum.inl_injective h))
    · by_cases hm : m = q
      · subst hm
        rw [fuseVertex_inr_self, hinl] at h
        exact absurd (Sum.inl_injective h) (by simp)
      · rw [fuseVertex_inr_of_ne D hm, hinl] at h
        exact absurd h Sum.inl_ne_inr
    · by_cases hl : l = q
      · subst hl
        rw [fuseVertex_inr_self, hinl] at h
        exact absurd (Sum.inl_injective h) (by simp)
      · rw [fuseVertex_inr_of_ne D hl, hinl] at h
        exact absurd h Sum.inr_ne_inl
    · by_cases hl : l = q <;> by_cases hm : m = q
      · rw [hl, hm]
      · subst hl
        rw [fuseVertex_inr_self, fuseVertex_inr_of_ne D hm] at h
        exact absurd h Sum.inl_ne_inr
      · subst hm
        rw [fuseVertex_inr_self, fuseVertex_inr_of_ne D hl] at h
        exact absurd h Sum.inr_ne_inl
      · rw [fuseVertex_inr_of_ne D hl, fuseVertex_inr_of_ne D hm] at h
        exact congrArg Sum.inr (congrArg Subtype.val (Sum.inr_injective h))
  · rintro ((_ | v) | ⟨l, hl⟩)
    · exact ⟨Sum.inr q, fuseVertex_inr_self D⟩
    · exact ⟨Sum.inl v, rfl⟩
    · exact ⟨Sum.inr l, fuseVertex_inr_of_ne D hl⟩

/-- Half-edges in each component as many as its degree stay so when two legs are merged. -/
theorem Diagram.IsSpreadByDegree.fuse {c : Fin n → HalfEdge D.V D.L}
    (hc : D.graph.IsSpreadByDegree c) {p q : D.L} (hpq : p ≠ q) :
    (D.fuse p q hpq).graph.IsSpreadByDegree (fuseHalf hpq ∘ c) := by
  intro a
  have h := hc.two_mul_card (P := fun b => (D.fuse p q hpq).graph.Linked a (D.fuseVertex q b))
    fun b b' hb h => h.trans (linked_fuse D hpq hb)
  refine Eq.trans (congrArg (2 * ·) ?_) (h.trans ?_)
  · exact Nat.card_congr (Equiv.subtypeEquivRight fun i =>
      ⟨fun h => h.trans (linked_vertexOf_fuseEquiv D hpq (c i)),
        fun h => h.trans (linked_vertexOf_fuseEquiv D hpq (c i)).symm⟩)
  · exact Nat.card_congr ((Equiv.ofBijective _ (fuseVertex_bijective D q)).subtypeEquiv fun _ =>
      Iff.rfl)

variable (k) (β : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))) (κ) (N : ℕ)

/-- The `STU` relation for the series in the edges. -/
theorem edgeInserted_stu (D : TangleDiagram S) {s : S} {l₁ l₂ : List D.L} {p q : D.L} (hpq : p ≠ q)
    (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle) (h : D.legs s = l₁ ++ p :: q :: l₂) :
    edgeInserted k β κ N (D.fuse p q hpq) =
      edgeInserted k β κ N D - edgeInserted k β κ N (D.permLegs (Equiv.swap p q)) := by
  obtain ⟨n, c, hc⟩ := D.graph.exists_isSpreadByDegree
  have hc' : (D.permLegs (Equiv.swap p q)).graph.IsSpreadByDegree c := hc
  rw [edgeInserted_eq k β κ N hc, edgeInserted_eq k β κ N hc',
    edgeInserted_eq k β κ N (hc.fuse hpq), ← smul_sub]
  exact congrArg _ (cutValue_stu c _ _ hpq hs h)

variable {κ} (hκ : ∀ s, κ s ≠ SiteKind.circledAsterisk)

/-- The series in the edges of diagrams, as a linear map. -/
def insertEdges : TangleSpace k κ →ₗ[k] TangleSpace k κ :=
  TangleSpace.lift (edgeInserted k β κ N)
    (fun _ _ => edgeInserted_iso k β κ N)
    (fun D v _ _ => edgeInserted_swapSlots k β κ N D v)
    (fun D v w => edgeInserted_ihx k β κ N D v w)
    (fun D _ _ _ _ _ hpq hs hl => edgeInserted_stu k κ β N D hpq hs hl)
    (fun _ s _ hs _ => absurd hs (hκ s))

theorem insertEdges_of (D : TangleDiagram S) :
    insertEdges k β N hκ (of k κ D) = edgeInserted k β κ N D :=
  lift_of _ _ _ _ _ _ _

end Jacobi

end
