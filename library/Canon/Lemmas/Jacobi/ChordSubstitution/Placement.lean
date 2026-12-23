/-
Coloured diagrams placed on intervals, one leg on each.
-/
import Canon.FiniteTypeFoundations.QTangleIntegral.ChordMap
import Canon.Lemmas.FiniteTypeFoundations.Join.SideBySide
import Canon.Lemmas.Jacobi.ChordSubstitution.Chordwise
import Canon.Lemmas.Jacobi.PsiOperator.PlaceLegs

/-!
# Coloured diagrams placed on intervals

A coloured diagram with two legs at each colour of a set can be placed on intervals named by the
points of a word, one leg on each interval, in every way that respects the colours.  The pairs of
a class of coloured diagrams and the sum of its placings span a space of pairs
(`Jacobi.placementPairs`).  It contains the unit pair, it contains a two-legged diagram at one
colour with twice its placing at the two ends of a chord, and it is closed under products and
stacks at disjoint sets of colours.  Joining the intervals to a circle in the order of the word
turns the second component into the first glued into the frame of the word
(`Jacobi.join_eq_frameGluing`).
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram FiniteTypeFoundations

/-- Two lists with the same entries, one with at most one entry, are equal. -/
theorem _root_.List.Perm.eq_of_length_le_one {α : Type*} {l l' : List α} (h : l.Perm l')
    (h' : l'.length ≤ 1) : l = l' := by
  match l', h' with
  | [], _ => exact h.eq_nil
  | [_], _ => exact List.perm_singleton.mp h

section embed

variable {S P : Type} [DecidableEq P] {L : Type} [Fintype L]

/-- The entries of an embedded list lie over their place. -/
theorem mem_embedPieces [DecidableEq L] {e : L → P} {p : P} {l : L} :
    l ∈ embedPieces e p ↔ e l = p := by
  simp [embedPieces]

/-- An embedding puts at most one entry at each place. -/
theorem length_embedPieces_le [DecidableEq L] {e : L → P} (he : Function.Injective e) (p : P) :
    (embedPieces e p).length ≤ 1 := by
  rw [embedPieces, Finset.length_toList, Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter] at ha hb
  exact he (ha.2.trans hb.2.symm)

end embed

/-- A diagram with its legs alone on the intervals chosen by an embedding. -/
def placeAt {S P : Type} [DecidableEq P] (B : TangleDiagram S) (σ : B.L ↪ P) :
    TangleDiagram P where
  V := B.V
  L := B.L
  graph := B.graph
  legs p := embedPieces σ p
  legs_nodup _ := Finset.nodup_toList _
  legs_disjoint _ _ hpq _ hp hq :=
    hpq ((mem_embedPieces.mp hp).symm.trans (mem_embedPieces.mp hq))
  legs_cover l := ⟨σ l, mem_embedPieces.mpr rfl⟩
  linked_leg := B.linked_leg

variable {k : Type*} [Field k] [CharZero k] {n : ℕ}

/-- The kinds of the intervals named by the points of a word. -/
abbrev segmentKinds (n : ℕ) : Fin (2 * n) → SiteKind := skeletonKinds fun _ => false

open Classical in
/-- The placings of the legs of a coloured diagram at points of their colours. -/
def placements (c : Fin (2 * n) → Fin n) (B : TangleDiagram (Colour n)) :
    Finset (B.L ↪ Fin (2 * n)) :=
  Finset.univ.filter fun σ => ∀ y, ∀ l ∈ B.legs y, c (σ l) = y

theorem mem_placements {c : Fin (2 * n) → Fin n} {B : TangleDiagram (Colour n)}
    {σ : B.L ↪ Fin (2 * n)} : σ ∈ placements c B ↔ ∀ y, ∀ l ∈ B.legs y, c (σ l) = y := by
  simp [placements]

variable (k) in
/-- The pairs of a coloured diagram with two legs at each colour of `s` and none at the others,
and the sum of its placings at points of the colours. -/
def placementPairs (c : Fin (2 * n) → Fin n) (s : Finset (Fin n)) :
    Submodule k (TangleSpace k (colourKinds n) × TangleSpace k (segmentKinds n)) :=
  Submodule.span k {x | ∃ B : TangleDiagram (Colour n),
    (∀ y, (B.legs y).length = if y ∈ s then 2 else 0) ∧
      x = (of k (colourKinds n) B, ∑ σ ∈ placements c B, of k (segmentKinds n) (placeAt B σ))}

omit [CharZero k] in
/-- The empty diagram and the empty chord diagram on the intervals form a pair. -/
theorem one_mem_placementPairs (c : Fin (2 * n) → Fin n) :
    ((1 : colouredOpenAlgebra k n), chordsToJacobi k (fun _ : Fin (2 * n) => false) 1) ∈
      placementPairs k c ∅ := by
  refine Submodule.subset_span ⟨TangleDiagram.empty _, fun y => by simp [TangleDiagram.empty],
    Prod.ext rfl ?_⟩
  have : IsEmpty (TangleDiagram.empty (Colour n)).L := inferInstanceAs (IsEmpty Empty)
  have huniq : placements c (TangleDiagram.empty (Colour n)) =
      {Function.Embedding.ofIsEmpty} := by
    ext σ
    rw [mem_placements, Finset.mem_singleton]
    exact ⟨fun _ => Function.Embedding.ext fun l => isEmptyElim l, fun _ y l => isEmptyElim l⟩
  rw [huniq, Finset.sum_singleton]
  show chordsToJacobi k (fun _ : Fin (2 * n) => false) 1 = _
  rw [← map_one (StrandChord.ChordAlgebra.of k (Fin (2 * n))), chordsToJacobi_of]
  have hL : IsEmpty (FiniteTypeFoundations.chordTangle (1 : StrandChord.Diagram (Fin (2 * n)))).L :=
    ⟨fun z => by simpa [StrandChord.Raw.points, StrandChord.Diagram.chords_one] using z.2⟩
  have : IsEmpty (FiniteTypeFoundations.chordTangle (1 : StrandChord.Diagram (Fin (2 * n)))).V :=
    inferInstanceAs (IsEmpty (Fin 0))
  have : IsEmpty (placeAt (TangleDiagram.empty (Colour n))
      (Function.Embedding.ofIsEmpty : _ ↪ Fin (2 * n))).L := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (placeAt (TangleDiagram.empty (Colour n))
      (Function.Embedding.ofIsEmpty : _ ↪ Fin (2 * n))).V := inferInstanceAs (IsEmpty Empty)
  refine of_iso (Iso.of_pair (Equiv.equivOfIsEmpty _ _) (Equiv.equivOfIsEmpty _ _)
    (fun x => ?_) fun p => SiteKind.SameLegs.of_eq _ ?_)
  · rcases x with ⟨v, _⟩ | l
    · exact isEmptyElim v
    · exact isEmptyElim l
  · exact (List.eq_nil_iff_forall_not_mem.mpr isEmptyElim).trans
      (List.eq_nil_iff_forall_not_mem.mpr isEmptyElim).symm

variable {c : Fin (2 * n) → Fin n} {s t : Finset (Fin n)}

/-- A leg lies at a colour of the set. -/
theorem site_mem_of_length {B : TangleDiagram (Colour n)}
    (hB : ∀ y, (B.legs y).length = if y ∈ s then 2 else 0) {y : Colour n} {l : B.L}
    (hl : l ∈ B.legs y) : y ∈ s := by
  by_contra hy
  have := hB y
  rw [if_neg hy, List.length_eq_zero_iff] at this
  rw [this] at hl
  cases hl

/-- A placing of the union is a placing of each part, and two placings at disjoint sets of
colours form one of the union. -/
theorem sum_placements_stack {M : Type*} [AddCommMonoid M] {B E : TangleDiagram (Colour n)}
    (hB : ∀ y, (B.legs y).length = if y ∈ s then 2 else 0)
    (hE : ∀ y, (E.legs y).length = if y ∈ t then 2 else 0) (hst : Disjoint s t)
    (F : ((B.stack E).L ↪ Fin (2 * n)) → M)
    (G : (B.L ↪ Fin (2 * n)) → (E.L ↪ Fin (2 * n)) → M)
    (hFG : ∀ ρ : (B.stack E).L ↪ Fin (2 * n), F ρ =
      G (Function.Embedding.inl.trans ρ) (Function.Embedding.inr.trans ρ)) :
    ∑ ρ ∈ placements c (B.stack E), F ρ =
      ∑ σ ∈ placements c B, ∑ τ ∈ placements c E, G σ τ := by
  classical
  have hdis : ∀ σ ∈ placements c B, ∀ τ ∈ placements c E, ∀ l m, σ l ≠ τ m := by
    intro σ hσ τ hτ l m e
    obtain ⟨y, hy⟩ := B.legs_cover l
    obtain ⟨z, hz⟩ := E.legs_cover m
    have h1 := mem_placements.mp hσ y l hy
    rw [e, mem_placements.mp hτ z m hz] at h1
    exact Finset.disjoint_left.mp hst (site_mem_of_length hB hy)
      (h1 ▸ site_mem_of_length hE hz)
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun ρ _ => (Function.Embedding.inl.trans ρ, Function.Embedding.inr.trans ρ))
    (fun στ h => ⟨Sum.elim στ.1 στ.2, στ.1.injective.sumElim στ.2.injective fun l m =>
      hdis _ (Finset.mem_product.mp h).1 _ (Finset.mem_product.mp h).2 l m⟩) ?_ ?_ ?_ ?_ ?_
  · intro ρ hρ
    refine Finset.mem_product.mpr ⟨mem_placements.mpr fun y l hl => ?_,
      mem_placements.mpr fun y l hl => ?_⟩
    · exact mem_placements.mp hρ y (Sum.inl l)
        (List.mem_append_left _ (List.mem_map.mpr ⟨l, hl, rfl⟩))
    · exact mem_placements.mp hρ y (Sum.inr l)
        (List.mem_append_right _ (List.mem_map.mpr ⟨l, hl, rfl⟩))
  · rintro ⟨σ, τ⟩ h
    obtain ⟨hσ, hτ⟩ := Finset.mem_product.mp h
    refine mem_placements.mpr fun y l hl => ?_
    rcases List.mem_append.mp (show l ∈ (B.legs y).map Sum.inl ++ (E.legs y).map Sum.inr from hl)
      with hl | hl <;> obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
    · exact mem_placements.mp hσ y m hm
    · exact mem_placements.mp hτ y m hm
  · intro ρ _
    exact Function.Embedding.ext fun l => by rcases l with l | l <;> rfl
  · rintro ⟨σ, τ⟩ _
    rfl
  · intro ρ _
    exact hFG ρ

/-- Stacking two placings is placing the union. -/
theorem iso_stack_placeAt {B E : TangleDiagram (Colour n)} (ρ : (B.stack E).L ↪ Fin (2 * n)) :
    Iso (segmentKinds n)
      ((placeAt E (Function.Embedding.inr.trans ρ)).stack
        (placeAt B (Function.Embedding.inl.trans ρ)))
      (placeAt (B.stack E) ρ) := by
  refine ⟨Equiv.sumComm E.V B.V, Equiv.sumComm E.L B.L, Diagram.sum_comm E.graph B.graph,
    fun p => SiteKind.SameLegs.of_eq _ ?_⟩
  refine ((List.Perm.eq_of_length_le_one ?_ (length_embedPieces_le ρ.injective p))).symm
  refine (List.perm_ext_iff_of_nodup
    ((((placeAt E (Function.Embedding.inr.trans ρ)).stack
      (placeAt B (Function.Embedding.inl.trans ρ))).legs_nodup p).map
        (Equiv.sumComm E.L B.L).injective) (Finset.nodup_toList _)).mpr fun l => ?_
  refine Iff.trans List.mem_map ?_
  constructor
  · rintro ⟨m, hm, rfl⟩
    rcases List.mem_append.mp hm with hm | hm <;> obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm <;>
      (have h' := mem_embedPieces.mp hm'; exact mem_embedPieces.mpr h')
  · intro hl
    replace hl := mem_embedPieces.mp hl
    rcases l with l | l
    · exact ⟨Sum.inr l, List.mem_append_right _ (List.mem_map.mpr ⟨l, mem_embedPieces.mpr hl, rfl⟩),
        rfl⟩
    · exact ⟨Sum.inl l, List.mem_append_left _ (List.mem_map.mpr ⟨l, mem_embedPieces.mpr hl, rfl⟩),
        rfl⟩

omit [CharZero k] in
/-- **Products and stacks.**  Pairs at disjoint sets of colours multiply, the first factor being
put on top. -/
theorem mul_mem_placementPairs (hst : Disjoint s t)
    {x x' : colouredOpenAlgebra k n} {u u' : TangleSpace k (segmentKinds n)}
    (hx : (x, u) ∈ placementPairs k c s) (hx' : (x', u') ∈ placementPairs k c t) :
    (x * x', TangleSpace.stack k (segmentKinds n) (fun _ => Or.inl rfl) u' u) ∈
      placementPairs k c (s ∪ t) := by
  suffices key : ∀ p ∈ placementPairs k c s, ∀ q ∈ placementPairs k c t,
      (((p.1 : colouredOpenAlgebra k n) * q.1 : colouredOpenAlgebra k n),
        TangleSpace.stack k (segmentKinds n) (fun _ => Or.inl rfl) q.2 p.2) ∈
        placementPairs k c (s ∪ t) from key _ hx _ hx'
  intro p hp q hq
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨B, hB, rfl⟩ := hp
    induction hq using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨E, hE, rfl⟩ := hq
      refine Submodule.subset_span ⟨B.stack E, fun y => ?_, Prod.ext
        (colouredOpenAlgebra.of_mul_of k n B E) ?_⟩
      · change ((B.legs y).map Sum.inl ++ (E.legs y).map Sum.inr).length = _
        rw [List.length_append, List.length_map, List.length_map, hB, hE]
        by_cases h1 : y ∈ s
        · simp [h1, Finset.disjoint_left.mp hst h1]
        · by_cases h2 : y ∈ t <;> simp [h1, h2]
      · simp only [map_sum, LinearMap.sum_apply]
        rw [sum_placements_stack hB hE hst
          (fun ρ => of k (segmentKinds n) (placeAt (B.stack E) ρ))
          (fun σ τ => TangleSpace.stack k (segmentKinds n) (fun _ => Or.inl rfl)
            (of k (segmentKinds n) (placeAt E τ)) (of k (segmentKinds n) (placeAt B σ)))]
        intro ρ
        exact (of_iso (iso_stack_placeAt ρ)).trans (TangleSpace.stack_of_of _ _ _ _ _).symm
    | zero => simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, map_zero, LinearMap.zero_apply]
              exact Submodule.zero_mem _
    | add a b _ _ ha hb =>
      simp only [Prod.fst_add, Prod.snd_add, mul_add, map_add, LinearMap.add_apply]
      exact Submodule.add_mem _ ha hb
    | smul r a _ ha =>
      simp only [Prod.smul_fst, Prod.smul_snd, mul_smul_comm, map_smul, LinearMap.smul_apply]
      exact Submodule.smul_mem _ r ha
  | zero => simp only [Prod.fst_zero, Prod.snd_zero, zero_mul, map_zero]
            exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    simp only [Prod.fst_add, Prod.snd_add, add_mul, map_add]
    exact Submodule.add_mem _ ha hb
  | smul r a _ ha =>
    simp only [Prod.smul_fst, Prod.smul_snd, smul_mul_assoc, map_smul]
    exact Submodule.smul_mem _ r ha

/-- The pieces that put two intervals at two points. -/
theorem isJoining_pair (e : Fin 2 → Fin (2 * n)) :
    IsJoining (skeletonKinds fun _ : Fin 2 => false) (segmentKinds n) (embedPieces e) :=
  isJoining_embedPieces e

/-- A two-legged diagram at one colour, with twice its placing at the two ends of the chord. -/
theorem atChord_mem_placementPairs {i : Fin n} {e : Fin 2 ↪ Fin (2 * n)}
    (he : ∀ p, c p = i ↔ ∃ j, e j = p) (C : TangleDiagram (Fin 2)) (x : Fin 2 ≃ C.L)
    (hx : ∀ j, C.legs j = [x j]) (D : TangleDiagram Unit) (hD : Fintype.card D.L = 2) :
    (atChord k i (of k _ D), (2 : k) • joinSpace k (isJoining_pair e)
        (placeLegs (skeletonKinds fun _ : Fin 2 => false) C (of k _ D))) ∈
      placementPairs k c {i} := by
  classical
  refine Submodule.subset_span ⟨D.colourLegs i, fun y => ?_, Prod.ext (atChord_of k i D) ?_⟩
  · change (if y = i then D.legs () else []).length = _
    by_cases hy : y = i
    · rw [if_pos hy, if_pos (Finset.mem_singleton.mpr hy),
        ← List.toFinset_card_of_nodup (D.legs_nodup ()),
        Finset.eq_univ_iff_forall.mpr fun l => List.mem_toFinset.mpr (D.mem_legs_unit l),
        Finset.card_univ, hD]
    · rw [if_neg hy, if_neg (fun h => hy (Finset.mem_singleton.mp h)), List.length_nil]
  have hcard : Fintype.card C.L = 2 := by rw [← Fintype.card_congr x, Fintype.card_fin]
  have hone : ∀ g : D.L ≃ C.L,
      joinSpace k (isJoining_pair e) (ofGraph (skeletonKinds fun _ : Fin 2 => false) C
        (Space.relabelLegs k g (D.graph.cls k))) =
      of k (segmentKinds n) (placeAt (D.colourLegs i)
        ((g.trans x.symm).toEmbedding.trans e)) := by
    intro g
    have hG : (D.graph.relabelLegs g).LegLinked :=
      Diagram.LegLinked.relabelLegs D.linked_leg g
    rw [← Diagram.cls_relabelLegs, ofGraph_cls _ C _ hG, joinSpace_of]
    refine of_iso (Iso.of_pair (Equiv.refl _) g (fun a => ?_) fun p =>
      SiteKind.SameLegs.of_eq _ ?_)
    · exact Diagram.map_pair_apply _ D.graph a
    · refine List.Perm.eq_of_length_le_one ?_ (by
        rw [List.length_map]
        exact length_embedPieces_le ((g.trans x.symm).toEmbedding.trans e).injective p)
      refine (List.perm_ext_iff_of_nodup (((C.withGraph _ hG).join (embedPieces e)
        (isJoining_pair e).toIsCutting).legs_nodup p)
        ((Finset.nodup_toList _).map g.injective)).mpr fun m => ?_
      refine Iff.trans List.mem_flatMap (Iff.trans ?_ List.mem_map.symm)
      constructor
      · rintro ⟨j, hj, hm⟩
        replace hm : m = x j := List.mem_singleton.mp (hx j ▸ (hm :))
        subst hm
        refine ⟨g.symm (x j), mem_embedPieces.mpr ?_, g.apply_symm_apply _⟩
        show e (x.symm (g (g.symm (x j)))) = p
        rw [g.apply_symm_apply, x.symm_apply_apply]
        exact mem_embedPieces.mp hj
      · rintro ⟨l, hl, rfl⟩
        refine ⟨x.symm (g l), mem_embedPieces.mpr (mem_embedPieces.mp hl :), ?_⟩
        show g l ∈ C.legs _
        rw [hx, x.apply_symm_apply]
        exact List.mem_singleton_self _
  rw [placeLegs_of, map_smul, map_sum, Finset.sum_congr rfl fun g _ => hone g, smul_smul, hcard,
    Nat.factorial_two, Nat.cast_two, mul_inv_cancel₀ (two_ne_zero' k), one_smul]
  have hmem : ∀ l, l ∈ (D.colourLegs i).legs i := fun l => by
    show l ∈ if i = i then D.legs () else []
    rw [if_pos rfl]
    exact D.mem_legs_unit l
  refine Finset.sum_bij' (fun g _ => (g.trans x.symm).toEmbedding.trans e)
    (fun σ hσ => (Equiv.ofBijective (fun l =>
      ((he (σ l)).mp (mem_placements.mp hσ i l (hmem l))).choose)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun l m h => σ.injective ?_,
        (show Fintype.card D.L = _ from hD).trans (Fintype.card_fin 2).symm⟩)).trans x) ?_ ?_ ?_ ?_ ?_
  · rw [← ((he (σ l)).mp (mem_placements.mp hσ i l (hmem l))).choose_spec,
      ← ((he (σ m)).mp (mem_placements.mp hσ i m (hmem m))).choose_spec]
    exact congrArg e h
  · intro g _
    refine mem_placements.mpr fun y l hl => ?_
    change l ∈ (if y = i then D.legs () else []) at hl
    split_ifs at hl with hy
    · rw [hy]
      exact (he _).mpr ⟨_, rfl⟩
    · cases hl
  · exact fun _ _ => Finset.mem_univ _
  · intro g hg
    refine Equiv.ext fun l => ?_
    rw [Equiv.trans_apply, Equiv.ofBijective_apply, ← x.eq_symm_apply]
    exact e.injective ((he _).mp ((he _).mpr ⟨x.symm (g l), rfl⟩)).choose_spec
  · intro σ hσ
    refine Function.Embedding.ext fun l => ?_
    show e (x.symm (x _)) = σ l
    rw [x.symm_apply_apply]
    exact ((he (σ l)).mp (mem_placements.mp hσ i l (hmem l))).choose_spec
  · exact fun _ _ => rfl

/-- The pieces of the circle of a word: all its points in their order. -/
theorem isJoining_word (n : ℕ) :
    IsJoining (segmentKinds n) (fun _ : Unit => SiteKind.circle)
      (fun _ => List.finRange (2 * n)) :=
  ⟨⟨fun _ => List.nodup_finRange _, fun _ _ h => absurd (Subsingleton.elim _ _) h,
    fun p => ⟨(), List.mem_finRange p⟩⟩, fun _ => Or.inr ⟨fun _ _ => rfl, Or.inr rfl⟩⟩

/-- **Placing and joining is gluing into the frame.** -/
theorem join_eq_frameGluing {x : TangleSpace k (colourKinds n)}
    {u : TangleSpace k (segmentKinds n)} (h : (x, u) ∈ placementPairs k c Finset.univ) :
    joinSpace k (isJoining_word n) u = frameGluing k c x := by
  suffices key : ∀ p ∈ placementPairs k c Finset.univ,
      joinSpace k (isJoining_word n) p.2 = frameGluing k c p.1 from key _ h
  intro p hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    classical
    obtain ⟨B, hB, rfl⟩ := hp
    have hcard : Fintype.card B.L = 2 * n := by
      rw [← sum_numLegs_eq_card B]
      exact (Finset.sum_congr rfl fun y _ => (hB y).trans (if_pos (Finset.mem_univ y))).trans
        (by simp [mul_comm])
    rw [frameGluing_of k c B hcard, map_sum]
    refine (Finset.sum_bij' (fun β _ => β.toEmbedding)
      (fun (σ : B.L ↪ Fin (2 * n)) _ => Equiv.ofBijective σ ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨σ.2, hcard.trans (Fintype.card_fin _).symm⟩)) ?_ ?_ ?_ ?_ ?_).symm
    · exact fun β hβ => mem_placements.mpr (Finset.mem_filter.mp hβ).2
    · exact fun σ hσ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_placements.mp hσ⟩
    · exact fun β _ => Equiv.ext fun _ => rfl
    · exact fun σ _ => Function.Embedding.ext fun _ => rfl
    · intro β _
      rw [joinSpace_of]
      refine of_iso (Iso.of_pair (Equiv.refl _) (Equiv.refl _) (fun a => ?_) fun u =>
        SiteKind.SameLegs.of_eq _ ?_)
      · have hid : ∀ z : HalfEdge B.V B.L,
            halfEdgeEquiv (Equiv.refl B.V) (Equiv.refl B.L) z = z := fun z => by rcases z <;> rfl
        exact (congrArg B.graph.pair (hid a)).trans (hid _).symm
      · have hperm : (List.ofFn β.symm).Perm (B.forgetColours.legs ()) :=
          (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr β.symm.injective)
            (B.forgetColours.legs_nodup ())).mpr fun l =>
            ⟨fun _ => B.forgetColours.mem_legs_unit l,
              fun _ => List.mem_ofFn.mpr ⟨β l, β.symm_apply_apply l⟩⟩
        have hp : ∀ p, embedPieces β.toEmbedding p = [β.symm p] := fun p => by
          have := embedPieces_apply β.toEmbedding.injective (β.symm p)
          rwa [Equiv.coe_toEmbedding, β.apply_symm_apply] at this
        show (B.forgetColours.setLegs () (List.ofFn β.symm)).legs () =
          ((List.finRange (2 * n)).flatMap fun p => embedPieces β.toEmbedding p).map id
        rw [List.map_id, setLegs_legs_self _ hperm, List.ofFn_eq_map]
        simp only [hp]
        exact List.map_eq_flatMap
  | zero => simp only [Prod.fst_zero, Prod.snd_zero, map_zero]
  | add a b _ _ ha hb => simp only [Prod.fst_add, Prod.snd_add, map_add, ha, hb]
  | smul r a _ ha => simp only [Prod.smul_fst, Prod.smul_snd, map_smul, ha]

end Jacobi

end
