import Canon.Lemmas.Jacobi.Forest.Deframe
import Canon.Lemmas.Jacobi.Forest.StarIdeal

/-!
# The deframing on the strands and one extra strand

On the sites `Fin m ⊕ Unit`, the `m` strands and the extra strand `*`, the deframing at the `m`
strands fixes the chords from the strands to `*` and the products of such chords, respects the
span of the diagrams that have a cycle or a component with two legs on `*`, and restricts to
the deframing of the diagrams on the `m` strands.

## Main results

* `Jacobi.Forest.deframe_strutClass`: the deframing fixes the chord from a strand to `*`.
* `Jacobi.Forest.deframe_top`, `deframe_of_topDiagram`: it fixes the chords of a word.
* `Jacobi.Forest.deframe_mem_starPart`: it respects the span of the diagrams with a cycle or a
  component with two legs on `*`.
* `Jacobi.Forest.emb_mul`, `emb_one`, `emb_chordPower`: reading the diagrams on the `m` strands
  as diagrams on the strands and `*` is multiplicative and keeps the isolated chords.
* `Jacobi.Forest.deframe_emb`: on the diagrams without legs on `*` it is the deframing of the
  diagrams on the `m` strands.
-/

noncomputable section

namespace Jacobi

open TangleDiagram SmallDiagram TangleSpace

namespace TangleDiagram

variable {S : Type}

/-- A walk on the graph of a diagram that starts in a part stays in it, and is a walk on the
restricted graph. -/
theorem transGen_step_restrictGraph (D : TangleDiagram S) (P : D.V ⊕ D.L → Prop)
    (hP : D.IsPart P) (x' : HalfEdge {v : D.V // P (Sum.inl v)} {l : D.L // P (Sum.inr l)})
    {y : HalfEdge D.V D.L} (h : Relation.TransGen D.graph.Step (D.partIncl P x') y) :
    ∃ y', D.partIncl P y' = y ∧ Relation.TransGen (D.restrictGraph P hP).Step x' y' := by
  have hinj : Function.Injective (D.partNode P) :=
    Sum.map_injective.mpr ⟨Subtype.val_injective, Subtype.val_injective⟩
  have one : ∀ (a' : HalfEdge {v : D.V // P (Sum.inl v)} {l : D.L // P (Sum.inr l)})
      (b : HalfEdge D.V D.L), D.graph.Step (D.partIncl P a') b →
      ∃ b', D.partIncl P b' = b ∧ (D.restrictGraph P hP).Step a' b' := by
    intro a' b hab
    have hv : Diagram.vertexOf b
        = D.partNode P (Diagram.vertexOf ((D.restrictGraph P hP).pair a')) := by
      rw [hab.1, ← D.partIncl_restrictGraph_pair P hP a', vertexOf_partIncl]
    have hPb : P (Diagram.vertexOf b) := by
      rw [hv]
      exact D.partNode_mem P _
    set b' := D.partEquiv P ⟨b, hPb⟩ with hb'
    have hbb : D.partIncl P b' = b := by
      unfold partIncl
      rw [hb', Equiv.symm_apply_apply]
    refine ⟨b', hbb, ?_, fun e => hab.2 ?_⟩
    · refine hinj ?_
      rw [← vertexOf_partIncl, hbb, hv]
    · rw [← hbb, e, D.partIncl_restrictGraph_pair P hP a']
  induction h with
  | single hab =>
    obtain ⟨b', hb', hs⟩ := one x' _ hab
    exact ⟨b', hb', Relation.TransGen.single hs⟩
  | tail _ hbc ih =>
    obtain ⟨b', rfl, hs⟩ := ih
    obtain ⟨c', hc', hs'⟩ := one b' _ hbc
    exact ⟨c', hc', hs.tail hs'⟩

/-- A cycle of the graph of a diagram through a part is a cycle of the restricted graph. -/
theorem hasCycle_restrictGraph (D : TangleDiagram S) (P : D.V ⊕ D.L → Prop) (hP : D.IsPart P)
    {x : HalfEdge D.V D.L} (hx : P (Diagram.vertexOf x))
    (h : Relation.TransGen D.graph.Step x x) : (D.restrictGraph P hP).HasCycle := by
  set x' := D.partEquiv P ⟨x, hx⟩ with hx'
  have hxx : D.partIncl P x' = x := by
    unfold partIncl
    rw [hx', Equiv.symm_apply_apply]
  have h' : Relation.TransGen D.graph.Step (D.partIncl P x') (D.partIncl P x') := by
    rw [hxx]
    exact h
  obtain ⟨y', hy', hs⟩ := D.transGen_step_restrictGraph P hP x' h'
  have e : y' = x' := D.partIncl_injective P hy'
  exact ⟨x', e ▸ hs⟩

/-- A walk of at least one step ends at a trivalent vertex. -/
theorem exists_vertexOf_eq_inl_of_transGen_step {V L : Type*} (G : Diagram V L)
    {x y : HalfEdge V L} (h : Relation.TransGen G.Step x y) :
    ∃ v, Diagram.vertexOf y = Sum.inl v := by
  obtain ⟨z, -, hzy⟩ := Relation.TransGen.tail'_iff.mp h
  rcases y with ⟨v, i⟩ | l
  · exact ⟨v, rfl⟩
  · exfalso
    refine hzy.2 ?_
    rcases hp : G.pair z with ⟨w, j⟩ | l'
    · have := hzy.1
      rw [hp] at this
      exact absurd this (by simp [Diagram.vertexOf])
    · have := hzy.1
      rw [hp] at this
      exact congrArg Sum.inr (Sum.inr_injective this)

/-- When a part of a splitting of a diagram with a cycle is made of self-chords, the other part
has a cycle. -/
theorem hasCycle_part_one_of_isSelfChords {A : Set S} (D : TangleDiagram S)
    {c : D.V ⊕ D.L → Fin 2} (h : D.IsNodeColoring c) (hP : (D.part c h 0).IsSelfChords A)
    (hD : D.graph.HasCycle) : (D.part c h 1).graph.HasCycle := by
  obtain ⟨x, hx⟩ := hD
  obtain ⟨v, hv⟩ := exists_vertexOf_eq_inl_of_transGen_step D.graph hx
  refine D.hasCycle_restrictGraph (fun a => c a = 1) (h.isPart 1) (x := x) ?_ hx
  rw [hv]
  rcases Fin.exists_fin_two.mp ⟨c (Sum.inl v), rfl⟩ with h0 | h1
  · exact (hP.1.false ⟨v, h0⟩).elim
  · exact h1

/-- When a part of a splitting of a diagram is made of self-chords of the strands other than
`*`, the legs on `*` lie in the other part. -/
theorem part_coloring_eq_one_of_mem_legs_star (D : TangleDiagram (S ⊕ Unit))
    {c : D.V ⊕ D.L → Fin 2} (h : D.IsNodeColoring c)
    (hP : (D.part c h 0).IsSelfChords (Set.range Sum.inl)) {a : D.L}
    (ha : a ∈ D.legs (Sum.inr ())) : c (Sum.inr a) = 1 := by
  rcases Fin.exists_fin_two.mp ⟨c (Sum.inr a), rfl⟩ with h0 | h1
  · exfalso
    obtain ⟨s, hs⟩ := (D.part c h 0).legs_cover ⟨a, h0⟩
    obtain ⟨⟨i, rfl⟩, -⟩ := hP.2 s _ hs
    exact D.legs_disjoint (Sum.inl i) (Sum.inr ()) (by simp)
      (val_mem_legs_of_mem_legs_part D h 0 hs) ha
  · exact h1

/-- When a part of a splitting of a diagram with two legs on `*` in one component is made of
self-chords of the strands other than `*`, the other part has two legs on `*` in one
component. -/
theorem hasDoubleStar_part_one_of_isSelfChords (D : TangleDiagram (S ⊕ Unit))
    {c : D.V ⊕ D.L → Fin 2} (h : D.IsNodeColoring c)
    (hP : (D.part c h 0).IsSelfChords (Set.range Sum.inl)) (hD : D.HasDoubleStar) :
    (D.part c h 1).HasDoubleStar := by
  obtain ⟨l, l', hne, hl, hl', hlink⟩ := hD
  have hcol := fun a ha => D.part_coloring_eq_one_of_mem_legs_star h hP (a := a) ha
  have hmem : ∀ a (ha : a ∈ D.legs (Sum.inr ())),
      (⟨a, hcol a ha⟩ : (D.part c h 1).L) ∈ (D.part c h 1).legs (Sum.inr ()) := fun a ha =>
    List.mem_filterMap.mpr ⟨a, ha, dif_pos (hcol a ha)⟩
  obtain ⟨b', hb', hlink'⟩ := D.linked_restrictGraph (fun a => c a = 1) (h.isPart 1) hlink
    (Sum.inr ⟨l, hcol l hl⟩) rfl
  refine ⟨⟨l, hcol l hl⟩, ⟨l', hcol l' hl'⟩, fun e => hne (congrArg Subtype.val e),
    hmem l hl, hmem l' hl', ?_⟩
  rcases b' with w | b
  · exact absurd hb' (by simp [partNode])
  · have e : b = ⟨l', hcol l' hl'⟩ := Subtype.ext (Sum.inr_injective hb')
    rw [← e]
    exact hlink'

end TangleDiagram

namespace Forest

variable (k : Type*) [CommRing k] (m : ℕ)

/-- The deframing at the `m` strands fixes the chord from a strand to `*`. -/
theorem deframe_strutClass (j : Fin m) :
    deframe k (Set.range Sum.inl) (strutClass k m j) = strutClass k m j := by
  refine deframe_of_eq_self k (strut j) ?_
  rintro _ ⟨i, rfl⟩ l hl l' hl' hp
  rw [strut_legs_inl] at hl hl'
  by_cases hij : i = j
  · rw [if_pos hij] at hl hl'
    have e : l = l' := (List.mem_singleton.mp hl).trans (List.mem_singleton.mp hl').symm
    subst e
    exact (strut j).graph.pair_ne _ hp
  · rw [if_neg hij] at hl
    exact List.not_mem_nil hl

/-- The deframing at the `m` strands fixes the products of the chords from the strands to
`*`. -/
theorem deframe_top (a : FreeAlgebra k (Fin m)) :
    deframe k (Set.range Sum.inl) (top k m a) = top k m a := by
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    have e : top k m (algebraMap k _ r) = r • (1 : TangleSpace k (starKinds m)) := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, top_one]
      rfl
    rw [e, map_smul, deframe_one]
  | grade1 j =>
    rw [top_ι]
    exact deframe_strutClass k m j
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | mul a b ha hb =>
    rw [top_mul]
    change deframe k _ (top k m a * top k m b) = top k m a * top k m b
    rw [deframe_mul, ha, hb]

/-- The deframing at the `m` strands fixes the diagram of the chords of a word from the strands
to `*`. -/
theorem deframe_of_topDiagram (u : List (Fin m)) :
    deframe k (Set.range Sum.inl) (of k (starKinds m) (topDiagram u))
      = of k (starKinds m) (topDiagram u) := by
  rw [← top_prod_ι, deframe_top]

variable {k m}

/-- The deframing at the `m` strands respects the span of the diagrams that have a cycle or a
component with two legs on `*`. -/
theorem deframe_mem_starPart {x : TangleSpace k (starKinds m)}
    (hx : x ∈ starPart k (starKinds m)) :
    deframe k (Set.range Sum.inl) x ∈ starPart k (starKinds m) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨D, hD, rfl⟩ := hy
    refine deframe_of_mem k (starPart k (starKinds m))
      (fun s _ x hx => stack_mem_starPart_right (starKinds_free m) _ hx) D fun c h hP => ?_
    refine of_mem_starPart _ ?_
    rcases hD with hD | hD
    · exact Or.inl (D.hasCycle_part_one_of_isSelfChords h hP hD)
    · exact Or.inr (D.hasDoubleStar_part_one_of_isSelfChords h hP hD)
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  | smul r a _ ha =>
    rw [map_smul]
    exact Submodule.smul_mem _ r ha

/-! ### The diagrams without legs on the extra strand -/

section emb

variable (k) (m)

/-- A stack of two diagrams on the `m` strands, read on the strands and `*`, is the stack of
the two diagrams read on the strands and `*`. -/
theorem iso_addStar_stack (κ : Fin m ⊕ Unit → SiteKind) (D E : TangleDiagram (Fin m)) :
    Iso κ (D.addStar.stack E.addStar) (D.stack E).addStar := by
  refine Iso.of_same (V := D.V ⊕ E.V) (L := D.L ⊕ E.L) rfl (fun s => ?_) ..
  rcases s with i | u
  · change [i].flatMap (fun t => (D.legs t).map (Sum.inl : D.L → D.L ⊕ E.L)
        ++ (E.legs t).map (Sum.inr : E.L → D.L ⊕ E.L))
      = ([i].flatMap D.legs).map (Sum.inl : D.L → D.L ⊕ E.L)
        ++ ([i].flatMap E.legs).map (Sum.inr : E.L → D.L ⊕ E.L)
    simp
  · rfl

/-- Reading the diagrams on the `m` strands as diagrams on the strands and `*` is
multiplicative. -/
theorem emb_mul (x y : TangleSpace k (fun _ : Fin m => SiteKind.interval)) :
    emb k m (x * y) = emb k m x * emb k m y := by
  induction x using TangleSpace.induction_on with
  | h0 => rw [zero_mul, map_zero, zero_mul]
  | hof D =>
    induction y using TangleSpace.induction_on with
    | h0 => rw [mul_zero, map_zero, mul_zero]
    | hof E =>
      rw [TangleSpace.of_mul_of_eq_of_stack, emb_of, emb_of, emb_of,
        TangleSpace.of_mul_of_eq_of_stack]
      exact of_iso (iso_addStar_stack m _ D E)
    | hadd y y' hy hy' => rw [mul_add, map_add, map_add, mul_add, hy, hy']
    | hsmul r y hy => rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, hy]
  | hadd x x' hx hx' => rw [add_mul, map_add, map_add, add_mul, hx, hx']
  | hsmul r x hx => rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, hx]

/-- The empty diagram on the `m` strands is the empty diagram on the strands and `*`. -/
theorem emb_one : emb k m 1 = 1 := by
  change emb k m (of k _ (empty (Fin m))) = of k (starKinds m) (empty (Fin m ⊕ Unit))
  rw [emb_of]
  refine (of_iso (Iso.of_same (V := Empty) (L := Empty) rfl (fun s => ?_) ..)).symm
  rcases s with i | u <;> rfl

/-- The chord with both feet on a strand, read on the strands and `*`. -/
theorem emb_of_strandChord (i : Fin m) :
    emb k m (of k _ (strandChord i i))
      = of k (starKinds m) (strandChord (Sum.inl i) (Sum.inl i)) := by
  rw [emb_of]
  refine of_iso (Iso.of_same (V := Empty) (L := Fin 2) rfl (fun s => ?_) ..)
  rcases s with t | u
  · change [t].flatMap (fun t => (if t = i then [(0 : Fin 2)] else [])
        ++ (if t = i then [(1 : Fin 2)] else []))
      = (if (Sum.inl t : Fin m ⊕ Unit) = Sum.inl i then [(0 : Fin 2)] else [])
        ++ (if (Sum.inl t : Fin m ⊕ Unit) = Sum.inl i then [(1 : Fin 2)] else [])
    by_cases hti : t = i <;> simp [hti]
  · rfl

/-- Isolated chords on the `m` strands, read on the strands and `*`. -/
theorem emb_chordPower (n : Fin m → ℕ) :
    emb k m (chordPower k n) = chordPower k (Sum.elim n fun _ => 0) := by
  suffices key : ∀ (N : ℕ) (n : Fin m → ℕ), ∑ i, n i = N →
      emb k m (chordPower k n) = chordPower k (Sum.elim n fun _ => 0) from key _ n rfl
  intro N
  induction N with
  | zero =>
    intro n hn
    have hn0 : n = fun _ => 0 := by
      funext i
      exact (Finset.sum_eq_zero_iff.mp hn) i (Finset.mem_univ i)
    have h0 : (Sum.elim n fun _ => 0 : Fin m ⊕ Unit → ℕ) = fun _ => 0 := by
      funext s
      rcases s with i | u
      · exact congrFun hn0 i
      · rfl
    rw [h0, hn0, chordPower_zero, chordPower_zero, emb_one]
  | succ N ih =>
    intro n hn
    obtain ⟨i, hi⟩ : ∃ i, 0 < n i := by
      by_contra hne
      have : ∑ i, n i = 0 := Finset.sum_eq_zero fun i _ => by
        by_contra h0
        exact hne ⟨i, Nat.pos_of_ne_zero h0⟩
      omega
    have e : n = fun t => (fun t => n t - if t = i then 1 else 0) t + if t = i then 1 else 0 := by
      funext t
      by_cases hti : t = i
      · subst hti
        simp only [if_pos]
        omega
      · simp [hti]
    have hsum : ∑ t, (n t - if t = i then 1 else 0) = N := by
      have h1 : ∑ t, n t = ∑ t, ((n t - if t = i then 1 else 0) + if t = i then 1 else 0) :=
        Finset.sum_congr rfl fun t _ => congrFun e t
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i (fun _ => 1),
        if_pos (Finset.mem_univ i)] at h1
      omega
    have e' : (Sum.elim n fun _ => 0 : Fin m ⊕ Unit → ℕ) = fun s =>
        (Sum.elim (fun t => n t - if t = i then 1 else 0) fun _ => 0 : Fin m ⊕ Unit → ℕ) s
          + if s = Sum.inl i then 1 else 0 := by
      funext s
      rcases s with t | u
      · change n t = (n t - if t = i then 1 else 0)
          + if (Sum.inl t : Fin m ⊕ Unit) = Sum.inl i then 1 else 0
        by_cases hti : t = i
        · subst hti
          simp only [if_pos]
          omega
        · simp [hti]
      · simp
    rw [e', chordPower_add_single, ← ih _ hsum, ← emb_of_strandChord, ← emb_mul, ← map_neg,
      ← chordPower_add_single, ← e]

/-- A diagram on the `m` strands, read on the strands and `*`, is made of self-chords of the
`m` strands exactly if it is made of self-chords. -/
theorem isSelfChords_addStar_iff (P : TangleDiagram (Fin m)) :
    P.addStar.IsSelfChords (Set.range Sum.inl) ↔ P.IsSelfChords Set.univ := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun s l hl => ⟨Set.mem_univ s, ?_⟩⟩
    obtain ⟨-, l', hl', hp⟩ := h2 (Sum.inl s) l (by rw [addStar_legs_inl]; exact hl)
    rw [addStar_legs_inl] at hl'
    exact ⟨l', hl', hp⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun s l hl => ?_⟩
    rcases s with i | u
    · rw [addStar_legs_inl] at hl
      obtain ⟨-, l', hl', hp⟩ := h2 i l hl
      exact ⟨⟨i, rfl⟩, l', by rw [addStar_legs_inl]; exact hl', hp⟩
    · rw [addStar_legs_inr] at hl
      exact absurd hl List.not_mem_nil

/-- The character of self-chords of the `m` strands on a diagram without legs on `*` is the
character of self-chords of the diagram on the `m` strands. -/
theorem selfChordCharacter_emb_of (P : TangleDiagram (Fin m)) :
    selfChordCharacter k (Set.range Sum.inl) (emb k m (of k _ P))
      = emb k m (selfChordCharacter k Set.univ (of k _ P)) := by
  rw [emb_of]
  by_cases hP : P.IsSelfChords Set.univ
  · rw [selfChordCharacter_of_of_isSelfChords k hP,
      selfChordCharacter_of_of_isSelfChords k ((isSelfChords_addStar_iff m P).mpr hP),
      emb_chordPower]
    congr 1
    funext s
    rcases s with i | u
    · exact congrArg (fun l : List P.L => l.length / 2) (addStar_legs_inl P i)
    · exact Nat.zero_div 2
  · rw [selfChordCharacter_of_of_not k hP,
      selfChordCharacter_of_of_not k fun h => hP ((isSelfChords_addStar_iff m P).mp h), map_zero]

/-- A part of a diagram on the `m` strands read on the strands and `*` is the part of the
diagram, read on the strands and `*`. -/
theorem iso_part_addStar (κ : Fin m ⊕ Unit → SiteKind) (D : TangleDiagram (Fin m))
    {c : D.V ⊕ D.L → Fin 2} (h : D.IsNodeColoring c) (i : Fin 2) :
    Iso κ (D.part c h i).addStar (D.addStar.part c h i) := by
  have hid : ∀ z : HalfEdge {v : D.V // c (Sum.inl v) = i} {l : D.L // c (Sum.inr l) = i},
      halfEdgeEquiv (Equiv.refl {v : D.V // c (Sum.inl v) = i})
        (Equiv.refl {l : D.L // c (Sum.inr l) = i}) z = z := fun z => by
    rw [halfEdgeEquiv_refl]
    rfl
  refine Iso.of_pair (D := (D.part c h i).addStar) (E := D.addStar.part c h i) (Equiv.refl _)
    (Equiv.refl _) (fun x => ?_) (fun s => SiteKind.SameLegs.of_eq _ ?_)
  · have hincl : ∀ y : HalfEdge {v : D.V // c (Sum.inl v) = i} {l : D.L // c (Sum.inr l) = i},
        D.addStar.partIncl (fun a => c a = i) y = D.partIncl (fun a => c a = i) y := by
      rintro (⟨v, j⟩ | l) <;> rfl
    have hpair : ∀ y : HalfEdge {v : D.V // c (Sum.inl v) = i} {l : D.L // c (Sum.inr l) = i},
        (D.addStar.part c h i).graph.pair y = (D.part c h i).graph.pair y := fun y =>
      D.partIncl_injective (fun a => c a = i) <|
        (hincl _).symm.trans <|
          (D.addStar.partIncl_restrictGraph_pair (fun a => c a = i) (h.isPart i) y).trans <|
            (congrArg D.graph.pair (hincl y)).trans
              (D.partIncl_restrictGraph_pair (fun a => c a = i) (h.isPart i) y).symm
    exact (congrArg (D.addStar.part c h i).graph.pair (hid x)).trans
      ((hpair x).trans (hid _).symm)
  · refine Eq.trans ?_ (List.map_id _).symm
    rcases s with t | u
    · change ([t].flatMap D.legs).filterMap
          (fun l => if h : c (Sum.inr l) = i then some (⟨l, h⟩ : {l : D.L // c (Sum.inr l) = i})
            else none)
        = [t].flatMap fun t => (D.legs t).filterMap
          (fun l => if h : c (Sum.inr l) = i then some (⟨l, h⟩ : {l : D.L // c (Sum.inr l) = i})
            else none)
      simp
    · rfl

/-- On the diagrams without legs on `*`, the deframing at the `m` strands is the deframing of
the diagrams on the `m` strands. -/
theorem deframe_emb (x : TangleSpace k (fun _ : Fin m => SiteKind.interval)) :
    deframe k (Set.range Sum.inl) (emb k m x) = emb k m (deframe k Set.univ x) := by
  induction x using TangleSpace.induction_on with
  | h0 => simp only [map_zero]
  | hof D =>
    rw [emb_of, deframe_of, deframe_of, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h : D.IsNodeColoring c
    · have h' : D.addStar.IsNodeColoring c := h
      rw [dif_pos h, dif_pos h', emb_mul, ← selfChordCharacter_emb_of, emb_of, emb_of,
        of_iso (iso_part_addStar m _ D h 0), of_iso (iso_part_addStar m _ D h 1)]
    · have h' : ¬ D.addStar.IsNodeColoring c := h
      rw [dif_neg h, dif_neg h', map_zero]
  | hadd x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | hsmul r x hx => rw [map_smul, map_smul, map_smul, map_smul, hx]

end emb

end Forest

end Jacobi

end
