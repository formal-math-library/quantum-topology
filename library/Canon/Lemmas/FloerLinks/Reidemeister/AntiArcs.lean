/-
The arcs of the two ways to one crossing thick at a standard antiparallel bigon.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.AntiReading

/-!
# The two chains at a standard antiparallel bigon

One way from the straight strands to one crossing thick goes up to both crossings thick and down at
the other one, the other way makes the saddle, puts in the circle and goes up at that crossing.  In
both the roles end with the same weights and have the same surfaces, and all arcs lie on one path,
between two corners at the top.

* `FloerLinks.StandardAntiBigon.total_table`: the same weights and surfaces.
* `FloerLinks.StandardAntiBigon.isArcPairing_chains`: the arcs join the same points.
-/

open GlFoam GlFoam.SlabFoam GlFoam.Witness

namespace FloerLinks.StandardAntiBigon

attribute [local instance 5000] QuickDecide.existsFin QuickDecide.forallBool QuickDecide.forallFin

/-- The way through both crossings thick. -/
abbrev thickTail : List (Fin 5) := [1]

/-- The way through the circle, after the saddle. -/
abbrev circleTail : List (Fin 5) := [3, 4]

/-- The weights, the surfaces and the parting at the top are the same both ways. -/
theorem total_table : ∀ (up l : Bool) (c d : Fin 3),
    (∀ e, weightAfter up l (0 :: thickTail) (baseWeight l) c e =
      weightAfter up l (2 :: circleTail) (baseWeight l) c e) ∧
    monoTotal up l (0 :: thickTail) (baseWeight l) c =
      monoTotal up l (2 :: circleTail) (baseWeight l) c ∧
    biTotal up l (0 :: thickTail) (baseWeight l) c d =
      biTotal up l (2 :: circleTail) (baseWeight l) c d := by
  decide +kernel

/-- The two ways end with the same weights. -/
theorem weightAfter_chains (up l : Bool) : weightAfter up l (0 :: thickTail) (baseWeight l) =
    weightAfter up l (2 :: circleTail) (baseWeight l) :=
  funext fun c => funext fun e => (total_table up l c c).1 e

/-- The number of a corner of a cycle. -/
def cornerNode (up l : Bool) (s : Fin 5) (j : Fin (chainCycle up l s).length) : Node :=
  ((List.finRange _).find? fun v =>
    decide ((saddlePoints true).get v = (chainCycle up l s).get j)).getD ⟨0, by decide⟩

/-- It is the number of that corner. -/
theorem get_cornerNode : ∀ up l s j,
    (saddlePoints true).get (cornerNode up l s j) = (chainCycle up l s).get j := by
  decide +kernel

/-- The arcs of a chain, listed. -/
def arcList (up l : Bool) (P : List (Fin 5)) (R : Fin 3 → Fin 18 → ℤ) (c d : Fin 3) :
    List ((Node × ℕ) × (Node × ℕ)) :=
  (List.range P.length).flatMap fun k =>
    ((List.finRange _).filter fun v => levelParts up l P R c d k v).map
        (fun v => ((v, 2 * k), (v, 2 * k + 1))) ++
      ((List.finRange _).filter fun v => levelParts up l P R c d (k + 1) v).map
        (fun v => ((v, 2 * k + 1), (v, 2 * k + 2))) ++
      ((List.finRange _).filter fun j =>
          PartsOn up l (P.getD k 0) (weightAfter up l (P.take k) R) c d j).map
        fun j => ((cornerNode up l _ j, 2 * k + 1), (cornerNode up l _ (j + 1), 2 * k + 1))

/-- The listed arcs are the arcs. -/
theorem mem_arcList {up l : Bool} {P : List (Fin 5)} {R : Fin 3 → Fin 18 → ℤ} {c d : Fin 3}
    {a b : Node × ℕ} : (a, b) ∈ arcList up l P R c d ↔
      LevelArc (levelParts up l P R c d) (sideParts up l P R c d) P.length a b := by
  have node : ∀ {s j v}, (chainCycle up l s).get j = (saddlePoints true).get v →
      cornerNode up l s j = v := fun h =>
    saddlePoints_get_injective true ((get_cornerNode up l _ _).trans h)
  simp only [arcList, List.mem_flatMap, List.mem_range, List.mem_append, List.mem_map,
    List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨k, hk, (⟨v, hv, rfl, rfl⟩ | ⟨v, hv, rfl, rfl⟩) | ⟨j, hj, rfl, rfl⟩⟩
    exacts [.lower k v hk hv, .upper k v hk hv,
      .side k _ _ hk ⟨j, (get_cornerNode up l _ j).symm, (get_cornerNode up l _ (j + 1)).symm, hj⟩]
  · rintro (⟨k, v, hk, hv⟩ | ⟨k, v, hk, hv⟩ | ⟨k, v, w, hk, j, hv, hw, hj⟩)
    exacts [⟨k, hk, .inl (.inl ⟨v, hv, rfl, rfl⟩)⟩, ⟨k, hk, .inl (.inr ⟨v, hv, rfl, rfl⟩)⟩,
      ⟨k, hk, .inr ⟨j, hj, by rw [node hv], by rw [node hw]⟩⟩]

/-- One round of following the arcs from the points reached. -/
def follow (arcs : List ((Node × ℕ) × (Node × ℕ))) (pts : List (Node × ℕ)) : List (Node × ℕ) :=
  arcs.foldl (fun s a => if a.1 ∈ s then s.insert a.2 else if a.2 ∈ s then s.insert a.1 else s) pts

/-- What is reached is joined. -/
theorem eqvGen_of_mem_follow {R : Node × ℕ → Node × ℕ → Prop} {x : Node × ℕ} :
    ∀ (arcs : List ((Node × ℕ) × (Node × ℕ))) {pts : List (Node × ℕ)},
      (∀ a ∈ arcs, R a.1 a.2) → (∀ y ∈ pts, Relation.EqvGen R x y) →
        ∀ y ∈ follow arcs pts, Relation.EqvGen R x y
  | [], _, _, hp => hp
  | a :: arcs, pts, ha, hp => by
    refine eqvGen_of_mem_follow arcs (fun b hb => ha b (List.mem_cons_of_mem _ hb)) ?_
    intro y hy
    have h := Relation.EqvGen.rel _ _ (ha a List.mem_cons_self)
    dsimp only at hy
    split_ifs at hy with h₁ h₂
    · rcases List.mem_insert_iff.1 hy with rfl | hy
      exacts [(hp _ h₁).trans _ _ _ h, hp y hy]
    · rcases List.mem_insert_iff.1 hy with rfl | hy
      exacts [(hp _ h₂).trans _ _ _ (h.symm _ _), hp y hy]
    · exact hp y hy

/-- The points that five rounds there and back reach from one. -/
def reached (arcs : List ((Node × ℕ) × (Node × ℕ))) (root : Node × ℕ) : List (Node × ℕ) :=
  (follow (arcs.reverse ++ arcs))^[5] [root]

/-- What is reached from a point is joined to it. -/
theorem eqvGen_of_mem_reached {R : Node × ℕ → Node × ℕ → Prop}
    {arcs : List ((Node × ℕ) × (Node × ℕ))} (ha : ∀ a ∈ arcs, R a.1 a.2) {x y : Node × ℕ}
    (hy : y ∈ reached arcs x) : Relation.EqvGen R x y := by
  suffices h : ∀ n, ∀ y ∈ (follow (arcs.reverse ++ arcs))^[n] [x], Relation.EqvGen R x y from
    h _ y hy
  intro n
  induction n with
  | zero =>
    intro y hy
    rw [List.mem_singleton.1 hy]
    exact .refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact eqvGen_of_mem_follow _ (fun a h => ha a (by simpa using h)) ih

/-- An arc at an end of a chain is over a point parted there. -/
theorem parted_of_touches {A : ℕ → Node → Prop} {B : ℕ → Node → Node → Prop} {L : ℕ} {v : Node}
    {u : Bool} (h : ∃ z, LevelArc A B (L + 1) (v, endLevel L u) z ∨
      LevelArc A B (L + 1) z (v, endLevel L u)) : A (if u then L + 1 else 0) v := by
  obtain ⟨z, hz⟩ := h
  have key : ∀ a b, LevelArc A B (L + 1) a b → ∀ x, (x = a ∨ x = b) →
      (x.2 = 0 → A 0 x.1) ∧ (x.2 = 2 * (L + 1) → A (L + 1) x.1) := by
    rintro a b (⟨k, p, hk, hp⟩ | ⟨k, p, hk, hp⟩ | ⟨k, p, q, hk, hp⟩) x (rfl | rfl) <;>
      refine ⟨fun e => ?_, fun e => ?_⟩ <;> dsimp only at e ⊢
    all_goals first | omega | skip
    · rwa [show k = 0 by omega] at hp
    · rwa [show k + 1 = L + 1 by omega] at hp
  have := hz.elim (fun h => key _ _ h _ (.inl rfl)) fun h => key _ _ h _ (.inr rfl)
  cases u
  exacts [this.1 rfl, this.2 rfl]

/-- The corner at the top to which all arcs lead. -/
def rootNode (up l : Bool) : Node :=
  bif up then bif l then ⟨4, by decide⟩ else ⟨5, by decide⟩
  else bif l then ⟨10, by decide⟩ else ⟨11, by decide⟩

/-- All arcs lead to one point at the top. -/
def HasOnePath (up l : Bool) (s : Fin 5) (P : List (Fin 5)) (c d : Fin 3) : Prop :=
  ∀ a ∈ arcList up l (s :: P) (baseWeight l) c d,
    a.1 ∈ reached (arcList up l (s :: P) (baseWeight l) c d) (rootNode up l, 2 * (P.length + 1))

instance (up l : Bool) (s : Fin 5) (P : List (Fin 5)) (c d : Fin 3) :
    Decidable (HasOnePath up l s P c d) := by
  unfold HasOnePath
  infer_instance

/-- The last role does not part from the others. -/
theorem arcList_two (up l : Bool) (P : List (Fin 5)) (c : Fin 3) :
    arcList up l P (baseWeight l) c 2 = [] := by
  have hm : ∀ s, (2 : Fin 3) ∉ member l s := by
    revert l
    decide
  have hw : ∀ P, weightAfter up l P (baseWeight l) 2 = 0 := fun P => by
    induction P using List.reverseRecOn with
    | nil => rfl
    | append_singleton P s ih =>
      rw [weightAfter, List.foldl_append, List.foldl_cons, List.foldl_nil, moved, if_neg (hm s)]
      exact ih
  have hp : ∀ L : List (Finset (Fin 3)), (∀ t ∈ L, 2 ∉ t) → ¬PartedList L c 2 :=
    fun L h ⟨_, t, ht, h₂, _⟩ => h t ht h₂
  refine List.eq_nil_iff_forall_not_mem.2 fun ⟨a, b⟩ hx => ?_
  have hn : ∀ k v, ¬levelParts up l P (baseWeight l) c 2 k v := fun k v => hp _ <| by
    simp [hw]
  rcases mem_arcList.1 hx with ⟨k, v, -, hv⟩ | ⟨k, v, -, hv⟩ | ⟨k, v, w, -, j, -, -, hj⟩
  · exact hn _ _ hv
  · exact hn _ _ hv
  · have hs : ∀ R : Fin 3 → Fin 18 → ℤ, R 2 = 0 →
        2 ∉ Finset.univ.filter fun c => sideValue up l (P.getD k 0) (R c) j ≠ 0 := fun R h => by
      rw [Finset.mem_filter, h, sideValue, Pi.zero_apply, neg_zero, Bool.cond_self]
      exact fun k => k.2 rfl
    refine hp _ ?_ hj
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨hs _ (hw _), hs _ ((if_neg (hm _)).trans (hw _)), hm _⟩

/-- In both chains they do. -/
theorem path_table (up l : Bool) (c d : Fin 3) :
    HasOnePath up l 0 thickTail c d ∧ HasOnePath up l 2 circleTail c d := by
  have two : ∀ up l : Bool, HasOnePath up l 0 thickTail 0 1 ∧ HasOnePath up l 2 circleTail 0 1 := by
    decide +kernel
  have key : ∀ c d : Fin 3, c < d →
      HasOnePath up l 0 thickTail c d ∧ HasOnePath up l 2 circleTail c d := by
    intro c d h
    obtain rfl | ⟨rfl, rfl⟩ : d = 2 ∨ c = 0 ∧ d = 1 := by omega
    · simp [HasOnePath, arcList_two]
    · exact two up l
  have comm : ∀ P R, arcList up l P R c d = arcList up l P R d c := fun P R => by
    have h : ∀ L : List (Finset (Fin 3)), PartedList L c d ↔ PartedList L d c := fun _ => and_comm
    simp only [arcList, levelParts, PartsAt, PartsOn, h]
  rcases lt_trichotomy c d with h | rfl | h
  · exact key c d h
  · simp [HasOnePath, arcList, PartsAt, PartsOn, PartedList]
  · simp only [HasOnePath, comm]
    exact key d c h

/-- **The ends of one path.**  The points of the planes that a chain joins are those parted
there. -/
theorem leadsOut_of_hasOnePath {up l : Bool} {s : Fin 5} {P : List (Fin 5)} {c d : Fin 3}
    (h : HasOnePath up l s P c d) :
    LeadsOut (levelParts up l (s :: P) (baseWeight l) c d)
        (sideParts up l (s :: P) (baseWeight l) c d) P.length ∧
      ∀ v w u t, Relation.EqvGen (LevelArc (levelParts up l (s :: P) (baseWeight l) c d)
          (sideParts up l (s :: P) (baseWeight l) c d) (P.length + 1))
          (v, endLevel P.length u) (w, endLevel P.length t) ↔
        v = w ∧ u = t ∨
          PartsAt (if u then weightAfter up l (s :: P) (baseWeight l) else baseWeight l) c d v ∧
            PartsAt (if t then weightAfter up l (s :: P) (baseWeight l) else baseWeight l)
              c d w := by
  set A := levelParts up l (s :: P) (baseWeight l) c d
  set B := sideParts up l (s :: P) (baseWeight l) c d
  have hA : ∀ (u : Bool) v, A (if u then P.length + 1 else 0) v ↔
      PartsAt (if u then weightAfter up l (s :: P) (baseWeight l) else baseWeight l) c d v := by
    intro u v
    cases u
    · exact Iff.rfl
    · simp only [A, levelParts, if_true]
      rw [List.take_of_length_le (by simp)]
  have root : ∀ a b, LevelArc A B (P.length + 1) a b →
      Relation.EqvGen (LevelArc A B (P.length + 1)) (rootNode up l, 2 * (P.length + 1)) a :=
    fun a b hab => eqvGen_of_mem_reached (fun a ha => mem_arcList.1 ha)
      (h (a, b) (mem_arcList.2 hab))
  refine ⟨fun a b hab => ⟨rootNode up l, true, (root a b hab).symm _ _⟩,
    fun v w u t => ⟨fun hj => ?_, fun hor => ?_⟩⟩
  · rcases eqvGen_touches hj with e | ⟨hv, hw⟩
    · refine .inl ⟨congrArg Prod.fst e, ?_⟩
      have := congrArg Prod.snd e
      cases u <;> cases t <;> simp_all [endLevel]
    exact .inr ⟨(hA u v).1 (parted_of_touches hv), (hA t w).1 (parted_of_touches hw)⟩
  · rcases hor with ⟨rfl, rfl⟩ | ⟨hv, hw⟩
    · exact .refl _
    have key : ∀ (u : Bool) v, A (if u then P.length + 1 else 0) v →
        Relation.EqvGen (LevelArc A B (P.length + 1)) (rootNode up l, 2 * (P.length + 1))
          (v, endLevel P.length u) := by
      intro u v hv
      cases u
      · exact root _ _ (.lower 0 v (Nat.succ_pos _) hv)
      · have hab := LevelArc.upper (A := A) (B := B) (L := P.length + 1) P.length v
          (Nat.lt_succ_self _) hv
        exact (root _ _ hab).trans _ _ _ (.rel _ _ hab)
    exact ((key u v ((hA u v).2 hv)).symm _ _).trans _ _ _ (key t w ((hA t w).2 hw))

/-- **The arcs of the two chains join the same points.** -/
theorem isArcPairing_chains {up l : Bool} {c d : Fin 3} {A A₁ : ℕ → ℝ × ℝ → Prop}
    {B B₁ : ℕ → ℝ × ℝ → ℝ × ℝ → Prop}
    (hc : IsContraction A B (thickTail.length + 1) nodePoint nodeOf
      (levelParts up l (0 :: thickTail) (baseWeight l) c d)
      (sideParts up l (0 :: thickTail) (baseWeight l) c d))
    (hc₁ : IsContraction A₁ B₁ (circleTail.length + 1) nodePoint nodeOf
      (levelParts up l (2 :: circleTail) (baseWeight l) c d)
      (sideParts up l (2 :: circleTail) (baseWeight l) c d)) (h₀ : A 0 = A₁ 0) :
    IsArcPairing (Relation.Map (LevelArc A B (thickTail.length + 1))
        (levelPoint thickTail.length) (levelPoint thickTail.length))
      (Relation.Map (LevelArc A₁ B₁ (circleTail.length + 1)) (levelPoint circleTail.length)
        (levelPoint circleTail.length)) := by
  obtain ⟨h, hs⟩ := leadsOut_of_hasOnePath (path_table up l c d).1
  obtain ⟨h', hs'⟩ := leadsOut_of_hasOnePath (path_table up l c d).2
  exact isArcPairing_of_contraction hc hc₁ h₀ h h' fun v w u t => by
    rw [hs, hs', weightAfter_chains]

end FloerLinks.StandardAntiBigon
