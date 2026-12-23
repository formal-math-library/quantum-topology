/-
Quantities of Gauss diagrams that some of the Reidemeister moves keep and others change.
-/
import Canon.Lemmas.GaussDiagram.ThirdMove

/-!
# What each Reidemeister move on Gauss diagrams does

Each of the three moves is needed.  This file proves, for any Gauss diagrams:

* the number of arrows grows by one in a first move and by two in a second move, and stays in a
  third move and in a renumbering, so that its parity is kept along renumberings, second and
  third moves, and it cannot decrease along steps taken forwards;
* the number of arrows between different circles is kept by renumberings, first and third moves;
* the words read along the circles, with one letter of order two for the tails and another one
  for the heads of the arrows between different circles, have a product in the symmetric group
  on three letters whose triviality is kept by renumberings, first and second moves, while a
  third move exchanges two neighbouring letters.
-/

namespace GaussDiagramB

variable {n : ℕ}

/-! ### The number of arrows -/

/-- A renumbering keeps the number of arrows. -/
theorem arrows_eq_of_iso {D D' : GaussDiagramB n} (h : D.Iso D') : D'.arrows = D.arrows := by
  obtain ⟨-, σ, -⟩ := h
  simpa using (Fintype.card_congr σ).symm

/-- A first move adds one arrow. -/
theorem arrows_eq_of_isOmega1Move {D D' : GaussDiagramB n} (h : VirtualEquiv.IsOmega1Move D D') :
    D'.arrows = D.arrows + 1 := by
  obtain ⟨a, ι, hι, -, hsub⟩ := h
  have h1 : (Finset.univ.image ι).card = D.arrows := by
    rw [Finset.card_image_of_injective _ hsub.1, Finset.card_univ, Fintype.card_fin]
  have h2 : Finset.univ.image ι = Finset.univ.erase a := by
    ext x
    simp [hι x]
  rw [h2, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin] at h1
  have := a.pos
  omega

/-- A second move adds two arrows. -/
theorem arrows_eq_of_isOmega2Move {D D' : GaussDiagramB n} (h : VirtualEquiv.IsOmega2Move D D') :
    D'.arrows = D.arrows + 2 := by
  obtain ⟨a, b, ι, hab, hι, -, -, -, hsub⟩ := h
  have h1 : (Finset.univ.image ι).card = D.arrows := by
    rw [Finset.card_image_of_injective _ hsub.1, Finset.card_univ, Fintype.card_fin]
  have h2 : Finset.univ.image ι = (Finset.univ.erase a).erase b := by
    ext x
    simp [hι x, and_comm]
  rw [h2, Finset.card_erase_of_mem (by simp [hab.symm]),
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin] at h1
  have h3 : 2 ≤ D'.arrows := by
    have : ({a, b} : Finset (Fin D'.arrows)).card ≤ Fintype.card (Fin D'.arrows) :=
      Finset.card_le_univ _
    rwa [Finset.card_pair hab, Fintype.card_fin] at this
  omega

/-- A third move keeps the number of arrows. -/
theorem arrows_eq_of_isOmega3Move {D D' : GaussDiagramB n} (h : VirtualEquiv.IsOmega3Move D D') :
    D'.arrows = D.arrows := by
  obtain ⟨-, -, -, -, σ, -⟩ := h
  simpa using (Fintype.card_congr σ).symm

/-- A step, taken forwards, does not remove arrows. -/
theorem arrows_le_of_step {D D' : GaussDiagramB n} (h : VirtualEquiv.Step D D') :
    D.arrows ≤ D'.arrows := by
  rcases h with h | h | h | h
  · exact (arrows_eq_of_iso h).ge
  · rw [arrows_eq_of_isOmega1Move h]
    exact Nat.le_succ _
  · rw [arrows_eq_of_isOmega2Move h]
    exact Nat.le_add_right _ _
  · exact (arrows_eq_of_isOmega3Move h).ge

/-- Along a chain of steps that are all taken forwards the number of arrows does not decrease. -/
theorem arrows_le_of_reflTransGen_step {D D' : GaussDiagramB n}
    (h : Relation.ReflTransGen VirtualEquiv.Step D D') : D.arrows ≤ D'.arrows := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans (arrows_le_of_step h)

/-- Along a chain of renumberings, second and third moves, in either direction, the parity of the
number of arrows does not change: only a first move changes it. -/
theorem arrows_mod_two_eq_of_eqvGen {D D' : GaussDiagramB n}
    (h : Relation.EqvGen (fun A B : GaussDiagramB n =>
      A.Iso B ∨ VirtualEquiv.IsOmega2Move A B ∨ VirtualEquiv.IsOmega3Move A B) D D') :
    D.arrows % 2 = D'.arrows % 2 := by
  induction h with
  | rel A B h =>
    rcases h with h | h | h
    · rw [arrows_eq_of_iso h]
    · rw [arrows_eq_of_isOmega2Move h, Nat.add_mod_right]
    · rw [arrows_eq_of_isOmega3Move h]
  | refl A => rfl
  | symm A B _ ih => exact ih.symm
  | trans A B C _ _ ih ih' => exact ih.trans ih'

/-! ### Ends on circles -/

/-- An arrow end lies on one circle only. -/
theorem circle_eq_of_mem (D : GaussDiagramB n) {e : Fin D.arrows × Bool} {i j : Fin n}
    (hi : e ∈ D.circle i) (hj : e ∈ D.circle j) : i = j := by
  obtain ⟨k, hk⟩ := D.mem_iff e
  rw [(hk i).1 hi, (hk j).1 hj]

/-- Every arrow end lies on a circle. -/
theorem exists_mem_circle_of_end (D : GaussDiagramB n) (e : Fin D.arrows × Bool) :
    ∃ i, e ∈ D.circle i := by
  obtain ⟨k, hk⟩ := D.mem_iff e
  exact ⟨k, (hk k).2 rfl⟩

/-- The end after an end of a circle lies on the same circle. -/
theorem next_mem_circle (D : GaussDiagramB n) {i : Fin n} {x : Fin D.arrows × Bool}
    (hx : x ∈ D.circle i) : D.next x ∈ D.circle i := by
  rw [D.next_eq_cycle_next hx]
  exact Cycle.next_mem _ _ _ _

/-- Neighbours lie on the same circle. -/
theorem mem_circle_iff_of_adjacent {D : GaussDiagramB n} {x y : Fin D.arrows × Bool}
    (h : D.Adjacent x y) (i : Fin n) : x ∈ D.circle i ↔ y ∈ D.circle i := by
  have key : ∀ u v : Fin D.arrows × Bool, D.next u = v →
      (u ∈ D.circle i ↔ v ∈ D.circle i) := by
    intro u v huv
    refine ⟨fun hu => huv ▸ D.next_mem_circle hu, fun hv => ?_⟩
    obtain ⟨j, hj⟩ := D.exists_mem_circle_of_end u
    exact D.circle_eq_of_mem (huv ▸ D.next_mem_circle hj) hv ▸ hj
  rcases h with h | h
  · exact key x y h
  · exact (key y x h).symm

/-- Two ends of which one follows the other are neighbours. -/
theorem adjacent_of_follows {D : GaussDiagramB n} {o : ℤˣ} {x y : Fin D.arrows × Bool}
    (h : D.Follows o x y) : D.Adjacent x y := by
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · exact Or.inl h
  · exact Or.inr h

/-- An entry of a filtered cyclic word is an entry of the cyclic word. -/
private theorem mem_of_mem_filterCycle {α : Type*} (p : α → Bool) (s : Cycle α) (x : α)
    (h : x ∈ filterCycle p s) : x ∈ s := by
  induction s using Quotient.inductionOn' with
  | h l => exact (List.mem_filter.1 h).1

/-- An end lies on a circle of a subdiagram exactly if its image lies on that circle of the
larger diagram. -/
theorem mem_circle_iff_of_isSubdiagram {D D' : GaussDiagramB n} {ι : Fin D.arrows → Fin D'.arrows}
    (h : IsSubdiagram D D' ι) (e : Fin D.arrows × Bool) (i : Fin n) :
    (ι e.1, e.2) ∈ D'.circle i ↔ e ∈ D.circle i := by
  have key : ∀ j, e ∈ D.circle j → (ι e.1, e.2) ∈ D'.circle j := by
    intro j he
    have h1 : Prod.map ι id e ∈ (D.circle j).map (Prod.map ι id) := Cycle.mem_map.2 ⟨e, he, rfl⟩
    rw [h.2.1 j] at h1
    exact mem_of_mem_filterCycle _ _ _ h1
  refine ⟨fun he => ?_, key i⟩
  obtain ⟨j, hj⟩ := D.exists_mem_circle_of_end e
  exact D'.circle_eq_of_mem (key j hj) he ▸ hj

/-- A renumbering carries the ends on the circle `i` to the ends on the circle `ρ i`. -/
theorem mem_circle_iff_of_map_eq {D D' : GaussDiagramB n} {ρ : Equiv.Perm (Fin n)}
    {σ : Fin D.arrows ≃ Fin D'.arrows}
    (h : ∀ i, (D.circle i).map (Prod.map σ id) = D'.circle (ρ i)) (e : Fin D.arrows × Bool)
    (i : Fin n) : (σ e.1, e.2) ∈ D'.circle (ρ i) ↔ e ∈ D.circle i := by
  have key : ∀ j, e ∈ D.circle j → (σ e.1, e.2) ∈ D'.circle (ρ j) := by
    intro j he
    rw [← h j]
    exact Cycle.mem_map.2 ⟨e, he, rfl⟩
  refine ⟨fun he => ?_, key i⟩
  obtain ⟨j, hj⟩ := D.exists_mem_circle_of_end e
  exact ρ.injective (D'.circle_eq_of_mem (key j hj) he) ▸ hj

/-- The exchange of two ends of one circle keeps every end on its circle. -/
private theorem swap_mem_circle_iff_of_adjacent (D : GaussDiagramB n) {u v : Fin D.arrows × Bool}
    (h : D.Adjacent u v) (e : Fin D.arrows × Bool) (i : Fin n) :
    Equiv.swap u v e ∈ D.circle i ↔ e ∈ D.circle i := by
  by_cases heu : e = u
  · rw [heu, Equiv.swap_apply_left]
    exact (mem_circle_iff_of_adjacent h i).symm
  · by_cases hev : e = v
    · rw [hev, Equiv.swap_apply_right]
      exact mem_circle_iff_of_adjacent h i
    · rw [Equiv.swap_apply_of_ne_of_ne heu hev]

/-- A third move keeps every arrow end on its circle, up to the renumbering of the arrows. -/
theorem exists_mem_circle_iff_of_isOmega3Move {D D' : GaussDiagramB n}
    (h : VirtualEquiv.IsOmega3Move D D') :
    ∃ σ : Fin D.arrows ≃ Fin D'.arrows, ∀ (e : Fin D.arrows × Bool) (i : Fin n),
      (σ e.1, e.2) ∈ D'.circle i ↔ e ∈ D.circle i := by
  obtain ⟨a, b, c, o, σ, -, -, -, h₁, h₂, h₃, hc, -⟩ := h
  have hts : ∀ (e : Fin D.arrows × Bool) (i : Fin n),
      triangleSwap a b c e ∈ D.circle i ↔ e ∈ D.circle i := by
    intro e i
    unfold triangleSwap
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      swap_mem_circle_iff_of_adjacent D (adjacent_of_follows h₁),
      swap_mem_circle_iff_of_adjacent D (adjacent_of_follows h₂),
      swap_mem_circle_iff_of_adjacent D (adjacent_of_follows h₃)]
  refine ⟨σ, fun e i => ?_⟩
  rw [hc i, Cycle.mem_map]
  constructor
  · rintro ⟨e', he', heq⟩
    have : triangleSwap a b c e' = e :=
      Prod.ext (σ.injective (congrArg Prod.fst heq :)) (congrArg Prod.snd heq :)
    rw [← this]
    exact (hts e' i).2 he'
  · intro he
    refine ⟨(triangleSwap a b c).symm e, ?_, ?_⟩
    · rw [← hts, Equiv.apply_symm_apply]
      exact he
    · simp only [Function.comp_apply, Equiv.apply_symm_apply]
      rfl

/-! ### The arrows between different circles -/

/-- The number of arrows whose two ends lie on different circles. -/
def mixedArrows (D : GaussDiagramB n) : ℕ :=
  (Finset.univ.filter fun a : Fin D.arrows =>
    ¬ ∃ i, tail a ∈ D.circle i ∧ head a ∈ D.circle i).card

/-- A bijection between the arrows that carries the ends on the circle `i` to the ends on the
circle `ρ i` keeps the number of arrows between different circles. -/
theorem mixedArrows_eq_of_equiv {D D' : GaussDiagramB n} (ρ : Equiv.Perm (Fin n))
    (σ : Fin D.arrows ≃ Fin D'.arrows)
    (h : ∀ (e : Fin D.arrows × Bool) (i : Fin n), (σ e.1, e.2) ∈ D'.circle (ρ i) ↔ e ∈ D.circle i) :
    D'.mixedArrows = D.mixedArrows := by
  unfold mixedArrows
  refine (Finset.card_equiv σ fun a => ?_).symm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_iff_not]
  constructor
  · rintro ⟨i, h₁, h₂⟩
    exact ⟨ρ i, (h (tail a) i).2 h₁, (h (head a) i).2 h₂⟩
  · rintro ⟨i, h₁, h₂⟩
    refine ⟨ρ.symm i, (h (tail a) _).1 ?_, (h (head a) _).1 ?_⟩
    · rw [Equiv.apply_symm_apply]
      exact h₁
    · rw [Equiv.apply_symm_apply]
      exact h₂

/-- A first move keeps the number of arrows between different circles: the two ends of the new
arrow are neighbours, so they lie on one circle. -/
theorem mixedArrows_eq_of_isOmega1Move {D D' : GaussDiagramB n}
    (h : VirtualEquiv.IsOmega1Move D D') : D'.mixedArrows = D.mixedArrows := by
  obtain ⟨a, ι, hι, hadj, hsub⟩ := h
  unfold mixedArrows
  rw [← Finset.card_image_of_injective _ hsub.1]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hx
    have hxa : x ≠ a := by
      rintro rfl
      obtain ⟨i, hi⟩ := D'.exists_mem_circle_of_end (tail x)
      exact hx ⟨i, hi, (mem_circle_iff_of_adjacent hadj i).1 hi⟩
    obtain ⟨y, rfl⟩ := (hι x).2 hxa
    refine ⟨y, fun ⟨i, h₁, h₂⟩ => hx ⟨i, ?_, ?_⟩, rfl⟩
    · exact (mem_circle_iff_of_isSubdiagram hsub (tail y) i).2 h₁
    · exact (mem_circle_iff_of_isSubdiagram hsub (head y) i).2 h₂
  · rintro ⟨y, hy, rfl⟩ ⟨i, h₁, h₂⟩
    exact hy ⟨i, (mem_circle_iff_of_isSubdiagram hsub (tail y) i).1 h₁,
      (mem_circle_iff_of_isSubdiagram hsub (head y) i).1 h₂⟩

/-- Along a chain of renumberings, first and third moves, in either direction, the number of
arrows between different circles does not change: only a second move changes it. -/
theorem mixedArrows_eq_of_eqvGen {D D' : GaussDiagramB n}
    (h : Relation.EqvGen (fun A B : GaussDiagramB n =>
      A.Iso B ∨ VirtualEquiv.IsOmega1Move A B ∨ VirtualEquiv.IsOmega3Move A B) D D') :
    D.mixedArrows = D'.mixedArrows := by
  induction h with
  | rel A B h =>
    rcases h with h | h | h
    · obtain ⟨ρ, σ, hc, -⟩ := h
      exact (mixedArrows_eq_of_equiv ρ σ (mem_circle_iff_of_map_eq hc)).symm
    · exact (mixedArrows_eq_of_isOmega1Move h).symm
    · obtain ⟨σ, hσ⟩ := exists_mem_circle_iff_of_isOmega3Move h
      exact (mixedArrows_eq_of_equiv 1 σ hσ).symm
  | refl A => rfl
  | symm A B _ ih => exact ih.symm
  | trans A B C _ _ ih ih' => exact ih.trans ih'

/-! ### The words of the arrows between different circles -/

/-- The letter of an arrow end read on the circle `i`, an element of the symmetric group on three
letters: the identity if the other end of its arrow lies on the circle `i` too, and otherwise one
transposition for a tail and another one for a head. -/
def mixedLetter (D : GaussDiagramB n) (i : Fin n) (e : Fin D.arrows × Bool) :
    Equiv.Perm (Fin 3) :=
  if (e.1, !e.2) ∈ D.circle i then 1 else if e.2 then Equiv.swap 1 2 else Equiv.swap 0 1

/-- The words of all the circles are trivial: along every circle, read from any of its points, the
product of the letters of the arrow ends is the identity. -/
def MixedWordsTrivial (D : GaussDiagramB n) : Prop :=
  ∀ (i : Fin n) (l : List (Fin D.arrows × Bool)),
    D.circle i = (l : Cycle (Fin D.arrows × Bool)) → (l.map (D.mixedLetter i)).prod = 1

/-- In a group, whether the product of a word is trivial does not depend on where the reading of
the cyclic word starts. -/
private theorem prod_eq_one_iff_of_isRotated {G : Type*} [Group G] {l l' : List G}
    (h : l ~r l') : l.prod = 1 ↔ l'.prod = 1 := by
  constructor
  · intro hl
    obtain ⟨k, rfl⟩ := h
    exact List.prod_rotate_eq_one_of_prod_eq_one hl k
  · intro hl
    obtain ⟨k, rfl⟩ := h.symm
    exact List.prod_rotate_eq_one_of_prod_eq_one hl k

/-- Leaving out entries with trivial letters does not change the product of a word. -/
private theorem prod_map_filter_eq {α G : Type*} [Monoid G] (f : α → G) (p : α → Bool)
    (l : List α) (h : ∀ e ∈ l, p e = false → f e = 1) :
    ((l.filter p).map f).prod = (l.map f).prod := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have ih' := ih fun e he => h e (List.mem_cons_of_mem _ he)
    cases hp : p x with
    | true => rw [List.filter_cons_of_pos hp, List.map_cons, List.prod_cons, ih', List.map_cons,
        List.prod_cons]
    | false =>
      rw [List.filter_cons_of_neg (by rw [hp]; exact Bool.false_ne_true), ih', List.map_cons,
        List.prod_cons, h x List.mem_cons_self hp, one_mul]

/-- Every cyclic word is the cyclic word of a list. -/
private theorem exists_coe_eq {α : Type*} (s : Cycle α) : ∃ l : List α, s = (l : Cycle α) :=
  ⟨Quotient.out s, (Quotient.out_eq s).symm⟩

/-- The letter of an end of a subdiagram is the letter of its image in the larger diagram. -/
private theorem mixedLetter_of_isSubdiagram {D D' : GaussDiagramB n}
    {ι : Fin D.arrows → Fin D'.arrows} (h : IsSubdiagram D D' ι) (i : Fin n)
    (e : Fin D.arrows × Bool) :
    D'.mixedLetter i (Prod.map ι id e) = D.mixedLetter i e := by
  unfold mixedLetter
  have := mem_circle_iff_of_isSubdiagram h (e.1, !e.2) i
  simp only [Prod.map_fst, Prod.map_snd, id_eq]
  by_cases he : (e.1, !e.2) ∈ D.circle i
  · rw [if_pos he, if_pos (this.2 he)]
  · rw [if_neg he, if_neg fun h' => he (this.1 h')]

/-- The word of a circle of a subdiagram is trivial exactly if the word of that circle of the
larger diagram is, read without the ends of the arrows outside the subdiagram. -/
private theorem prod_eq_one_iff_of_isSubdiagram {D D' : GaussDiagramB n}
    {ι : Fin D.arrows → Fin D'.arrows} (h : IsSubdiagram D D' ι) (i : Fin n)
    {l : List (Fin D.arrows × Bool)} {l' : List (Fin D'.arrows × Bool)}
    (hl : D.circle i = (l : Cycle (Fin D.arrows × Bool)))
    (hl' : D'.circle i = (l' : Cycle (Fin D'.arrows × Bool))) :
    (l.map (D.mixedLetter i)).prod = 1 ↔
      (((l'.filter fun e => decide (∃ b, ι b = e.1)).map (D'.mixedLetter i)).prod = 1) := by
  have h₁ := h.2.1 i
  rw [hl, hl'] at h₁
  have h₂ : l.map (Prod.map ι id) ~r l'.filter fun e => decide (∃ b, ι b = e.1) :=
    Cycle.coe_eq_coe.1 h₁
  have h₃ : l.map (D.mixedLetter i) = (l.map (Prod.map ι id)).map (D'.mixedLetter i) := by
    rw [List.map_map]
    exact List.map_congr_left fun e _ => (mixedLetter_of_isSubdiagram h i e).symm
  rw [h₃]
  exact prod_eq_one_iff_of_isRotated (h₂.map _)

/-- The words of a subdiagram are trivial exactly if those of the larger diagram are, as soon as
on every circle of the larger diagram, read from a suitable point, the ends of the arrows outside
the subdiagram do not matter for the triviality of the word. -/
private theorem mixedWordsTrivial_iff_of_isSubdiagram {D D' : GaussDiagramB n}
    {ι : Fin D.arrows → Fin D'.arrows} (h : IsSubdiagram D D' ι)
    (H : ∀ i, ∃ l' : List (Fin D'.arrows × Bool),
      D'.circle i = (l' : Cycle (Fin D'.arrows × Bool)) ∧
        ((((l'.filter fun e => decide (∃ b, ι b = e.1)).map (D'.mixedLetter i)).prod = 1) ↔
          (l'.map (D'.mixedLetter i)).prod = 1)) :
    D.MixedWordsTrivial ↔ D'.MixedWordsTrivial := by
  constructor
  · intro hD i l'' hl''
    obtain ⟨l', hl', hiff⟩ := H i
    obtain ⟨l, hl⟩ := exists_coe_eq (D.circle i)
    have hrot : l' ~r l'' := Cycle.coe_eq_coe.1 (hl'.symm.trans hl'')
    rw [← prod_eq_one_iff_of_isRotated (hrot.map _), ← hiff,
      ← prod_eq_one_iff_of_isSubdiagram h i hl hl']
    exact hD i l hl
  · intro hD' i l hl
    obtain ⟨l', hl', hiff⟩ := H i
    rw [prod_eq_one_iff_of_isSubdiagram h i hl hl', hiff]
    exact hD' i l' hl'

/-- A first move keeps the triviality of the words: the two ends of the new arrow lie on one
circle, so their letters are trivial. -/
theorem mixedWordsTrivial_iff_of_isOmega1Move {D D' : GaussDiagramB n}
    (h : VirtualEquiv.IsOmega1Move D D') : D.MixedWordsTrivial ↔ D'.MixedWordsTrivial := by
  obtain ⟨a, ι, hι, hadj, hsub⟩ := h
  refine mixedWordsTrivial_iff_of_isSubdiagram hsub fun i => ?_
  obtain ⟨l', hl'⟩ := exists_coe_eq (D'.circle i)
  refine ⟨l', hl', ?_⟩
  rw [prod_map_filter_eq]
  intro e he hp
  have hea : e.1 = a := by
    by_contra hne
    rw [decide_eq_false_iff_not] at hp
    exact hp ((hι e.1).2 hne)
  have hei : e ∈ D'.circle i := by
    rw [hl']
    exact he
  have hboth : tail a ∈ D'.circle i ∧ head a ∈ D'.circle i := by
    obtain ⟨x, b⟩ := e
    cases hea
    cases b
    · exact ⟨hei, (mem_circle_iff_of_adjacent hadj i).1 hei⟩
    · exact ⟨(mem_circle_iff_of_adjacent hadj i).2 hei, hei⟩
  unfold mixedLetter
  rw [if_pos]
  obtain ⟨x, b⟩ := e
  cases hea
  cases b
  · exact hboth.2
  · exact hboth.1

/-- If two neighbouring ends `u`, `v` of a circle have letters with product one and are the only
ends of that circle outside the subdiagram, then the circle can be read from `u`, and leaving the
two ends out does not change the triviality of its word. -/
private theorem exists_coe_eq_of_next (D' : GaussDiagramB n)
    (f : Fin D'.arrows × Bool → Equiv.Perm (Fin 3)) (p : Fin D'.arrows × Bool → Bool) (i : Fin n)
    {u v : Fin D'.arrows × Bool} (hu : u ∈ D'.circle i) (hnext : D'.next u = v) (hne : u ≠ v)
    (hf : f u * f v = 1) (hpu : p u = false) (hpv : p v = false)
    (honly : ∀ e ∈ D'.circle i, p e = false → e = u ∨ e = v) :
    ∃ l' : List (Fin D'.arrows × Bool), D'.circle i = (l' : Cycle (Fin D'.arrows × Bool)) ∧
      ((((l'.filter p).map f).prod = 1) ↔ (l'.map f).prod = 1) := by
  obtain ⟨r, hr⟩ := D'.exists_circle_eq_of_next_eq hu hnext hne
  refine ⟨u :: v :: r, hr, ?_⟩
  have hnd : (u :: v :: r).Nodup := by
    have := D'.nodup i
    rw [hr] at this
    exact this
  have hfr : ((r.filter p).map f).prod = (r.map f).prod := by
    refine prod_map_filter_eq f p r fun e he hp => ?_
    exfalso
    have hmem : e ∈ D'.circle i := by
      rw [hr]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)
    rcases honly e hmem hp with rfl | rfl
    · exact (List.nodup_cons.1 hnd).1 (List.mem_cons_of_mem _ he)
    · exact (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).1 he
  rw [List.filter_cons_of_neg (by rw [hpu]; exact Bool.false_ne_true),
    List.filter_cons_of_neg (by rw [hpv]; exact Bool.false_ne_true), hfr, List.map_cons,
    List.map_cons, List.prod_cons, List.prod_cons, ← mul_assoc, hf, one_mul]

/-- The same for two neighbours in either order. -/
private theorem exists_coe_eq_of_adjacent (D' : GaussDiagramB n)
    (f : Fin D'.arrows × Bool → Equiv.Perm (Fin 3)) (p : Fin D'.arrows × Bool → Bool) (i : Fin n)
    {u v : Fin D'.arrows × Bool} (hu : u ∈ D'.circle i) (hadj : D'.Adjacent u v) (hne : u ≠ v)
    (hf : f u * f v = 1) (hpu : p u = false) (hpv : p v = false)
    (honly : ∀ e ∈ D'.circle i, p e = false → e = u ∨ e = v) :
    ∃ l' : List (Fin D'.arrows × Bool), D'.circle i = (l' : Cycle (Fin D'.arrows × Bool)) ∧
      ((((l'.filter p).map f).prod = 1) ↔ (l'.map f).prod = 1) := by
  rcases hadj with h | h
  · exact exists_coe_eq_of_next D' f p i hu h hne hf hpu hpv honly
  · exact exists_coe_eq_of_next D' f p i ((mem_circle_iff_of_adjacent (Or.inr h) i).1 hu) h hne.symm
      (mul_eq_one_comm.1 hf) hpv hpu fun e he hp => (honly e he hp).symm

/-- A second move keeps the triviality of the words: the tails of the two new arrows are
neighbours with the same letter of order two, and so are their heads. -/
theorem mixedWordsTrivial_iff_of_isOmega2Move {D D' : GaussDiagramB n}
    (h : VirtualEquiv.IsOmega2Move D D') : D.MixedWordsTrivial ↔ D'.MixedWordsTrivial := by
  obtain ⟨a, b, ι, hab, hι, -, hT, hH, hsub⟩ := h
  refine mixedWordsTrivial_iff_of_isSubdiagram hsub fun i => ?_
  have hp : ∀ e : Fin D'.arrows × Bool,
      decide (∃ y, ι y = e.1) = false ↔ (e.1 = a ∨ e.1 = b) := by
    intro e
    rw [decide_eq_false_iff_not, hι e.1]
    tauto
  -- the case of two ends of the same kind `t` on the circle, the other two ends elsewhere
  have pair : ∀ t : Bool, (a, t) ∈ D'.circle i → (a, !t) ∉ D'.circle i →
      D'.Adjacent (a, t) (b, t) → D'.Adjacent (a, !t) (b, !t) →
      ∃ l' : List (Fin D'.arrows × Bool), D'.circle i = (l' : Cycle (Fin D'.arrows × Bool)) ∧
        ((((l'.filter fun e => decide (∃ y, ι y = e.1)).map (D'.mixedLetter i)).prod = 1) ↔
          (l'.map (D'.mixedLetter i)).prod = 1) := by
    intro t hat hat' hadj hadj'
    have hbt' : (b, !t) ∉ D'.circle i := fun hb => hat' ((mem_circle_iff_of_adjacent hadj' i).2 hb)
    refine exists_coe_eq_of_adjacent D' _ _ i hat hadj
      (fun he => hab (congrArg Prod.fst he)) ?_ ((hp _).2 (Or.inl rfl)) ((hp _).2 (Or.inr rfl)) ?_
    · unfold mixedLetter
      rw [if_neg hat', if_neg hbt']
      cases t
      · exact Equiv.swap_mul_self _ _
      · exact Equiv.swap_mul_self _ _
    · rintro ⟨x, s⟩ he hpe
      have hs : s = t ∨ s = !t := by cases s <;> cases t <;> simp
      rcases (hp _).1 hpe with hx | hx
      · have hx' : x = a := hx
        rw [hx'] at he ⊢
        rcases hs with hs | hs
        · exact Or.inl (by rw [hs])
        · rw [hs] at he
          exact absurd he hat'
      · have hx' : x = b := hx
        rw [hx'] at he ⊢
        rcases hs with hs | hs
        · exact Or.inr (by rw [hs])
        · rw [hs] at he
          exact absurd he hbt'
  by_cases hiff : tail a ∈ D'.circle i ↔ head a ∈ D'.circle i
  · -- all four new ends on the circle, or none: their letters are trivial
    obtain ⟨l', hl'⟩ := exists_coe_eq (D'.circle i)
    refine ⟨l', hl', ?_⟩
    rw [prod_map_filter_eq]
    intro e he hpe
    have hall : ∀ x : Fin D'.arrows × Bool, (x.1 = a ∨ x.1 = b) →
        (x ∈ D'.circle i ↔ tail a ∈ D'.circle i) := by
      rintro ⟨x, s⟩ (hx | hx) <;> cases hx <;> cases s
      · exact Iff.rfl
      · exact hiff.symm
      · exact (mem_circle_iff_of_adjacent hT i).symm
      · exact (mem_circle_iff_of_adjacent hH i).symm.trans hiff.symm
    have hei : e ∈ D'.circle i := by
      rw [hl']
      exact he
    unfold mixedLetter
    rw [if_pos ((hall (e.1, !e.2) ((hp e).1 hpe)).2 ((hall e ((hp e).1 hpe)).1 hei))]
  · by_cases hta : tail a ∈ D'.circle i
    · exact pair false hta (fun hha => hiff ⟨fun _ => hha, fun _ => hta⟩) hT hH
    · have hha : head a ∈ D'.circle i := by
        by_contra hha
        exact hiff ⟨fun h' => absurd h' hta, fun h' => absurd h' hha⟩
      exact pair true hha hta hH hT

/-- A renumbering keeps the triviality of the words. -/
theorem mixedWordsTrivial_iff_of_iso {D D' : GaussDiagramB n} (h : D.Iso D') :
    D.MixedWordsTrivial ↔ D'.MixedWordsTrivial := by
  obtain ⟨ρ, σ, hc, -⟩ := h
  have hlet : ∀ (i : Fin n) (e : Fin D.arrows × Bool),
      D'.mixedLetter (ρ i) (Prod.map σ id e) = D.mixedLetter i e := by
    intro i e
    unfold mixedLetter
    have := mem_circle_iff_of_map_eq hc (e.1, !e.2) i
    simp only [Prod.map_fst, Prod.map_snd, id_eq]
    by_cases he : (e.1, !e.2) ∈ D.circle i
    · rw [if_pos he, if_pos (this.2 he)]
    · rw [if_neg he, if_neg fun h' => he (this.1 h')]
  have hmap : ∀ (i : Fin n) (l : List (Fin D.arrows × Bool)),
      D.circle i = (l : Cycle (Fin D.arrows × Bool)) →
        D'.circle (ρ i) = ((l.map (Prod.map σ id) : List _) : Cycle (Fin D'.arrows × Bool)) ∧
          ((l.map (Prod.map σ id)).map (D'.mixedLetter (ρ i))).prod =
            (l.map (D.mixedLetter i)).prod := by
    intro i l hl
    refine ⟨by rw [← hc i, hl]; rfl, ?_⟩
    rw [List.map_map]
    exact congrArg List.prod (List.map_congr_left fun e _ => hlet i e)
  constructor
  · intro hD i' l' hl'
    obtain ⟨l, hl⟩ := exists_coe_eq (D.circle (ρ.symm i'))
    obtain ⟨h1, h2⟩ := hmap _ l hl
    rw [Equiv.apply_symm_apply] at h1 h2
    have hrot : l.map (Prod.map σ id) ~r l' := Cycle.coe_eq_coe.1 (h1.symm.trans hl')
    rw [← prod_eq_one_iff_of_isRotated (hrot.map _), h2]
    exact hD _ l hl
  · intro hD' i l hl
    obtain ⟨h1, h2⟩ := hmap i l hl
    rw [← h2]
    exact hD' _ _ h1

/-- Along a chain of renumberings, first and second moves, in either direction, the triviality of
the words does not change: only a third move, which exchanges neighbouring letters, changes it. -/
theorem mixedWordsTrivial_iff_of_eqvGen {D D' : GaussDiagramB n}
    (h : Relation.EqvGen (fun A B : GaussDiagramB n =>
      A.Iso B ∨ VirtualEquiv.IsOmega1Move A B ∨ VirtualEquiv.IsOmega2Move A B) D D') :
    D.MixedWordsTrivial ↔ D'.MixedWordsTrivial := by
  induction h with
  | rel A B h =>
    rcases h with h | h | h
    · exact mixedWordsTrivial_iff_of_iso h
    · exact mixedWordsTrivial_iff_of_isOmega1Move h
    · exact mixedWordsTrivial_iff_of_isOmega2Move h
  | refl A => exact Iff.rfl
  | symm A B _ ih => exact ih.symm
  | trans A B C _ _ ih ih' => exact ih.trans ih'

/-- The words of a Gauss diagram whose circles carry no arrow end are trivial. -/
theorem mixedWordsTrivial_of_forall_circle_eq_nil {D : GaussDiagramB n}
    (h : ∀ i, D.circle i = Cycle.nil) : D.MixedWordsTrivial := by
  intro i l hl
  have : l = [] := (Cycle.coe_eq_nil l).1 (hl.symm.trans (h i))
  rw [this]
  rfl

end GaussDiagramB
