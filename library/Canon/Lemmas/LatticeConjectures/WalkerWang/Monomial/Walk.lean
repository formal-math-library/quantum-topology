import Canon.Lemmas.LatticeConjectures.WalkerWang.Monomial.Lift
import Canon.Lemmas.FusionTheory.WalkerWang.LocalConfig
import Canon.LatticeConjectures.WalkerWang

/-!
# A string end walking through lifted labels

The steps of a string end are monomial on lifted labels. A product of such steps sends one state
to one state; its coefficient is the product of the linear phases of the swings times the ratio
of the weights after and before, as the weights in between cancel.

## Main results

* `LatticeConjectures.PlaquetteCurves.loopSteps_eq_flatMap_passSteps`: the steps of a loop,
  point by point.
* `LatticeConjectures.IsColumn.mul`: monomial columns compose.
* `LatticeConjectures.PointedLift.isColumn_walk`: the product of the steps of a walk.
-/

namespace LatticeConjectures

open FusionTheory CombinatorialMapB

/-- The column of the matrix `Z` at `i` is `k` at `j` and zero elsewhere. -/
def IsColumn {ι : Type*} [DecidableEq ι] (Z : Matrix ι ι ℂ) (i j : ι) (k : ℂ) : Prop :=
  ∀ z, Z z i = if z = j then k else 0

namespace IsColumn

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {X Y : Matrix ι ι ℂ} {i j l : ι} {k k' : ℂ}

omit [Fintype ι] in
/-- The identity fixes each basis vector. -/
theorem one (i : ι) : IsColumn (1 : Matrix ι ι ℂ) i i 1 :=
  fun _ => Matrix.one_apply

/-- Monomial columns compose. -/
theorem mul (hY : IsColumn Y i j k) (hX : IsColumn X j l k') : IsColumn (X * Y) i l (k' * k) := by
  intro z
  rw [Matrix.mul_apply, Fintype.sum_eq_single j fun y hy => by rw [hY y, if_neg hy, mul_zero],
    hY j, if_pos rfl, hX z]
  split_ifs <;> simp

/-- A list of matrices with monomial columns, the first one on the right. -/
theorem prod_cons {α : Type*} (f : α → Matrix ι ι ℂ) {a : α} {L : List α}
    (ha : IsColumn (f a) i j k) (hL : IsColumn ((L.map f).reverse.prod) j l k') :
    IsColumn (((a :: L).map f).reverse.prod) i l (k' * k) := by
  rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton]
  exact ha.mul hL

end IsColumn

universe u

namespace PointedLift

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {B : T.Braiding}
  {A : Type*} [AddCommGroup A] (K : PointedLift B A)
  {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*}
  (Γ : CombinatorialMapB D V E F) (dir : E → D) (s : A)

/-- The lifted labels after a list of steps of an end with label `s`: slides move the flow `s`,
the other steps change nothing. -/
def labelsAfter : List (LoopStep D) → (D → A) → D → A
  | [], ℓ => ℓ
  | Sum.inl (Sum.inl d) :: l, ℓ => labelsAfter l (slideLabels Γ dir s d ℓ)
  | Sum.inl (Sum.inr _) :: l, ℓ => labelsAfter l ℓ
  | Sum.inr _ :: l, ℓ => labelsAfter l ℓ

/-- The phase of a turn on the middle of an edge: the inverse twist in the top sheet, the twist
in the bottom one. -/
noncomputable def turnPhase (top : Bool) : Circle :=
  bif top then (K.c s s)⁻¹ else K.c s s

/-- The phase of the passage of the waiting junction by a string with label `s`: the
self-exchange of the string, over when `above`, inverted against the branching. -/
noncomputable def passPhase (down above : Bool) (s : A) : Circle :=
  if down = above then (K.c s s)⁻¹ else K.c s s

/-- The phase of one step at given labels: slides have none. -/
noncomputable def stepPhase : LoopStep D → (D → A) → Circle
  | Sum.inl (Sum.inl _), _ => 1
  | Sum.inl (Sum.inr (d, top, back)), ℓ => K.swingPhase Γ dir d top back s (ℓ d)
  | Sum.inr (Sum.inl top), _ => K.turnPhase s top
  | Sum.inr (Sum.inr (down, above)), _ => K.passPhase down above s

/-- The product of the phases of a list of steps, each at the labels that it finds. -/
noncomputable def walkPhase : List (LoopStep D) → (D → A) → Circle
  | [], _ => 1
  | a :: l, ℓ => K.stepPhase Γ dir s a ℓ * walkPhase l (labelsAfter Γ dir s [a] ℓ)

/-- The labels after two lists of steps in succession. -/
theorem labelsAfter_append (l l' : List (LoopStep D)) (ℓ : D → A) :
    labelsAfter Γ dir s (l ++ l') ℓ = labelsAfter Γ dir s l' (labelsAfter Γ dir s l ℓ) := by
  induction l generalizing ℓ with
  | nil => rfl
  | cons a l ih => rcases a with (d | x) | x <;> exact ih _

/-- The labels after a first step and further ones. -/
theorem labelsAfter_cons (a : LoopStep D) (l : List (LoopStep D)) (ℓ : D → A) :
    labelsAfter Γ dir s (a :: l) ℓ = labelsAfter Γ dir s l (labelsAfter Γ dir s [a] ℓ) :=
  labelsAfter_append Γ dir s [a] l ℓ

/-- The phase of two lists of steps in succession. -/
theorem walkPhase_append (l l' : List (LoopStep D)) (ℓ : D → A) :
    K.walkPhase Γ dir s (l ++ l') ℓ =
      K.walkPhase Γ dir s l ℓ * K.walkPhase Γ dir s l' (labelsAfter Γ dir s l ℓ) := by
  induction l generalizing ℓ with
  | nil => exact (one_mul _).symm
  | cons a l ih =>
    rw [List.cons_append, walkPhase, walkPhase, ih, labelsAfter_cons Γ dir s a l, mul_assoc]

/-- The flow of the labels out of the two ends of the edge of the dart `d`: zero on an edge that
carries one label. -/
def edgeDefect (ℓ : D → A) (d : D) : A :=
  flow Γ dir d (ℓ d) + flow Γ dir (Γ.flip d) (ℓ (Γ.flip d))

/-- The labels `ℓ` fit an end with label `s` at the position `q` that started on the edge `e₀`:
each edge carries the flow of the moving end and of the waiting one, and nothing else. -/
def FitsAt [DecidableEq E] (e₀ : E) (ℓ : D → A) (q : D × Bool) : Prop :=
  ∀ d, edgeDefect Γ dir ℓ d =
    (if Γ.edge d = Γ.edge q.1 then s else 0) - (if Γ.edge d = e₀ then s else 0)

/-- A walk of the end of a string that waits with its other end on the edge `e₀`: from a position,
a dart and a side, along a list of steps to a position. The end passes the middle of an edge in
the set `S` from the left side of the edge at one dart to the left side at the other, and on `e₀`
it passes the waiting junction there. -/
inductive IsWalk (e₀ : E) (S : E → Prop) :
    D × Bool → List (LoopStep D) → D × Bool → Prop
  | nil (q) : IsWalk e₀ S q [] q
  | slide {d l q} : IsWalk e₀ S (Γ.rot d, false) l q →
      IsWalk e₀ S (d, true) (Sum.inl (Sum.inl d) :: l) q
  | swing {d top back l q} : IsWalk e₀ S (d, true) l q →
      IsWalk e₀ S (d, false) (Sum.inl (Sum.inr (d, top, back)) :: l) q
  | turn {q top l q'} : IsWalk e₀ S q l q' → IsWalk e₀ S q (Sum.inr (Sum.inl top) :: l) q'
  | middle {d l q} : Γ.edge d ≠ e₀ → S (Γ.edge d) →
      IsWalk e₀ S (Γ.flip d, leftSide Γ dir (Γ.flip d)) l q →
      IsWalk e₀ S (d, leftSide Γ dir d) l q
  | pass {d above l q} : Γ.edge d = e₀ →
      IsWalk e₀ S (Γ.flip d, leftSide Γ dir (Γ.flip d)) l q →
      IsWalk e₀ S (d, leftSide Γ dir d)
        (Sum.inr (Sum.inr (decide (dir e₀ = Γ.flip d), above)) :: l) q

variable {e₀ : E} {S : E → Prop}

/-- Two walks in succession are a walk. -/
theorem IsWalk.append {q q' q'' : D × Bool} {l l' : List (LoopStep D)}
    (h : IsWalk Γ dir e₀ S q l q') (h' : IsWalk Γ dir e₀ S q' l' q'') :
    IsWalk Γ dir e₀ S q (l ++ l') q'' := by
  induction h with
  | nil => exact h'
  | slide _ ih => exact .slide (ih h')
  | swing _ ih => exact .swing (ih h')
  | turn _ ih => exact .turn (ih h')
  | middle he hS _ ih => exact .middle he hS (ih h')
  | pass he _ ih => exact .pass he (ih h')

/-- The flow out of a dart after a slide. -/
theorem flow_slideLabels (d : D) (ℓ : D → A) (d' : D) :
    flow Γ dir d' (slideLabels Γ dir s d ℓ d') = flow Γ dir d' (ℓ d') -
      (if d' = d then s else 0) + (if d' = Γ.rot d then s else 0) := by
  simp only [slideLabels, flow_add, flow_sub]
  congr 1
  · congr 1
    by_cases h : d' = d
    · subst h; rw [if_pos rfl, if_pos rfl, flow_flow]
    · rw [if_neg h, if_neg h, flow_zero]
  · by_cases h : d' = Γ.rot d
    · subst h; rw [if_pos rfl, if_pos rfl, flow_flow]
    · rw [if_neg h, if_neg h, flow_zero]

/-- A condition on a dart of an edge adds over its two ends. -/
theorem ite_dart_add [DecidableEq E] (d d' : D) :
    ((if d' = d then s else 0) + (if Γ.flip d' = d then s else 0) : A) =
      if Γ.edge d' = Γ.edge d then s else 0 := by
  by_cases h : d' = d
  · subst h
    simp [Γ.flip_ne]
  · by_cases h' : Γ.flip d' = d
    · rw [if_neg h, if_pos h', zero_add, if_pos (by rw [← h', Γ.edge_flip_apply])]
    · rw [if_neg h, if_neg h', if_neg, add_zero]
      exact fun e => (((Γ.edge_eq_iff d' d).1 e).elim (fun e' => h e'.symm) fun e' => h' e'.symm)

/-- A slide takes fitting labels to fitting labels. -/
theorem FitsAt.slide [DecidableEq E] {ℓ : D → A} {d : D} (h : FitsAt Γ dir s e₀ ℓ (d, true)) :
    FitsAt Γ dir s e₀ (slideLabels Γ dir s d ℓ) (Γ.rot d, false) := by
  intro d'
  have := h d'
  simp only [edgeDefect, flow_slideLabels, ← ite_dart_add Γ s d d',
    ← ite_dart_add Γ s (Γ.rot d) d'] at this ⊢
  linear_combination (norm := abel) this

/-- The second arm of the waiting junction on the edge `e₀`: the label near the tail, less `s`
while the moving end is at the tail. -/
def waitingArm (e₀ : E) (ℓ : D → A) (q : D × Bool) : A :=
  ℓ (dir e₀) - if q.1 = dir e₀ then s else 0

/-- A slide does not change the waiting junction. -/
theorem waitingArm_slideLabels {ℓ : D → A} {d : D} (hd : Γ.edge (dir e₀) = e₀) :
    waitingArm dir s e₀ (slideLabels Γ dir s d ℓ) (Γ.rot d, false) =
      waitingArm dir s e₀ ℓ (d, true) := by
  have : ∀ x, flow Γ dir (dir e₀) x = (x : A) := fun x => by simp [flow, hd]
  have h := flow_slideLabels Γ dir s d ℓ (dir e₀)
  rw [this, this] at h
  have c1 : (if Γ.rot d = dir e₀ then s else 0) = if dir e₀ = Γ.rot d then s else (0 : A) :=
    if_congr eq_comm rfl rfl
  have c2 : (if d = dir e₀ then s else 0) = if dir e₀ = d then s else (0 : A) :=
    if_congr eq_comm rfl rfl
  simp only [waitingArm]
  rw [h, c1, c2]
  abel

/-- **The product of the steps of a walk.** Let `f` give the matrices of the steps, `st` the index
of labels and a position and `wt` their weight. If each step has a monomial column with its phase
times the ratio of weights, and the passing of a middle away from `e₀` keeps index and weight,
then a walk has a monomial column with the product of the phases times the ratio of the weights
at its ends. -/
theorem isColumn_walk {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : LoopStep D → Matrix ι ι ℂ) (st : (D → A) → D × Bool → ι)
    (wt : (D → A) → D × Bool → Circle) (Inv : (D → A) → D × Bool → Prop)
    {P : LoopStep D → Prop}
    (hslide : ∀ ℓ d, P (Sum.inl (Sum.inl d)) → Inv ℓ (d, true) →
      Inv (slideLabels Γ dir s d ℓ) (Γ.rot d, false) ∧
      IsColumn (f (Sum.inl (Sum.inl d))) (st ℓ (d, true))
          (st (slideLabels Γ dir s d ℓ) (Γ.rot d, false))
        ((wt (slideLabels Γ dir s d ℓ) (Γ.rot d, false) / wt ℓ (d, true) : Circle) : ℂ))
    (hswing : ∀ ℓ d top back, P (Sum.inl (Sum.inr (d, top, back))) → Inv ℓ (d, false) →
      Inv ℓ (d, true) ∧
      IsColumn (f (Sum.inl (Sum.inr (d, top, back)))) (st ℓ (d, false)) (st ℓ (d, true))
        ((K.swingPhase Γ dir d top back s (ℓ d) * (wt ℓ (d, true) / wt ℓ (d, false)) :
          Circle) : ℂ))
    (hturn : ∀ ℓ q top, P (Sum.inr (Sum.inl top)) → Inv ℓ q →
      IsColumn (f (Sum.inr (Sum.inl top))) (st ℓ q) (st ℓ q) ((K.turnPhase s top : Circle) : ℂ))
    (hmiddle : ∀ ℓ d, Γ.edge d ≠ e₀ → Inv ℓ (d, leftSide Γ dir d) →
      Inv ℓ (Γ.flip d, leftSide Γ dir (Γ.flip d)) ∧
      st ℓ (d, leftSide Γ dir d) = st ℓ (Γ.flip d, leftSide Γ dir (Γ.flip d)) ∧
        wt ℓ (d, leftSide Γ dir d) = wt ℓ (Γ.flip d, leftSide Γ dir (Γ.flip d)))
    (hpass : ∀ ℓ d above, Γ.edge d = e₀ →
        P (Sum.inr (Sum.inr (decide (dir e₀ = Γ.flip d), above))) →
      Inv ℓ (d, leftSide Γ dir d) →
      Inv ℓ (Γ.flip d, leftSide Γ dir (Γ.flip d)) ∧
      IsColumn (f (Sum.inr (Sum.inr (decide (dir e₀ = Γ.flip d), above))))
          (st ℓ (d, leftSide Γ dir d))
        (st ℓ (Γ.flip d, leftSide Γ dir (Γ.flip d)))
        ((K.passPhase (decide (dir e₀ = Γ.flip d)) above s *
          (wt ℓ (Γ.flip d, leftSide Γ dir (Γ.flip d)) / wt ℓ (d, leftSide Γ dir d)) :
            Circle) : ℂ))
    {q q' : D × Bool} {l : List (LoopStep D)} (h : IsWalk Γ dir e₀ S q l q') :
    ∀ {ℓ : D → A}, (∀ a ∈ l, P a) → Inv ℓ q →
      Inv (labelsAfter Γ dir s l ℓ) q' ∧
      IsColumn ((l.map f).reverse.prod) (st ℓ q) (st (labelsAfter Γ dir s l ℓ) q')
        ((K.walkPhase Γ dir s l ℓ * (wt (labelsAfter Γ dir s l ℓ) q' / wt ℓ q) : Circle) : ℂ) := by
  induction h with
  | nil q =>
    intro ℓ _ hℓ
    refine ⟨hℓ, ?_⟩
    simp only [labelsAfter, walkPhase, one_mul, div_self', Circle.coe_one, List.map_nil,
      List.reverse_nil, List.prod_nil]
    exact IsColumn.one _
  | @slide d l q h ih =>
    intro ℓ hP hℓ
    obtain ⟨hi, hc⟩ := hslide ℓ d (hP _ List.mem_cons_self) hℓ
    obtain ⟨hi', hc'⟩ := ih (fun a ha => hP a (List.mem_cons_of_mem _ ha)) hi
    have key := IsColumn.prod_cons f hc hc'
    rw [← Circle.coe_mul, mul_assoc, div_mul_div_cancel] at key
    rw [walkPhase, stepPhase, one_mul]
    exact ⟨hi', key⟩
  | @swing d top back l q h ih =>
    intro ℓ hP hℓ
    obtain ⟨hi, hc⟩ := hswing ℓ d top back (hP _ List.mem_cons_self) hℓ
    obtain ⟨hi', hc'⟩ := ih (fun a ha => hP a (List.mem_cons_of_mem _ ha)) hi
    have key := IsColumn.prod_cons f hc hc'
    rw [← Circle.coe_mul, mul_mul_mul_comm, div_mul_div_cancel] at key
    rw [walkPhase, stepPhase, mul_comm (K.swingPhase Γ dir d top back s (ℓ d))]
    exact ⟨hi', key⟩
  | @turn q top l q' h ih =>
    intro ℓ hP hℓ
    obtain ⟨hi', hc'⟩ := ih (fun a ha => hP a (List.mem_cons_of_mem _ ha)) hℓ
    have key := IsColumn.prod_cons f (hturn ℓ q top (hP _ List.mem_cons_self) hℓ) hc'
    rw [← Circle.coe_mul, mul_right_comm, mul_comm (K.walkPhase Γ dir s l ℓ)] at key
    exact ⟨hi', key⟩
  | @middle d l q he _ h ih =>
    intro ℓ hP hℓ
    obtain ⟨hi, hs, hw⟩ := hmiddle ℓ d he hℓ
    rw [hs, hw]
    exact ih hP hi
  | @pass d above l q he h ih =>
    intro ℓ hP hℓ
    obtain ⟨hi, hc⟩ := hpass ℓ d above he (hP _ List.mem_cons_self) hℓ
    obtain ⟨hi', hc'⟩ := ih (fun a ha => hP a (List.mem_cons_of_mem _ ha)) hi
    have key := IsColumn.prod_cons f hc hc'
    rw [← Circle.coe_mul, mul_mul_mul_comm, div_mul_div_cancel] at key
    rw [walkPhase, stepPhase, mul_comm (K.passPhase (decide (dir e₀ = Γ.flip d)) above s)]
    exact ⟨hi', key⟩

end PointedLift

namespace PlaquetteCurves

variable {D : Type*} [Fintype D] [DecidableEq D] {V E F : Type*} [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {P : Type*} (L : PlaquetteCurves Γ P)

/-- The passage of the waiting junction by the moving end when the loop of `p` comes to the point
`x` over the edge where it started. -/
noncomputable def passSteps (b : {dir : E → D // Γ.IsBranching dir}) (p : P)
    (x : Γ.SidePoint L.mid L.corner) : List (LoopStep D) :=
  if x ≠ L.start p ∧ x.2.1 = false ∧ Γ.edge x.1 = Γ.edge (L.start p).1 then
    [Sum.inr (Sum.inr (decide (b.1 (Γ.edge x.1) = x.1), L.isHigher b (L.start p) x))]
  else []

/-- The steps of a loop, point by point: a passage, then the chord from the point. -/
theorem loopSteps_eq_flatMap_passSteps (b : {dir : E → D // Γ.IsBranching dir}) (p : P) :
    L.loopSteps b p =
      (L.loop p).flatMap fun x => L.passSteps b p x ++ L.chordSteps b x (L.chord x) :=
  rfl

end PlaquetteCurves

end LatticeConjectures
