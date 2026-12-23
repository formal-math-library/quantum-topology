/-
Annular diagrams are determined by how they are made outwards.
-/
import Canon.Lemmas.FurtherNotions.AnnularLink.Action
import Canon.Lemmas.FurtherNotions.AnnularLink.Existence

/-!
# Generators and relations of annular diagrams

The annular diagrams from a fixed inner circle have an annular action. If the elements of a set with
such an action are made outwards from one of them, then they are determined by the diagrams that are
drawn in the same way, as long as no circle bounds a disc: the relations of an annular action are
all the relations between the operations.

## Main definitions

* `FurtherNotions.AnnularLink.drawings n`: the annular diagrams from `n` inner points, with circles.
* `FurtherNotions.AnnularLink.AnnularAction.drawn`: the elements of a set together with diagrams.

## Main results

* `FurtherNotions.AnnularLink.AnnularAction.Made.normal`: the last operation can be chosen.
* `FurtherNotions.AnnularLink.AnnularAction.Made.eq_of_snd_eq`: elements with the same diagram are
  equal.
-/

namespace FurtherNotions.AnnularLink

open AnnularTL Drawing

variable {n N : ℕ}

/-- Equal drawings with the same number of outer points. -/
theorem mk_injective {X Y : Diagram n N × ℕ} (h : (⟨N, X⟩ : Drawing n) = ⟨N, Y⟩) : X = Y :=
  eq_of_heq (Sigma.mk.inj h).2

/-- The annular diagrams with circles from `n` inner points, continued outwards. -/
def drawings (n : ℕ) : AnnularAction fun N => Diagram n N × ℕ where
  add i h := glue (newPair _ i h)
  join i h := glue (newPair _ i h).adjoint
  turn {N} :=
    { toFun := glue (Diagram.rotation N 1)
      invFun := glue (Diagram.rotation N (-1))
      left_inv := fun X => mk_injective (by
        have h := turn_turn (-1) 1 ⟨N, X⟩
        rwa [neg_add_cancel, turn_zero] at h)
      right_inv := fun X => mk_injective (by
        have h := turn_turn 1 (-1) ⟨N, X⟩
        rwa [add_neg_cancel, turn_zero] at h) }
  add_add {N i j} hij hj X := mk_injective (by
    have h := add_add (X := ⟨N, X⟩) hij hj
    rwa [add_mk (hij.trans hj), add_mk hj, add_mk (by omega), add_mk (by omega)] at h)
  join_join {N i j} hij hj X := mk_injective (by
    have h := join_join (X := ⟨N + 2 + 2, X⟩) hij (by simpa using hj)
    rwa [join_mk (by omega), join_mk (by omega), join_mk (by omega), join_mk hj] at h)
  join_add_of_le {N i j} hij hj X := mk_injective (by
    have h := join_add_of_le (X := ⟨N + 2, X⟩) hij (by simpa using hj)
    rwa [add_mk (by omega), join_mk (by omega), join_mk hj, add_mk (by omega)] at h)
  join_add_of_ge {N i j} hij hj X := mk_injective (by
    have h := join_add_of_ge (X := ⟨N + 2, X⟩) hij (by simpa using hj)
    rwa [add_mk (by omega), join_mk (by omega), join_mk (by omega), add_mk hj] at h)
  join_succ_add {N i} hi X := mk_injective (by
    have h := join_succ_add (X := ⟨N, X⟩) hi
    rwa [add_mk (by omega), join_mk hi] at h)
  join_add_succ {N i} hi X := mk_injective (by
    have h := join_add_succ (X := ⟨N, X⟩) hi
    rwa [add_mk hi, join_mk (by omega)] at h)
  turn_add {N i} hi X := mk_injective (by
    have h := turn_add (X := ⟨N, X⟩) hi
    rw [add_mk (by omega)] at h
    exact h.trans (add_mk hi _))
  turn_join {N i} hi X := mk_injective (by
    have h := turn_join (i := i) (X := ⟨N + 2, X⟩) (by simpa using hi)
    rw [join_mk (by omega)] at h
    exact h.trans (join_mk hi _))
  turn_add_last {N} X := mk_injective (by
    have h := wrap_eq ⟨N, X⟩
    rw [wrap, add_mk (Nat.zero_le N), add_mk le_rfl] at h
    exact h.symm)
  join_last_turn {N} X := by
    have h := congrArg Diagram.adjoint (turn_newPair_last (m := N))
    rw [Diagram.adjoint_comp, Diagram.adjoint_comp, adjoint_rotation, adjoint_rotation,
      neg_neg] at h
    exact glue_glue_eq h (Diagram.comp_rotation _ _).2 (Diagram.comp_rotation _ _).2 X
  turn_zero X := by
    show glue (Diagram.rotation 0 1) X = X
    rw [show Diagram.rotation 0 1 = Diagram.id 0 from diagram_zero_ext rfl, glue_id]

/-- Turning by `c` points. -/
theorem drawings_turn_zpow (c : ℤ) (X : Diagram n N × ℕ) :
    ((drawings n).turn ^ c) X = glue (Diagram.rotation N c) X := by
  have h : ∀ (a b : ℤ) (X : Diagram n N × ℕ),
      glue (Diagram.rotation N a) (glue (Diagram.rotation N b) X) =
        glue (Diagram.rotation N (a + b)) X := fun a b X => mk_injective (turn_turn a b ⟨N, X⟩)
  induction c using Int.induction_on with
  | zero => exact (mk_injective (turn_zero ⟨N, X⟩)).symm
  | succ c ih =>
    rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply, ih]
    exact h _ _ _
  | pred c ih =>
    rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih]
    exact h _ _ _

universe u

variable {A : ℕ → Type u} {M : AnnularAction A} {x₀ : A n} {k : ℕ}

/-- Elements of a graded set with annular diagrams and circles. -/
abbrev Drawn (A : ℕ → Type u) (n N : ℕ) : Type u :=
  A N × Diagram n N × ℕ

/-- An element that is drawn by radial curves. -/
def radial (x₀ : A n) : Drawn A n n :=
  (x₀, Diagram.id n, 0)

/-- The elements of a set with an annular action, together with their drawings. -/
def AnnularAction.drawn (M : AnnularAction A) (n : ℕ) : AnnularAction (Drawn A n) :=
  M.prod (drawings n)

/-- An element turned together with its drawing. -/
theorem drawn_turn_zpow (c : ℤ) (z : Drawn A n N) :
    ((M.drawn n).turn ^ c) z = ((M.turn ^ c) z.1, glue (Diagram.rotation N c) z.2) :=
  Prod.ext (apply_zpow (f := Prod.fst) (fun _ => rfl) c z)
    ((apply_zpow (f := Prod.snd) (τ := (drawings n).turn) (fun _ => rfl) c z).trans
      (drawings_turn_zpow c z.2))

/-- Turning keeps the number of circles. -/
theorem circles_turn_zpow (c : ℤ) (z : Drawn A n N) :
    (((M.drawn n).turn ^ c) z).2.2 = z.2.2 := by
  rw [drawn_turn_zpow]
  show z.2.2 + _ = _
  rw [(rotation_comp_circles _ _).1, add_zero]

/-- A new curve with joined ends is one more circle. -/
theorem circles_join_add {i : ℕ} (h : i ≤ N) (y : Drawn A n N) :
    ((M.drawn n).join i h ((M.drawn n).add i h y)).2.2 = y.2.2 + 1 := by
  show (glue (newPair N i h).adjoint (glue (newPair N i h) y.2)).2 = _
  rw [glue_glue, (joinPair_circle h).1, (joinPair_circle h).2, glue_id]

/-- **Normal form**: an element whose drawing has no circles that bound discs ends with a new curve,
or is made by joining points only, or ends with a circle around the hole. -/
theorem AnnularAction.Made.normal {z : Drawn A n N}
    (hz : (M.drawn n).Made (radial x₀) k z) (h₀ : z.2.2 = 0) :
    (∃ j < k, (M.drawn n).Added (radial x₀) j z) ∨
      (M.drawn n).Joined (radial x₀) z ∨
        ∃ j < k, (M.drawn n).Looped (radial x₀) j z := by
  induction k using Nat.strong_induction_on generalizing N z with
  | _ k ih =>
    cases hz with
    | start c => exact Or.inr (Or.inl (.turn c .start))
    | @add c k _ i h x hx =>
      exact Or.inl ⟨k, Nat.lt_succ_self k, AnnularAction.Added.turn (.add h hx) c⟩
    | @join c k _ i h x hx =>
      have h₁ := h₀
      rw [circles_turn_zpow] at h₁
      have h₁' : x.2.2 = 0 := (Nat.add_eq_zero_iff.1 h₁).1
      rcases ih k (Nat.lt_succ_self k) hx h₁' with ⟨j, hj, hx'⟩ | hx' | ⟨j, -, hx'⟩
      · rcases hx'.join h with ⟨y, rfl⟩ | hx' | hx' | hx'
        · rw [circles_join_add] at h₁
          exact absurd h₁ (Nat.succ_ne_zero _)
        · refine (ih j (by omega) (hx'.turn c) h₀).imp ?_ (Or.imp_right ?_) <;>
            exact fun ⟨l, hl, h⟩ => ⟨l, by omega, h⟩
        · exact Or.inl ⟨_, by omega, hx'.turn c⟩
        · exact Or.inr (Or.inr ⟨j, by omega, hx'.turn c⟩)
      · exact Or.inr (Or.inl (.turn c (.join h hx')))
      · cases hx'

/-! ### The last new curve -/

open Sum

/-- The curves at the outer points of a turned diagram. -/
theorem rotation_comp_inr {m : ℕ} (D : Diagram n m) (c : ℤ) (u : Point m) :
    ((Diagram.rotation m c).comp D).arc (inr (u.shift c)) =
      Sum.map id (Point.shift c) (D.arc (inr u)) := by
  rcases hu : D.arc (inr u) with b | v
  · have hb : D.arc (inl b) = inr u := by rw [← hu, D.arc_arc]
    have h : ((Diagram.rotation m c).comp D).arc (inl b) = inr (u.shift c) :=
      comp_inl_inr hb (Diagram.rotation_arc_inl _ _)
    rw [← h, Diagram.arc_arc]
    rfl
  · refine comp_inr_turn ?_ hu (Diagram.rotation_arc_inl _ _)
    rw [Diagram.rotation_arc_inr, Point.shift_shift, add_neg_cancel, Point.shift_zero]

/-- Different points keep different numbers. -/
theorem skip_injective {i m : ℕ} (h : i ≤ m) : Function.Injective (skip i : Point m → _) :=
  fun x y hxy => by
    have := congrArg (fun z => (newPair m i h).arc (inr z)) hxy
    simpa only [newPair_skip, inl.injEq] using this

/-- If points are joined only, every curve at an outer point comes from the inner circle. -/
theorem isLeft_arc_of_joined {z : Drawn A n N}
    (hz : (M.drawn n).Joined (radial x₀) z) (u : Point N) :
    (z.2.1.arc (inr u)).isLeft := by
  induction hz with
  | start => rfl
  | @turn c _ x _ ih =>
    rw [drawn_turn_zpow]
    obtain ⟨b, hb⟩ := Sum.isLeft_iff.1 (ih (u.shift (-c)))
    have h := rotation_comp_inr x.2.1 c (u.shift (-c))
    rw [hb, Point.shift_shift, neg_add_cancel, Point.shift_zero] at h
    exact (congrArg Sum.isLeft h).trans rfl
  | @join N i h x _ ih =>
    obtain ⟨b, hb⟩ := Sum.isLeft_iff.1 (ih (skip i u))
    have hb' : x.2.1.arc (inl b) = inr (skip i u) := by rw [← hb, Diagram.arc_arc]
    have h' := comp_inl_inr hb' (adjoint_newPair_skip h u)
    have := congrArg ((newPair N i h).adjoint.comp x.2.1).arc h'
    rw [Diagram.arc_arc] at this
    exact (congrArg Sum.isLeft this.symm).trans rfl

/-- An element whose drawing has a curve between its last two outer points ends with this curve. -/
theorem exists_eq_add_last {z : Drawn A n (N + 2)}
    (hz : (M.drawn n).Made (radial x₀) k z) (h₀ : z.2.2 = 0)
    (harc : z.2.1.arc (inr (place N (by omega) 0)) = inr (place (N + 1) (by omega) 0)) :
    ∃ j < k, ∃ y : Drawn A n N, (M.drawn n).Made (radial x₀) j y ∧
      z = (M.drawn n).add N le_rfl y := by
  induction k using Nat.strong_induction_on generalizing N z with
  | _ k ih =>
    rcases hz.normal h₀ with ⟨j, hj, hz'⟩ | hz' | ⟨j, -, hz'⟩
    · cases hz' with
      | @add _ i h y hy =>
        rcases (show i = N ∨ i + 1 = N ∨ i + 2 ≤ N by omega) with rfl | rfl | hi
        · exact ⟨j, hj, y, hy, rfl⟩
        · have := (newPair_comp_snd h y.2.1 0).symm.trans harc
          simp [place] at this
          omega
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ N by omega)
          have h₁ : y.2.1.arc (inr (place m (by omega) 0)) = inr (place (m + 1) (by omega) 0) := by
            have h₂ := newPair_comp_skip h y.2.1 (place m (by omega) 0)
            rw [skip_place_ge (by omega)] at h₂
            have h₃ := h₂.symm.trans harc
            rw [← skip_place_ge (show i ≤ m + 1 by omega) (Nat.lt_succ_self _)] at h₃
            rcases hv : y.2.1.arc (inr (place m (by omega) 0)) with b | v
            · rw [hv] at h₃
              exact absurd h₃ nofun
            · rw [hv] at h₃
              exact congrArg inr (skip_injective h (inr.inj h₃))
          obtain ⟨l, hl, v, hv, rfl⟩ := ih j hj hy (Nat.add_eq_zero_iff.1 h₀).1 h₁
          exact ⟨l + 1, by omega, _, hv.add' (by omega),
            ((M.drawn n).add_add (by omega) le_rfl v).symm⟩
      | @wrap _ y hy =>
        have h₁ := rotation_comp_inr ((newPair N N le_rfl).comp y.2.1) 1 (place N (by omega) 0)
        rw [newPair_comp_fst, Sum.map_inr, place_shift_one (by omega), place_shift_last] at h₁
        have h₂ := ((M.drawn n).turn ((M.drawn n).add N le_rfl y)).2.1.arc_arc
          (inr (place N (by omega) 0))
        rw [harc] at h₂
        have := h₂.symm.trans h₁
        simp [place] at this
    · have := isLeft_arc_of_joined hz' (place N (by omega) 0)
      rw [harc] at this
      exact absurd this nofun
    · cases hz'

/-! ### Reading the operations inside out -/

/-- A diagram glued outside the radial one. -/
theorem glue_id_right {m : ℕ} (E : Diagram n m) : glue E (Diagram.id n, 0) = (E, 0) := by
  rw [glue, Diagram.comp_id, Diagram.circles_id_right]

variable (M x₀) in
/-- A drawn element is the value at `x₀` of a map made inside out, whose drawing is the reflected
one. -/
def HasDual (z : Drawn A n N) : Prop :=
  ∃ (f : A n → A N) (l : ℕ), f x₀ = z.1 ∧
    ((M.dual (A N)).drawn N).Made (radial id) l (f, z.2.1.adjoint, z.2.2)

/-- One more operation after a map that is made inside out. -/
theorem HasDual.comp {m : ℕ} {z : Drawn A n N} (hz : HasDual M x₀ z) (g : A N → A m)
    (G : Diagram N m) {l : ℕ}
    (hg : ((M.dual (A m)).drawn m).Made (radial id) l (g, G.adjoint, 0)) :
    HasDual M x₀ ((g z.1, glue G z.2) : Drawn A n m) := by
  obtain ⟨f, l', hf, h⟩ := hz
  refine ⟨g ∘ f, l + l', congrArg g hf, hg.trans ?_⟩
  have h' := h.map (M' := (M.dual (A m)).drawn m)
    (f := fun K w =>
      (g ∘ w.1, (glue w.2.1 (G.adjoint, 0)).1, (glue w.2.1 (G.adjoint, 0)).2 + w.2.2))
    (fun h x => Prod.ext rfl (glue_after _ _ _ _).symm)
    (fun h x => Prod.ext rfl (glue_after _ _ _ _).symm)
    (fun x => Prod.ext rfl (glue_after _ _ _ _).symm)
  have e₁ : ((glue (Diagram.id N) (G.adjoint, 0)).1, (glue (Diagram.id N) (G.adjoint, 0)).2 + 0) =
      (G.adjoint, 0) := by
    rw [glue_id]
  have e₂ : ((glue z.2.1.adjoint (G.adjoint, 0)).1,
      (glue z.2.1.adjoint (G.adjoint, 0)).2 + z.2.2) =
        ((glue G z.2).1.adjoint, (glue G z.2).2) := by
    refine Prod.ext (Diagram.adjoint_comp _ _).symm ?_
    show 0 + z.2.1.adjoint.circles G.adjoint + z.2.2 = z.2.2 + G.circles z.2.1
    rw [Diagram.circles_adjoint, zero_add, add_comm]
  have e₃ := congrArg (Prod.mk g) e₁
  have e₄ := congrArg (Prod.mk (g ∘ f)) e₂
  exact e₃ ▸ e₄ ▸ h'

/-- Every made element has a dual. -/
theorem AnnularAction.Made.hasDual {z : Drawn A n N}
    (hz : (M.drawn n).Made (radial x₀) k z) : HasDual M x₀ z := by
  have turn : ∀ {N : ℕ} {z : Drawn A n N} (c : ℤ), HasDual M x₀ z →
      HasDual M x₀ (((M.drawn n).turn ^ c) z) := by
    intro N z c h
    rw [drawn_turn_zpow]
    refine h.comp (l := 0) _ _ ?_
    have e := drawn_turn_zpow (M := M.dual (A N)) (n := N) (-c) (radial id)
    rw [AnnularAction.dual_turn_zpow, neg_neg] at e
    have e' : (glue (Diagram.rotation N (-c)) (Diagram.id N, 0)) =
        ((Diagram.rotation N c).adjoint, 0) := by
      rw [glue_id_right, adjoint_rotation]
    exact (e.trans (congrArg (Prod.mk _) e')) ▸ AnnularAction.Made.start (-c)
  induction hz with
  | start c =>
    refine turn c ⟨id, 0, rfl, ?_⟩
    exact congrArg (fun D => (id, D, 0)) (Diagram.adjoint_id n) ▸
      AnnularAction.Made.start (M := (M.dual (A n)).drawn n) (x₀ := radial id) 0
  | @add c _ N i h _ _ ih =>
    refine turn c (ih.comp (l := 1) _ _ ?_)
    exact congrArg (Prod.mk (M.add i h)) (glue_id_right (newPair N i h).adjoint) ▸
      (AnnularAction.Made.start (M := (M.dual (A (N + 2))).drawn (N + 2)) (n := N + 2)
        (x₀ := radial id) 0).join' h
  | @join c _ N i h _ _ ih =>
    refine turn c (ih.comp (l := 1) _ _ ?_)
    rw [Diagram.adjoint_adjoint]
    exact congrArg (Prod.mk (M.join i h)) (glue_id_right (newPair N i h)) ▸
      (AnnularAction.Made.start (M := (M.dual (A N)).drawn N) (n := N)
        (x₀ := (radial id)) 0).add' h

/-! ### Elements are determined by their drawings -/

/-- A new curve can be taken away again. -/
theorem glue_newPair_injective {i : ℕ} (h : i ≤ N) :
    Function.Injective (glue (newPair N i h) : Diagram n N × ℕ → _) := by
  intro X Y hXY
  have e : ∀ X : Diagram n N × ℕ, glue (newPair N i h).adjoint (glue (newPair N i h) X) =
      (X.1, X.2 + 1) := fun X => by
    rw [glue_glue, (joinPair_circle h).1, (joinPair_circle h).2, glue_id]
  have := congrArg (glue (newPair N i h).adjoint) hXY
  rw [e, e, Prod.mk.injEq] at this
  exact Prod.ext this.1 (Nat.succ_injective this.2)

/-- An element that ends with a new curve has a curve between two outer points. -/
theorem exists_arc_of_added {z : Drawn A n N} (hz : (M.drawn n).Added (radial x₀) k z) :
    ∃ u v, z.2.1.arc (inr u) = inr v := by
  cases hz with
  | add h hy => exact ⟨_, _, newPair_comp_fst h _ 0⟩
  | @wrap N y hy =>
    have h := rotation_comp_inr ((newPair N N le_rfl).comp y.2.1) 1 (place N (by omega) 0)
    rw [newPair_comp_fst] at h
    exact ⟨_, _, h⟩

/-- A circle around the hole is one more essential circle. -/
theorem loops_loop (z : Drawn A 0 0) :
    ((M.drawn 0).loop z).2.1.loops = z.2.1.loops + 1 ∧ ((M.drawn 0).loop z).2.2 = z.2.2 := by
  let F := (Diagram.rotation 2 1).comp (newPair 0 0 le_rfl)
  let E := (newPair 0 0 le_rfl).adjoint
  have h : ((M.drawn 0).loop z).2 = ((glue (E.comp F) z.2).1, (glue (E.comp F) z.2).2 + 0) := by
    show glue E (glue (Diagram.rotation 2 1) (glue (newPair 0 0 le_rfl) z.2)) = _
    rw [glue_glue (Diagram.rotation 2 1), (rotation_comp_circles _ _).1, add_zero, glue_glue E F,
      show E.circles F = 0 by decide]
  have h₁ : Gluing.essentialCircles (E.comp F) z.2.1 = 0 :=
    Finset.card_eq_zero.2 (Finset.eq_empty_of_isEmpty _)
  have h₂ : Gluing.contractibleCircles (E.comp F) z.2.1 = 0 :=
    Finset.card_eq_zero.2 (Finset.eq_empty_of_isEmpty _)
  rw [h]
  refine ⟨?_, congrArg (z.2.2 + ·) h₂⟩
  show z.2.1.loops + (E.comp F).loops + Gluing.essentialCircles (E.comp F) z.2.1 = _
  rw [h₁, show (E.comp F).loops = 1 by decide]

/-- Without marked points an element is drawn by circles around the hole. -/
theorem exists_eq_loop_iterate {x₀ : A 0} {z : Drawn A 0 0}
    (hz : (M.drawn 0).Made (radial x₀) k z) (h₀ : z.2.2 = 0) :
    ∃ e : ℕ, z = (M.drawn 0).loop^[e] (radial x₀) := by
  induction k using Nat.strong_induction_on generalizing z with
  | _ k ih =>
    rcases hz.normal h₀ with ⟨j, hj, hz'⟩ | hz' | ⟨j, hj, hz'⟩
    · cases hz'
    · rcases hz'.eq_or_le with ⟨c, h⟩ | h
      · exact ⟨0, (eq_of_heq (Sigma.mk.inj_iff.1 h).2).trans (AnnularAction.turn_zpow_zero c _)⟩
      · omega
    · cases hz' with
      | @loop y hy =>
        obtain ⟨e, rfl⟩ := ih j hj hy ((loops_loop y).2.symm.trans h₀)
        exact ⟨e + 1, (Function.iterate_succ_apply' _ _ _).symm⟩

/-- An element that is drawn by radial curves is the first one, turned. -/
theorem exists_eq_turn {z : Drawn A n n} (hn : n ≠ 0)
    (hz : (M.drawn n).Made (radial x₀) k z) (h₀ : z.2.2 = 0)
    (hout : z.2.1.adjoint.throughCount = n) :
    ∃ c : ℤ, z = ((M.drawn n).turn ^ c) (radial x₀) := by
  rcases hz.normal h₀ with ⟨j, -, hz'⟩ | hz' | ⟨j, -, hz'⟩
  · obtain ⟨u, v, huv⟩ := exists_arc_of_added hz'
    have h : (z.2.1.arc (inr u)).swap.isRight := (Diagram.throughCount_eq_iff _).1 hout u
    rw [huv] at h
    exact absurd h nofun
  · rcases hz'.eq_or_le with ⟨c, h⟩ | h
    · exact ⟨c, eq_of_heq (Sigma.mk.inj_iff.1 h).2⟩
    · omega
  · exact absurd hz'.eq_zero hn

/-- **Elements made from one element are equal if they have the same drawing without circles that
bound discs**: isotopies give all relations between the operations. -/
theorem AnnularAction.Made.eq_of_snd_eq {k' : ℕ} {z z' : Drawn A n N}
    (hz : (M.drawn n).Made (radial x₀) k z)
    (hz' : (M.drawn n).Made (radial x₀) k' z') (h : z.2 = z'.2) (h₀ : z.2.2 = 0) :
    z = z' := by
  induction hS : n + N using Nat.strong_induction_on generalizing A M n N x₀ k k' z z' with
  | _ S ih =>
    subst hS
    have outer : ∀ {A : ℕ → Type u} {M : AnnularAction A} {p q k k' : ℕ} {x₀ : A p}
        {z z' : Drawn A p q}, (M.drawn p).Made (radial x₀) k z →
          (M.drawn p).Made (radial x₀) k' z' → z.2 = z'.2 → z.2.2 = 0 → p + q = n + N →
            z.2.1.adjoint.throughCount ≠ q → z = z' := by
      intro A M p q k k' x₀ z z' hz hz' h h₀ hpq hout
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le'
        (Oriented.two_le_of_throughCount_ne z.2.1.adjoint hout)
      obtain ⟨u, hu⟩ := z.2.1.adjoint.exists_arc_eq_shift_one_of_throughCount_ne hout
      have hu' : z.2.1.arc (inr u) = inr (u.shift 1) := by
        have h : (z.2.1.arc (inr u)).swap = inl (u.shift 1) := hu
        rw [← Sum.swap_swap (z.2.1.arc (inr u)), h]
        rfl
      let c : ℤ := (place m (by omega) 0 : Point (m + 2)).pos - u.pos
      have hc : u.shift c = place m (by omega) 0 :=
        Point.pos_injective (by rw [Point.pos_shift]; exact add_sub_cancel _ _)
      have h₁ : (((M.drawn p).turn ^ c) z).2.1.arc (inr (place m (by omega) 0)) =
          inr (place (m + 1) (by omega) 0) := by
        rw [drawn_turn_zpow, ← place_shift_one (by omega), ← hc]
        refine (rotation_comp_inr z.2.1 c u).trans ?_
        rw [hu', Sum.map_inr, Point.shift_shift, Point.shift_shift, add_comm 1 c]
      have hs : (((M.drawn p).turn ^ c) z).2 = (((M.drawn p).turn ^ c) z').2 := by
        rw [drawn_turn_zpow, drawn_turn_zpow, h]
      have h₂ : (((M.drawn p).turn ^ c) z).2.2 = 0 := (circles_turn_zpow c z).trans h₀
      obtain ⟨j, -, y, hy, e⟩ := exists_eq_add_last (hz.turn c) h₂ h₁
      obtain ⟨j', -, y', hy', e'⟩ := exists_eq_add_last (hz'.turn c) (hs ▸ h₂) (hs ▸ h₁)
      rw [e, e'] at hs
      rw [e] at h₂
      refine ((M.drawn p).turn ^ c).injective ?_
      rw [e, e', ih _ (by omega) hy hy' (glue_newPair_injective le_rfl hs)
        (Nat.add_eq_zero_iff.1 h₂).1 rfl]
    by_cases hout : z.2.1.adjoint.throughCount = N
    · by_cases hin : z.2.1.throughCount = n
      · have hle := z.2.1.throughCount_le
        have hle' := z.2.1.adjoint.throughCount_le
        obtain rfl : n = N := by omega
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · obtain ⟨e, rfl⟩ := exists_eq_loop_iterate hz h₀
          obtain ⟨e', rfl⟩ := exists_eq_loop_iterate hz' (h ▸ h₀)
          have hl : ∀ e, ((M.drawn 0).loop^[e] (radial x₀)).2.1.loops = e := by
            intro e
            induction e with
            | zero => rfl
            | succ e ih => rw [Function.iterate_succ_apply', (loops_loop _).1, ih]
          obtain rfl : e = e' := by rw [← hl e, h, hl e']
          rfl
        · obtain ⟨c, rfl⟩ := exists_eq_turn hn.ne' hz h₀ hout
          obtain ⟨c', rfl⟩ := exists_eq_turn hn.ne' hz' (h ▸ h₀) (h ▸ hout)
          rw [drawn_turn_zpow, drawn_turn_zpow] at h
          have h₁ := congrArg (fun D => D.1.arc (inl (0, ⟨0, hn⟩)))
            ((glue_id_right _).symm.trans (h.trans (glue_id_right _)))
          have h₂ : Point.pos (Point.shift c _) = Point.pos (Point.shift c' _) :=
            congrArg Point.pos (inr.inj h₁)
          rw [Point.pos_shift, Point.pos_shift, add_right_inj] at h₂
          rw [h₂]
      · obtain ⟨f, l, hf, hl⟩ := hz.hasDual
        obtain ⟨f', l', hf', hl'⟩ := hz'.hasDual
        have e := outer hl hl' (by rw [h]) h₀ (add_comm _ _) (by
          rw [Diagram.adjoint_adjoint]
          exact hin)
        refine Prod.ext ?_ h
        rw [← hf, ← hf', (Prod.mk.inj e).1]
    · exact outer hz hz' h h₀ rfl hout

end FurtherNotions.AnnularLink
