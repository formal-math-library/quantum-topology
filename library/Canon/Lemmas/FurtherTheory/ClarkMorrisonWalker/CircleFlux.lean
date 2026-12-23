/-
The circles of the smoothings of a diagram have disorientation number zero.
-/
import Canon.ClarkMorrisonWalker.StateSmoothing
import Canon.Lemmas.ClarkMorrisonWalker.Winding
import Canon.Lemmas.Diagram.PlanarityCriterion
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Rat.Floor

/-!
# The flux through a circle of a state

Give each edge the potential of the region on one fixed side, where the potential rises by one
across each strand.  It is constant along the intervals of every state, and at each mark it is one
higher on the side of the fringe.  So on every circle the sources and the sinks have the same
values, and as many of either kind face each way: the conservation argument after Lemma 4.4 of
Clark, Morrison and Walker.

## Main results

* `FurtherTheory.exists_markPotential`: the potentials of the sides of the marks.
* `FurtherTheory.exists_colouring_flux`: the signs, and their balance on every union of circles.
* `FurtherTheory.windingDifference_disorientedSmoothing`: disorientation number zero.
-/

noncomputable section

namespace FurtherTheory

open Diagram Diagram.PD ClarkMorrisonWalker ClarkMorrisonWalker.DisorientationNumber Sum

variable (D : PD) (o : D.Orientation)

/-- Edge potentials: at a dart they are the value of the crossing, one more when the next dart
leaves. -/
theorem exists_edgePotential :
    ∃ (P : D.Dart → ℚ) (Q : D.Crossing → ℚ), (∀ d, P (D.edge d) = P d) ∧
      ∀ d : D.Dart, P d = Q d.1 + if o.out (D.rot d) then 1 else 0 := by
  have four : ∀ f : ZMod 4 → ℤ, ∑ i, f i = f 0 + f 1 + f 2 + f 3 := fun f => Fin.sum_univ_four f
  obtain ⟨g, hface, hflow⟩ := D.isPlanar.exists_flow_potential
    (fun d => if o.out d then 1 else -1) (fun d => by rw [o.out_edge]; cases o.out d <;> rfl)
    (fun c => by
      rw [four]
      have h2 : o.out (c, 2) = !o.out (c, 0) := o.out_opp (c, 0)
      have h3 : o.out (c, 3) = !o.out (c, 1) := o.out_opp (c, 1)
      rw [h2, h3]
      cases o.out (c, 0) <;> cases o.out (c, 1) <;> rfl)
  let P : D.Dart → ℚ := fun d => g d + if o.out d then 0 else 1
  have hedge : ∀ d, P (D.edge d) = P d := fun d => by
    have h := hflow d
    simp only [P, o.out_edge]
    cases ho : o.out d <;> simp [ho] at h ⊢ <;> linarith
  let F : D.Dart → ℚ := fun d => P d - if o.out (D.rot d) then 1 else 0
  have hF : ∀ d, F (D.rot d) = F d := fun d => by
    have h1 : g (D.rot d) = g (D.edge d) := by
      conv_lhs => rw [← D.edge_edge d]
      exact hface (D.edge d)
    have h2 := hflow d
    have h3 : o.out (D.rot (D.rot d)) = !o.out d := by
      have := o.out_opp (d.1, d.2)
      convert this using 2
      exact Prod.ext rfl (by show d.2 + 1 + 1 = d.2 + 2; ring)
    simp only [F, P, h1, h3]
    cases ho : o.out d <;> cases hr : o.out (D.rot d) <;> simp [ho] at h2 ⊢ <;> linarith
  refine ⟨P, fun c => F (c, 0), hedge, fun ⟨c, i⟩ => ?_⟩
  have h : ∀ n : ℕ, F (c, (n : ZMod 4)) = F (c, 0) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ]; exact (hF (c, n)).trans ih
  have hi := h i.val
  rw [ZMod.natCast_zmod_val] at hi
  show P (c, i) = F (c, 0) + _
  rw [← hi]
  simp [F]

variable {D o}

/-- Equal sums of neighbouring counts force equal counts. -/
theorem eq_of_add_shift_eq (n n' : ℚ → ℕ) (lo : ℚ) (h0 : ∀ k < lo, n k = 0 ∧ n' k = 0)
    (h : ∀ k, n k + n (k - 1) = n' k + n' (k - 1)) : n = n' := by
  have key : ∀ (j : ℕ) (k : ℚ), k < lo + j → n k = n' k := by
    intro j
    induction j with
    | zero =>
      exact fun k hk => by
        simpa using (h0 k (by simpa using hk)).1.trans (h0 k (by simpa using hk)).2.symm
    | succ j ih =>
      intro k hk
      have := h k
      rw [ih (k - 1) (by push_cast at hk; linarith)] at this
      omega
  funext k
  obtain ⟨j, hj⟩ := exists_nat_gt (k - lo)
  exact key j k (by linarith)

variable (D o)

/-- The sides of the marks of a state have potentials: one higher on the side of the fringe and
constant along each interval. -/
theorem exists_markPotential (s : D.State) :
    ∃ v : (D.disorientedSmoothing o s).Mark × Bool → ℚ, (∀ m, v (m, true) = v (m, false) + 1) ∧
      ∀ x, v (inl x.1, x.2) = v (inr ((D.disorientedSmoothing o s).interval x).1,
        ((D.disorientedSmoothing o s).interval x).2) := by
  obtain ⟨P, Q, hP, hQ⟩ := exists_edgePotential D o
  let crossing : (D.disorientedSmoothing o s).Mark → D.Crossing :=
    Sum.elim (fun c => c.1) fun c => c.1
  have hstop : ∀ d, P (D.markStop o s d) = P d := fun d => by
    by_cases hd : D.IsDisorientedAt o s d.1
    · rw [markStop, if_pos hd]
    · have h1 := D.out_markStop o s hd
      have hrot : o.out (D.rot (D.markStop o s d)) = o.out (D.rot d) := by
        obtain ⟨c, i⟩ := d
        have key : ∀ f : ZMod 4 → Bool, (∀ j, f (j + 2) = !f j) → ∀ i j : ZMod 4,
            (j = i + 1 ∨ j = i - 1) → f j = (!f i) → f (j + 1) = f (i + 1) := by
          decide
        obtain ⟨j, hj, he⟩ : ∃ j, (j = i + 1 ∨ j = i - 1) ∧ D.markStop o s (c, i) = (c, j) := by
          rw [markStop, if_neg hd]
          unfold smooth
          split_ifs
          · exact ⟨_, .inl rfl, rfl⟩
          · exact ⟨_, .inr rfl, rfl⟩
        rw [he] at h1 ⊢
        exact key (fun k => o.out (c, k)) (fun k => o.out_opp (c, k)) i j hj h1
      rw [hQ, hQ, hrot, markStop, if_neg hd, smooth_fst]
  have hdart : ∀ (m : D.StateMark o s) (b : Bool),
      P (D.markDart o s (m, b)).1 = Q m.1.1 + if b then 1 else 0 := fun m b => by
    have h := D.markSide_markDart o s (m, b)
    rw [hQ, show o.out (D.rot (D.markDart o s (m, b)).1) = b from congrArg Prod.snd h,
      show (D.markDart o s (m, b)).1.1 = m.1.1 from congrArg (fun q => q.1.1.1) h]
  refine ⟨fun q => Q (crossing q.1) + if q.2 then 1 else 0, fun m => by simp, ?_⟩
  rintro ⟨c, b⟩
  revert c
  show ∀ c : {c // D.IsDisorientedAt o s c}, Q c.1 + (if b then (1 : ℚ) else 0) =
    Q (D.farSide o s ((c, false), b)).1.1.1 +
      if (D.farSide o s ((c, false), b)).2 then 1 else 0
  intro c
  rw [← hdart (c, false) b, ← hdart]
  rw [farSide, markDart_markSide]
  have key : ∀ u v, Relation.EqvGen (fun u v => D.edge u = v ∨ D.markStop o s u = v) u v →
      P u = P v := fun u v h => by
    induction h with
    | rel a b hab => rcases hab with rfl | rfl; exacts [(hP a).symm, (hstop a).symm]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact key _ _ (PathEnd.eqvGen_otherEnd _ _ _ _)

open Classical in
/-- **No flux through a circle**: there are signs of the sides of the marks of a state, opposite at
each mark and constant along each interval, with as many positive sources as positive sinks on
every set of marks closed under neighbours. -/
theorem exists_colouring_flux (s : D.State) :
    ∃ β : (D.disorientedSmoothing o s).Mark × Bool → Bool, IsColouring β ∧
      ∀ A : (D.disorientedSmoothing o s).Mark → Prop,
        (∀ m m', Adjacent m m' → (A m ↔ A m')) →
          Nat.card {c : (D.disorientedSmoothing o s).Source // A (inl c) ∧ β (inl c, true) = true} =
            Nat.card {c : (D.disorientedSmoothing o s).Sink //
              A (inr c) ∧ β (inr c, true) = true} := by
  obtain ⟨v, hv, hint⟩ := exists_markPotential D o s
  have hv' : ∀ m b, v (m, b) = v (m, false) + if b then 1 else 0 := fun m b => by
    cases b <;> simp [hv]
  let sign : ℚ → Bool := fun x => decide (Even ⌊x⌋)
  refine ⟨fun q => sign (v q), ⟨fun m => ?_, fun x => congrArg sign (hint x)⟩, fun A hA => ?_⟩
  · show sign (v (m, false)) = !sign (v (m, true))
    simp only [sign, hv, Int.floor_add_one, Int.even_add_one]
    by_cases h : Even ⌊v (m, false)⌋ <;> simp [h]
  · let S := {c : (D.disorientedSmoothing o s).Source // A (inl c)}
    let T := {c : (D.disorientedSmoothing o s).Sink // A (inr c)}
    let p : S → ℚ := fun c => v (inl c.1, false)
    let q : T → ℚ := fun c => v (inr c.1, false)
    let n : ℚ → ℕ := fun k => Nat.card {c // p c = k}
    let n' : ℚ → ℕ := fun k => Nat.card {c // q c = k}
    let E : S × Bool ≃ T × Bool :=
      { toFun := fun x => (⟨((D.disorientedSmoothing o s).interval (x.1.1, x.2)).1,
            (hA _ _ ⟨(x.1.1, x.2), rfl, rfl⟩).1 x.1.2⟩,
          ((D.disorientedSmoothing o s).interval (x.1.1, x.2)).2)
        invFun := fun y => (⟨((D.disorientedSmoothing o s).interval.symm (y.1.1, y.2)).1,
            (hA _ _ ⟨_, rfl, rfl⟩).2 (by rw [Equiv.apply_symm_apply]; exact y.1.2)⟩,
          ((D.disorientedSmoothing o s).interval.symm (y.1.1, y.2)).2)
        left_inv := fun x => by
          refine Prod.ext (Subtype.ext ?_) ?_ <;> simp
        right_inv := fun y => by
          refine Prod.ext (Subtype.ext ?_) ?_ <;> simp }
    have sides : ∀ (X : Type) [Finite X] (q : X → ℚ) (k : ℚ),
        Nat.card {x : X × Bool // (q x.1 + if x.2 then 1 else 0) = k} =
          Nat.card {x : X // q x = k} + Nat.card {x : X // q x = k - 1} := fun X _ q k => by
      rw [← Nat.card_sum]
      refine Nat.card_congr (((Equiv.prodComm X Bool).trans (Equiv.boolProdEquivSum X)).subtypeEquiv
        (q := Sum.elim (fun x => q x = k) fun x => q x = k - 1) (fun x => ?_)
          |>.trans Equiv.subtypeSum)
      rcases x with ⟨x, _ | _⟩ <;> simp [Equiv.boolProdEquivSum, eq_sub_iff_add_eq]
    have hshift : ∀ k, n k + n (k - 1) = n' k + n' (k - 1) := fun k => by
      refine ((sides S p k).symm.trans ?_).trans (sides T q k)
      exact Nat.card_congr (E.subtypeEquiv fun x => Iff.of_eq
        (congrArg (· = k) (((hv' _ _).symm.trans (hint (x.1.1, x.2))).trans (hv' _ _))))
    have hn : n = n' := by
      obtain ⟨lo, hlo⟩ := (Set.toFinite (Set.range p ∪ Set.range q)).bddBelow
      refine eq_of_add_shift_eq n n' lo (fun k hk => ⟨?_, ?_⟩) hshift
      · exact Nat.card_eq_zero.2 (.inl ⟨fun c => absurd (hlo (.inl ⟨c.1, c.2⟩)) (not_le.2 hk)⟩)
      · exact Nat.card_eq_zero.2 (.inl ⟨fun c => absurd (hlo (.inr ⟨c.1, c.2⟩)) (not_le.2 hk)⟩)
    let e : S ≃ T := Equiv.ofFiberEquiv (f := p) (g := q)
      fun k => (Finite.card_eq.1 (congrFun hn k)).some
    have he : ∀ c, q (e c) = p c := fun c => Equiv.ofFiberEquiv_map (f := p) (g := q) _ c
    refine (Nat.card_congr ?_).trans
      ((Nat.card_congr (e.subtypeEquiv (p := fun c => sign (v (inl c.1, true)) = true)
        (q := fun c => sign (v (inr c.1, true)) = true) fun c => ?_)).trans (Nat.card_congr ?_))
    · exact (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm
    · rw [hv, hv]
      exact Iff.of_eq (congrArg (fun k => sign (k + 1) = true) (he c).symm)
    · exact Equiv.subtypeSubtypeEquivSubtypeInter (fun c => A (inr c))
        fun c => sign (v (inr c, true)) = true

/-- **Every circle of a state has disorientation number zero**: on a smoothing that is one circle
every orientation has as many positive sources as positive sinks. -/
theorem windingDifference_disorientedSmoothing (s : D.State)
    (hS : IsCircle (D.disorientedSmoothing o s))
    {β : (D.disorientedSmoothing o s).Mark × Bool → Bool} (hβ : IsColouring β) :
    windingDifference β = 0 := by
  obtain ⟨γ, hγ, h⟩ := exists_colouring_flux D o s
  have h0 : windingDifference γ = 0 := by
    have := h (fun _ => True) fun _ _ _ => Iff.rfl
    simp only [true_and] at this
    rw [windingDifference, this, sub_self]
  rcases eq_or_eq_flip hS hγ hβ with rfl | rfl
  · exact h0
  · rw [windingDifference_flip, h0, neg_zero]

end FurtherTheory

end
