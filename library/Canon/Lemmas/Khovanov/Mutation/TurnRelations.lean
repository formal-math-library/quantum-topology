/-
The relations between the arrows are kept by turning over a disc.
-/
import Canon.Lemmas.Khovanov.Mutation.CutCircles
import Canon.Lemmas.Khovanov.Odd.ArrowVectors

/-!
# Relations between arrows under a mutation in a disc

In a state, a relation between the arrows splits by the colour of the regions through which the
arrows run.  A relation of one colour stays one after the disc is turned, if the arrows inside
are reversed or not by a rule that depends only on the colour and the axis: where the two
strands inside meet the same matching outside and the turn would need the other rule, the
regions between the strands have the other colour and nothing flows between them.

* `Diagram.PD.DiscMutation.sideSign`, `colourSign`: the rule.
* `Diagram.PD.DiscMutation.sum_turn_eq_zero`: relations go to relations.
-/

namespace Diagram

namespace PD

open KhovanovOdd

variable {D D' : PD}

/-- Opposite darts at a crossing where a state differs from the state of a colouring lie in one
region of that colouring. -/
theorem regionSetoid_opp_of_ne {χ : D.Dart → Bool} {s : D.State} {c : D.Crossing}
    (h : s c ≠ D.checkerState χ c) (k : ZMod 4) :
    D.regionSetoid χ s (c, k) (c, k + 2) := by
  have e : Function.update (Function.update s c (D.checkerState χ c)) c (!D.checkerState χ c) =
      s := by
    rw [Function.update_idem, Function.update_eq_self_iff]
    exact (Bool.eq_not.2 h).symm
  have hr := regionSetoid_update (χ := χ) (t := Function.update s c (D.checkerState χ c))
    (Function.update_self ..) k
  rw [e] at hr
  rw [hr]
  exact (le_sup_right : Setoid.ofPair ((c, k) : D.Dart) (c, k + 2) ≤ _) (Setoid.ofPair_rel _ _)

/-- The boundary of a face of one colour lies in one region of that colour in every state. -/
theorem regionSetoid_of_sameCycle {χ : D.Dart → Bool}
    (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d) (h2 : ∀ d, χ (D.edge d) = !χ d) (s : D.State)
    {x y : D.Dart} (hx : χ x = true) (h : (D.rotPerm * D.edgePerm).SameCycle x y) :
    D.regionSetoid χ s x y := by
  obtain ⟨n, -, rfl⟩ := h.exists_pow_eq'
  suffices key : ∀ n : ℕ, χ (((D.rotPerm * D.edgePerm) ^ n) x) = true ∧
      D.regionSetoid χ s x (((D.rotPerm * D.edgePerm) ^ n) x) from (key n).2
  intro n
  induction n with
  | zero => exact ⟨hx, Setoid.refl' _ _⟩
  | succ n ih =>
    set z := ((D.rotPerm * D.edgePerm) ^ n) x with hz
    rw [pow_succ', Equiv.Perm.mul_apply, ← hz]
    show χ (D.rot (D.edge z)) = true ∧ _
    refine ⟨by rw [h1]; exact ih.1, Setoid.trans' _ ih.2 ?_⟩
    have e : D.smooth (D.checkerState χ) (D.edge z) = D.rot (D.edge z) := by
      have hcol : χ (D.edge z) = false := by rw [h2, ih.1]; rfl
      obtain ⟨⟨c, j⟩, hcj⟩ : ∃ d, D.edge z = d := ⟨_, rfl⟩
      rw [hcj] at hcol ⊢
      have key : D.checkerState χ c = (D.isOver (c, j) != χ (c, j)) := by
        have four : ∀ u : ZMod 4, u = 0 ∨ u = 0 + 1 ∨ u = 0 + 1 + 1 ∨ u = 0 + 1 + 1 + 1 := by
          decide
        have hr : ∀ u, χ (c, u + 1) = !χ (c, u) := fun u => colour_rot h1 h2 (c, u)
        unfold checkerState
        rcases four j with rfl | rfl | rfl | rfl <;> simp only [hr, D.isOver_rot] <;>
          cases D.isOver (c, 0) <;> cases χ (c, 0) <;> rfl
      unfold PD.smooth
      rw [key, hcol, if_pos (by cases D.isOver (c, j) <;> rfl)]
      rfl
    refine Setoid.trans' _ (Relation.EqvGen.rel z (D.edge z) (Or.inl rfl)) ?_
    show D.regionSetoid χ s (D.edge z) (D.rot (D.edge z))
    rw [← e]
    exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl))

namespace DiscMutation

variable (M : DiscMutation D D')

/-- A function constant on the cut circles of a state. -/
def IsCutConst (s : D.State) (g : D.Dart → ℤ) : Prop :=
  ∀ x y, M.cutSetoid s x y → g x = g y

/-- The flow of a combination of arrows through a function on darts. -/
def pairing (i : D.Crossing → ZMod 4) (x : D.Crossing → ℤ) (g : D.Dart → ℤ) : ℤ :=
  ∑ c, x c * (g (c, i c) - g (c, i c + 2))

/-- The part of a combination inside the disc. -/
def innerPart (x : D.Crossing → ℤ) : D.Crossing → ℤ := fun c => if M.inside c then x c else 0

/-- The part of a combination outside the disc. -/
def outerPart (x : D.Crossing → ℤ) : D.Crossing → ℤ := fun c => if M.inside c then 0 else x c

/-- Whether the arrows inside are kept, `1`, or reversed, `-1`, in regions of the colour of `χ`:
always reversed by a turn about the vertical axis, otherwise according to the colour at the
second point. -/
def sideSign (χ : D.Dart → Bool) : ℤ :=
  if M.reverses = false then -1 else if χ (M.outerEnd 1) = decide (M.perm 0 = 1) then 1 else -1

/-- The sign of an arrow in a state: of its side and of the colour through which it runs. -/
def colourSign (χ : D.Dart → Bool) (s : D.State) (c : D.Crossing) : ℤ :=
  if M.inside c then
    (if s c = D.checkerState χ c then M.sideSign (D.oppColouring χ) else M.sideSign χ)
  else 1

/-- A function on the circles, from functions on the cut circles inside and outside that agree at
the four points. -/
theorem isCircleConst_glue {s : D.State} {g g' : D.Dart → ℤ} (hg : M.IsCutConst s g)
    (hg' : M.IsCutConst s g') (h : ∀ k, g (M.innerEnd k) = g' (M.outerEnd k)) :
    IsCircleConst D s fun d => if M.inside d.1 then g d else g' d := by
  set f : D.Dart → ℤ := fun d => if M.inside d.1 then g d else g' d with hf
  have hcut : M.cutSetoid s ≤ Setoid.ker f := fun a b hab => by
    show f a = f b
    simp only [hf, M.inside_eq_of_cutSetoid hab, hg a b hab, hg' a b hab]
  have hle : StateCircles.circleSetoid D.edge (D.smooth s) ≤ Setoid.ker f := by
    refine Setoid.eqvGen_le ?_
    rintro a b (rfl | rfl)
    · by_cases ha : M.inside (D.edge a).1 = M.inside a.1
      · exact hcut (Relation.EqvGen.rel _ _ (Or.inl (if_pos ha).symm))
      · obtain ⟨k, rfl | rfl⟩ := M.edge_crossing a ha <;> show f _ = f _
        · simp only [hf, M.edge_innerEnd, M.inside_innerEnd, M.inside_outerEnd, h k,
            Bool.false_eq_true, if_false, if_true]
        · simp only [hf, M.edge_outerEnd, M.inside_innerEnd, M.inside_outerEnd, h k,
            Bool.false_eq_true, if_false, if_true]
    · exact hcut (Relation.EqvGen.rel _ _ (Or.inr rfl))
  exact fun a b hab => hle ((D.dartCircle_eq_iff_circleSetoid s a b).1 hab)

/-- A function on circles is constant on cut circles. -/
theorem isCutConst_of_isCircleConst {s : D.State} {f : D.Dart → ℤ} (hf : IsCircleConst D s f) :
    M.IsCutConst s f := fun x y h => hf x y (M.dartCircle_of_cutSetoid h)

/-- A function on circles has equal values at the two ends over a point. -/
theorem apply_innerEnd_eq {s : D.State} {f : D.Dart → ℤ} (hf : IsCircleConst D s f) (k : ZMod 4) :
    f (M.innerEnd k) = f (M.outerEnd k) :=
  hf _ _ (by rw [← M.edge_innerEnd, D.dartCircle_edge])

/-- The flow of the two parts. -/
theorem pairing_parts (i : D.Crossing → ZMod 4) (x : D.Crossing → ℤ) (g g' : D.Dart → ℤ) :
    pairing i x (fun d => if M.inside d.1 then g d else g' d) =
      pairing i (M.innerPart x) g + pairing i (M.outerPart x) g' := by
  simp only [pairing, innerPart, outerPart, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  cases M.inside c <;> simp

/-- Nothing flows through a constant. -/
theorem pairing_const (i : D.Crossing → ZMod 4) (x : D.Crossing → ℤ) (a : ℤ) :
    pairing i x (fun _ => a) = 0 := by
  simp [pairing]

/-- Turning a function over turns the flow around. -/
theorem pairing_const_sub (i : D.Crossing → ZMod 4) (x : D.Crossing → ℤ) (a : ℤ)
    (g : D.Dart → ℤ) : pairing i x (fun d => a - g d) = -pairing i x g := by
  simp only [pairing, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

section Colour

variable {χ : D.Dart → Bool} (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
  (h2 : ∀ d, χ (D.edge d) = !χ d) (h3 : ∀ k, χ (M.outerEnd k) = χ (M.innerEnd (k + 1)))

include h1 h2 h3 in
/-- **A relation of one colour** stays a relation when the disc is turned and the arrows inside
change by the sign of that colour. -/
theorem pairing_turn_of_colour {s : D.State} {i : D.Crossing → ZMod 4} {x : D.Crossing → ℤ}
    (hx : ∀ c, s c = D.checkerState χ c → x c = 0)
    (h : ∀ f, IsCircleConst D s f → pairing i x f = 0) {g : D.Dart → ℤ}
    (hg : M.IsCutConst s g) (hglue : ∀ k, g (M.innerEnd k) = g (M.outerEnd (M.perm k))) :
    M.sideSign χ * pairing i (M.innerPart x) g + pairing i (M.outerPart x) g = 0 := by
  set p := M.innerEnd with hp
  set q := M.outerEnd with hq
  have flat_in : ∀ g a, M.IsCutConst s g → (∀ k, g (p k) = a) →
      pairing i (M.innerPart x) g = 0 := fun g a hg hga => by
    have e := h _ (M.isCircleConst_glue hg (g' := fun _ => a) (fun _ _ _ => rfl) fun k => hga k)
    rwa [pairing_parts, pairing_const, add_zero] at e
  have flat_out : ∀ g a, M.IsCutConst s g → (∀ k, g (q k) = a) →
      pairing i (M.outerPart x) g = 0 := fun g a hg hga => by
    have e := h _ (M.isCircleConst_glue (g := fun _ => a) (fun _ _ _ => rfl) hg
      fun k => (hga k).symm)
    rwa [pairing_parts, pairing_const, zero_add] at e
  obtain ⟨m, hm, hmatch⟩ := M.exists_innerMatch h1 h2 h3 s
  obtain ⟨n, hn, hnmatch⟩ := M.exists_outerMatch h1 h2 h3 s
  have four : ∀ u : ZMod 4, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by decide
  have hperm : M.perm = (fun k => k + 2) ∨ M.perm = (fun k => 1 - k) ∨
      M.perm = fun k => 3 - k := M.axis.elim (fun a => Or.inl a.2) fun a => Or.inr a.2
  have hinv : ∀ k, M.perm (M.perm k) = k := by
    rcases hperm with e | e | e <;> rw [e] <;> decide
  have hgm : ∀ k, g (p (m k)) = g (p k) := fun k =>
    (hg _ _ ((hmatch k (m k)).2 (Or.inr rfl))).symm
  have hgn : ∀ k, g (q (n k)) = g (q k) := fun k =>
    (hg _ _ ((hnmatch k (n k)).2 (Or.inr rfl))).symm
  by_cases hmn : m = n
  swap
  · -- different matchings: everything is one circle
    have hqm : ∀ k, g (q (m k)) = g (q k) := by
      intro k
      have e1 := hglue (M.perm k)
      have e2 := hglue (M.perm (m k))
      rw [hinv] at e1 e2
      rw [← e2, ← e1]
      have comm : M.perm (m k) = m (M.perm k) := by
        clear * - hperm hm
        revert k
        rcases hperm with e | e | e <;> rcases hm with e' | e' <;> rw [e, e'] <;>
          intro k <;> revert k <;> decide
      rw [comm, hgm]
    have hq0 : ∀ k, g (q k) = g (q 0) := by
      have a1 := hqm 0
      have a2 := hgn 0
      have a3 := hqm 1
      have a4 := hgn 1
      intro k
      rcases hm with rfl | rfl <;> rcases hn with rfl | rfl
      · exact absurd rfl hmn
      · change g (q 1) = _ at a1
        change g (q 3) = _ at a2
        change g (q 2) = _ at a4
        rcases four k with rfl | rfl | rfl | rfl
        · rfl
        · exact a1
        · exact a4.trans a1
        · exact a2
      · change g (q 3) = _ at a1
        change g (q 1) = _ at a2
        change g (q 2) = _ at a3
        rcases four k with rfl | rfl | rfl | rfl
        · rfl
        · exact a2
        · exact a3.trans a2
        · exact a1
      · exact absurd rfl hmn
    rw [flat_in g _ hg fun k => (hglue k).trans (hq0 _), flat_out g _ hg hq0, mul_zero, add_zero]
  subst hmn
  -- one matching: two values
  have hpair : ∀ k, g (p k) = if k = 0 ∨ k = m 0 then g (p 0) else g (p 2) := by
    intro k
    split_ifs with hk
    · rcases hk with rfl | rfl
      · rfl
      · exact hgm 0
    · have hk2 : k = 2 ∨ k = m 2 := by
        revert hk k
        rcases hm with rfl | rfl <;> decide
      rcases hk2 with rfl | rfl
      · rfl
      · exact hgm 2
  -- no flow between the strands if their common region has the other colour
  have flux : ∀ k, m k ≠ k + 1 → χ (q k) = false → ∀ g, M.IsCutConst s g →
      pairing i (M.innerPart x) g = 0 := by
    intro k hk hcol g hg
    classical
    set g' : D.Dart → ℤ := fun d =>
      if M.cutSetoid s (q 0) d then g (p 0) else if M.cutSetoid s (q 2) d then g (p 2) else 0
      with hg'def
    have hg' : M.IsCutConst s g' := fun a b hab => by
      have e : ∀ z, (M.cutSetoid s z a ↔ M.cutSetoid s z b) := fun z =>
        ⟨fun hz => Setoid.trans' _ hz hab, fun hz => Setoid.trans' _ hz (Setoid.symm' _ hab)⟩
      simp only [hg'def, e]
    have hends : ∀ j, g (p j) = g' (q j) := by
      intro j
      have e2 : (j = 0 ∨ j = m 0) ∨ j = 2 ∨ j = m 2 := by
        revert j
        rcases hm with rfl | rfl <;> decide
      simp only [hg'def, hq, hnmatch]
      rcases e2 with hj | hj
      · rw [if_pos hj]
        rcases hj with rfl | rfl
        · rfl
        · exact (hg _ _ ((hmatch 0 _).2 (Or.inr rfl))).symm
      · have hne : ¬(j = 0 ∨ j = m 0) := by
          revert hj j
          rcases hm with rfl | rfl <;> decide
        rw [if_neg hne, if_pos hj]
        rcases hj with rfl | rfl
        · rfl
        · exact (hg _ _ ((hmatch 2 _).2 (Or.inr rfl))).symm
    set f : D.Dart → ℤ := fun d => if M.inside d.1 then g d else g' d with hfdef
    have hf : IsCircleConst D s f := M.isCircleConst_glue hg hg' hends
    obtain ⟨u, hu, hw⟩ := exists_regionDecomposition h1 h2 s f hf
    have e1 : pairing i (M.innerPart x) g = pairing i (M.innerPart x) fun d => f d - u d := by
      refine Finset.sum_congr rfl fun c _ => ?_
      cases hc : M.inside c
      · simp [innerPart, hc]
      · by_cases hsc : s c = D.checkerState χ c
        · simp [innerPart, hc, hx c hsc]
        · simp only [hfdef, hc, if_true, hu _ _ (regionSetoid_opp_of_ne hsc (i c))]
          ring
    have hw' : IsCircleConst D s fun d => f d - u d := fun a b hab =>
      hw a b (regionSetoid_of_dartCircle hab)
    rw [e1]
    -- make the values at the neighbours equal
    obtain ⟨g₄, hg₄, heq, hk4⟩ : ∃ g₄, IsCircleConst D s g₄ ∧
        pairing i (M.innerPart x) (fun d => f d - u d) = pairing i (M.innerPart x) g₄ ∧
        g₄ (p k) = g₄ (p (k + 1)) := by
      rcases M.sameFace k with hs | hs
      · refine ⟨_, hw', rfl, ?_⟩
        show f (p k) - u (p k) = f (p (k + 1)) - u (p (k + 1))
        have e := hw _ _ (regionSetoid_of_sameCycle (χ := D.oppColouring χ)
          (oppColouring_face h1) (oppColouring_edge h2) s
          (by rw [oppColouring, hcol]; rfl) hs)
        exact (M.apply_innerEnd_eq hw' k).trans e
      · set b := (f (p (k + 1)) - u (p (k + 1))) - (f (p k) - u (p k)) with hb
        refine ⟨fun d => f d - u d + if D.pieceSetoid (p k).1 d.1 then b else 0,
          fun a c hac => ?_, Finset.sum_congr rfl fun c _ => ?_, ?_⟩
        · have e : D.pieceSetoid (p k).1 a.1 ↔ D.pieceSetoid (p k).1 c.1 :=
            ⟨fun hz => Setoid.trans' _ hz (pieceSetoid_of_dartCircle hac),
              fun hz => Setoid.trans' _ hz (Setoid.symm' _ (pieceSetoid_of_dartCircle hac))⟩
          have hac' := hw' a c hac
          simp only [e]
          simp only at hac'
          rw [hac']
        · simp only [add_sub_add_right_eq_sub]
        · simp only [if_pos (Setoid.refl' D.pieceSetoid (p k).1),
            if_neg (show ¬D.pieceSetoid (p k).1 (p (k + 1)).1 from hs)]
          omega
    rw [heq]
    refine flat_in g₄ (g₄ (p k)) (M.isCutConst_of_isCircleConst hg₄) fun j => ?_
    have hg4m : ∀ l, g₄ (p (m l)) = g₄ (p l) := fun l =>
      ((M.isCutConst_of_isCircleConst hg₄) _ _ ((hmatch l (m l)).2 (Or.inr rfl))).symm
    have hj : (j = k ∨ j = m k) ∨ j = k + 1 ∨ j = m (k + 1) := by
      revert hk
      clear * - hm
      revert j k
      rcases hm with rfl | rfl <;> decide
    rcases hj with (rfl | rfl) | rfl | rfl
    · rfl
    · exact hg4m k
    · exact hk4.symm
    · exact (hg4m _).trans hk4.symm
  -- the colours at the outer ends
  have hcol : ∀ k, χ (q (k + 1)) = !χ (q k) := fun k => M.colour_outerEnd h2 h3 k
  by_cases hkeep : M.perm 0 = 0 ∨ M.perm 0 = m 0
  · -- the turn keeps both pairs
    have hid : ∀ k, g (p k) = g (q k) := by
      intro k
      rw [hglue k]
      have hk : M.perm k = k ∨ M.perm k = m k := by
        clear * - hperm hm hkeep
        revert hkeep
        revert k
        rcases hperm with e | e | e <;> rcases hm with rfl | rfl <;> rw [e] <;> decide
      rcases hk with e | e <;> rw [e]
      exact hgn k
    have e := h _ (M.isCircleConst_glue hg hg hid)
    rw [pairing_parts] at e
    rcases M.axis with ⟨hr, hp'⟩ | ⟨hr, hp'⟩
    · exfalso
      rw [hp'] at hkeep
      revert hkeep
      rcases hm with rfl | rfl <;> decide
    by_cases hc : χ (q 1) = decide (M.perm 0 = 1)
    · rw [sideSign, if_neg (by simp [hr]), if_pos hc, one_mul]
      exact e
    · have hz : pairing i (M.innerPart x) g = 0 := by
        rcases hp' with hp' | hp' <;> rw [hp'] at hc hkeep <;> rcases hm with rfl | rfl
        · refine flux 1 (by decide) ?_ g hg
          simpa [show ((3 : ZMod 4) = 1) ↔ False by decide] using hc
        · exact absurd hkeep (by decide)
        · exact absurd hkeep (by decide)
        · refine flux 0 (by decide) ?_ g hg
          have e0 := hcol 0
          rw [zero_add, show χ (q 1) = true by
            simpa [show ((3 : ZMod 4) = 1) ↔ False by decide] using hc] at e0
          simpa using e0.symm
      rw [hz, mul_zero]
      rwa [hz] at e
  · -- the turn exchanges the two pairs
    have hsum : ∀ k, g (p 0) + g (p 2) - g (p k) = g (q k) := by
      intro k
      have e := hglue (M.perm k)
      rw [hinv] at e
      rw [← e, hpair k, hpair (M.perm k)]
      have hiff : (M.perm k = 0 ∨ M.perm k = m 0) ↔ ¬(k = 0 ∨ k = m 0) := by
        clear * - hperm hm hkeep
        revert hkeep
        revert k
        rcases hperm with e | e | e <;> rcases hm with rfl | rfl <;> rw [e] <;> decide
      by_cases hk : k = 0 ∨ k = m 0
      · rw [if_pos hk, if_neg fun hh => hiff.1 hh hk]
        ring
      · rw [if_neg hk, if_pos (hiff.2 hk)]
        ring
    have hg'' : M.IsCutConst s fun d => g (p 0) + g (p 2) - g d := fun a b hab => by
      simp only [hg a b hab]
    have e := h _ (M.isCircleConst_glue hg'' hg hsum)
    rw [pairing_parts, pairing_const_sub] at e
    by_cases hsign : M.sideSign χ = -1
    · rw [hsign, neg_one_mul]
      exact e
    · have hz : pairing i (M.innerPart x) g = 0 := by
        unfold sideSign at hsign
        rcases M.axis with ⟨hr, hp'⟩ | ⟨hr, hp'⟩
        · exact absurd (if_pos hr) hsign
        rw [if_neg (by simp [hr])] at hsign
        have hc : χ (q 1) = decide (M.perm 0 = 1) := by
          by_contra hc
          exact hsign (if_neg hc)
        rcases hp' with hp' | hp' <;> rw [hp'] at hc hkeep <;> rcases hm with rfl | rfl
        · exact absurd (Or.inr rfl) hkeep
        · refine flux 0 (by decide) ?_ g hg
          have e0 := hcol 0
          rw [zero_add, show χ (q 1) = true by
            simpa [show ((3 : ZMod 4) = 1) ↔ False by decide] using hc] at e0
          simpa using e0.symm
        · refine flux 1 (by decide) ?_ g hg
          simpa [show ((3 : ZMod 4) = 1) ↔ False by decide] using hc
        · exact absurd (Or.inr rfl) hkeep
      rw [hz, mul_zero]
      rwa [hz, neg_zero] at e

include h1 h2 h3 in
/-- **Relations between arrows go to relations** when the disc is turned and the arrows inside
change by the sign of the colour through which they run. -/
theorem sum_turn_eq_zero {s : D.State} {i : D.Crossing → ZMod 4} {x : D.Crossing → ℤ}
    (h : ∀ f, IsCircleConst D s f → pairing i x f = 0) {g : D.Dart → ℤ}
    (hg : M.IsCutConst s g) (hglue : ∀ k, g (M.innerEnd k) = g (M.outerEnd (M.perm k))) :
    pairing i (fun c => M.colourSign χ s c * x c) g = 0 := by
  set xA : D.Crossing → ℤ := fun c => if s c = D.checkerState χ c then 0 else x c with hA
  set xB : D.Crossing → ℤ := fun c => if s c = D.checkerState χ c then x c else 0 with hB
  have hsplit : ∀ f, IsCircleConst D s f → pairing i xA f = 0 ∧ pairing i xB f = 0 := by
    intro f hf
    obtain ⟨u, hu, hw⟩ := exists_regionDecomposition h1 h2 s f hf
    have hsum : pairing i xA f + pairing i xB f = pairing i x f := by
      simp only [pairing, hA, hB, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
    have e : pairing i xA f = pairing i x fun d => f d - u d := by
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hsc : s c = D.checkerState χ c
      · have hr := hw _ _ (regionSetoid_opp_of_ne (χ := D.oppColouring χ) (s := s) (c := c)
          (by rw [checkerState_oppColouring, compState, hsc]; simp) (i c))
        simp only [hA, if_pos hsc, hr]
        ring
      · simp only [hA, if_neg hsc, hu _ _ (regionSetoid_opp_of_ne hsc (i c))]
        ring
    have eA : pairing i xA f = 0 :=
      e.trans (h _ fun a b hab => hw a b (regionSetoid_of_dartCircle hab))
    exact ⟨eA, by rw [eA, zero_add, h f hf] at hsum; exact hsum⟩
  have hA' := M.pairing_turn_of_colour h1 h2 h3 (x := xA)
    (fun c hc => if_pos hc) (fun f hf => (hsplit f hf).1) hg hglue
  have hB' := M.pairing_turn_of_colour (χ := D.oppColouring χ) (oppColouring_face h1)
    (oppColouring_edge h2) (fun k => by simp only [oppColouring, h3]) (x := xB)
    (fun c hc => by
      rw [checkerState_oppColouring, compState] at hc
      exact if_neg (by rw [hc]; simp))
    (fun f hf => (hsplit f hf).2) hg hglue
  refine Eq.trans ?_ ((congrArg₂ (· + ·) hA' hB').trans (add_zero 0))
  simp only [pairing, innerPart, outerPart, hA, hB, colourSign, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  cases M.inside c <;> by_cases hsc : s c = D.checkerState χ c <;>
    simp only [hsc, if_true, if_false, Bool.false_eq_true] <;> ring

end Colour

end DiscMutation

end PD

end Diagram
