/-
The edges of a cube of resolutions read backwards.
-/
import Canon.Lemmas.Khovanov.CubeCommutes
import Mathlib.Logic.Equiv.Sum
import Mathlib.Data.Matrix.Mul

/-!
# Reverse edge maps of a cube of resolutions

Setting of `Canon/Lemmas/Khovanov/CubeCommutes.lean`.  Every edge of the cube merges two circles
or splits one, and so does the same edge read backwards.  Reading the edges at a set of crossings
backwards therefore gives another cube of the same kind, with the states flipped at these
crossings; this is the cube of the diagram with these crossings changed.

## Main results

* `KhovanovB.CubeCommutes.edgeEntry_flip`: the edges of the flipped cube are the edges of the
  cube, read backwards at the flipped crossings.
* `KhovanovB.CubeCommutes.sum_edgeEntry_mul_reverseEntry_comm`,
  `KhovanovB.CubeCommutes.sum_reverseEntry_mul_reverseEntry_comm`: edge maps at two crossings
  commute, whichever way each of them is read.
* `KhovanovB.CubeCommutes.sum_edgeEntry_mul_reverseEntry_self`: at one crossing the edge followed
  by its reverse, plus the reverse followed by the edge, multiplies by the sum of the variables of
  the two strands.
* `KhovanovB.CubeCommutes.reverseEntry_eq_edgeEntry_flipLabels`: the reverse edge map is the
  transpose of the edge map for the dual basis of the algebra.
-/

namespace KhovanovB

namespace CubeCommutes

open Finset Function

section Local

variable {X A B : Type*} [Fintype X] [DecidableEq A] [DecidableEq B]

/-- The coefficient of the labelling `ℓ'` in the product of the labelling `ℓ` of the circles of
`f` with the variable of the circle through the point `e`: this circle is labelled `1` in `ℓ` and
`x` in `ℓ'`, and the other labels agree. -/
def pointCoeff (f : X → A) (e : X) (ℓ ℓ' : A → Bool) : ℤ :=
  if ℓ (f e) = false ∧ ℓ' (f e) = true ∧ ∀ z, f z ≠ f e → ℓ' (f z) = ℓ (f z) then 1 else 0

variable [DecidableEq X] [Fintype A] [Fintype B]

omit [DecidableEq B] [Fintype B] in
/-- Multiplication by the variable of a circle, seen in the ambient module. -/
theorem sum_pointCoeff {f : X → A} (hf : Function.Surjective f) (e : X) (ℓ : A → Bool)
    (L : X → Bool) :
    ∑ ℓ' : A → Bool, pointCoeff f e ℓ ℓ' * image f ℓ' L = mulVar e (image f ℓ) L := by
  rw [mulVar_image, sum_mul_image]
  unfold pointCoeff
  by_cases h : ∀ a, count1 f L a + (if a = f e then 1 else 0) = if ℓ a then 0 else 1
  · have he := h (f e)
    rw [if_pos rfl] at he
    have hℓ : ℓ (f e) = false := by
      by_contra hl
      rw [if_pos (by simpa using hl)] at he
      omega
    have h0 : count1 f L (f e) = 0 := by simpa [hℓ] using he
    have hle : ∀ a, count1 f L a ≤ 1 := fun a => by
      have := h a
      split_ifs at this <;> omega
    have hoff : ∀ z, f z ≠ f e → decide (count1 f L (f z) = 0) = ℓ (f z) := fun z hz => by
      have := h (f z)
      rw [if_neg hz, add_zero] at this
      exact ((le_one_and_decide_iff _ _).2 this).2
    rw [if_pos h, if_pos hle, if_pos ⟨hℓ, by simpa using h0, hoff⟩]
  · rw [if_neg h]
    by_cases hle : ∀ a, count1 f L a ≤ 1
    · rw [if_pos hle, if_neg]
      rintro ⟨hℓ, h0, hoff⟩
      refine h fun a => ?_
      obtain ⟨z, rfl⟩ := hf a
      by_cases hz : f z = f e
      · rw [hz, if_pos rfl, hℓ, of_decide_eq_true h0]
        rfl
      · rw [if_neg hz, add_zero]
        exact (le_one_and_decide_iff _ _).1 ⟨hle _, hoff z hz⟩
    · rw [if_neg hle]

/-- An edge followed by its reverse multiplies by the sum of the variables of the two strands. -/
theorem sum_edgeCoeff_mul_edgeCoeff {f : X → A} {g : X → B} {p q : X}
    (h : MergeOrSplit f g p q) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (ℓ ℓ'' : A → Bool) :
    ∑ ℓ' : B → Bool, edgeCoeff f g p q mulCoeff comulCoeff ℓ ℓ' *
        edgeCoeff g f p q mulCoeff comulCoeff ℓ' ℓ'' =
      pointCoeff f p ℓ ℓ'' + pointCoeff f q ℓ ℓ'' := by
  refine congrFun (coeff_eq_of_sum_mul_image_eq hf
    (fun ℓ'' => ∑ ℓ' : B → Bool, edgeCoeff f g p q mulCoeff comulCoeff ℓ ℓ' *
      edgeCoeff g f p q mulCoeff comulCoeff ℓ' ℓ'')
    (fun ℓ'' => pointCoeff f p ℓ ℓ'' + pointCoeff f q ℓ ℓ'') fun L => ?_) ℓ''
  have h' : MergeOrSplit g f p q := Or.symm h
  calc
    ∑ ℓ'', (∑ ℓ' : B → Bool, edgeCoeff f g p q mulCoeff comulCoeff ℓ ℓ' *
        edgeCoeff g f p q mulCoeff comulCoeff ℓ' ℓ'') * image f ℓ'' L
      = ∑ ℓ' : B → Bool, edgeCoeff f g p q mulCoeff comulCoeff ℓ ℓ' *
          edgeOp g p q (image g ℓ') L := by
        simp only [← sum_edgeCoeff h' hg hf, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
    _ = edgeOp g p q (edgeOp f p q (image f ℓ)) L := by
        rw [← edgeOp_sum]
        simp only [sum_edgeCoeff h hf hg]
    _ = mulVar p (image f ℓ) L + mulVar q (image f ℓ) L := by
        rcases h with h | h
        · simp only [edgeOp, if_neg h.1, if_pos h.2.1]
        · simp only [edgeOp, if_pos h.2.1, if_neg h.1]
    _ = ∑ ℓ'', (pointCoeff f p ℓ ℓ'' + pointCoeff f q ℓ ℓ'') * image f ℓ'' L := by
        simp only [add_mul, Finset.sum_add_distrib, sum_pointCoeff hf]

omit [DecidableEq X] [Fintype A] [Fintype B] in
/-- An edge read backwards is the transpose of the edge for the dual basis, in which the two
labels are exchanged. -/
theorem edgeCoeff_flipLabels {f : X → A} {g : X → B} {p q : X} (h : MergeOrSplit f g p q)
    (ℓ : A → Bool) (ℓ' : B → Bool) :
    edgeCoeff g f p q mulCoeff comulCoeff ℓ' ℓ =
      edgeCoeff f g p q mulCoeff comulCoeff (fun a => !ℓ a) (fun b => !ℓ' b) := by
  have hm : ∀ a b c, comulCoeff c a b = mulCoeff (!a) (!b) (!c) := by decide
  have hΔ : ∀ a b c, mulCoeff a b c = comulCoeff (!c) (!a) (!b) := by decide
  unfold edgeCoeff
  rcases h with h | h
  · have hcond : (∀ z, g z ≠ g p → g z ≠ g q → ℓ (f z) = ℓ' (g z)) ↔
        ∀ z, f z ≠ f p → f z ≠ f q → (!ℓ' (g z)) = !ℓ (f z) := by
      refine forall_congr' fun z => ?_
      rw [← h.2.1, Bool.not_inj_iff, ne_eq, h.coarse_eq_iff z]
      tauto
    rw [if_pos h.2.1, if_neg h.1, ← hm]
    exact if_congr hcond rfl rfl
  · have hcond : (∀ z, g z ≠ g p → g z ≠ g q → ℓ (f z) = ℓ' (g z)) ↔
        ∀ z, f z ≠ f p → f z ≠ f q → (!ℓ' (g z)) = !ℓ (f z) := by
      refine forall_congr' fun z => ?_
      rw [← h.2.1, Bool.not_inj_iff, ne_eq (f z), h.coarse_eq_iff z]
      tauto
    rw [if_neg h.1, if_pos h.2.1, ← hΔ]
    exact if_congr hcond rfl rfl

end Local

section Global

variable {n : ℕ} {X : Type*} [Fintype X] {Circ : (Fin n → Bool) → Type*}
  [∀ s, DecidableEq (Circ s)]

/-- The flip of the states of a cube at the crossings marked by `b`. -/
def flipState (b : Fin n → Bool) : Equiv.Perm (Fin n → Bool) :=
  Function.Involutive.toPerm (fun s k => xor (s k) (b k))
    (fun s => funext fun k => by simp)

/-- The flip of a state at a crossing: exchanged exactly at the marked crossings. -/
theorem flipState_apply (b s : Fin n → Bool) (k : Fin n) :
    flipState b s k = xor (s k) (b k) :=
  rfl

/-- A flip commutes with changing one crossing. -/
theorem flipState_update (b s : Fin n → Bool) (c : Fin n) (v : Bool) :
    flipState b (update s c v) = update (flipState b s) c (xor v (b c)) := by
  funext k
  by_cases h : k = c
  · subst h
    simp [flipState_apply]
  · simp [flipState_apply, update_of_ne h]

/-- The enhanced states of the flipped cube are those of the cube. -/
def flipGen (b : Fin n → Bool) :
    (Σ s : Fin n → Bool, Circ (flipState b s) → Bool) ≃ Σ s : Fin n → Bool, Circ s → Bool :=
  Equiv.sigmaCongrLeft (β := fun s => Circ s → Bool) (flipState b)

/-- The coefficient of the edge at the crossing `c` read backwards, from a state with the
1-smoothing at `c` to the one with the 0-smoothing there. -/
def reverseEntry (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (m Δ : Bool → Bool → Bool → ℤ) (c : Fin n) (x y : Σ s : Fin n → Bool, Circ s → Bool) : ℤ :=
  if x.1 c = true ∧ y.1 = update x.1 c false then
    edgeCoeff (circleOf x.1) (circleOf y.1) (p c) (q c) m Δ x.2 y.2
  else 0

/-- An edge map at `c` changes the state at `c` and nowhere else. -/
theorem edgeEntry_ne_zero_state {circleOf : ∀ s, X → Circ s} {p q : Fin n → X}
    {m Δ : Bool → Bool → Bool → ℤ} {c : Fin n} {x y : Σ s : Fin n → Bool, Circ s → Bool}
    (h : edgeEntry circleOf p q m Δ c x y ≠ 0) : y.1 = update x.1 c (!x.1 c) := by
  unfold edgeEntry at h
  split_ifs at h with h1
  · rw [h1.1]
    exact h1.2
  · exact absurd rfl h

/-- A reverse edge map at `c` changes the state at `c` and nowhere else. -/
theorem reverseEntry_ne_zero_state {circleOf : ∀ s, X → Circ s} {p q : Fin n → X}
    {m Δ : Bool → Bool → Bool → ℤ} {c : Fin n} {x y : Σ s : Fin n → Bool, Circ s → Bool}
    (h : reverseEntry circleOf p q m Δ c x y ≠ 0) : y.1 = update x.1 c (!x.1 c) := by
  unfold reverseEntry at h
  split_ifs at h with h1
  · rw [h1.1]
    exact h1.2
  · exact absurd rfl h

/-- The edges of the cube flipped at `b` are the edges of the cube, read backwards at the
crossings marked by `b`. -/
theorem edgeEntry_flip (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (m Δ : Bool → Bool → Bool → ℤ) (b : Fin n → Bool) (c : Fin n)
    (x y : Σ s : Fin n → Bool, Circ (flipState b s) → Bool) :
    edgeEntry (fun s => circleOf (flipState b s)) p q m Δ c x y =
      if b c then reverseEntry circleOf p q m Δ c (flipGen b x) (flipGen b y)
      else edgeEntry circleOf p q m Δ c (flipGen b x) (flipGen b y) := by
  obtain ⟨s, ℓ⟩ := x
  obtain ⟨t, ℓ'⟩ := y
  have hiff : t = update s c true ↔
      flipState b t = update (flipState b s) c (xor true (b c)) := by
    rw [← flipState_update, (flipState b).apply_eq_iff_eq]
  cases hb : b c
  · have hs : flipState b s c = s c := by simp [flipState_apply, hb]
    rw [hb] at hiff
    simp only [flipGen, Equiv.sigmaCongrLeft_apply, edgeEntry, Bool.false_eq_true, if_false, hs]
    exact if_congr (and_congr_right fun _ => hiff) rfl rfl
  · have hs : flipState b s c = !s c := by simp [flipState_apply, hb]
    rw [hb] at hiff
    simp only [flipGen, Equiv.sigmaCongrLeft_apply, reverseEntry, edgeEntry, if_true, hs,
      Bool.not_eq_true']
    exact if_congr (and_congr_right fun _ => hiff) rfl rfl

omit [Fintype X] [∀ s, DecidableEq (Circ s)] in
/-- The flipped cube is again a cube of merges and splits. -/
theorem mergeOrSplit_flip {circleOf : ∀ s, X → Circ s} {p q : Fin n → X}
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    (b : Fin n → Bool) (s s' : Fin n → Bool) (c : Fin n) (hc : s c = false)
    (hs' : s' = update s c true) :
    MergeOrSplit (circleOf (flipState b s)) (circleOf (flipState b s')) (p c) (q c) := by
  subst hs'
  rw [flipState_update]
  cases hb : b c
  · exact hMS _ _ c (by simp [flipState_apply, hc, hb]) rfl
  · refine Or.symm (hMS _ _ c (by simp) ?_)
    have h : flipState b s c = true := by simp [flipState_apply, hc, hb]
    rw [update_idem, ← h, update_eq_self]

variable [DecidableEq X] [∀ s, Fintype (Circ s)] {circleOf : ∀ s, X → Circ s} {p q : Fin n → X}

/-- The edge maps at two different crossings commute when those at the crossings marked by `b`
are read backwards. -/
theorem sum_flipped_mul_flipped_comm (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    (b : Fin n → Bool) {c c' : Fin n} (hne : c ≠ c')
    (x z : Σ s : Fin n → Bool, Circ s → Bool) :
    ∑ y : Σ s : Fin n → Bool, Circ s → Bool,
        (if b c then reverseEntry circleOf p q mulCoeff comulCoeff c x y
          else edgeEntry circleOf p q mulCoeff comulCoeff c x y) *
        (if b c' then reverseEntry circleOf p q mulCoeff comulCoeff c' y z
          else edgeEntry circleOf p q mulCoeff comulCoeff c' y z) =
      ∑ y : Σ s : Fin n → Bool, Circ s → Bool,
        (if b c' then reverseEntry circleOf p q mulCoeff comulCoeff c' x y
          else edgeEntry circleOf p q mulCoeff comulCoeff c' x y) *
        (if b c then reverseEntry circleOf p q mulCoeff comulCoeff c y z
          else edgeEntry circleOf p q mulCoeff comulCoeff c y z) := by
  obtain ⟨x, rfl⟩ := (flipGen b).surjective x
  obtain ⟨z, rfl⟩ := (flipGen b).surjective z
  refine ((flipGen b).sum_comp _).symm.trans (Eq.trans ?_ ((flipGen b).sum_comp _))
  simp only [← edgeEntry_flip]
  exact sum_edgeEntry_mul_edgeEntry_comm _ p q (fun s => hsurj _)
    (mergeOrSplit_flip hMS b) hne x z

/-- The edge map at one crossing commutes with the reverse edge map at another one. -/
theorem sum_edgeEntry_mul_reverseEntry_comm (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    {c c' : Fin n} (hne : c ≠ c') (x z : Σ s : Fin n → Bool, Circ s → Bool) :
    ∑ y : Σ s : Fin n → Bool, Circ s → Bool,
        edgeEntry circleOf p q mulCoeff comulCoeff c x y *
          reverseEntry circleOf p q mulCoeff comulCoeff c' y z =
      ∑ y : Σ s : Fin n → Bool, Circ s → Bool,
        reverseEntry circleOf p q mulCoeff comulCoeff c' x y *
          edgeEntry circleOf p q mulCoeff comulCoeff c y z := by
  simpa [hne] using sum_flipped_mul_flipped_comm hsurj hMS (fun k => decide (k = c')) hne x z

/-- The reverse edge maps at two crossings commute. -/
theorem sum_reverseEntry_mul_reverseEntry_comm (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    {c c' : Fin n} (hne : c ≠ c') (x z : Σ s : Fin n → Bool, Circ s → Bool) :
    ∑ y : Σ s : Fin n → Bool, Circ s → Bool,
        reverseEntry circleOf p q mulCoeff comulCoeff c x y *
          reverseEntry circleOf p q mulCoeff comulCoeff c' y z =
      ∑ y : Σ s : Fin n → Bool, Circ s → Bool,
        reverseEntry circleOf p q mulCoeff comulCoeff c' x y *
          reverseEntry circleOf p q mulCoeff comulCoeff c y z := by
  simpa using sum_flipped_mul_flipped_comm hsurj hMS (fun _ => true) hne x z

omit [DecidableEq X] in
/-- A sum over the enhanced states that is supported over one state. -/
theorem sum_sigma_eq {s : Fin n → Bool} (F : (Σ s : Fin n → Bool, Circ s → Bool) → ℤ)
    (h : ∀ y, y.1 ≠ s → F y = 0) : ∑ y, F y = ∑ ℓ : Circ s → Bool, F ⟨s, ℓ⟩ := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single s]
  · exact fun t _ ht => Finset.sum_eq_zero fun ℓ _ => h ⟨t, ℓ⟩ ht
  · exact fun h' => absurd (Finset.mem_univ _) h'

/-- **An edge and its reverse.**  Going along the edge at `c` and back, or back and along,
multiplies by the sum of the variables of the circles through the two strands at `c`. -/
theorem sum_edgeEntry_mul_reverseEntry_self (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    (c : Fin n) (s : Fin n → Bool) (ℓ ℓ'' : Circ s → Bool) :
    ∑ y : Σ s : Fin n → Bool, Circ s → Bool,
        (edgeEntry circleOf p q mulCoeff comulCoeff c ⟨s, ℓ⟩ y *
            reverseEntry circleOf p q mulCoeff comulCoeff c y ⟨s, ℓ''⟩ +
          reverseEntry circleOf p q mulCoeff comulCoeff c ⟨s, ℓ⟩ y *
            edgeEntry circleOf p q mulCoeff comulCoeff c y ⟨s, ℓ''⟩) =
      pointCoeff (circleOf s) (p c) ℓ ℓ'' + pointCoeff (circleOf s) (q c) ℓ ℓ'' := by
  cases hc : s c
  · have hback : s = update (update s c true) c false := by
      rw [update_idem, ← hc, update_eq_self]
    rw [sum_sigma_eq (s := update s c true) _ fun y hy => by
      simp [edgeEntry, reverseEntry, hc, hy]]
    rw [← sum_edgeCoeff_mul_edgeCoeff (hMS s _ c hc rfl) (hsurj _) (hsurj _)]
    refine Finset.sum_congr rfl fun ℓ' _ => ?_
    simp [edgeEntry, reverseEntry, hc, ← hback]
  · have hback : s = update (update s c false) c true := by
      rw [update_idem, ← hc, update_eq_self]
    rw [sum_sigma_eq (s := update s c false) _ fun y hy => by
      simp [edgeEntry, reverseEntry, hc, hy]]
    rw [← sum_edgeCoeff_mul_edgeCoeff (Or.symm (hMS _ s c (by simp) hback)) (hsurj _) (hsurj _)]
    refine Finset.sum_congr rfl fun ℓ' _ => ?_
    simp [edgeEntry, reverseEntry, hc, ← hback]

omit [DecidableEq X] [∀ s, Fintype (Circ s)] in
/-- The reverse edge map is the transpose of the edge map, with the labels of every circle
exchanged. -/
theorem reverseEntry_eq_edgeEntry_flipLabels
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    (c : Fin n) (x y : Σ s : Fin n → Bool, Circ s → Bool) :
    reverseEntry circleOf p q mulCoeff comulCoeff c x y =
      edgeEntry circleOf p q mulCoeff comulCoeff c ⟨y.1, fun C => !y.2 C⟩
        ⟨x.1, fun C => !x.2 C⟩ := by
  have hiff : (x.1 c = true ∧ y.1 = update x.1 c false) ↔
      (y.1 c = false ∧ x.1 = update y.1 c true) := by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by rw [h2, update_self], ?_⟩
      rw [h2, update_idem, ← h1, update_eq_self]
    · rintro ⟨h1, h2⟩
      refine ⟨by rw [h2, update_self], ?_⟩
      rw [h2, update_idem, ← h1, update_eq_self]
  unfold reverseEntry edgeEntry
  by_cases h : x.1 c = true ∧ y.1 = update x.1 c false
  · rw [if_pos h, if_pos (hiff.1 h),
      edgeCoeff_flipLabels (hMS y.1 x.1 c (hiff.1 h).1 (hiff.1 h).2) y.2 x.2]
  · rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]

end Global

end CubeCommutes

end KhovanovB
