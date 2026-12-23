/-
The blackboard numbers of the plat of a braid word are the framings of its closure.
-/
import Canon.Lemmas.Braid.ClosureFraming
import Canon.Lemmas.Braid.StrandReverse
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists.DrawnWrithe
import Canon.Lemmas.Kontsevich.Combinatorial.PlatMorseWord
import Canon.Lemmas.Kontsevich.Plat.ParallelDatum
import Canon.Lemmas.Kontsevich.Plat.PlatWordBase

/-!
# The blackboard numbers of a plat

The two strands of a letter of a plat word cross in the middle of the letter, and the diagram of
the plat has no other crossings. So the blackboard number of a component is the signed number of
the letters both of whose strands lie on it. For the plat word of a braid word this is the framing
of the component in the closed braid: the crossings with descending strands cancel.

## Main statements

* `Kontsevich.Plat.boardNumber_eq_weightedExponent`: the blackboard numbers of a plat.
* `Kontsevich.Plat.boardNumber_platWord`: the blackboard numbers of the plat of a braid word are
  the diagonal of the linking matrix of the word.
-/

open Set Braid StrandChord.Plat Kontsevich.LinkInvariance Autonomous.WordCat TangleB

noncomputable section

namespace Kontsevich

namespace Plat

variable {n k : ℕ}

/-- The weight of a crossing of two strands with a component and a direction: the sign of a
positive letter if both lie on the component `κ`, and zero otherwise. -/
def selfWeight (κ : Fin k) (u v : Fin k × Bool) : ℤ :=
  if u.1 = κ ∧ v.1 = κ then if u.2 = v.2 then 1 else -1 else 0

/-! ### The descending strands of the plat of a braid word -/

/-- The sum of a function over the places up to `s` after two neighbouring places are exchanged. -/
theorem sum_Iic_comp_adjSwap {A : Type*} [AddCommGroup A] (F : Fin n → A) (i : Fin (n - 1))
    (s : Fin n) :
    ∑ j ∈ Finset.Iic s, F (BraidGroup.adjSwap n i j) = ∑ j ∈ Finset.Iic s, F j +
      if s = ⟨i, by omega⟩ then F ⟨i + 1, by omega⟩ - F ⟨i, by omega⟩ else 0 := by
  split_ifs with h
  · subst h
    have h1 : ∑ j ∈ Finset.Iio (⟨i, by omega⟩ : Fin n), F (BraidGroup.adjSwap n i j) =
        ∑ j ∈ Finset.Iio (⟨i, by omega⟩ : Fin n), F j := by
      refine Finset.sum_congr rfl fun j hj => congrArg F (Fin.ext ?_)
      have := Fin.lt_def.1 (Finset.mem_Iio.1 hj)
      simp only at this
      rw [adjSwap_val_other i (by omega) (by omega)]
    have h2 : BraidGroup.adjSwap n i ⟨i, by omega⟩ = ⟨i + 1, by omega⟩ :=
      Fin.ext (adjSwap_val_left i rfl)
    rw [← Finset.Iio_insert, Finset.sum_insert (by simp), Finset.sum_insert (by simp), h1, h2]
    abel
  · rw [add_zero]
    refine Finset.sum_equiv (BraidGroup.adjSwap n i) (fun j => ?_) fun _ _ => rfl
    replace h : s.val ≠ i.val := fun e => h (Fin.ext e)
    rw [Finset.mem_Iic, Finset.mem_Iic, Fin.le_def, Fin.le_def, adjSwap_val]
    split_ifs <;> omega

/-- The number of pairs of a descending strand on `κ` and an ascending one on `κ` that is not to
the right of it. -/
def pairCount (κ : Fin k) (ℓ g : Fin n → Fin k) : ℤ :=
  ∑ s, if g s = κ then ∑ j ∈ Finset.Iic s, if ℓ j = κ then 1 else 0 else 0

/-- The count of pairs after two neighbouring ascending strands are exchanged. -/
theorem pairCount_comp_adjSwap (κ : Fin k) (ℓ g : Fin n → Fin k) (i : Fin (n - 1)) :
    pairCount κ (ℓ ∘ BraidGroup.adjSwap n i) g = pairCount κ ℓ g +
      if g ⟨i, by omega⟩ = κ then (if ℓ ⟨i + 1, by omega⟩ = κ then 1 else 0) -
        (if ℓ ⟨i, by omega⟩ = κ then 1 else 0) else 0 := by
  have h := fun s => sum_Iic_comp_adjSwap (fun j => if ℓ j = κ then (1 : ℤ) else 0) i s
  simp only [pairCount, Function.comp_apply, h]
  have e : ∀ s : Fin n, (if g s = κ then (∑ j ∈ Finset.Iic s, if ℓ j = κ then (1 : ℤ) else 0) +
      (if s = ⟨i, by omega⟩ then (if ℓ ⟨i + 1, by omega⟩ = κ then 1 else 0) -
        (if ℓ ⟨i, by omega⟩ = κ then 1 else 0) else 0) else 0) =
      (if g s = κ then (∑ j ∈ Finset.Iic s, if ℓ j = κ then (1 : ℤ) else 0) else 0) +
        if s = ⟨i, by omega⟩ then (if g ⟨i, by omega⟩ = κ then
          (if ℓ ⟨i + 1, by omega⟩ = κ then 1 else 0) -
            (if ℓ ⟨i, by omega⟩ = κ then 1 else 0) else 0) else 0 := by
    intro s
    by_cases hs : s = ⟨i, by omega⟩
    · subst hs
      simp only [if_true]
      split_ifs <;> simp
    · simp only [if_neg hs, add_zero]
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The component and the direction of the strand at a place, if the ascending strand of the pair
`s` lies on the component `ℓ s` and the descending one on `g s`. -/
def pairLabel (ℓ g : Fin n → Fin k) (e : Fin (2 * n)) : Fin k × Bool :=
  if isUp e then (ℓ (slot e), true) else (g (slot e), false)

/-- **The descending strands of a plat** only add the change of the count of pairs to the signed
number of self-crossings of a component. -/
theorem weightedExponent_platWord (κ : Fin k) (g : Fin n → Fin k)
    (w : List (Fin (n - 1) × Bool)) (ℓ : Fin n → Fin k) :
    weightedExponent (selfWeight κ) (platWord w.reverse).reverse (pairLabel ℓ g) +
        pairCount κ ℓ g =
      weightedExponent (fun x y => if x = κ ∧ y = κ then 1 else 0) w ℓ +
        pairCount κ (ℓ ∘ ⇑(strandPerm w)⁻¹) g := by
  induction w generalizing ℓ with
  | nil => simp [weightedExponent_nil]
  | cons a w ih =>
    have e1 : (platWord (a :: w).reverse).reverse =
        (⟨2 * a.1.val + 1, by have := a.1.isLt; omega⟩, false) ::
          (⟨2 * a.1.val, by have := a.1.isLt; omega⟩, a.2) ::
          (⟨2 * a.1.val + 1, by have := a.1.isLt; omega⟩, true) ::
          (platWord w.reverse).reverse := by
      simp [platWord, platLetter]
    have e2 : ((pairLabel ℓ g ∘ BraidGroup.adjSwap (2 * n) ⟨2 * a.1.val + 1, by omega⟩) ∘
        BraidGroup.adjSwap (2 * n) ⟨2 * a.1.val, by omega⟩) ∘
          BraidGroup.adjSwap (2 * n) ⟨2 * a.1.val + 1, by omega⟩ =
        pairLabel (ℓ ∘ BraidGroup.adjSwap n a.1) g := by
      funext e
      have h0 : (BraidGroup.adjSwap (2 * n) ⟨2 * a.1.val + 1, by omega⟩
          (BraidGroup.adjSwap (2 * n) ⟨2 * a.1.val, by omega⟩
            (BraidGroup.adjSwap (2 * n) ⟨2 * a.1.val + 1, by omega⟩ e))) =
          strandPerm (platLetter a) e := by
        simp [platLetter, strandPerm_cons, Equiv.Perm.mul_apply]
      simp only [Function.comp_apply, h0, pairLabel]
      rcases Nat.mod_two_eq_zero_or_one e.val with he | he
      · have h1 := strandPerm_platLetter_even a (slot e) (j := e) (by rw [val_slot]; omega)
        rw [if_pos (by simp [isUp, h1]), if_pos (by simp [isUp, he])]
        exact congrArg (fun s => (ℓ s, true)) (Fin.ext (by rw [val_slot, h1]; omega))
      · have h1 : ¬ isUp e = true := by simp [isUp, he]
        rw [strandPerm_platLetter_odd a he, if_neg h1, if_neg h1]
    have h := ih (ℓ ∘ BraidGroup.adjSwap n a.1)
    have e3 : (ℓ ∘ BraidGroup.adjSwap n a.1) ∘ ⇑(strandPerm w)⁻¹ =
        ℓ ∘ ⇑(strandPerm (a :: w))⁻¹ := by
      rw [strandPerm_cons, mul_inv_rev]
      rfl
    rw [pairCount_comp_adjSwap, e3] at h
    -- the labels at the three crossings
    have hn := a.1.isLt
    have hp : ∀ m (hm : m < 2 * n) (s : Fin n), m = 2 * s →
        pairLabel ℓ g ⟨m, hm⟩ = (ℓ s, true) := by
      rintro m hm s rfl
      exact (if_pos (isUp_even s)).trans (by rw [show slot ⟨2 * s, hm⟩ = s from slot_even s])
    have hq : ∀ m (hm : m < 2 * n) (s : Fin n), m = 2 * s + 1 →
        pairLabel ℓ g ⟨m, hm⟩ = (g s, false) := by
      rintro m hm s rfl
      exact (if_neg (by simp [isUp])).trans (by rw [show slot ⟨2 * s + 1, hm⟩ = s from slot_odd s])
    rw [e1, weightedExponent_cons, weightedExponent_cons, weightedExponent_cons,
      weightedExponent_cons, e2]
    have s1 : BraidGroup.adjSwap (2 * n) ⟨2 * a.1.val + 1, by omega⟩ ⟨2 * a.1.val, by omega⟩ =
        ⟨2 * a.1.val, by omega⟩ := Fin.ext (by rw [adjSwap_val]; simp only; split_ifs <;> omega)
    have s2 : BraidGroup.adjSwap (2 * n) ⟨2 * a.1.val + 1, by omega⟩
        ⟨2 * a.1.val + 1, by omega⟩ = ⟨2 * a.1.val + 2, by omega⟩ :=
      Fin.ext (by rw [adjSwap_val]; simp only; split_ifs <;> omega)
    have s3 : BraidGroup.adjSwap (2 * n) ⟨2 * a.1.val, by omega⟩
        ⟨2 * a.1.val + 1, by omega⟩ = ⟨2 * a.1.val, by omega⟩ :=
      Fin.ext (by rw [adjSwap_val]; simp only; split_ifs <;> omega)
    have s4 : BraidGroup.adjSwap (2 * n) ⟨2 * a.1.val, by omega⟩
        ⟨2 * a.1.val + 1 + 1, by omega⟩ = ⟨2 * a.1.val + 2, by omega⟩ :=
      Fin.ext (by rw [adjSwap_val]; simp only; split_ifs <;> omega)
    have s5 : BraidGroup.adjSwap (2 * n) ⟨2 * a.1.val + 1, by omega⟩
        ⟨2 * a.1.val + 2, by omega⟩ = ⟨2 * a.1.val + 1, by omega⟩ :=
      Fin.ext (by rw [adjSwap_val]; simp only; split_ifs <;> omega)
    simp only [Function.comp_apply, s1, s2, s3, s4, s5, hp (2 * a.1) (by omega) ⟨a.1, by omega⟩ rfl,
      hp (2 * a.1 + 2) (by omega) ⟨a.1 + 1, by omega⟩ rfl,
      hq (2 * a.1 + 1) (by omega) ⟨a.1, by omega⟩ rfl]
    by_cases u : ℓ ⟨a.1, by omega⟩ = κ <;> by_cases v : ℓ ⟨a.1 + 1, by omega⟩ = κ <;>
      by_cases z : g ⟨a.1, by omega⟩ = κ <;> cases hb : a.2 <;>
      simp only [selfWeight, u, v, z, if_true, if_false, and_self, and_true, and_false,
        Bool.false_eq_true, Bool.true_eq_false] at h ⊢ <;> linarith

/-! ### The letters of a reversed word -/

/-- The strand on the left (`false`) or on the right (`true`) of a letter, below it, named by its
place before the word, which is read from its last letter. -/
def letterEdge {m : ℕ} (W : List (Fin (m - 1) × Bool)) (i : Fin W.length) (b : Bool) : Fin m :=
  strandPerm (W.drop (i + 1)) ⟨W[i].1 + b.toNat, by cases b <;> simp <;> omega⟩

/-- The weighted exponent sum of a reversed word as a sum over the letters of the word. -/
theorem weightedExponent_reverse {ι : Type*} {m : ℕ} (φ : ι → ι → ℤ) (hφ : ∀ u v, φ u v = φ v u)
    (W : List (Fin (m - 1) × Bool)) (lab : Fin m → ι) :
    weightedExponent φ W.reverse lab = ∑ i : Fin W.length, (if W[i].2 then 1 else -1) *
      φ (lab (letterEdge W i false)) (lab (letterEdge W i true)) := by
  induction W with
  | nil => rfl
  | cons a W ih =>
    rw [List.reverse_cons, weightedExponent_append, ih, strandPerm_reverse, inv_inv,
      weightedExponent_cons, weightedExponent_nil, add_comm, add_zero]
    refine Eq.trans (congrArg₂ _ ?_ rfl) (Fin.sum_univ_succ (n := W.length)
      fun i : Fin (W.length + 1) => (if (a :: W)[i].2 then 1 else -1) *
        φ (lab (letterEdge (a :: W) i false)) (lab (letterEdge (a :: W) i true))).symm
    show (if a.2 = true then φ (lab (strandPerm W _)) (lab (strandPerm W _))
      else -φ (lab (strandPerm W _)) (lab (strandPerm W _))) =
        (if a.2 = true then 1 else -1) * φ (lab (strandPerm W _)) (lab (strandPerm W _))
    split_ifs
    · exact (one_mul _).symm
    · rw [neg_one_mul, hφ]
      rfl

/-! ### The crossings of a plat -/

variable {x : Fin (2 * n) → ℝ} {δ : Fin (2 * n - 1) → ℝ} {W : List (Fin (2 * n - 1) × Bool)}
  {f : Fin k → Fin n} {g : Fin n → Fin k} {L : Link3 k} {T : TangleB 0 k} {A B C : ℝ}

/-- The height of the middle of a letter. -/
def letterHeight (W : List (Fin (2 * n - 1) × Bool)) (i : Fin W.length) : ℝ :=
  1 - (2 * i + 1) / W.length

/-- Different letters have different heights. -/
theorem letterHeight_injective : Function.Injective (letterHeight W) := by
  intro i j h
  have hℓ : (0 : ℝ) < W.length := by exact_mod_cast i.pos
  simp only [letterHeight] at h
  have := (div_left_inj' hℓ.ne').1 (sub_right_injective h)
  exact Fin.ext (by exact_mod_cast (by linarith : (i : ℝ) = j))

/-- The height of a letter is the middle of its window. -/
theorem letterDepth_letterHeight (i : Fin W.length) :
    letterDepth W.length i (letterHeight W i) = 1 / 2 :=
  letterDepth_middle i.pos i

/-- The letters lie between the heights `-1` and `1`. -/
theorem abs_letterHeight_le (i : Fin W.length) : |letterHeight W i| ≤ 1 := by
  have hmid := letterDepth_letterHeight i
  exact abs_le_one_of_letterDepth i.2 (by rw [hmid]; norm_num) (by rw [hmid]; norm_num)

/-- The positions of the two strands of a letter in its middle. -/
theorem pos_letterEdge (x : Fin (2 * n) → ℝ) (δ : Fin (2 * n - 1) → ℝ) (i : Fin W.length)
    (b : Bool) : (wordDatum x δ W).pos (letterEdge W i b) (letterHeight W i) =
      ⟨x ⟨W[i].1 + 1, by omega⟩ - δ W[i].1, (if b then 1 else -1) *
        (bif W[i].2 then δ W[i].1 else -δ W[i].1)⟩ := by
  have hmid := letterDepth_letterHeight i
  rw [letterEdge, wordDatum_pos_letter x δ W i.2 _ (by rw [hmid]; norm_num)
    (by rw [hmid]; norm_num), hmid]
  cases b
  · rw [letterMove_half _ (Or.inr (adjSwap_val_left _ rfl)),
      if_neg (by rw [adjSwap_val_left _ rfl]; omega)]
    rfl
  · rw [letterMove_half _ (Or.inl (adjSwap_val_right _ rfl)), if_pos (adjSwap_val_right _ rfl)]
    rfl

/-- In the middle of a letter no other strand has the real part of its two strands. -/
theorem exists_letterEdge (h : IsAdmissible x δ) (i : Fin W.length) {e : Fin (2 * n)}
    (he : ((wordDatum x δ W).pos e (letterHeight W i)).re =
      x ⟨W[i].1 + 1, by omega⟩ - δ W[i].1) : ∃ b, e = letterEdge W i b := by
  have hmid := letterDepth_letterHeight i
  obtain ⟨q, rfl⟩ := (strandPerm (W.drop (i + 1))).surjective e
  rw [wordDatum_pos_letter x δ W i.2 _ (by rw [hmid]; norm_num) (by rw [hmid]; norm_num)] at he
  by_cases h1 : q.val = W[i].1.val
  · exact ⟨false, congrArg _ (Fin.ext h1)⟩
  by_cases h2 : q.val = W[i].1.val + 1
  · exact ⟨true, congrArg _ (Fin.ext h2)⟩
  have hq : BraidGroup.adjSwap (2 * n) W[i].1 q = q := Fin.ext (adjSwap_val_other _ h1 h2)
  change (letterMove x δ W[i] (BraidGroup.adjSwap (2 * n) W[i].1 q) _).re = _ at he
  rw [hq, letterMove_other x δ _ h1 h2, Complex.ofReal_re] at he
  have hδ := h.pos W[i].1
  have hs := h.slide_pos W[i].1
  have hb := base_succ_eq_add_slideLength x δ W[i].1
  rcases Nat.lt_or_ge q.val W[i].1.val with hlt | hge
  · have : x q < x ⟨W[i].1.val, by omega⟩ := h.strictMono (Fin.lt_def.2 hlt)
    linarith
  · have : x ⟨W[i].1.val + 1, by omega⟩ < x q :=
      h.strictMono (Fin.lt_def.2 (by simp only; omega))
    linarith

/-- The point of the plane under the crossing of a letter. -/
def letterPoint (x : Fin (2 * n) → ℝ) (δ : Fin (2 * n - 1) → ℝ) (A B : ℝ)
    (W : List (Fin (2 * n - 1) × Bool)) (i : Fin W.length) : ℝ × ℝ :=
  (x ⟨W[i].1 + 1, by omega⟩ - δ W[i].1 + A, letterHeight W i + B)

/-- The strands of a letter pass over its point, at different points of space. -/
theorem exists_circle_letterEdge (h : IsAdmissible x δ)
    (hB : ((wordDatum x δ W).picture f g).IsBoxOf L T A B C) (i : Fin W.length) :
    ∃ s s', T.circle (g (slot (letterEdge W i false))) s ≠
        T.circle (g (slot (letterEdge W i true))) s' ∧
      proj (T.circle (g (slot (letterEdge W i false))) s) = letterPoint x δ A B W i ∧
      proj (T.circle (g (slot (letterEdge W i true))) s') = letterPoint x δ A B W i := by
  have key : ∀ b, ∃ s, T.circle (g (slot (letterEdge W i b))) s =
      LinkPicture.boxPoint A B C ⟨x ⟨W[i].1 + 1, by omega⟩ - δ W[i].1, (if b then 1 else -1) *
        (bif W[i].2 then δ W[i].1 else -δ W[i].1)⟩ (letterHeight W i) := fun b => by
    obtain ⟨s, hs, hp⟩ := hB.presents.exists_param (e := letterEdge W i b)
      (picture_alive_of_abs_le _ (abs_letterHeight_le i))
    refine ⟨s / (2 * Real.pi), (hB.circle_eq _ _).trans ?_⟩
    rw [show 2 * Real.pi * (s / (2 * Real.pi)) = s by field_simp, ← pos_letterEdge]
    exact congrArg₂ (LinkPicture.boxPoint A B C) hp hs
  obtain ⟨s, hs⟩ := key false
  obtain ⟨s', hs'⟩ := key true
  refine ⟨s, s', fun e => ?_, congrArg proj hs, congrArg proj hs'⟩
  have hδ := h.pos W[i].1
  have := congrArg Complex.im (hB.boxPoint_injective (hs.symm.trans (e.trans hs'))).1
  cases hb : W[i].2 <;> simp only [hb, cond_true, cond_false, if_true, Bool.false_eq_true,
    if_false] at this <;> linarith

/-- **The crossing of a letter** lies over its point, and at its height no other points of the
tangle lie over one point of the plane. -/
theorem isCross_letterPoint (h : IsAdmissible x δ)
    (hB : ((wordDatum x δ W).picture f g).IsBoxOf L T A B C) (i : Fin W.length) :
    T.IsCross (letterPoint x δ A B W i) W[i].2 (!isUp (letterEdge W i false))
        (!isUp (letterEdge W i true)) ∧
      ∀ J ∈ T.jets, ∀ J' ∈ T.jets, proj J.1 = proj J'.1 → J.1 ≠ J'.1 →
        J.1.2.2 = letterHeight W i + B → proj J.1 = letterPoint x δ A B W i := by
  obtain ⟨-, X, -, -, hn, hL, hR⟩ := picture_isLayerAt_letter h hB i.2
  have key : ∀ J ∈ T.jets, ∀ J' ∈ T.jets, proj J.1 = proj J'.1 → J.1 ≠ J'.1 →
      J.1.2.2 = letterHeight W i + B → proj J.1 = (X, letterHeight W i + B) :=
    fun J hJ J' hJ' he hne hz => (eq_node_of_proj_eq (lo := letterHeight W i + B)
      (hi := letterHeight W i + B) hn hL hR (fun z hz hz' => absurd (le_antisymm hz.2 hz.1) hz')
      hJ hJ' he hne ⟨hz.ge, hz.le⟩).1
  obtain ⟨s, s', hne, hs, hs'⟩ := exists_circle_letterEdge h hB i
  have hX : letterPoint x δ A B W i = (X, letterHeight W i + B) :=
    hs.symm.trans (key (T.circle _ s, deriv (T.circle _) s) (Or.inr ⟨_, s, rfl⟩)
      (T.circle _ s', deriv (T.circle _) s') (Or.inr ⟨_, s', rfl⟩) (hs.trans hs'.symm) hne
      (congrArg Prod.snd hs))
  have hget : ∀ m (hm : m < 2 * n), (strandSigns (W.drop (i + 1))).getD m false =
      !isUp (strandPerm (W.drop (i + 1)) ⟨m, hm⟩) := fun m hm => by
    rw [← List.getElem_eq_getD (h := by simpa [strandSigns] using hm)]
    simp [strandSigns, platSign]
  refine ⟨?_, fun J hJ J' hJ' he hne hz => (key J hJ J' hJ' he hne hz).trans hX.symm⟩
  rw [hX]
  have hn' : T.IsCross (X, letterHeight W i + B) W[i].2
    ((strandSigns (W.drop (i + 1))).getD W[i].1 false)
    ((strandSigns (W.drop (i + 1))).getD (W[i].1 + 1) false) := hn
  rwa [hget _ (by omega), hget _ (by omega)] at hn'

/-- Two points of the tangle over one point of the plane are at the height of a letter. -/
theorem exists_letterHeight (h : IsAdmissible x δ) (hW : IsPlatWord W)
    (hB : ((wordDatum x δ W).picture f g).IsBoxOf L T A B C) {J J' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hJ : J ∈ T.jets) (hJ' : J' ∈ T.jets) (he : proj J.1 = proj J'.1) (hne : J.1 ≠ J'.1) :
    ∃ i, J.1.2.2 = letterHeight W i + B := by
  by_contra! hno
  have node : ∀ {t : ℝ} {s : Slab RibbonCat.sig}, T.IsLayerAt 0 T.width (t + B) s →
      J.1.2.2 - B = t → ∃ b, s.gen = .box b := by
    rintro t s ⟨-, X, -, -, hn, hL, hR⟩ rfl
    exact (eq_node_of_proj_eq hn hL hR (fun z hz hz' => absurd (le_antisymm hz.2 hz.1) hz')
      hJ hJ' he hne (by simp)).2
  have htip : ∀ e, ((wordDatum x δ W).picture f g).tipLevel e ≠ J.1.2.2 - B := fun e he => by
    change Fin (2 * n) at e
    rw [picture_tipLevel] at he
    split_ifs at he
    · obtain ⟨b, hb⟩ := node (picture_isLayerAt_cap h hW hB _) he.symm
      exact nomatch hb
    · obtain ⟨b, hb⟩ := node (picture_isLayerAt_cup h hW hB _) he.symm
      exact nomatch hb
  obtain ⟨l, hl⟩ := picture_exists_isLevelWord h hW hB htip fun i hi e =>
    hno ⟨i, hi⟩ (by rw [letterHeight, ← e]; ring)
  exact hne (congrArg Prod.fst (hl.eq_of_proj_eq hJ hJ' (by ring) he))

/-- A point of a component over the point of a letter is on one of the two edges of the letter. -/
theorem exists_letterEdge_of_proj (h : IsAdmissible x δ)
    (hB : ((wordDatum x δ W).picture f g).IsBoxOf L T A B C) {i : Fin W.length} {κ : Fin k} {s : ℝ}
    (hs : proj (T.circle κ s) = letterPoint x δ A B W i) :
    ∃ b, g (slot (letterEdge W i b)) = κ ∧ T.circle κ s = LinkPicture.boxPoint A B C
      ((wordDatum x δ W).pos (letterEdge W i b) (letterHeight W i)) (letterHeight W i) := by
  have hc := hB.circle_eq κ s
  have hz : L.height κ (2 * Real.pi * s) = letterHeight W i := by
    have := congrArg Prod.snd hs
    rw [hc] at this
    exact add_right_cancel this
  rw [hz] at hc
  rcases hB.presents.edge_or_tip κ (2 * Real.pi * s) with ⟨e, he, -, hp, -⟩ | ⟨e, -, hlev, -⟩
  · rw [hp, hz] at hc
    have hre : ((wordDatum x δ W).pos e (letterHeight W i)).re =
        x ⟨W[i].1 + 1, by omega⟩ - δ W[i].1 := by
      have := congrArg Prod.fst hs
      rw [hc] at this
      exact add_right_cancel this
    obtain ⟨b, rfl⟩ := exists_letterEdge h i hre
    exact ⟨b, he, hc⟩
  · exact absurd (hlev.symm.trans hz) (picture_tipLevel_ne e (abs_letterHeight_le i))

/-- **The blackboard numbers of a plat.** The blackboard number of a component is the signed
number of the letters both of whose strands lie on it. -/
theorem boardNumber_eq_weightedExponent (h : IsAdmissible x δ) (hW : IsPlatWord W)
    (hB : ((wordDatum x δ W).picture f g).IsBoxOf L T A B C) (κ : Fin k) :
    boardNumber T (Sum.inr κ) = ((weightedExponent (selfWeight κ) W.reverse
      (fun e => (g (slot e), isUp e)) : ℤ) : ℝ) := by
  classical
  set q := letterPoint x δ A B W with hq
  have hinj : Function.Injective q := fun i j e =>
    letterHeight_injective (add_right_cancel (congrArg Prod.snd e))
  let S : Finset (Fin W.length) := Finset.univ.filter fun i => ∀ b, g (slot (letterEdge W i b)) = κ
  let ε : ℝ × ℝ → ℤ := Function.extend q (fun i => if (W[i].2 = true ↔
    (!isUp (letterEdge W i false)) = !isUp (letterEdge W i true)) then 1 else -1) 0
  have hQ : ∀ p, p ∈ S.image q ↔ ∃ σ σ', T.circle κ σ ≠ T.circle κ σ' ∧
      proj (T.circle κ σ) = p ∧ proj (T.circle κ σ') = p := fun p => by
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have := exists_circle_letterEdge h hB i
      rwa [hi, hi] at this
    · rintro ⟨σ, σ', hne, hσ, hσ'⟩
      have hJ : ∀ r, (T.circle κ r, deriv (T.circle κ) r) ∈ T.jets := fun r => Or.inr ⟨κ, r, rfl⟩
      obtain ⟨i, hi⟩ := exists_letterHeight h hW hB (hJ σ) (hJ σ') (hσ.trans hσ'.symm) hne
      have hp := (isCross_letterPoint h hB i).2 _ (hJ σ) _ (hJ σ') (hσ.trans hσ'.symm) hne hi
      refine ⟨i, ?_, hp.symm.trans hσ⟩
      obtain ⟨b, hb, hc⟩ := exists_letterEdge_of_proj h hB hp
      obtain ⟨b', hb', hc'⟩ := exists_letterEdge_of_proj h hB (hσ'.trans (hσ.symm.trans hp))
      have hbb : b ≠ b' := fun e => hne (hc.trans (e ▸ hc'.symm))
      intro d
      rcases Bool.eq_or_eq_not d b with rfl | rfl
      · exact hb
      · rwa [← Bool.eq_not_of_ne hbb.symm]
  have hε : ∀ i, ε (q i) = if (W[i].2 = true ↔ (!isUp (letterEdge W i false)) =
      !isUp (letterEdge W i true)) then 1 else -1 := fun i => hinj.extend_apply _ _ i
  rw [boardNumber_circle_eq_sum_selfCrossings (picture_isMorseWord h hW hB) κ _ hQ ε,
    Finset.sum_image hinj.injOn, weightedExponent_reverse _ fun u v => ?_, Finset.sum_filter]
  · refine congrArg Int.cast (Finset.sum_congr rfl fun i _ => ?_)
    rw [hε, selfWeight, mul_ite, mul_zero]
    refine if_congr Bool.forall_bool ?_ rfl
    cases W[i].2 <;> by_cases e : isUp (letterEdge W i false) = isUp (letterEdge W i true) <;>
      simp [e]
  · simp only [selfWeight, and_comm, eq_comm]
  · intro p hp pos s t hc
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨h1, h2, h3⟩ := (isCross_letterPoint h hB i).1.unique hc
    rw [hε, h1, h2, h3]

/-- **The blackboard numbers of the plat of a braid word** are the framings of the closure of the
word. -/
theorem boardNumber_platWord {w : List (Fin (n - 1) × Bool)} (h : IsAdmissible x δ)
    (hg : IsBase (BraidGroup.toPerm (2 * n)
      (BraidGroup.mk (2 * n) (FreeGroup.mk (platWord w.reverse)))) f g)
    (hB : ((wordDatum x δ (platWord w.reverse)).picture f g).IsBoxOf L T A B C) (κ : Fin k) :
    boardNumber T (Sum.inr κ) =
      ((ReshetikhinTuraev.linkingMatrix w (ReshetikhinTuraev.Component.mk w (f κ))
        (ReshetikhinTuraev.Component.mk w (f κ)) : ℤ) : ℝ) := by
  rw [toPerm_platWord_reverse, IsBase, slotPerm_evenPerm] at hg
  have hlab : ∀ s, g (strandPerm w s) = g s := fun s =>
    (hg _ _).2 (Equiv.Perm.sameCycle_apply_right.2 ((hg s _).1 rfl))
  rw [boardNumber_eq_weightedExponent h (isPlatWord_platWord _) hB,
    linkingMatrix_self_eq_weightedExponent
      (fun s => ⟨g s, (hg s _).1 rfl, fun c hc => ((hg s c).2 hc).symm⟩) hlab
      (fun c => (hg _ _).2 (Equiv.Perm.SameCycle.refl _ _))]
  have e := weightedExponent_platWord κ g w g
  rw [labelling_comp_inv hlab, add_left_inj] at e
  rw [← e]
  congr 2
  funext a
  simp only [pairLabel]
  cases isUp a <;> rfl

end Plat

end Kontsevich

end
