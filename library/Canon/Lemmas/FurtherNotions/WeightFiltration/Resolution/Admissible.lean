/-
A centre of a weighted set of functions is admissible.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.Centre
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Centres are admissible

If the list `l` is a centre of the weighted set `E`, then each member of `E` has for `l` at least
the weight that it has in `E`.

## Main results

* `FurtherNotions.WeightFiltration.weightIdeal_le`: `weightIdeal l` is the smallest multiplicative
  family of ideals in which the members of `l` have their weights.
* `FurtherNotions.WeightFiltration.apply_mem_weightIdeal`: a derivation lowers the weight at most by the
  largest weight of a function that it does not kill.
* `FurtherNotions.WeightFiltration.IsCentre.mem_weightIdeal`: centres are admissible.
* `FurtherNotions.WeightFiltration.IsCentre.mono`: a centre of `E` remains one when functions that are
  admissible for it are added to `E`.
-/

namespace FurtherNotions.WeightFiltration

variable {A : Type*} [CommRing A]

/-! ### The ideals of functions of a given weight -/

/-- Every function has weight at least `c` when `c` is not positive. -/
theorem weightIdeal_of_nonpos (l : List (A × ℚ)) {c : ℚ} (hc : c ≤ 0) : weightIdeal l c = ⊤ := by
  induction l with
  | nil => simp [weightIdeal, hc]
  | cons p l ih =>
    refine top_le_iff.1 (le_trans ?_ (le_iSup _ 0))
    simp [ih]

/-- For the empty list only `0` has positive weight. -/
theorem weightIdeal_nil_of_pos {c : ℚ} (hc : 0 < c) : weightIdeal ([] : List (A × ℚ)) c = ⊥ := by
  simp [weightIdeal, hc]

/-- The ideals of functions of weight at least `c` decrease with `c`. -/
theorem weightIdeal_antitone (l : List (A × ℚ)) : Antitone (weightIdeal l) := by
  induction l with
  | nil =>
    intro c d hcd
    by_cases hd : d ≤ 0
    · simp [weightIdeal, hd, hcd.trans hd]
    · simp [weightIdeal, hd]
  | cons p l ih =>
    intro c d hcd
    exact iSup_mono fun j ↦ Ideal.mul_mono_right (ih (by linarith))

/-- A product of functions of weights at least `c` and `d` has weight at least `c + d`. -/
theorem weightIdeal_mul_le (l : List (A × ℚ)) (c d : ℚ) :
    weightIdeal l c * weightIdeal l d ≤ weightIdeal l (c + d) := by
  induction l generalizing c d with
  | nil =>
    by_cases hc : c ≤ 0
    · by_cases hd : d ≤ 0
      · simp [weightIdeal, hc, hd, add_nonpos hc hd]
      · simp [weightIdeal, hd]
    · simp [weightIdeal, hc]
  | cons p l ih =>
    simp only [weightIdeal, Ideal.iSup_mul, Ideal.mul_iSup]
    refine iSup_le fun j ↦ iSup_le fun i ↦ ?_
    have h : Ideal.span {p.1 ^ i} * Ideal.span {p.1 ^ j} = Ideal.span {p.1 ^ (i + j)} := by
      rw [Ideal.span_singleton_mul_span_singleton, pow_add]
    refine le_trans (le_of_eq (mul_mul_mul_comm _ _ _ _)) (le_trans ?_ (le_iSup _ (i + j)))
    rw [h]
    refine Ideal.mul_mono_right ((ih _ _).trans (weightIdeal_antitone l (le_of_eq ?_)))
    push_cast
    ring

/-- A longer list gives more functions of a given weight. -/
theorem weightIdeal_le_cons (p : A × ℚ) (l : List (A × ℚ)) (c : ℚ) :
    weightIdeal l c ≤ weightIdeal (p :: l) c := by
  refine le_trans (le_of_eq ?_) (le_iSup _ 0)
  simp

/-- The first function of a list has its weight. -/
theorem fst_mem_weightIdeal_cons (p : A × ℚ) (l : List (A × ℚ)) :
    p.1 ∈ weightIdeal (p :: l) p.2 := by
  refine (le_iSup (fun j : ℕ ↦ Ideal.span {p.1 ^ j} * weightIdeal l (p.2 - j * p.2)) 1 :) ?_
  simp [weightIdeal_of_nonpos]

/-- The functions of a list have their weights. -/
theorem mem_weightIdeal_of_mem {l : List (A × ℚ)} {p : A × ℚ} (h : p ∈ l) :
    p.1 ∈ weightIdeal l p.2 := by
  induction l with
  | nil => simp at h
  | cons q l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact fst_mem_weightIdeal_cons p l
    · exact weightIdeal_le_cons q l _ (ih h)

/-- The `n`-th power of a function of weight at least `c` has weight at least `n c`. -/
theorem pow_mem_weightIdeal {l : List (A × ℚ)} {c : ℚ} {y : A} (hy : y ∈ weightIdeal l c) (n : ℕ) :
    y ^ n ∈ weightIdeal l (n * c) := by
  induction n with
  | zero => simp [weightIdeal_of_nonpos]
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact weightIdeal_mul_le l _ _ (Ideal.mul_mem_mul ih hy)

/-- The ideals `weightIdeal l` are the smallest multiplicative family of ideals in which the members
of the list `l` have their weights. -/
theorem weightIdeal_le {l : List (A × ℚ)} {G : ℚ → Ideal A} (h₀ : ∀ c ≤ 0, G c = ⊤)
    (hG : ∀ c d, G c * G d ≤ G (c + d)) (hl : ∀ p ∈ l, p.1 ∈ G p.2) (c : ℚ) :
    weightIdeal l c ≤ G c := by
  induction l generalizing c with
  | nil =>
    by_cases hc : c ≤ 0
    · simp [h₀ c hc]
    · simp [weightIdeal, hc]
  | cons p l ih =>
    have hp (j : ℕ) : p.1 ^ j ∈ G (j * p.2) := by
      induction j with
      | zero => simp [h₀]
      | succ j hj =>
        have := hG _ _ (Ideal.mul_mem_mul hj (hl p (by simp)))
        rw [pow_succ]
        convert this using 2
        push_cast
        ring
    refine iSup_le fun j ↦ ?_
    refine (Ideal.mul_mono ((Ideal.span_singleton_le_iff_mem _).2 (hp j))
      (ih (fun q hq ↦ hl q (by simp [hq])) _)).trans ((hG _ _).trans (le_of_eq ?_))
    congr 1
    ring

/-- Modulo an ideal, too, weights add up under multiplication. -/
theorem sup_mul_sup_le (l : List (A × ℚ)) (I : Ideal A) (c d : ℚ) :
    (weightIdeal l c ⊔ I) * (weightIdeal l d ⊔ I) ≤ weightIdeal l (c + d) ⊔ I := by
  rw [Ideal.sup_mul, Ideal.mul_sup]
  refine sup_le (sup_le ?_ ?_) ?_
  · exact (weightIdeal_mul_le l c d).trans le_sup_left
  · exact le_sup_of_le_right Ideal.mul_le_right
  · exact le_sup_of_le_right Ideal.mul_le_left

/-- If modulo an ideal the members of a list have their weights for another list, then so have all
functions. -/
theorem weightIdeal_le_sup {l l' : List (A × ℚ)} {I : Ideal A}
    (h : ∀ p ∈ l, p.1 ∈ weightIdeal l' p.2 ⊔ I) (c : ℚ) : weightIdeal l c ≤ weightIdeal l' c ⊔ I :=
  weightIdeal_le (G := fun c ↦ weightIdeal l' c ⊔ I)
    (fun c hc ↦ by simp [weightIdeal_of_nonpos l' hc]) (sup_mul_sup_le l' I) h c

/-- A list with more members gives more functions of a given weight. -/
theorem weightIdeal_mono {l l' : List (A × ℚ)} (h : l ⊆ l') (c : ℚ) :
    weightIdeal l c ≤ weightIdeal l' c :=
  weightIdeal_le (fun _ hc ↦ weightIdeal_of_nonpos l' hc) (weightIdeal_mul_le l')
    (fun _ hp ↦ mem_weightIdeal_of_mem (h hp)) c

/-- Modulo its first function, a list gives no more functions of a given weight than its rest. -/
theorem weightIdeal_cons_le (p : A × ℚ) (l : List (A × ℚ)) (c : ℚ) :
    weightIdeal (p :: l) c ≤ weightIdeal l c ⊔ Ideal.span {p.1} := by
  refine iSup_le fun j ↦ ?_
  rcases j with _ | j
  · simp
  · refine le_trans Ideal.mul_le_left (le_sup_of_le_right ?_)
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact dvd_pow_self _ (by simp)

/-- An ideal that contains the members of a list contains all functions of positive weight. -/
theorem weightIdeal_le_of_pos {l : List (A × ℚ)} {J : Ideal A} (hl : ∀ p ∈ l, p.1 ∈ J) {c : ℚ}
    (hc : 0 < c) : weightIdeal l c ≤ J := by
  induction l generalizing c with
  | nil => simp [weightIdeal_nil_of_pos hc]
  | cons p l ih =>
    refine (weightIdeal_cons_le p l c).trans (sup_le (ih (fun q hq ↦ hl q (by simp [hq])) hc) ?_)
    exact (Ideal.span_singleton_le_iff_mem _).2 (hl p List.mem_cons_self)

variable [Algebra ℚ A]

/-- A derivation lowers the weight of a function at most by `w`, if it kills the functions of the
list whose weight exceeds `w`. -/
theorem apply_mem_weightIdeal {l : List (A × ℚ)} {w : ℚ} (hw : 0 ≤ w) (D : Derivation ℚ A A)
    (hl : ∀ p ∈ l, p.2 ≤ w ∨ D p.1 = 0) {c : ℚ} {g : A} (hg : g ∈ weightIdeal l c) :
    D g ∈ weightIdeal l (c - w) := by
  induction l generalizing c g with
  | nil =>
    by_cases hc : c ≤ 0
    · simp [weightIdeal, show c ≤ w by linarith]
    · obtain rfl : g = 0 := by simpa [weightIdeal, hc] using hg
      simp
  | cons p l ih =>
    rw [weightIdeal] at hg
    induction hg using Submodule.iSup_induction' with
    | zero => simp
    | add x y _ _ hx hy => simpa using add_mem hx hy
    | mem j x hx =>
      obtain ⟨h, hh, rfl⟩ := Ideal.mem_span_singleton_mul.1 hx
      have key (i : ℕ) (r : A) (hr : r ∈ weightIdeal l (c - w - i * p.2)) :
          p.1 ^ i * r ∈ weightIdeal (p :: l) (c - w) :=
        le_iSup (fun j : ℕ ↦ Ideal.span {p.1 ^ j} * weightIdeal l (c - w - j * p.2)) i
          (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hr)
      rw [D.leibniz, D.leibniz_pow, smul_eq_mul, smul_eq_mul, nsmul_eq_mul, smul_eq_mul]
      refine add_mem (key j _ ?_) ?_
      · convert ih (fun q hq ↦ hl q (by simp [hq])) hh using 2
        ring
      · rcases hl p (by simp) with hp | hp
        · rcases j with _ | j
          · simp
          · have := key j (h * ((j + 1 : ℕ) * D p.1)) (Ideal.mul_mem_right _ _
              (weightIdeal_antitone l (by push_cast; linarith) hh))
            convert this using 1
            simp only [Nat.add_sub_cancel]
            ring
        · simp [hp]

/-- Modulo functions that a derivation kills, too, it lowers the weight of a function at most by
`w`, if it kills the functions of the list whose weight exceeds `w`. -/
theorem apply_mem_weightIdeal_sup {l : List (A × ℚ)} {w : ℚ} (hw : 0 ≤ w) {D : Derivation ℚ A A}
    (hl : ∀ p ∈ l, p.2 ≤ w ∨ D p.1 = 0) {P : List A} (hP : ∀ y ∈ P, D y = 0) {c : ℚ} {g : A}
    (hg : g ∈ weightIdeal l c ⊔ Ideal.span {y | y ∈ P}) :
    D g ∈ weightIdeal l (c - w) ⊔ Ideal.span {y | y ∈ P} := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hg
  rw [map_add]
  refine add_mem (Ideal.mem_sup_left (apply_mem_weightIdeal hw D hl ha)) (Ideal.mem_sup_right ?_)
  clear hg
  induction hb using Submodule.span_induction with
  | mem y hy => simp [hP y hy]
  | zero => simp
  | add x y _ _ hx hy => simpa using add_mem hx hy
  | smul r y hy h =>
    rw [smul_eq_mul, D.leibniz]
    exact add_mem (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_right _ _ hy)

/-! ### Centres are admissible -/

/-- If `D y = 1` and an ideal `J` that contains a power of `y` is stable under `y D`, then
`h + y D h ∈ J` implies `h ∈ J`, since `1 + y D` multiplies `yʲ` by `1 + j`. -/
theorem mem_of_add_mul_apply_mem {D : Derivation ℚ A A} {y : A} (hy : D y = 1) {J : Ideal A}
    (hJ : ∀ x ∈ J, y * D x ∈ J) {n : ℕ} (hn : y ^ n ∈ J) {h : A} (hh : h + y * D h ∈ J) :
    h ∈ J := by
  have key (j : ℕ) : h ∈ J ⊔ Ideal.span {y ^ j} := by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨x, hx, z, hz, rfl⟩ := Submodule.mem_sup.1 ih
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 hz
      refine add_mem (Ideal.mem_sup_left hx) ?_
      have h₁ : D (y ^ j * r) = y ^ j * D r + j * y ^ (j - 1) * r := by
        simp only [D.leibniz, D.leibniz_pow, hy, smul_eq_mul, nsmul_eq_mul]
        ring
      have h₂ : y * (j * y ^ (j - 1) * r) = j * (y ^ j * r) := by
        rcases j with _ | j
        · simp
        · rw [Nat.add_sub_cancel]
          ring
      have h₃ : ((j : A) + 1) * (y ^ j * r) ∈ J ⊔ Ideal.span {y ^ (j + 1)} := by
        have h₄ : ((j : A) + 1) * (y ^ j * r) = (x + y ^ j * r + y * D (x + y ^ j * r)) -
            (x + y * D x) + y ^ (j + 1) * (-D r) := by
          rw [map_add, h₁]
          linear_combination -h₂
        rw [h₄]
        exact add_mem (Ideal.mem_sup_left (sub_mem hh (add_mem hx (hJ x hx))))
          (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
      have h₅ : y ^ j * r = algebraMap ℚ A (j + 1)⁻¹ * (((j : A) + 1) * (y ^ j * r)) := by
        have : algebraMap ℚ A (j + 1)⁻¹ * ((j : A) + 1) = 1 := by
          have := congrArg (algebraMap ℚ A) (inv_mul_cancel₀ (Nat.cast_add_one_ne_zero (R := ℚ) j))
          simpa using this
        rw [← mul_assoc, this, one_mul]
      rw [h₅]
      exact Ideal.mul_mem_left _ _ h₃
  refine (sup_le le_rfl ?_ : J ⊔ Ideal.span {y ^ n} ≤ J) (key n)
  rwa [Ideal.span_singleton_le_iff_mem]

/-- The ideal spanned by a list is spanned by its first member and the rest. -/
theorem span_mem_cons {A : Type*} [CommRing A] (y : A) (P : List A) :
    Ideal.span {z | z ∈ y :: P} = Ideal.span {y} ⊔ Ideal.span {z | z ∈ P} := by
  rw [← Ideal.span_union]
  congr 1
  ext z
  simp

/-- The first function of a list may be moved to the functions modulo which one works. -/
theorem weightIdeal_cons_sup_le {A : Type*} [CommRing A] (y : A) (w : ℚ) (l : List (A × ℚ))
    (P : List A) (c : ℚ) : weightIdeal ((y, w) :: l) c ⊔ Ideal.span {z | z ∈ P} ≤
      weightIdeal l c ⊔ Ideal.span {z | z ∈ y :: P} := by
  rw [span_mem_cons, ← sup_assoc]
  exact sup_le_sup_right (weightIdeal_cons_le (y, w) l c) _

/-- Let `D` kill `P`, and let `D y = 1`. If a weighted set is stable under `D`, up to units and each
time at the cost of the weight `w`, and is admissible for `l` modulo `y` and `P`, then it is
admissible for the list that begins with `y`, of weight `w`, modulo `P`. -/
theorem mem_weightIdeal_cons_sup {P : List A} {y : A} {w : ℚ} (hw : 0 < w) {D : Derivation ℚ A A}
    (hP : ∀ z ∈ P, D z = 0) (hy : D y = 1) {l : List (A × ℚ)} (hl : ∀ q ∈ l, q.2 ≤ w)
    {F : Set (ℚ × A)} (hF : ∀ p ∈ F, w < p.1 → ∃ v, IsUnit v ∧ (p.1 - w, v * D p.2) ∈ F)
    (h : ∀ p ∈ F, p.2 ∈ weightIdeal l p.1 ⊔ Ideal.span {z | z ∈ y :: P}) {p : ℚ × A} (hp : p ∈ F) :
    p.2 ∈ weightIdeal ((y, w) :: l) p.1 ⊔ Ideal.span {z | z ∈ P} := by
  obtain ⟨n, hn⟩ := exists_nat_ge (p.1 / w)
  rw [div_le_iff₀ hw] at hn
  induction n generalizing p with
  | zero => simp [weightIdeal_of_nonpos _ (by simpa using hn : p.1 ≤ 0)]
  | succ n ih =>
    have hl' : ∀ q ∈ (y, w) :: l, q.2 ≤ w ∨ D q.1 = 0 := by
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      exacts [Or.inl le_rfl, Or.inl (hl q hq)]
    have hD : D p.2 ∈ weightIdeal ((y, w) :: l) (p.1 - w) ⊔ Ideal.span {z | z ∈ P} := by
      rcases le_or_gt p.1 w with hpw | hpw
      · simp [weightIdeal_of_nonpos _ (sub_nonpos.2 hpw)]
      · obtain ⟨v, hv, hvp⟩ := hF p hp hpw
        exact (Ideal.unit_mul_mem_iff_mem _ hv).1
          (ih (p := (p.1 - w, v * D p.2)) hvp (by push_cast at hn; linarith))
    have hp' := h p hp
    rw [span_mem_cons, ← sup_assoc, sup_right_comm] at hp'
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hp'
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 hb
    replace ha := sup_le_sup_right (weightIdeal_le_cons (y, w) l p.1) _ ha
    have hb' : b ∈ weightIdeal ((y, w) :: l) (p.1 - w) ⊔ Ideal.span {z | z ∈ P} := by
      have hyw : y ∈ weightIdeal ((y, w) :: l) w := fst_mem_weightIdeal_cons (y, w) l
      refine mem_of_add_mul_apply_mem hy (fun x hx ↦ ?_) (n := n) ?_ ?_
      · have := sup_mul_sup_le ((y, w) :: l) (Ideal.span {z | z ∈ P}) _ _ (Ideal.mul_mem_mul
          (Ideal.mem_sup_left hyw) (apply_mem_weightIdeal_sup hw.le hl' hP hx))
        simpa using this
      · refine Ideal.mem_sup_left (weightIdeal_antitone _ ?_ (pow_mem_weightIdeal hyw n))
        push_cast at hn
        linarith
      · have := apply_mem_weightIdeal_sup hw.le hl' hP ha
        have h₁ : D p.2 = D a + (b + y * D b) := by
          rw [← hab, map_add, D.leibniz, hy]
          simp only [smul_eq_mul]
          ring
        rw [← add_sub_cancel_left (D a) (b + y * D b), ← h₁]
        exact sub_mem hD this
    rw [← hab]
    refine add_mem ha ?_
    have := sup_mul_sup_le ((y, w) :: l) (Ideal.span {z | z ∈ P}) _ _ (Ideal.mul_mem_mul
      (Ideal.mem_sup_left (fst_mem_weightIdeal_cons (y, w) l)) hb')
    simpa using this

/-- Derivatives have positive weights. -/
theorem derived.pos {P : List A} {w : ℚ} {E : Set (ℚ × A)} (hE : ∀ p ∈ E, 0 < p.1) {c : ℚ} {g : A}
    (h : derived P w E c g) : 0 < c := by
  induction h with
  | @of c g h => exact hE (c, g) h
  | deriv D _ hc _ _ => exact sub_pos.2 hc

/-- A larger weighted set has more derivatives. -/
theorem derived.mono {P : List A} {w : ℚ} {E F : Set (ℚ × A)} (hEF : E ⊆ F) {c : ℚ} {g : A}
    (h : derived P w E c g) : derived P w F c g := by
  induction h with
  | of h => exact .of (hEF h)
  | deriv D hD hc _ ih => exact .deriv D hD hc ih

/-- The derivatives of functions that are admissible for a list with weights at most `w` are
admissible for it. -/
theorem derived.mem_weightIdeal {P : List A} {w : ℚ} (hw : 0 ≤ w) {l : List (A × ℚ)}
    (hl : ∀ q ∈ l, q.2 ≤ w) {E : Set (ℚ × A)}
    (hE : ∀ p ∈ E, p.2 ∈ weightIdeal l p.1 ⊔ Ideal.span {z | z ∈ P}) {c : ℚ} {g : A}
    (h : derived P w E c g) : g ∈ weightIdeal l c ⊔ Ideal.span {z | z ∈ P} := by
  induction h with
  | @of c g h => exact hE (c, g) h
  | deriv D hD _ _ ih => exact apply_mem_weightIdeal_sup hw (fun q hq ↦ .inl (hl q hq)) hD ih

/-- **Centres are admissible**: each member of `E` has for a centre of `E` at least its weight. -/
theorem IsCentre.mem_weightIdeal {P : List A} {E : Set (ℚ × A)} {l : List (A × ℚ)}
    (h : IsCentre P E l) {p : ℚ × A} (hp : p ∈ E) :
    p.2 ∈ weightIdeal l p.1 ⊔ Ideal.span {z | z ∈ P} := by
  induction h generalizing p with
  | nil h => exact Ideal.mem_sup_right (h p hp)
  | cons hw _ hD hl _ ih =>
    obtain ⟨D, hP, hy⟩ := hD
    exact mem_weightIdeal_cons_sup hw hP hy hl
      (fun p hp hpw ↦ ⟨1, isUnit_one, by simpa using hp.deriv D hP hpw⟩) (fun p hp ↦ ih hp) (.of hp)

/-- A centre of a weighted set remains one when functions that are admissible for it are added to
the set. -/
theorem IsCentre.mono {P : List A} {E F : Set (ℚ × A)} {l : List (A × ℚ)} (h : IsCentre P E l)
    (hEF : E ⊆ F) (hF : ∀ p ∈ F, 0 < p.1 ∧ p.2 ∈ weightIdeal l p.1 ⊔ Ideal.span {z | z ∈ P}) :
    IsCentre P F l := by
  induction h generalizing F with
  | nil h =>
    refine .nil fun p hp ↦ ?_
    have := hF p hp
    simpa [weightIdeal_nil_of_pos this.1] using this.2
  | @cons P E y w l hw hy hD hl h ih =>
    refine .cons hw (hy.mono hEF) hD hl (ih (fun p hp ↦ hp.mono hEF) fun p hp ↦ ?_)
    refine ⟨derived.pos (fun p hp ↦ (hF p hp).1) hp, ?_⟩
    have hl' : ∀ q ∈ (y, w) :: l, q.2 ≤ w := by
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      exacts [le_rfl, hl q hq]
    exact weightIdeal_cons_sup_le y w l P p.1
      (derived.mem_weightIdeal hw.le hl' (fun p hp ↦ (hF p hp).2) hp)

end FurtherNotions.WeightFiltration
