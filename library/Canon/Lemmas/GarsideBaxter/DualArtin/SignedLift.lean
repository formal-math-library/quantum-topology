import Canon.Lemmas.Coxeter.ArtinTits
import Canon.Lemmas.Coxeter.Deligne.WeakOrder
import Canon.Lemmas.GarsideBaxter.Artin.Root
import Canon.Lemmas.GarsideBaxter.DualArtin.DihedralCoeff

/-!
# Signed lifts of the elements of a Coxeter group

A half cone is a set of vectors which, like its complement, is closed under addition and positive
multiples. It gives each element `w` of the Coxeter group a lift in the Artin group: along a
reduced word the generator of a step has exponent `1` when the root crossed by the step lies in
the half cone, and `-1` otherwise. This does not depend on the word, since along a dihedral
sequence of roots the membership changes at most once.

* `GarsideBaxter.HalfCone`, `GarsideBaxter.HalfCone.pullback`: half cones and their preimages.
* `GarsideBaxter.HalfCone.Sided`: exactly one of a vector and its negative belongs.
* `GarsideBaxter.signedLift`: the lift.
* `GarsideBaxter.signedLift_mul`: it is multiplicative when the crossed roots are sided.
-/

namespace GarsideBaxter

open CoxeterMatrix

/-- A half cone: a set such that it and its complement are closed under addition and under
positive multiples. -/
structure HalfCone (B : Type*) where
  /-- The set of vectors. -/
  carrier : Set (B → ℝ)
  /-- The set is closed under addition. -/
  add_mem' : ∀ {x y}, x ∈ carrier → y ∈ carrier → x + y ∈ carrier
  /-- The complement is closed under addition. -/
  add_not_mem' : ∀ {x y}, x ∉ carrier → y ∉ carrier → x + y ∉ carrier
  /-- The set is closed under positive multiples. -/
  smul_mem' : ∀ {a : ℝ} {x}, 0 < a → x ∈ carrier → a • x ∈ carrier

namespace HalfCone

variable {B C : Type*} (P : HalfCone B) {x y : B → ℝ} {a b : ℝ}

instance : Membership (B → ℝ) (HalfCone B) := ⟨fun P x => x ∈ P.carrier⟩

/-- Two half cones with the same vectors are equal. -/
@[ext] theorem ext {P Q : HalfCone B} (h : ∀ x, x ∈ P ↔ x ∈ Q) : P = Q := by
  cases P; cases Q; congr; exact Set.ext h

/-- A half cone is closed under addition. -/
theorem add_mem (hx : x ∈ P) (hy : y ∈ P) : x + y ∈ P := P.add_mem' hx hy

/-- The complement of a half cone is closed under addition. -/
theorem add_not_mem (hx : x ∉ P) (hy : y ∉ P) : x + y ∉ P := P.add_not_mem' hx hy

/-- A half cone is closed under positive multiples. -/
theorem smul_mem (ha : 0 < a) (hx : x ∈ P) : a • x ∈ P := P.smul_mem' ha hx

/-- Membership of a positive multiple. -/
theorem smul_mem_iff (ha : 0 < a) : a • x ∈ P ↔ x ∈ P :=
  ⟨fun h => by simpa [ha.ne'] using P.smul_mem (inv_pos.2 ha) h, P.smul_mem ha⟩

/-- A positive combination of two vectors on the same side is on that side. -/
theorem add_smul_mem_iff (ha : 0 < a) (hb : 0 < b) (h : x ∈ P ↔ y ∈ P) :
    a • x + b • y ∈ P ↔ x ∈ P := by
  by_cases hx : x ∈ P
  · exact iff_of_true (P.add_mem (P.smul_mem ha hx) (P.smul_mem hb (h.1 hx))) hx
  · exact iff_of_false (P.add_not_mem (mt (P.smul_mem_iff ha).1 hx)
      (mt (fun hy => h.2 ((P.smul_mem_iff hb).1 hy)) hx)) hx

/-- The preimage of a half cone under a linear map. -/
def pullback (f : (C → ℝ) →ₗ[ℝ] (B → ℝ)) : HalfCone C where
  carrier := {x | f x ∈ P}
  add_mem' {x y} hx hy := by simpa only [Set.mem_ofPred_eq, map_add] using P.add_mem hx hy
  add_not_mem' {x y} hx hy := by
    simpa only [Set.mem_ofPred_eq, map_add] using P.add_not_mem hx hy
  smul_mem' {a x} ha hx := by simpa only [Set.mem_ofPred_eq, map_smul] using P.smul_mem ha hx

/-- Membership in a preimage. -/
@[simp] theorem mem_pullback (f : (C → ℝ) →ₗ[ℝ] (B → ℝ)) (x : C → ℝ) :
    x ∈ P.pullback f ↔ f x ∈ P := Iff.rfl

/-- Exactly one of a vector and its negative lies in the half cone. -/
def Sided (x : B → ℝ) : Prop := -x ∈ P ↔ x ∉ P

/-- Being sided in a preimage. -/
theorem sided_pullback (f : (C → ℝ) →ₗ[ℝ] (B → ℝ)) (x : C → ℝ) :
    (P.pullback f).Sided x ↔ P.Sided (f x) := by simp [Sided]

end HalfCone

variable {B : Type*} (M : CoxeterMatrix B) [DecidableEq B]

open Classical in
/-- The generator of `s`, inverted when the basis vector of `s` is outside the half cone. -/
noncomputable def signedGenerator (P : HalfCone B) (s : B) : M.BraidGroup :=
  if Pi.single s 1 ∈ P then M.braidGenerator s else (M.braidGenerator s)⁻¹

variable [Fintype B]

/-- The half cone seen from the chamber moved by `w`. -/
noncomputable def moveCone (w : M.Group) (P : HalfCone B) : HalfCone B :=
  P.pullback (M.titsRepresentation w)

omit [DecidableEq B] in
/-- The half cone at the fundamental chamber. -/
@[simp] theorem moveCone_one (P : HalfCone B) : moveCone M 1 P = P := by
  ext x; simp [moveCone]

omit [DecidableEq B] in
/-- Moving twice. -/
theorem moveCone_mul (u v : M.Group) (P : HalfCone B) :
    moveCone M (u * v) P = moveCone M v (moveCone M u P) := by
  ext x; simp [moveCone]

/-- One signed step, as an operator on the lifts of the remaining word. -/
noncomputable def signedStep (s : B) : Function.End (HalfCone B → M.BraidGroup) :=
  fun F P => signedGenerator M P s * F (moveCone M (M.simple s) P)

/-- The signed product of the generators along a word. -/
noncomputable def signedWordLift : List B → HalfCone B → M.BraidGroup
  | [], _ => 1
  | s :: l, P => signedGenerator M P s * signedWordLift l (moveCone M (M.simple s) P)

/-- The operator of a word. -/
theorem prod_map_signedStep_apply (l : List B) (F : HalfCone B → M.BraidGroup) (P : HalfCone B) :
    (l.map (signedStep M)).prod F P =
      signedWordLift M l P * F (moveCone M (M.toCoxeterSystem.wordProd l) P) := by
  induction l generalizing P with
  | nil =>
    simp only [List.map_nil, List.prod_nil, signedWordLift, CoxeterSystem.wordProd_nil,
      moveCone_one, one_mul]
    rfl
  | cons s l ih =>
    rw [List.map_cons, List.prod_cons]
    change signedGenerator M P s * (l.map (signedStep M)).prod F _ = _
    rw [ih, CoxeterSystem.wordProd_cons, M.toCoxeterSystem_simple, moveCone_mul, signedWordLift,
      mul_assoc]

/-- An alternating word whose steps take the values of `f` in the first `k` places and those of
`g` afterwards. -/
theorem signedWordLift_altWord (f g : B → M.BraidGroup) (s t : B) {k n : ℕ} (P : HalfCone B)
    (hk : k ≤ n)
    (h : ∀ i < n, signedGenerator M
        (moveCone M (M.toCoxeterSystem.wordProd (altWord s t i)) P) (altLetter s t i) =
      if i < k then f (altLetter s t i) else g (altLetter s t i)) :
    signedWordLift M (altWord s t n) P =
      altProd (f s) (f t) 0 k * altProd (g s) (g t) k (n - k) := by
  induction n generalizing s t k P with
  | zero => simp [altWord, signedWordLift, Nat.le_zero.1 hk]
  | succ n ih =>
    have h0 : signedGenerator M P s = if 0 < k then f s else g s := by
      simpa [altWord] using h 0 (by omega)
    have ht : ∀ k', k' ≤ n → (∀ i, i < k' ↔ i + 1 < k) →
        signedWordLift M (altWord t s n) (moveCone M (M.simple s) P) =
          altProd (f t) (f s) 0 k' * altProd (g t) (g s) k' (n - k') := by
      intro k' hk' hiff
      refine ih t s _ hk' fun i hi => ?_
      have := h (i + 1) (by omega)
      rw [altWord, CoxeterSystem.wordProd_cons, M.toCoxeterSystem_simple, moveCone_mul,
        altLetter_succ] at this
      simpa [hiff i] using this
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [altWord, signedWordLift, h0, ht 0 n.zero_le (by omega), if_neg (lt_irrefl 0)]
      simp [altProd, altProd_swap]
    · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [altWord, signedWordLift, h0, ht k (by omega) (by omega), if_pos hk0,
        Nat.succ_sub_succ, altProd, altLetter_zero, altProd_swap (g s), mul_assoc,
        altProd_swap (f s)]

omit [Fintype B] in
/-- Along a dihedral sequence membership in a half cone changes at most once. -/
theorem exists_dihedralRoot_mem_iff {s t : B} (hst : s ≠ t) (P : HalfCone B) :
    ∃ k ≤ M s t, ∀ i < M s t,
      (dihedralRoot M s t i ∈ P ↔ Pi.single s 1 ∈ P) ↔ i < k := by
  classical
  let p : ℕ → Prop := fun i => dihedralRoot M s t i ∈ P ↔ Pi.single s 1 ∈ P
  have down : ∀ i j, i ≤ j → j < M s t → p j → p i := by
    intro i j hij hj hpj
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [p, dihedralRoot_zero hst]
    rcases hij.eq_or_lt with rfl | hlt
    · exact hpj
    have key := dihedralCoeff_smul_dihedralRoot (M := M) hst hij
    have h1 := P.smul_mem_iff (x := dihedralRoot M s t i)
      (dihedralCoeff_pos hst (n := j) (by omega) (Or.inr hj))
    have h2 := P.add_smul_mem_iff (dihedralCoeff_pos hst hi (Or.inr (hlt.trans hj)))
      (dihedralCoeff_pos (M := M) hst (n := j - i) (by omega) (Or.inr (by omega))) hpj
    rw [← key] at h2
    exact (h1.symm.trans h2).trans hpj
  by_cases hall : ∀ i < M s t, p i
  · exact ⟨M s t, le_rfl, fun i hi => iff_of_true (hall i hi) hi⟩
  push Not at hall
  refine ⟨Nat.find hall, (Nat.find_spec hall).1.le, fun i hi => ⟨fun hp => ?_, fun hlt => ?_⟩⟩
  · by_contra hc
    exact (Nat.find_spec hall).2 (down _ _ (not_lt.1 hc) hi hp)
  · by_contra hp
    exact Nat.find_min hall hlt ⟨hi, hp⟩

omit [Fintype B] [DecidableEq B] in
/-- The alternating products of two standard generators of length the entry agree. -/
theorem altProd_braidGenerator_comm (s t : B) :
    altProd (M.braidGenerator s) (M.braidGenerator t) 0 (M s t) =
      altProd (M.braidGenerator t) (M.braidGenerator s) 0 (M s t) := by
  have e : ∀ a b n, altProd (M.braidGenerator a) (M.braidGenerator b) 0 n =
      ((altWord a b n).map M.braidGenerator).prod := by
    intro a b n
    induction n generalizing a b with
    | zero => rfl
    | succ n ih => simp [altWord, altProd, altProd_swap, ih]
  rw [e, e]
  exact M.prod_map_altWord_comm M.braidGenerator_braidWord s t

/-- The signed braid relation: the two alternating words of length `M s t` have the same lift. -/
theorem signedWordLift_altWord_comm {s t : B} (hst : s ≠ t) (P : HalfCone B) :
    signedWordLift M (altWord s t (M s t)) P = signedWordLift M (altWord t s (M s t)) P := by
  rcases Nat.eq_zero_or_pos (M s t) with h0 | h0
  · simp [h0, altWord]
  set m := M s t with hm
  obtain ⟨k, hk, hkey⟩ := exists_dihedralRoot_mem_iff M hst P
  have hrel := altProd_braidGenerator_comm M s t
  rw [← hm] at hrel
  have hs : ∀ i, Pi.single (altLetter s t i) 1 ∈
      moveCone M (M.toCoxeterSystem.wordProd (altWord s t i)) P ↔ dihedralRoot M s t i ∈ P := by
    intro i
    rw [moveCone, HalfCone.mem_pullback, titsRepresentation_altWord_single hst]
  have ht : ∀ i < m, (Pi.single (altLetter t s i) 1 ∈
      moveCone M (M.toCoxeterSystem.wordProd (altWord t s i)) P ↔
        dihedralRoot M s t (m - 1 - i) ∈ P) := by
    intro i hi
    rw [moveCone, HalfCone.mem_pullback, titsRepresentation_altWord_single hst.symm,
      dihedralRoot_swap h0.ne' hi]
  by_cases hP : Pi.single s 1 ∈ P
  · simp only [hP, iff_true] at hkey
    rw [signedWordLift_altWord M M.braidGenerator (fun a => (M.braidGenerator a)⁻¹) s t P hk
      (fun i hi => by simp only [signedGenerator, hs i, hkey i hi]),
      signedWordLift_altWord M (fun a => (M.braidGenerator a)⁻¹) M.braidGenerator t s P
        (k := m - k) (Nat.sub_le _ _) (fun i hi => by
          simp only [signedGenerator, ht i hi, hkey (m - 1 - i) (by omega)]
          by_cases h : m - 1 - i < k
          · simp [h, show ¬i < m - k by omega]
          · simp [h, show i < m - k by omega]),
      show m - (m - k) = k by omega]
    exact altProd_mul_inv_eq (by rwa [show k + (m - k) = m by omega])
  · simp only [hP, iff_false] at hkey
    rw [signedWordLift_altWord M (fun a => (M.braidGenerator a)⁻¹) M.braidGenerator s t P hk
      (fun i hi => by
        by_cases h : i < k
        · exact (if_neg (mt (hs i).1 ((hkey i hi).2 h))).trans (if_pos h).symm
        · exact (if_pos ((hs i).2 (not_not.1 (mt (hkey i hi).1 h)))).trans (if_neg h).symm),
      signedWordLift_altWord M M.braidGenerator (fun a => (M.braidGenerator a)⁻¹) t s P
        (k := m - k) (Nat.sub_le _ _) (fun i hi => by
          by_cases h : m - 1 - i < k
          · exact (if_neg (mt (ht i hi).1 ((hkey _ (by omega)).2 h))).trans
              (if_neg (show ¬i < m - k by omega)).symm
          · exact (if_pos ((ht i hi).2 (not_not.1 (mt (hkey _ (by omega)).1 h)))).trans
              (if_pos (show i < m - k by omega)).symm),
      show m - (m - k) = k by omega]
    exact (altProd_mul_inv_eq (by rw [show m - k + k = m by omega]; exact hrel.symm)).symm

/-- The signed steps satisfy the braid relations. -/
theorem signedStep_braidRelationsHold : M.BraidRelationsHold (signedStep M) := by
  intro i j
  have h : ((altWord i j (M i j)).map (signedStep M)).prod =
      ((altWord j i (M i j)).map (signedStep M)).prod := by
    funext F P
    by_cases hij : i = j
    · rw [hij]
    rw [prod_map_signedStep_apply, prod_map_signedStep_apply,
      signedWordLift_altWord_comm M hij]
    congr 3
    simp only [CoxeterSystem.wordProd, toCoxeterSystem_simple]
    exact M.prod_map_altWord_comm M.simple_braidRelationsHold i j
  simp only [CoxeterSystem.braidWord, M.symmetric j i]
  rw [altWord_eq_alternatingWord, altWord_eq_alternatingWord] at h
  by_cases he : Even (M i j)
  · simpa [he] using h
  · simpa [he] using h.symm

/-- The signed lift of a group element. -/
noncomputable def signedLift (P : HalfCone B) (w : M.Group) : M.BraidGroup :=
  M.liftElement (signedStep M) w (fun _ => 1) P

/-- The lift of the identity. -/
@[simp] theorem signedLift_one (P : HalfCone B) : signedLift M P 1 = 1 := by
  simp only [signedLift, M.liftElement_one]
  rfl

variable {M}

/-- The first step of a reduced product. -/
theorem signedLift_simple_mul_of_not_isLeftDescent {w : M.Group} {s : B} (P : HalfCone B)
    (h : ¬M.toCoxeterSystem.IsLeftDescent w s) :
    signedLift M P (M.simple s * w) =
      signedGenerator M P s * signedLift M (moveCone M (M.simple s) P) w := by
  have hd : M.toCoxeterSystem.IsLeftDescent (M.simple s * w) s := by
    rw [← M.toCoxeterSystem_simple]
    rw [M.toCoxeterSystem.isLeftDescent_iff_not_isLeftDescent_mul,
      M.toCoxeterSystem.simple_mul_simple_cancel_left]
    exact h
  simp only [signedLift]
  rw [M.liftElement_of_isLeftDescent (signedStep_braidRelationsHold M) hd,
    ← M.toCoxeterSystem_simple, M.toCoxeterSystem.simple_mul_simple_cancel_left,
    M.toCoxeterSystem_simple]
  rfl

/-- The first step of any product whose root is sided. -/
theorem signedLift_simple_mul (w : M.Group) {s : B} {P : HalfCone B}
    (h : P.Sided (Pi.single s 1)) :
    signedLift M P (M.simple s * w) =
      signedGenerator M P s * signedLift M (moveCone M (M.simple s) P) w := by
  by_cases hd : M.toCoxeterSystem.IsLeftDescent w s
  · have hinv : M.simple s * M.simple s = 1 := by
      simpa using M.toCoxeterSystem.simple_mul_simple_self s
    have hn : ¬M.toCoxeterSystem.IsLeftDescent (M.simple s * w) s := by
      simpa using M.toCoxeterSystem.isLeftDescent_iff_not_isLeftDescent_mul.1 hd
    have := signedLift_simple_mul_of_not_isLeftDescent (moveCone M (M.simple s) P) hn
    rw [← mul_assoc, hinv, one_mul, ← moveCone_mul, hinv, moveCone_one] at this
    rw [this, ← mul_assoc]
    have hmem : Pi.single s 1 ∈ moveCone M (M.simple s) P ↔ Pi.single s 1 ∉ P := by
      rw [moveCone, HalfCone.mem_pullback, titsRepresentation_simple, rootReflection_self
        (isRoot_single M s)]
      exact h
    by_cases hs : Pi.single s 1 ∈ P <;> simp [signedGenerator, hmem, hs]
  · exact signedLift_simple_mul_of_not_isLeftDescent P hd

/-- The lift is multiplicative on `u v` when the roots crossed by `u` are sided. -/
theorem signedLift_mul {u : M.Group} {P : HalfCone B} (v : M.Group)
    (h : ∀ γ, IsRoot M γ → 0 ≤ γ → M.titsRepresentation u⁻¹ γ ≤ 0 → P.Sided γ) :
    signedLift M P (u * v) = signedLift M P u * signedLift M (moveCone M u P) v := by
  induction hn : M.toCoxeterSystem.length u using Nat.strong_induction_on generalizing u P with
  | _ n ih =>
    by_cases hu : u = 1
    · subst hu; simp
    obtain ⟨s, hs⟩ := M.toCoxeterSystem.exists_leftDescent_of_ne_one hu
    obtain ⟨u', rfl⟩ : ∃ u', M.simple s * u' = u :=
      ⟨(M.simple s)⁻¹ * u, mul_inv_cancel_left _ _⟩
    have hn' : ¬M.toCoxeterSystem.IsLeftDescent u' s := by
      have := M.toCoxeterSystem.isLeftDescent_iff_not_isLeftDescent_mul.1 hs
      rwa [← M.toCoxeterSystem_simple, M.toCoxeterSystem.simple_mul_simple_cancel_left] at this
    have hlt : M.toCoxeterSystem.length u' < n := by
      rw [← hn, ← M.toCoxeterSystem_simple]
      have := M.toCoxeterSystem.not_isLeftDescent_iff.1 hn'
      omega
    have hs0 : P.Sided (Pi.single s 1) :=
      h _ (isRoot_single M s) (by simp [Pi.single_nonneg]) (M.root_nonpos _ s hs)
    have key := ih _ hlt (u := u') (P := moveCone M (M.simple s) P) (fun γ hγ hpos hneg => by
      rw [moveCone, HalfCone.sided_pullback]
      refine h _ (hγ.apply _) (hγ.nonneg_simple_apply hpos ?_) (by simpa using hneg)
      rintro rfl
      exact M.root_ne_zero u' s (le_antisymm hneg (M.root_nonneg u' s hn'))) rfl
    rw [mul_assoc, signedLift_simple_mul _ hs0, key, signedLift_simple_mul _ hs0,
      mul_assoc, moveCone_mul]

end GarsideBaxter
