/-
Some number of half turns of a trivial thin knot is odd, whatever the signs of the discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.WordSums
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Family
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Slots
import Canon.Lemmas.FurtherProofs.KnotContact.Top.CoefficientUnits
import Canon.Lemmas.FurtherProofs.KnotContact.Windows.SecondDegree
import Canon.Lemmas.FurtherProofs.KnotContact.Windows.UnknotTests
import Mathlib.Algebra.DualNumber

/-!
# Odd numbers of half turns

Suppose that the strips of a thin knot have odd numbers, with any signs.  If the numbers of its half
turns without letters over the resting half are even, then small maps of the short chords to a ring
with `2 = 0` are augmentations, so the knot is not trivial.

## Main definitions

* `KnotContact.Thin.cordMap e`: the map that sends the short chords of degree zero to `e`.

## Main results

* `KnotContact.Thin.HasFamilyWords.exists_odd`: some number of half turns is odd.
-/

noncomputable section

namespace KnotContact.Thin

open NgDGA Windows Braid

variable {n m q : ℕ} {R : Type*} [CommRing R] {S : Type*} [CommRing S] [Algebra R S]

/-- The short chords of degree zero go to `e`, the other chords to `0`. -/
def cordMap (e : S) : FreeAlgebra R (SlicedChord n m) →ₐ[R] S :=
  FreeAlgebra.lift R fun
    | .a _ _ => e
    | _ => 0

theorem cordMap_eq_zero (e : S) {k : ℕ} (hk : k ≠ 0) {x : FreeAlgebra R (SlicedChord n m)}
    (hx : x ∈ homog R SlicedChord.degree k) : cordMap e x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    obtain ⟨y, hy, hy'⟩ : ∃ y ∈ w, SlicedChord.degree y ≠ 0 := by
      by_contra! hc
      exact hk (hw.symm.trans (List.sum_eq_zero (by simpa using hc)))
    rw [map_list_prod, List.map_map]
    refine List.prod_eq_zero (List.mem_map.2 ⟨y, hy, ?_⟩)
    cases y <;> first | exact absurd rfl hy' | simp [cordMap]
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul r a _ ha => rw [map_smul, ha, smul_zero]

theorem mul_cordMap {e : S} (he : e * e = 0) (x : FreeAlgebra R (SlicedChord n m)) :
    e * cordMap e x = e * cordMap 0 x := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 y => cases y <;> simp [cordMap, he]
  | mul a b ha hb => rw [map_mul, map_mul, ← mul_assoc, ha, mul_right_comm, hb]; ring
  | add a b ha hb => rw [map_add, map_add, mul_add, mul_add, ha, hb]

/-- Values that move on with the half circle return after one turn, with the numbers of the strands
changed by the braid. -/
theorem Blocks.eq_slot {β : Blocks n} {A : Type*} (hm : m = β.length * q) (hm0 : 0 < m)
    {H : ZMod (2 * m) → Fin n → Fin n → A}
    (hH : ∀ s i j, H s i j = H (s + 1) (β.renumber q (opposite s) i) (β.renumber q s j))
    {s₀ : ZMod (2 * m)} (hs₀ : s₀ = 0 ∨ s₀ = m) (i j : Fin n) :
    H s₀ i j = H s₀ (β.slot β.length i) (β.slot β.length j) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hlast : m / q = β.length := by rw [hm, Nat.mul_div_cancel _ hq]
  have h1 (i j) (k : ℕ) (hk : k ≤ m) : H 0 i j = H k i (β.slot (k / q) j) := by
    induction k with
    | zero => simp [Blocks.slot, List.reduceOption]
    | succ k ih =>
      have h2 : opposite (k : ZMod (2 * m)) = ((k + m : ℕ) : ZMod (2 * m)) := by simp [opposite]
      rw [ih (by omega), hH, β.renumber_slot (by omega), h2,
        β.renumber_of_length_le (by omega) (by omega), Equiv.Perm.one_apply, Nat.cast_succ]
  have h2 (i j) (k : ℕ) (hk : k ≤ m) : H m i j = H (m + k : ℕ) (β.slot (k / q) i) j := by
    induction k with
    | zero => simp [Blocks.slot, List.reduceOption]
    | succ k ih =>
      have h3 : opposite ((m + k : ℕ) : ZMod (2 * m)) = (k : ZMod (2 * m)) := by
        have := ZMod.natCast_self (2 * m)
        push_cast [opposite] at this ⊢
        linear_combination this
      rw [ih (by omega), hH, h3, β.renumber_slot (by omega),
        β.renumber_of_length_le (by omega) (by omega), Equiv.Perm.one_apply, ← Nat.cast_succ]
      rfl
  have h3 := h1 (k := m) (hk := le_rfl)
  have h4 := h2 (k := m) (hk := le_rfl)
  rw [hlast] at h3 h4
  rw [← two_mul, ZMod.natCast_self] at h4
  rcases hs₀ with rfl | rfl
  · rw [h3, h4]
  · rw [h4, h3]

/-- A cycle changes the order of each pair at some time. -/
theorem exists_pow_lt {π : Equiv.Perm (Fin n)} (hπ : ∀ i j, π.SameCycle i j) {i j : Fin n}
    (hij : i ≠ j) : ∃ k : ℕ, (π ^ k) j < (π ^ k) i := by
  by_contra! h
  have h1 (i : Fin n) : ∑ k ∈ Finset.range (orderOf π), ((π ^ k) (π i)).val =
      ∑ k ∈ Finset.range (orderOf π), ((π ^ k) i).val := by
    have h2 := (Finset.sum_range_succ (fun k => ((π ^ k) i).val) (orderOf π)).symm.trans
      (Finset.sum_range_succ' _ _)
    rw [pow_orderOf_eq_one, pow_zero] at h2
    exact (add_right_cancel h2).symm
  have h3 (t : ℕ) : ∑ k ∈ Finset.range (orderOf π), ((π ^ k) ((π ^ t) i)).val =
      ∑ k ∈ Finset.range (orderOf π), ((π ^ k) i).val := by
    induction t with
    | zero => rfl
    | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply, h1, ih]
  obtain ⟨t, -, rfl⟩ := (hπ i j).exists_pow_eq'
  refine (h3 t).not_gt (Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.2 (orderOf_pos π)⟩
    fun k _ => ?_)
  exact (h k).lt_of_ne fun h' => hij ((π ^ k).injective h')

/-- Entries that a cycle keeps vanish, if those above the diagonal have one value besides zero, and
those below it another one. -/
theorem eq_zero_of_sameCycle {A : Type*} [Zero A] {π : Equiv.Perm (Fin n)}
    (hπ : ∀ i j, π.SameCycle i j) {H : Fin n → Fin n → A} {x y : A} (hxy : x ≠ y)
    (hlt : ∀ i j, i < j → H i j = 0 ∨ H i j = x) (hgt : ∀ i j, j < i → H i j = 0 ∨ H i j = y)
    (h : ∀ i j, H i j = H (π i) (π j)) {i j : Fin n} (hij : i ≠ j) : H i j = 0 := by
  have h1 (k : ℕ) : H i j = H ((π ^ k) i) ((π ^ k) j) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [ih, h, pow_succ']; rfl
  by_contra h0
  rcases hij.lt_or_gt with hlt' | hgt'
  · obtain ⟨k, hk⟩ := exists_pow_lt hπ hij
    exact hxy (((hlt _ _ hlt').resolve_left h0).symm.trans
      ((h1 k).trans ((hgt _ _ hk).resolve_left (h1 k ▸ h0))))
  · obtain ⟨k, hk⟩ := exists_pow_lt hπ hij.symm
    exact hxy (((hlt _ _ hk).resolve_left (h1 k ▸ h0)).symm.trans
      ((h1 k).symm.trans ((hgt _ _ hgt').resolve_left h0)))

/-- Long chords whose small values move on with the half circle have the value zero, if those over
the resting half do. -/
theorem cordMap_eq_zero_of_step {β : Blocks n} (hm : m = β.length * q) (hm0 : 0 < m)
    (hβ : ∀ i j, (β.slot β.length).SameCycle i j)
    {Z : ZMod (2 * m) → Fin n → Fin n → FreeAlgebra R (SlicedChord n m)}
    (step : ∀ e : S, e * e = 0 → (∀ s i j, e * cordMap e (Z s i j) = 0) → ∀ s i j,
      cordMap e (Z s i j) =
        cordMap e (Z (s + 1) (β.renumber q (opposite s) i) (β.renumber q s j)))
    {s₀ : ZMod (2 * m)} (hs₀ : s₀ = 0 ∨ s₀ = m) {u v : S}
    (hdiag : ∀ e : S, ∀ i, cordMap e (Z s₀ i i) = 0)
    (hlt : ∀ e : S, ∀ i j, i < j → cordMap e (Z s₀ i j) = 0 ∨ cordMap e (Z s₀ i j) = u * e)
    (hgt : ∀ e : S, ∀ i j, j < i → cordMap e (Z s₀ i j) = 0 ∨ cordMap e (Z s₀ i j) = v * e)
    {e : S} (he : e * e = 0) (huv : e = 0 ∨ u * e ≠ v * e) (s : ZMod (2 * m)) (i j : Fin n) :
    cordMap e (Z s i j) = 0 := by
  have back {e : S} (he : e * e = 0) (h₀ : ∀ s i j, e * cordMap e (Z s i j) = 0)
      (hs : ∀ i j, cordMap e (Z s₀ i j) = 0) (s i j) : cordMap e (Z s i j) = 0 := by
    have h1 (k : ℕ) : ∀ i j, cordMap e (Z (s₀ - k) i j) = 0 := by
      induction k with
      | zero => simpa using hs
      | succ k ih =>
        intro i j
        rw [step e he h₀, show s₀ - ((k + 1 : ℕ) : ZMod (2 * m)) + 1 = s₀ - k by push_cast; ring,
          ih]
    have : NeZero (2 * m) := ⟨by omega⟩
    simpa using h1 (s₀ - s).val i j
  have h0 := back (e := 0) (mul_zero 0) (fun _ _ _ => zero_mul _) fun i j => by
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact (hlt 0 i j hij).elim id fun h => h.trans (mul_zero _)
    · exact hdiag 0 i
    · exact (hgt 0 i j hij).elim id fun h => h.trans (mul_zero _)
  rcases huv with rfl | huv
  · exact h0 s i j
  have h1 (s i j) : e * cordMap e (Z s i j) = 0 := by rw [mul_cordMap he, h0, mul_zero]
  refine back he h1 (fun i j => ?_) s i j
  rcases eq_or_ne i j with rfl | hij
  · exact hdiag e i
  · exact eq_zero_of_sameCycle hβ huv (hlt e) (hgt e)
      (fun i j => Blocks.eq_slot hm hm0 (H := fun s i j => cordMap e (Z s i j)) (step e he h1)
        hs₀ i j) hij

/-! ### The values of a family -/

section Family

variable {X A : Type*} [AddCommGroup A]

/-- An additive map takes an element to the sum over some of its words, if it vanishes on the other
ones. -/
theorem map_eq_sum_of_wordCount {ι : Type*} [Fintype ι] {f : ι → List X × (Fin 3 → ℤ)}
    (hf : Function.Injective f) (φ : FreeAlgebra Coefficient X →+ A) {p : FreeAlgebra Coefficient X}
    (hp : ∀ w a, wordCount w a p ≠ 0 → (w, a) ∈ Set.range f ∨
      φ (((∏ k, coefficientUnit k ^ a k : Coefficientˣ) : Coefficient) •
        (w.map (FreeAlgebra.ι Coefficient)).prod) = 0) :
    φ p = ∑ i, wordCount (f i).1 (f i).2 p •
      φ (((∏ k, coefficientUnit k ^ (f i).2 k : Coefficientˣ) : Coefficient) •
        ((f i).1.map (FreeAlgebra.ι Coefficient)).prod) := by
  classical
  rw [← sub_eq_zero]
  simp only [← map_zsmul, ← map_sum, ← map_sub]
  refine mem_of_wordCount (S := φ.ker) fun w a hw => ?_
  rw [single_one_eq_prod]
  rw [map_sub, map_sum] at hw
  have h1 (i : ι) : wordCount w a (wordCount (f i).1 (f i).2 p •
      (((∏ k, coefficientUnit k ^ (f i).2 k : Coefficientˣ) : Coefficient) •
        ((f i).1.map (FreeAlgebra.ι Coefficient)).prod)) =
      if (w, a) = f i then wordCount w a p else 0 := by
    rw [map_zsmul, ← single_one_eq_prod, wordCount_single_smul]
    by_cases h : (w, a) = f i
    · rw [if_pos h, if_pos (Prod.ext_iff.1 h), ← h, smul_eq_mul, mul_one]
    · rw [if_neg h, if_neg fun h' => h (Prod.ext h'.1 h'.2), smul_zero]
  simp only [h1] at hw
  by_cases h2 : (w, a) ∈ Set.range f
  · obtain ⟨i, hi⟩ := h2
    rw [Finset.sum_eq_single i (fun j _ hj => if_neg fun h => hj (hf (h.symm.trans hi.symm)))
      (by simp), if_pos hi.symm, sub_self] at hw
    exact absurd rfl hw
  · rw [Finset.sum_eq_zero fun i _ => if_neg fun h => h2 ⟨i, h.symm⟩, sub_zero] at hw
    exact (hp w a hw).resolve_left h2

variable {M : ℕ} {β : Blocks n}
  {flat : Blocks n → SlicedChord n (M * q) → FreeAlgebra Coefficient (SlicedChord n (M * q))}
  {half : Blocks n → ℤˣ → SlicedChord n (M * q) →
    FreeAlgebra Coefficient (SlicedChord n (M * q))}
  {S : Type*} [CommRing S] [Algebra Coefficient S]

omit [Algebra Coefficient S] in
/-- The value of an odd number. -/
private theorem odd_smul (h2 : (2 : S) = 0) {z : ℤ} (hz : Odd z) (x : S) : z • x = x := by
  obtain ⟨k, rfl⟩ := hz
  rw [zsmul_eq_mul]
  push_cast
  rw [h2, zero_mul, zero_add, one_mul]

omit [Algebra Coefficient S] in
private theorem even_smul (h2 : (2 : S) = 0) {z : ℤ} (hz : Even z) (x : S) : z • x = 0 := by
  obtain ⟨k, rfl⟩ := hz
  rw [← two_mul, zsmul_eq_mul]
  push_cast
  rw [h2, zero_mul, zero_mul]

/-- The unit of a flat word has the value one. -/
private theorem algebraMap_flatClass
    (hl : algebraMap Coefficient S (∏ k, coefficientUnit k ^ β.loopClass k : Coefficientˣ) = 1)
    (x : SlicedChord n m) (w : List (SlicedChord n m)) :
    algebraMap Coefficient S (∏ k, coefficientUnit k ^ β.flatClass x w k : Coefficientˣ) = 1 := by
  unfold Blocks.flatClass
  split_ifs
  · have h1 (z : ℤ) : (∏ k, coefficientUnit k ^ (z • β.loopClass) k : Coefficientˣ) =
        (∏ k, coefficientUnit k ^ β.loopClass k) ^ z := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_comm z, zpow_mul, Finset.prod_zpow]
    have h2 : Units.map (algebraMap Coefficient S : Coefficient →* S)
        (∏ k, coefficientUnit k ^ β.loopClass k) = 1 := Units.ext hl
    rw [h1]
    have h3 := map_zpow (Units.map (algebraMap Coefficient S : Coefficient →* S))
      (∏ k, coefficientUnit k ^ β.loopClass k) ((w.map (SlicedChord.firstEnds 2)).sum)
    rw [h2, one_zpow] at h3
    exact congrArg Units.val h3
  · simp

/-- The values of two letters. -/
private theorem cordMap_mul_cordMap {e : S} (he : e * e = 0) (x y : SlicedChord n m) :
    cordMap e (FreeAlgebra.ι Coefficient x) * cordMap e (FreeAlgebra.ι Coefficient y) = 0 := by
  cases x <;> cases y <;> simp [cordMap, he]

/-- Short chords at wide slices bound elements of the value zero. -/
private theorem cordMap_flat_b (h : HasFamilyWords flat half) (hβ : β.IsClosed M) (hm : 0 < M * q)
    (h2 : (2 : S) = 0)
    (hl : algebraMap Coefficient S (∏ k, coefficientUnit k ^ β.loopClass k : Coefficientˣ) = 1)
    {s : ZMod (2 * (M * q))} {p : OffDiag (Fin n)} (hodd : ∀ v, Odd (wordCount
      [β.short q s (p, v)] (β.flatClass (.b s p) [β.short q s (p, v)]) (flat β (.b s p)))) {e : S}
    (he : e * e = 0) : cordMap e (flat β (.b s p)) = 0 := by
  obtain ⟨length, hw⟩ := h.flat_word β hβ
  have hs : s ≠ s + 1 := fun hs => by
    have : Fact (1 < 2 * (M * q)) := ⟨by omega⟩
    exact one_ne_zero (left_eq_add.1 hs)
  have hf : Function.Injective fun v => ([β.short q s (p, v)],
      β.flatClass (.b s p) [β.short q s (p, v)]) := by
    intro v v' hv
    replace hv : β.short q s (p, v) = β.short q s (p, v') := by simpa using congrArg Prod.fst hv
    cases v <;> cases v'
    · rfl
    · exact absurd (SlicedChord.a.inj hv).1 hs
    · exact absurd (SlicedChord.a.inj hv).1 hs.symm
    · rfl
  have h1 := map_eq_sum_of_wordCount hf (cordMap e : _ →ₐ[Coefficient] S).toLinearMap.toAddMonoidHom
    (p := flat β (.b s p)) fun w a hwa => by
      obtain ⟨hw, rfl, -⟩ := hw _ _ _ hwa
      cases hw with
      | refl => exact .inr (by simp [cordMap])
      | short mem =>
        rcases mem with rfl | rfl | rfl
        · exact .inl ⟨false, rfl⟩
        · exact .inr (by simp [cordMap])
        · exact .inl ⟨true, rfl⟩
      | split letter ne ne' two_le mem =>
        obtain ⟨x, y, w, rfl⟩ : ∃ x y w', w = x :: y :: w' := by
          rcases w with _ | ⟨x, _ | ⟨y, w⟩⟩ <;> simp at two_le ⊢
        exact .inr (by simp [← mul_assoc, cordMap_mul_cordMap he])
  refine h1.trans ?_
  simp only [odd_smul h2 (hodd _), LinearMap.toAddMonoidHom_coe, AlgHom.toLinearMap_apply, map_smul,
    Algebra.smul_def (R := Coefficient) (A := S), algebraMap_flatClass hl, one_mul]
  have h3 (v) : cordMap e (FreeAlgebra.ι Coefficient (β.short q s (p, v))) = e := by
    cases v <;> simp [cordMap, Blocks.short]
  simp [h3]
  linear_combination e * h2

private theorem half_short (h : HasFamilyWords flat half) (hβ : β.IsClosed M) (σ : ℤˣ)
    {x : SlicedChord n (M * q)} (hx : ¬ x.IsLong) : half β σ x = 0 := by
  refine ext_wordCount fun w a => ?_
  rw [map_zero]
  by_contra h1
  exact hx (h.half_word β hβ σ _ _ _ h1).1

private theorem half_e_mem (h : HasFamilyWords flat half) (hβ : β.IsClosed M) (σ : ℤˣ)
    (s : ZMod (2 * (M * q))) (i j : Fin n) :
    half β σ (.e s i j) ∈ homog Coefficient SlicedChord.degree 1 := by
  refine mem_of_wordCount (S := (homog Coefficient SlicedChord.degree 1).toAddSubgroup)
    fun w a hw => Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, ?_, rfl⟩)
  have h1 := (h.half_word β hβ σ _ _ _ hw).2.2
  simp only [SlicedChord.degree] at h1
  omega

/-- Derivations that vanish on the letters of the half turns. -/
private theorem cordMap_signedDer_half (h : HasFamilyWords flat half) (hβ : β.IsClosed M) (σ : ℤˣ)
    {e : S} (hb : ∀ s p, cordMap e (flat β (.b s p)) = 0) (s : ZMod (2 * (M * q))) (i j : Fin n) :
    cordMap e (signedDer SlicedChord.degree (flat β) (half β σ (.e s i j))) = 0 := by
  obtain ⟨length, hw⟩ := h.flat_word β hβ
  have ha (s p) : flat β (.a s p) = 0 := by
    refine ext_wordCount fun w a => ?_
    rw [map_zero]
    by_contra h1
    have h2 := (hw _ _ _ h1).2.2
    simp [SlicedChord.degree] at h2
  refine mem_of_wordCount (S := ((cordMap e : _ →ₐ[Coefficient] S).toLinearMap ∘ₗ
    signedDer SlicedChord.degree (flat β)).toAddMonoidHom.ker) fun w a hw => ?_
  have h1 := (h.half_word β hβ σ _ _ _ hw).2.1
  clear hw
  have h3 : cordMap e (signedDer SlicedChord.degree (flat β)
      (w.map (FreeAlgebra.ι Coefficient)).prod) = 0 := by
    induction w with
    | nil =>
      have h3 : signedDer SlicedChord.degree (flat β) (1 : FreeAlgebra Coefficient _) = 0 :=
        twistedDer_one ..
      rw [List.map_nil, List.prod_nil, h3, map_zero]
    | cons x w ih =>
      rw [List.map_cons, List.prod_cons, signedDer_mul, map_add, map_mul, map_mul,
        ih fun y hy => h1 y (List.mem_cons_of_mem _ hy), mul_zero, zero_add, signedDer_ι]
      obtain ⟨k, -, p, rfl⟩ | ⟨k, -, p, rfl⟩ := h1 x List.mem_cons_self
      · rw [ha, map_zero, zero_mul]
      · rw [hb, zero_mul]
  simp [h3]

/-- The half turns of the long chords have the same small values before and after each step. -/
private theorem cordMap_half_step (h : HasFamilyWords flat half) (hβ : β.IsClosed M)
    (hm : 0 < M * q) (hn : 2 ≤ n) (h2 : (2 : S) = 0)
    (hl : algebraMap Coefficient S (∏ k, coefficientUnit k ^ β.loopClass k : Coefficientˣ) = 1)
    (hd : IsSemifree SlicedChord.degree fun x => flat β x + half β 1 x + half β (-1) x)
    (hlong : ∀ s i j v, Odd (wordCount [β.long q s i j v]
      (β.flatClass (.e s i j) [β.long q s i j v]) (flat β (.e s i j)))) {e : S}
    (hb : ∀ s p, cordMap e (flat β (.b s p)) = 0) {σ : ℤˣ}
    (h0 : ∀ s i j, e * cordMap e (half β σ (.c s i j)) = 0) (s : ZMod (2 * (M * q)))
    (i j : Fin n) : cordMap e (half β σ (.c s i j)) =
      cordMap e (half β σ (.c (s + 1) (β.renumber q (opposite s) i) (β.renumber q s j))) := by
  obtain ⟨length, hw⟩ := h.flat_word β hβ
  obtain ⟨g, hg⟩ := h.turns β hβ
  have hn' (k : ℕ) (hk : 0 < k) (hk' : k < 4) : (k : ZMod (2 * n)) ≠ 0 := fun h => by
    have := Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff _ _).1 h)
    omega
  have key := congrArg (cordMap e) (hd.signedDer_add_signedDer_eq_zero (t := (1 : ZMod (2 * n)))
    (by simpa using hn' 1) (by simpa [one_add_one_eq_two] using hn' 2)
    (by simpa [one_add_one_eq_two, two_add_one_eq_three] using hn' 3) (fun x => (hg x).1)
    (fun σ x => by simpa using (hg x).2 σ) σ (.e s i j))
  rw [map_add, cordMap_signedDer_half h hβ σ hb, add_zero, map_zero] at key
  have hE (s i j) : cordMap e (half β σ (.e s i j)) = 0 :=
    cordMap_eq_zero e one_ne_zero (half_e_mem h hβ σ s i j)
  have hL {s i j y} (hy : y ∈ β.besideLong q s i j) : e * cordMap e (half β σ y) = 0 := by
    rcases hy with rfl | rfl | rfl
    · exact h0 _ _ _
    · rw [hE, mul_zero]
    · exact h0 _ _ _
  have hS {s p y} (hy : y ∈ β.beside q s p) : half β σ y = 0 ∧
      (cordMap e (FreeAlgebra.ι Coefficient y) = e ∨
        cordMap e (FreeAlgebra.ι Coefficient y) = 0) := by
    rcases hy with rfl | rfl | rfl
    · exact ⟨half_short h hβ σ not_false, .inl (by simp [cordMap])⟩
    · exact ⟨half_short h hβ σ not_false, .inr (by simp [cordMap])⟩
    · exact ⟨half_short h hβ σ not_false, .inl (by simp [cordMap])⟩
  have hs : s ≠ s + 1 := fun hs => by
    have : Fact (1 < 2 * (M * q)) := ⟨by omega⟩
    exact one_ne_zero (left_eq_add.1 hs)
  have hf : Function.Injective fun v => ([β.long q s i j v],
      β.flatClass (.e s i j) [β.long q s i j v]) := by
    intro v v' hv
    replace hv : β.long q s i j v = β.long q s i j v' := by simpa using congrArg Prod.fst hv
    cases v <;> cases v'
    · rfl
    · exact absurd (SlicedChord.c.inj hv).1 hs
    · exact absurd (SlicedChord.c.inj hv).1 hs.symm
    · rfl
  have h1 := map_eq_sum_of_wordCount hf ((cordMap e : _ →ₐ[Coefficient] S).toLinearMap ∘ₗ
    signedDer SlicedChord.degree (half β σ)).toAddMonoidHom
    (p := flat β (.e s i j)) fun w a hwa => by
      obtain ⟨hw, rfl, -⟩ := hw _ _ _ hwa
      cases hw with
      | refl => exact .inr (by simp [hE])
      | long mem =>
        rcases mem with rfl | rfl | rfl
        · exact .inl ⟨false, rfl⟩
        · exact .inr (by simp [hE])
        · exact .inl ⟨true, rfl⟩
      | finish letter mem mem' =>
        refine .inr ?_
        rcases (hS mem).2 with h3 | h3 <;>
          simp [signedDer_mul, parity_ι, (hS mem).1, h3, hL mem']
      | start letter mem mem' =>
        refine .inr ?_
        rcases (hS mem').2 with h3 | h3 <;>
          simp [signedDer_mul, (hS mem').1, h3, mul_comm _ e, hL mem]
  have h3 : ∑ v, cordMap e (half β σ (β.long q s i j v)) = 0 := by
    refine Eq.trans ?_ (h1.symm.trans key)
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [odd_smul h2 (hlong s i j v)]
    simp only [LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      map_smul, Algebra.smul_def (R := Coefficient) (A := S), algebraMap_flatClass hl, one_mul,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, signedDer_ι]
  rw [Fintype.sum_bool] at h3
  simp only [Blocks.long] at h3
  linear_combination h3 - cordMap e (half β σ (.c (s + 1) (β.renumber q (opposite s) i)
    (β.renumber q s j))) * h2

/-- The half turns over the resting half, if the numbers of those without letters are even. -/
private theorem cordMap_half_rest (h : HasFamilyWords flat half) (hβ : β.IsClosed M)
    (h2 : (2 : S) = 0) {σ : ℤˣ} (heven : ∀ δ i, Even (wordCount [] (turnClass σ δ)
      (half β σ (.c (restSlice (M * q) σ) i i)))) (e : S) (i j : Fin n) :
    (i = j → cordMap e (half β σ (.c (restSlice (M * q) σ) i j)) = 0) ∧
      ∀ δ : ℤˣ, (if δ = 1 then i < j else j < i) →
        cordMap e (half β σ (.c (restSlice (M * q) σ) i j)) = 0 ∨
          cordMap e (half β σ (.c (restSlice (M * q) σ) i j)) = algebraMap Coefficient S
            (∏ k, coefficientUnit k ^ turnClass σ δ k : Coefficientˣ) * e := by
  refine ⟨?_, fun δ hδ => ?_⟩
  · rintro rfl
    have hf : Function.Injective fun δ : ℤˣ =>
        (([] : List (SlicedChord n (M * q))), turnClass σ δ) := fun δ δ' hδ => by
      have h1 := congrFun (congrArg Prod.snd hδ) 1
      rcases Int.units_eq_one_or δ with rfl | rfl <;>
        rcases Int.units_eq_one_or δ' with rfl | rfl <;> simp [turnClass] at h1 ⊢
    refine (map_eq_sum_of_wordCount hf
      (cordMap e : _ →ₐ[Coefficient] S).toLinearMap.toAddMonoidHom fun w a hw => .inl ?_).trans
        (Finset.sum_eq_zero fun δ _ => even_smul h2 (heven δ i) _)
    obtain ⟨δ, rfl, ⟨-, rfl⟩ | ⟨s, p, hp, -⟩⟩ := h.rest_word β hβ σ i i w a hw
    · exact ⟨δ, rfl⟩
    · exact absurd ((congrArg Prod.fst hp).trans (congrArg Prod.snd hp).symm) p.2
  · have h1 : cordMap e (half β σ (.c (restSlice (M * q) σ) i j)) ∈
        AddSubgroup.zmultiples (algebraMap Coefficient S
          (∏ k, coefficientUnit k ^ turnClass σ δ k : Coefficientˣ) * e) := by
      refine mem_of_wordCount (S := (AddSubgroup.zmultiples _).comap
        (cordMap e : _ →ₐ[Coefficient] S).toLinearMap.toAddMonoidHom) fun w a hw => ?_
      obtain ⟨δ', rfl, ⟨rfl, -⟩ | ⟨s, p, hp, rfl, hp'⟩⟩ := h.rest_word β hβ σ i j w a hw
      · split_ifs at hδ <;> exact absurd hδ (lt_irrefl _)
      obtain rfl : δ' = δ := by
        rcases Int.units_eq_one_or δ with rfl | rfl <;>
          rcases Int.units_eq_one_or δ' with rfl | rfl <;> simp at hδ hp' ⊢
        all_goals exact absurd hδ hp'.asymm
      rw [single_one_eq_prod]
      refine AddSubgroup.mem_comap.2 ?_
      simp only [LinearMap.toAddMonoidHom_coe, AlgHom.toLinearMap_apply, map_smul,
        Algebra.smul_def (R := Coefficient) (A := S), List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one]
      simp [cordMap]
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.1 h1
    rcases Int.even_or_odd z with h3 | h3
    · exact .inl (hz.symm.trans (even_smul h2 h3 _))
    · exact .inr (hz.symm.trans (odd_smul h2 h3 _))

open scoped DualNumber in
private theorem exists_small : ∃ (S : Type) (_ : CommRing S) (a : Sˣ) (e : S),
    (2 : S) = 0 ∧ e * e = 0 ∧ e ≠ 0 ∧ e ≠ a * e := by
  have h2 : (2 : (ZMod 2)[ε]) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) (ZMod 2)[ε]) 2]
    exact map_zero _
  have h3 : (1 + ε : (ZMod 2)[ε]) * (1 + ε) = 1 := by
    linear_combination DualNumber.eps_mul_eps (R := ZMod 2) + (ε : (ZMod 2)[ε]) * h2
  refine ⟨(ZMod 2)[ε][ε], inferInstance, Units.map (algebraMap (ZMod 2)[ε] _).toMonoidHom
    ⟨1 + ε, 1 + ε, h3, h3⟩, ε, ?_, DualNumber.eps_mul_eps, fun h => ?_, fun h => ?_⟩
  · rw [← map_ofNat (algebraMap (ZMod 2)[ε] (ZMod 2)[ε][ε]) 2, h2, map_zero]
  · simpa using congrArg TrivSqZeroExt.snd h
  · exact zero_ne_one (α := ZMod 2) (congrArg (fun x : (ZMod 2)[ε][ε] => x.snd.snd) h)

/-- **Some number of half turns is odd** if the knot is trivial and its strips have odd numbers: its
algebra is then stable tame isomorphic to one without generators of degree zero. -/
theorem HasFamilyWords.exists_odd (h : HasFamilyWords flat half) (hn : 2 ≤ n) (hm : 0 < M * q)
    (hβ : β.IsClosed M)
    (hd : IsSemifree SlicedChord.degree fun x => flat β x + half β 1 x + half β (-1) x)
    (hshort : ∀ s p v, Odd (wordCount [β.short q s (p, v)]
      (β.flatClass (.b s p) [β.short q s (p, v)]) (flat β (.b s p))))
    (hlong : ∀ s i j v, Odd (wordCount [β.long q s i j v]
      (β.flatClass (.e s i j) [β.long q s i j v]) (flat β (.e s i j))))
    {Z : Type*} {deg : Z → ℕ} {d₀ : Z → FreeAlgebra Coefficient Z} (hd₀ : IsSemifree deg d₀)
    (hdeg : ∀ z, deg z ≠ 0) (hiso : IsStableTameIsomorphic SlicedChord.degree
      (fun x => flat β x + half β 1 x + half β (-1) x) deg d₀) :
    ∃ σ δ i, Odd (wordCount [] (turnClass σ δ) (half β σ (.c (restSlice (M * q) σ) i i))) := by
  by_contra! hN
  simp only [Int.not_odd_iff_even] at hN
  obtain ⟨S, _, a, e, h2, he, he0, hae⟩ := exists_small
  obtain ⟨f, hf⟩ := exists_ringHom_coefficientUnit ![(a ^ β.loopClass 1)⁻¹, a, 1]
  let := f.toAlgebra
  have hu (k : Fin 3 → ℤ) : Units.map (algebraMap Coefficient S : Coefficient →* S)
      (∏ i, coefficientUnit i ^ k i) = (a ^ β.loopClass 1)⁻¹ ^ k 0 * a ^ k 1 := by
    have h1 (i : Fin 3) : Units.map (algebraMap Coefficient S : Coefficient →* S)
        (coefficientUnit i) = ![(a ^ β.loopClass 1)⁻¹, a, 1] i := Units.ext (hf i)
    simp [h1, Fin.prod_univ_three]
  have hl : algebraMap Coefficient S (∏ k, coefficientUnit k ^ β.loopClass k : Coefficientˣ) = 1 :=
    congrArg (Units.val (α := S)) ((hu β.loopClass).trans (c := 1)
      (by rw [show β.loopClass 0 = 1 from rfl, zpow_one, inv_mul_cancel]))
  obtain ⟨length, hw⟩ := h.flat_word β hβ
  have hc (s i j) : flat β (.c s i j) = 0 := by
    refine ext_wordCount fun w a => ?_
    rw [map_zero]
    by_contra h1
    obtain ⟨h2, -, h3⟩ := hw _ _ _ h1
    cases h2
    simp [SlicedChord.degree] at h3
  have haug {e : S} (he : e * e = 0) (hv : e = 0 ∨ e ≠ a * e) : IsAugmentation SlicedChord.degree
      (fun x => flat β x + half β 1 x + half β (-1) x)
      (cordMap (R := Coefficient) (n := n) (m := M * q) e) := by
    have hb {e : S} (he : e * e = 0) (s p) : cordMap e (flat β (.b s p)) = 0 :=
      cordMap_flat_b h hβ hm h2 hl (hshort s p) he
    have hv' (σ : ℤˣ) : algebraMap Coefficient S
        (∏ k, coefficientUnit k ^ turnClass σ 1 k : Coefficientˣ) = 1 ∧ algebraMap Coefficient S
          (∏ k, coefficientUnit k ^ turnClass σ (-1) k : Coefficientˣ) = a :=
      ⟨congrArg (Units.val (α := S)) ((hu (turnClass σ 1)).trans (c := 1) (by simp [turnClass])),
        congrArg (Units.val (α := S)) ((hu (turnClass σ (-1))).trans (c := a)
          (by simp [turnClass]))⟩
    have hh (σ : ℤˣ) := cordMap_eq_zero_of_step (S := S) (β := β) (by rw [hβ.length_eq]) hm
      (by rw [hβ.length_eq]; exact hβ.sameCycle) (Z := fun s i j => half β σ (.c s i j))
      (fun e he h0 => cordMap_half_step h hβ hm hn h2 hl hd hlong (hb he) h0)
      (s₀ := restSlice (M * q) σ) (by unfold restSlice; split_ifs <;> simp)
      (fun e i => (cordMap_half_rest h hβ h2 (hN σ) e i i).1 rfl)
      (fun e i j hij => (cordMap_half_rest h hβ h2 (hN σ) e i j).2 1 (by simpa using hij))
      (fun e i j hij => (cordMap_half_rest h hβ h2 (hN σ) e i j).2 (-1) (by simpa using hij)) he
      (hv.imp id fun hv => by rwa [(hv' σ).1, (hv' σ).2, one_mul])
    refine ⟨fun x hx => cordMap_eq_zero e hx (ι_mem_homog SlicedChord.degree x), fun x => ?_⟩
    cases x with
    | a s p => rw [hd.eq_zero _ rfl, map_zero]
    | b s p =>
      have h0 (σ : ℤˣ) : half β σ (.b s p) = 0 := half_short h hβ σ not_false
      rw [h0, h0, add_zero, add_zero, hb he]
    | c s i j => rw [hc, zero_add, map_add, hh, hh, add_zero]
    | e s i j => exact cordMap_eq_zero e one_ne_zero (hd.mem_homog (.e s i j))
  have h3 := (haug (mul_zero 0) (.inl rfl)).eq (haug he (.inr hae)) hd hd₀ hiso hdeg
  have h4 := DFunLike.congr_fun h3
    (FreeAlgebra.ι Coefficient (.a 0 ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩))
  exact he0 (by simpa [cordMap] using h4.symm)

end Family

end KnotContact.Thin
