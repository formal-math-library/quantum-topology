/-
Root data of Lie superalgebras without isotropic odd roots.
-/
import Canon.Lemmas.LieSuper.Kac.RootDatum
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Order.Preorder.Finite

/-!
# Root data without isotropic odd roots

A root datum of a Lie superalgebra that has odd roots, none of them of length zero, is the root
datum of `osp(1 | 2n)`: the odd roots are the vectors `±δ j` of an orthogonal frame of one
length, and the even roots are the `±δ j ± δ l` and the `±2 δ j`.

The argument uses no positivity of the pairing.  Two odd roots that are neither proportional
nor orthogonal have even Cartan integers, so the product of the reflections in them has infinite
order on their span, against the finiteness of the roots; hence the odd roots form an orthogonal
frame up to signs.  The reflections in the even roots permute the odd roots, so the roots that
lie in the span of the frame are orthogonal to the others, and by irreducibility all roots lie
in it; the reflection of a vector of the frame in an even root then shows the shape of the even
root, and irreducibility once more shows that every pair of vectors of the frame occurs.

## Main statements

* `LieSuperalgebraB.NoIsotropic.exists_eq_smul_of_finite`: in a finite set stable under its
  reflections, two vectors with Cartan integers `n`, `m` such that `2 ≤ |n * m - 2|` are
  proportional.
* `LieSuperalgebraB.SuperRootDatum.exists_isTypeB_zero`: the classification.
-/

namespace LieSuperalgebraB

namespace NoIsotropic

variable {K : Type*} [Field K] [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]

/-- The coordinates, on two vectors `x` and `y` with Cartan integers `n` and `m`, of the images
of `x` under the powers of the product of the two reflections. -/
def coeff (n m : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | j + 1 => ((n * m - 1) * (coeff n m j).1 + m * (coeff n m j).2,
      -n * (coeff n m j).1 - (coeff n m j).2)

/-- The second coordinates satisfy the recurrence of the trace `n * m - 2`. -/
theorem coeff_snd_add_two (n m : ℤ) (j : ℕ) :
    (coeff n m (j + 2)).2 = (n * m - 2) * (coeff n m (j + 1)).2 - (coeff n m j).2 := by
  simp only [coeff]
  ring

/-- When `2 ≤ |n * m - 2|` the second coordinates grow strictly in absolute value. -/
theorem abs_coeff_snd_lt (n m : ℤ) (hn : n ≠ 0) (ht : 2 ≤ |n * m - 2|) (j : ℕ) :
    |(coeff n m j).2| < |(coeff n m (j + 1)).2| := by
  induction j with
  | zero => simpa [coeff] using hn
  | succ j ih =>
    rw [coeff_snd_add_two]
    have h1 : |(n * m - 2) * (coeff n m (j + 1)).2| = |n * m - 2| * |(coeff n m (j + 1)).2| :=
      abs_mul _ _
    have h2 := abs_sub_abs_le_abs_sub ((n * m - 2) * (coeff n m (j + 1)).2) (coeff n m j).2
    have h3 : 0 ≤ |(coeff n m (j + 1)).2| := abs_nonneg _
    nlinarith

/-- When `2 ≤ |n * m - 2|` the second coordinates are pairwise distinct. -/
theorem coeff_snd_injective (n m : ℤ) (hn : n ≠ 0) (ht : 2 ≤ |n * m - 2|) :
    Function.Injective fun j => (coeff n m j).2 := by
  have hmono : StrictMono fun j => |(coeff n m j).2| :=
    strictMono_nat_of_lt_succ (abs_coeff_snd_lt n m hn ht)
  intro i j h
  exact hmono.injective (congrArg abs h)

omit [CharZero K] in
/-- The vectors with the coordinates `coeff n m j` lie in every set that contains `x` and `y` and
is stable under its reflections. -/
theorem coeff_mem {F : LinearMap.BilinForm K V} {X : Set V}
    (hrefl : ∀ v ∈ X, ∀ w ∈ X, ∀ k : ℤ, 2 * F v w = k * F w w → v - k • w ∈ X) {x y : V}
    (hx : x ∈ X) (hy : y ∈ X) {n m : ℤ} (hn : 2 * F x y = n * F y y)
    (hm : 2 * F y x = m * F x x) (j : ℕ) :
    (coeff n m j).1 • x + (coeff n m j).2 • y ∈ X := by
  induction j with
  | zero => simpa [coeff] using hx
  | succ j ih =>
    set a := (coeff n m j).1
    set b := (coeff n m j).2
    have h1 : a • x + b • y - (a * n + 2 * b) • y ∈ X := by
      refine hrefl _ ih y hy _ ?_
      simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, zsmul_eq_mul]
      push_cast
      linear_combination (a : K) * hn
    have h2 : a • x + b • y - (a * n + 2 * b) • y = a • x + (-(a * n + b)) • y := by
      module
    rw [h2] at h1
    have h3 : a • x + (-(a * n + b)) • y - (2 * a + (-(a * n + b)) * m) • x ∈ X := by
      refine hrefl _ h1 x hx _ ?_
      simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, zsmul_eq_mul]
      push_cast
      linear_combination (-(a * n + b) : K) * hm
    have h4 : a • x + (-(a * n + b)) • y - (2 * a + (-(a * n + b)) * m) • x =
        ((n * m - 1) * a + m * b) • x + (-n * a - b) • y := by
      module
    rw [h4] at h3
    exact h3

/-- In a finite set of vectors that is stable under its reflections, two vectors whose Cartan
integers `n`, `m` satisfy `2 ≤ |n * m - 2|` and `n ≠ 0` are proportional. -/
theorem exists_eq_smul_of_finite {F : LinearMap.BilinForm K V} {X : Set V} (hX : X.Finite)
    (hrefl : ∀ v ∈ X, ∀ w ∈ X, ∀ k : ℤ, 2 * F v w = k * F w w → v - k • w ∈ X) {x y : V}
    (hx : x ∈ X) (hy : y ∈ X) {n m : ℤ} (hn : 2 * F x y = n * F y y)
    (hm : 2 * F y x = m * F x x) (hn0 : n ≠ 0) (ht : 2 ≤ |n * m - 2|) :
    ∃ c : K, y = c • x := by
  by_contra hc
  refine (Set.infinite_of_injective_forall_mem (f := fun j => (coeff n m j).1 • x +
    (coeff n m j).2 • y) ?_ (coeff_mem hrefl hx hy hn hm)) hX
  intro i j hij
  by_contra hne
  have hb : (coeff n m i).2 ≠ (coeff n m j).2 := fun h => hne (coeff_snd_injective n m hn0 ht h)
  have hb' : (((coeff n m j).2 - (coeff n m i).2 : ℤ) : K) ≠ 0 := by
    exact_mod_cast sub_ne_zero.2 (Ne.symm hb)
  refine hc ⟨(((coeff n m i).1 - (coeff n m j).1 : ℤ) : K) /
    (((coeff n m j).2 - (coeff n m i).2 : ℤ) : K), ?_⟩
  have h1 : ((coeff n m j).2 - (coeff n m i).2) • y = ((coeff n m i).1 - (coeff n m j).1) • x := by
    have := hij
    simp only at this
    rw [sub_smul, sub_smul, sub_eq_sub_iff_add_eq_add, add_comm ((coeff n m j).2 • y)]
    exact this.symm
  rw [div_eq_inv_mul, mul_smul, Int.cast_smul_eq_zsmul, ← h1, ← Int.cast_smul_eq_zsmul K,
    smul_smul, inv_mul_cancel₀ hb', one_smul]

/-- The laws of the even roots `E` and the odd roots `O` of a root datum without isotropic
odd roots, for a bilinear form `F`. -/
structure Laws (F : LinearMap.BilinForm K V) (E O : Set V) : Prop where
  /-- The form is symmetric. -/
  symm : ∀ u v, F u v = F v u
  /-- There are finitely many roots. -/
  finite : (E ∪ O).Finite
  /-- The Cartan integers of an even root. -/
  int : ∀ e ∈ E, ∀ b ∈ E ∪ O, ∃ n : ℤ, 2 * F b e = n * F e e
  /-- The reflection in an even root keeps the even roots. -/
  refl_even : ∀ e ∈ E, ∀ b ∈ E, ∀ n : ℤ, 2 * F b e = n * F e e → b - n • e ∈ E
  /-- The reflection in an even root keeps the odd roots. -/
  refl_odd : ∀ e ∈ E, ∀ b ∈ O, ∀ n : ℤ, 2 * F b e = n * F e e → b - n • e ∈ O
  /-- The only multiples of an even root among the even roots are the root and its opposite. -/
  mul : ∀ e ∈ E, ∀ c : K, c • e ∈ E → c = 1 ∨ c = -1
  /-- Even roots are not isotropic. -/
  even : ∀ e ∈ E, F e e ≠ 0
  /-- Odd roots are not isotropic, and their doubles are even roots. -/
  odd : ∀ c ∈ O, F c c ≠ 0 ∧ c + c ∈ E
  /-- The roots do not split into two non-empty mutually orthogonal parts. -/
  irr : ∀ S : Set V, S ⊆ E ∪ O → S.Nonempty →
    (∀ a ∈ S, ∀ b ∈ E ∪ O, b ∉ S → F a b = 0) → S = E ∪ O

variable {F : LinearMap.BilinForm K V} {E O : Set V}

/-- The pairing of a root with an odd root `x` is an integer multiple of the length of `x`. -/
theorem Laws.odd_int (h : Laws F E O) {x : V} (hx : x ∈ O) {b : V} (hb : b ∈ E ∪ O) :
    ∃ p : ℤ, F b x = p * F x x := by
  obtain ⟨n, hn⟩ := h.int _ (h.odd x hx).2 b hb
  refine ⟨n, ?_⟩
  simp only [map_add, LinearMap.add_apply] at hn
  linear_combination hn / 4

omit [CharZero K] in
/-- The reflection in an odd root keeps the even roots. -/
theorem Laws.odd_refl_even (h : Laws F E O) {x : V} (hx : x ∈ O) {b : V} (hb : b ∈ E)
    {p : ℤ} (hp : F b x = p * F x x) : b - (2 * p) • x ∈ E := by
  have := h.refl_even _ (h.odd x hx).2 b hb p (by
    simp only [map_add, LinearMap.add_apply]
    linear_combination 4 * hp)
  have e : b - p • (x + x) = b - (2 * p) • x := by module
  rwa [e] at this

omit [CharZero K] in
/-- The reflection in an odd root keeps the odd roots. -/
theorem Laws.odd_refl_odd (h : Laws F E O) {x : V} (hx : x ∈ O) {b : V} (hb : b ∈ O)
    {p : ℤ} (hp : F b x = p * F x x) : b - (2 * p) • x ∈ O := by
  have := h.refl_odd _ (h.odd x hx).2 b hb p (by
    simp only [map_add, LinearMap.add_apply]
    linear_combination 4 * hp)
  have e : b - p • (x + x) = b - (2 * p) • x := by module
  rwa [e] at this

omit [CharZero K] in
/-- The opposite of an odd root is an odd root. -/
theorem Laws.neg_mem_odd (h : Laws F E O) {x : V} (hx : x ∈ O) : -x ∈ O := by
  have := h.odd_refl_odd hx hx (p := 1) (by simp)
  have e : x - (2 * 1 : ℤ) • x = -x := by module
  rwa [e] at this

omit [CharZero K] in
/-- The opposite of an even root is an even root. -/
theorem Laws.neg_mem_even (h : Laws F E O) {e : V} (he : e ∈ E) : -e ∈ E := by
  have := h.refl_even e he e he 2 (by push_cast; ring)
  have e' : e - (2 : ℤ) • e = -e := by module
  rwa [e'] at this

/-- Two odd roots are orthogonal, equal or opposite. -/
theorem Laws.odd_orth_or (h : Laws F E O) {x y : V} (hx : x ∈ O) (hy : y ∈ O) :
    F x y = 0 ∨ y = x ∨ y = -x := by
  by_contra hc
  push Not at hc
  obtain ⟨hxy, hne1, hne2⟩ := hc
  obtain ⟨p, hp⟩ := h.odd_int hy (Or.inr hx)
  obtain ⟨q, hq⟩ := h.odd_int hx (Or.inr hy)
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hxy (by simpa using hp)
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hxy (by rw [h.symm]; simpa using hq)
  have hfin : (O).Finite := h.finite.subset Set.subset_union_right
  have hrefl : ∀ v ∈ O, ∀ w ∈ O, ∀ k : ℤ, 2 * F v w = k * F w w → v - k • w ∈ O := by
    intro v hv w hw k hk
    obtain ⟨p', hp'⟩ := h.odd_int hw (Or.inr hv)
    have hk' : k = 2 * p' := by
      have h1 : ((k : K) - 2 * p') * F w w = 0 := by linear_combination -hk + 2 * hp'
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact_mod_cast sub_eq_zero.1 h2
      · exact absurd h2 (h.odd w hw).1
    rw [hk']
    exact h.odd_refl_odd hw hv hp'
  have ht : 2 ≤ |2 * p * (2 * q) - 2| := by
    have hpq : p * q ≠ 0 := mul_ne_zero hp0 hq0
    rcases lt_or_gt_of_ne hpq with h1 | h1
    · rw [abs_of_nonpos (by nlinarith)]
      nlinarith
    · rw [abs_of_nonneg (by nlinarith)]
      nlinarith
  obtain ⟨c, hc⟩ := exists_eq_smul_of_finite hfin hrefl hx hy (n := 2 * p) (m := 2 * q)
    (by push_cast; linear_combination 2 * hp) (by push_cast; linear_combination 2 * hq)
    (by simpa using hp0) ht
  have hcc : c • (x + x) ∈ E := by
    have := (h.odd y hy).2
    rwa [hc, ← smul_add] at this
  rcases h.mul _ (h.odd x hx).2 c hcc with rfl | rfl
  · exact hne1 (by simpa using hc)
  · exact hne2 (by simpa using hc)

/-- The odd roots are, up to signs, the vectors of an orthogonal family, which can be taken
through a given odd root. -/
theorem Laws.exists_frame (h : Laws F E O) {d : V} (hd : d ∈ O) :
    ∃ (n : ℕ) (δ : Fin n → V) (k₀ : Fin n), δ k₀ = d ∧ (∀ k, δ k ∈ O) ∧
      (∀ k l, k ≠ l → F (δ k) (δ l) = 0) ∧ ∀ z ∈ O, ∃ k, z = δ k ∨ z = -δ k := by
  have hfin : (O).Finite := h.finite.subset Set.subset_union_right
  let P : Set (Set V) := {T | T ⊆ O ∧ d ∈ T ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → F x y = 0}
  have hPfin : P.Finite := hfin.finite_subsets.subset fun T hT => hT.1
  have hPne : P.Nonempty := by
    refine ⟨{d}, Set.singleton_subset_iff.2 hd, rfl, fun x hx y hy hxy => ?_⟩
    exact absurd ((Set.mem_singleton_iff.1 hx).trans (Set.mem_singleton_iff.1 hy).symm) hxy
  obtain ⟨T, hT⟩ := hPfin.exists_maximal hPne
  have hTP : T ∈ P := hT.prop
  have key : ∀ z ∈ O, z ∈ T ∨ -z ∈ T := by
    intro z hz
    by_contra hc
    push Not at hc
    have hins : insert z T ∈ P := by
      refine ⟨Set.insert_subset hz hTP.1, Set.mem_insert_of_mem z hTP.2.1, ?_⟩
      intro x hx y hy hxy
      rcases Set.mem_insert_iff.1 hx with hx' | hx' <;>
        rcases Set.mem_insert_iff.1 hy with hy' | hy'
      · exact absurd (hx'.trans hy'.symm) hxy
      · rw [hx']
        rcases h.odd_orth_or hz (hTP.1 hy') with h1 | h1 | h1
        · exact h1
        · exact absurd (hx'.trans h1.symm) hxy
        · exact absurd (h1 ▸ hy') hc.2
      · rw [hy', h.symm]
        rcases h.odd_orth_or hz (hTP.1 hx') with h1 | h1 | h1
        · exact h1
        · exact absurd (h1.trans hy'.symm) hxy
        · exact absurd (h1 ▸ hx') hc.2
      · exact hTP.2.2 x hx' y hy' hxy
    exact hc.1 (hT.le_of_ge hins (Set.subset_insert z T) (Set.mem_insert z T))
  have hTfin : T.Finite := hfin.subset hTP.1
  let e := hTfin.toFinset.equivFin
  refine ⟨hTfin.toFinset.card, fun k => (e.symm k : V),
    e ⟨d, hTfin.mem_toFinset.2 hTP.2.1⟩, by simp, ?_, ?_, ?_⟩
  · intro k
    exact hTP.1 (hTfin.mem_toFinset.1 (e.symm k).2)
  · intro k l hkl
    refine hTP.2.2 _ (hTfin.mem_toFinset.1 (e.symm k).2) _ (hTfin.mem_toFinset.1 (e.symm l).2) ?_
    intro hh
    exact hkl (e.symm.injective (Subtype.ext hh))
  · intro z hz
    rcases key z hz with hzT | hzT
    · exact ⟨e ⟨z, hTfin.mem_toFinset.2 hzT⟩, Or.inl (by simp)⟩
    · exact ⟨e ⟨-z, hTfin.mem_toFinset.2 hzT⟩, Or.inr (by simp)⟩

/-- A frame of the odd roots: pairwise orthogonal odd roots `δ k` such that every odd root is
some `δ k` or its opposite. -/
structure IsFrame (F : LinearMap.BilinForm K V) (E O : Set V) {n : ℕ} (δ : Fin n → V) :
    Prop where
  /-- The laws of the roots. -/
  laws : Laws F E O
  /-- The vectors of the frame are odd roots. -/
  mem : ∀ k, δ k ∈ O
  /-- The vectors of the frame are pairwise orthogonal. -/
  orth : ∀ k l, k ≠ l → F (δ k) (δ l) = 0
  /-- Every odd root is a vector of the frame or the opposite of one. -/
  cover : ∀ z ∈ O, ∃ k, z = δ k ∨ z = -δ k

variable {n : ℕ} {δ : Fin n → V}

omit [CharZero K] in
/-- The vectors of a frame have non-zero length. -/
theorem IsFrame.norm_ne (hf : IsFrame F E O δ) (k : Fin n) : F (δ k) (δ k) ≠ 0 :=
  (hf.laws.odd _ (hf.mem k)).1

omit [CharZero K] in
/-- The pairings of the vectors of a frame. -/
theorem IsFrame.apply_eq (hf : IsFrame F E O δ) (k l : Fin n) :
    F (δ k) (δ l) = if k = l then F (δ k) (δ k) else 0 := by
  split_ifs with hkl
  · rw [hkl]
  · exact hf.orth k l hkl

/-- The orthogonal projection on the span of an orthogonal family of vectors. -/
noncomputable def proj (F : LinearMap.BilinForm K V) (δ : Fin n → V) (v : V) : V :=
  ∑ k, (F v (δ k) / F (δ k) (δ k)) • δ k

omit [CharZero K] in
/-- The projection of a difference with an integer multiple. -/
theorem proj_sub_zsmul (F : LinearMap.BilinForm K V) (δ : Fin n → V) (a b : V) (m : ℤ) :
    proj F δ (a - m • b) = proj F δ a - m • proj F δ b := by
  simp only [proj, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply, zsmul_eq_mul]
  module

omit [CharZero K] in
/-- The projection of an opposite. -/
theorem proj_neg (F : LinearMap.BilinForm K V) (δ : Fin n → V) (a : V) :
    proj F δ (-a) = -proj F δ a := by
  simp only [proj, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [map_neg, LinearMap.neg_apply]
  module

omit [CharZero K] in
/-- The pairing of a projection with a vector. -/
theorem form_proj (F : LinearMap.BilinForm K V) (δ : Fin n → V) (a b : V) :
    F (proj F δ a) b = ∑ k, F a (δ k) / F (δ k) (δ k) * F (δ k) b := by
  simp only [proj, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]

omit [CharZero K] in
/-- The projection fixes the vectors of the frame. -/
theorem IsFrame.proj_delta (hf : IsFrame F E O δ) (k : Fin n) : proj F δ (δ k) = δ k := by
  rw [proj, Finset.sum_eq_single k]
  · rw [div_self (hf.norm_ne k), one_smul]
  · intro l _ hlk
    rw [hf.orth k l (Ne.symm hlk), zero_div, zero_smul]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

omit [CharZero K] in
/-- The projection fixes the odd roots. -/
theorem IsFrame.proj_odd (hf : IsFrame F E O δ) {z : V} (hz : z ∈ O) : proj F δ z = z := by
  obtain ⟨k, rfl | rfl⟩ := hf.cover z hz
  · exact hf.proj_delta k
  · rw [proj_neg, hf.proj_delta]

/-- Every root lies in the span of a frame of the odd roots: the projection fixes it. -/
theorem IsFrame.proj_eq (hf : IsFrame F E O δ) (hn : 0 < n) {b : V} (hb : b ∈ E ∪ O) :
    proj F δ b = b := by
  have hS := hf.laws.irr {b | b ∈ E ∪ O ∧ proj F δ b = b} (fun b hb => hb.1)
    ⟨δ ⟨0, hn⟩, Or.inr (hf.mem _), hf.proj_delta _⟩ ?_
  · have : b ∈ {b | b ∈ E ∪ O ∧ proj F δ b = b} := by
      rw [hS]
      exact hb
    exact this.2
  · rintro a ⟨-, ha⟩ b hb hbS
    by_contra hab
    rcases hb with hb0 | hb1
    · have hall : ∀ k, F (δ k) b = 0 := by
        intro k
        obtain ⟨m, hm⟩ := hf.laws.int b hb0 (δ k) (Or.inr (hf.mem k))
        have hmem := hf.laws.refl_odd b hb0 (δ k) (hf.mem k) m hm
        have h1 := hf.proj_odd hmem
        rw [proj_sub_zsmul, hf.proj_delta] at h1
        have h2 : m • (proj F δ b - b) = 0 := by
          rw [smul_sub, sub_eq_zero]
          exact (sub_right_injective h1)
        rw [← Int.cast_smul_eq_zsmul K] at h2
        rcases smul_eq_zero.1 h2 with h3 | h3
        · rw [Int.cast_eq_zero.1 h3] at hm
          have : F (δ k) b = 0 := by
            have : (2 : K) * F (δ k) b = 0 := by simpa using hm
            simpa using this
          exact this
        · exact absurd ⟨Or.inl hb0, sub_eq_zero.1 h3⟩ hbS
      apply hab
      rw [← ha, form_proj]
      exact Finset.sum_eq_zero fun k _ => by rw [hall k, mul_zero]
    · exact hbS ⟨Or.inr hb1, hf.proj_odd hb1⟩

/-- The shape of an even root in the coordinates of a frame of the odd roots. -/
theorem IsFrame.even_shape (hf : IsFrame F E O δ) (hn : 0 < n) {b : V} (hb : b ∈ E) :
    (∃ k, b = (2 : ℤ) • δ k ∨ b = -((2 : ℤ) • δ k)) ∨
      ∃ k j, k ≠ j ∧ (b = δ k - δ j ∨ b = δ k + δ j ∨ b = -(δ k - δ j) ∨ b = -(δ k + δ j)) := by
  have hb' : b ∈ E ∪ O := Or.inl hb
  have hpb := hf.proj_eq hn hb'
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hf.laws.even 0 hb (by simp)
  obtain ⟨k, hk⟩ : ∃ k, F b (δ k) ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hb0
    rw [← hpb, proj]
    exact Finset.sum_eq_zero fun k _ => by rw [hc k, zero_div, zero_smul]
  obtain ⟨m, hm⟩ := hf.laws.int b hb (δ k) (Or.inr (hf.mem k))
  have hm0 : m ≠ 0 := by
    rintro rfl
    apply hk
    rw [hf.laws.symm]
    have : (2 : K) * F (δ k) b = 0 := by simpa using hm
    simpa using this
  have hz := hf.laws.refl_odd b hb (δ k) (hf.mem k) m hm
  obtain ⟨p, hp⟩ := hf.laws.odd_int (hf.mem k) hb'
  have hN := hf.norm_ne k
  have pair : ∀ z : V, δ k - m • b = z →
      (1 - (m : K) * p) * F (δ k) (δ k) = F z (δ k) := by
    intro z hz
    rw [← hz]
    simp only [map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply, zsmul_eq_mul, hp]
    ring
  have one_of : ∀ z : V, δ k - m • b = z → F z (δ k) = 0 → m = 1 ∨ m = -1 := by
    intro z hz hz0
    have h1 := pair z hz
    rw [hz0] at h1
    have h2 : (1 : K) - (m : K) * p = 0 := (mul_eq_zero.1 h1).resolve_right hN
    have h3 : m * p = 1 := by
      have : ((m * p : ℤ) : K) = 1 := by
        push_cast
        linear_combination -h2
      exact_mod_cast this
    exact Int.eq_one_or_neg_one_of_mul_eq_one h3
  obtain ⟨j, hj | hj⟩ := hf.cover _ hz
  · by_cases hjk : j = k
    · subst hjk
      exfalso
      apply hb0
      have h1 : (m : K) • b = 0 := by
        linear_combination (norm := module) (-1 : K) • hj
      exact (smul_eq_zero.1 h1).resolve_left (by exact_mod_cast hm0)
    · rcases one_of _ hj (hf.orth j k hjk) with rfl | rfl
      · exact Or.inr ⟨k, j, Ne.symm hjk, Or.inl (by
          linear_combination (norm := module) (-1 : K) • hj)⟩
      · exact Or.inr ⟨k, j, Ne.symm hjk, Or.inr (Or.inr (Or.inl (by
          linear_combination (norm := module) (1 : K) • hj)))⟩
  · by_cases hjk : j = k
    · subst hjk
      have h1 := pair _ hj
      rw [map_neg, LinearMap.neg_apply] at h1
      have h2 : (2 : K) - (m : K) * p = 0 := by
        have : ((2 : K) - (m : K) * p) * F (δ j) (δ j) = 0 := by linear_combination h1
        exact (mul_eq_zero.1 this).resolve_right hN
      have h3 : m * p = 2 := by
        have : ((m * p : ℤ) : K) = 2 := by
          push_cast
          linear_combination -h2
        exact_mod_cast this
      have h4 : m ∣ 2 := Dvd.intro p h3
      have h5 : m ≤ 2 := Int.le_of_dvd (by norm_num) h4
      have h6 : -2 ≤ m := by
        have := Int.le_of_dvd (by norm_num) ((neg_dvd).2 h4)
        omega
      have hd : δ j + δ j ∈ E := (hf.laws.odd _ (hf.mem j)).2
      interval_cases m
      · exfalso
        have hbe : b = -δ j := by
          linear_combination (norm := module) (2⁻¹ : K) • hj
        have h7 : (-2⁻¹ : K) • (δ j + δ j) ∈ E := by
          have e : (-2⁻¹ : K) • (δ j + δ j) = b := by
            rw [hbe]
            module
          rw [e]
          exact hb
        rcases hf.laws.mul _ hd _ h7 with h8 | h8 <;> norm_num at h8
      · exact Or.inl ⟨j, Or.inr (by linear_combination (norm := module) (1 : K) • hj)⟩
      · exact absurd rfl hm0
      · exact Or.inl ⟨j, Or.inl (by linear_combination (norm := module) (-1 : K) • hj)⟩
      · exfalso
        have hbe : b = δ j := by
          linear_combination (norm := module) (-2⁻¹ : K) • hj
        have h7 : (2⁻¹ : K) • (δ j + δ j) ∈ E := by
          have e : (2⁻¹ : K) • (δ j + δ j) = b := by
            rw [hbe]
            module
          rw [e]
          exact hb
        rcases hf.laws.mul _ hd _ h7 with h8 | h8 <;> norm_num at h8
    · have h0 : F (-δ j) (δ k) = 0 := by
        rw [map_neg, LinearMap.neg_apply, hf.orth j k hjk, neg_zero]
      rcases one_of _ hj h0 with rfl | rfl
      · exact Or.inr ⟨k, j, Ne.symm hjk, Or.inr (Or.inl (by
          linear_combination (norm := module) (-1 : K) • hj))⟩
      · exact Or.inr ⟨k, j, Ne.symm hjk, Or.inr (Or.inr (Or.inr (by
          linear_combination (norm := module) (1 : K) • hj)))⟩

omit [CharZero K] in
/-- If the difference of two vectors of the frame is an even root, so is their sum. -/
theorem IsFrame.add_mem_of_sub_mem (hf : IsFrame F E O δ) {k j : Fin n} (hkj : k ≠ j)
    (h : δ k - δ j ∈ E) : δ k + δ j ∈ E := by
  have := hf.laws.odd_refl_even (hf.mem j) h (p := -1) (by
    simp only [map_sub, LinearMap.sub_apply, hf.orth k j hkj]
    push_cast
    ring)
  have e : δ k - δ j - (2 * -1 : ℤ) • δ j = δ k + δ j := by module
  rwa [e] at this

omit [CharZero K] in
/-- If the sum of two vectors of the frame is an even root, so is their difference. -/
theorem IsFrame.sub_mem_of_add_mem (hf : IsFrame F E O δ) {k j : Fin n} (hkj : k ≠ j)
    (h : δ k + δ j ∈ E) : δ k - δ j ∈ E := by
  have := hf.laws.odd_refl_even (hf.mem j) h (p := 1) (by
    simp only [map_add, LinearMap.add_apply, hf.orth k j hkj]
    push_cast
    ring)
  have e : δ k + δ j - (2 * 1 : ℤ) • δ j = δ k - δ j := by module
  rwa [e] at this

omit [CharZero K] in
/-- The differences of two vectors of the frame, in the two orders, are even roots together. -/
theorem IsFrame.sub_mem_symm (hf : IsFrame F E O δ) {k j : Fin n} (h : δ k - δ j ∈ E) :
    δ j - δ k ∈ E := by
  have := hf.laws.neg_mem_even h
  rwa [neg_sub] at this

/-- Two vectors of the frame whose difference is an even root have the same length. -/
theorem IsFrame.norm_eq_of_sub_mem (hf : IsFrame F E O δ) {k j : Fin n} (hkj : k ≠ j)
    (h : δ k - δ j ∈ E) : F (δ k) (δ k) = F (δ j) (δ j) := by
  obtain ⟨m, hm⟩ := hf.laws.int _ h (δ k) (Or.inr (hf.mem k))
  have hz := hf.laws.refl_odd _ h (δ k) (hf.mem k) m hm
  simp only [map_sub, LinearMap.sub_apply, hf.orth k j hkj, hf.orth j k (Ne.symm hkj)] at hm
  have hNk := hf.norm_ne k
  have hNj := hf.norm_ne j
  have pj : F (δ k - m • (δ k - δ j)) (δ j) = m * F (δ j) (δ j) := by
    simp only [map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply, zsmul_eq_mul,
      hf.orth k j hkj]
    ring
  have pk : F (δ k - m • (δ k - δ j)) (δ k) = (1 - m) * F (δ k) (δ k) := by
    simp only [map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply, zsmul_eq_mul,
      hf.orth j k (Ne.symm hkj)]
    ring
  obtain ⟨i, hi⟩ := hf.cover _ hz
  by_cases hij : i = j
  · subst hij
    have h0 : F (δ k - m • (δ k - δ i)) (δ k) = 0 := by
      rcases hi with hi | hi <;> rw [hi] <;>
        simp [hf.orth i k (Ne.symm hkj)]
    rw [pk] at h0
    have h1 : (1 : K) - m = 0 := (mul_eq_zero.1 h0).resolve_right hNk
    linear_combination hm - (F (δ k) (δ k) + F (δ i) (δ i)) * h1
  · exfalso
    have h0 : F (δ k - m • (δ k - δ j)) (δ j) = 0 := by
      rcases hi with hi | hi <;> rw [hi] <;> simp [hf.orth i j hij]
    rw [pj] at h0
    have h1 : (m : K) = 0 := (mul_eq_zero.1 h0).resolve_right hNj
    rw [h1] at hm
    have : (2 : K) * F (δ k) (δ k) = 0 := by linear_combination hm
    simp [hNk] at this

/-- The relation that the difference is an even root is transitive on the frame. -/
theorem IsFrame.sub_mem_trans (hf : IsFrame F E O δ) {k l j : Fin n} (hkl : k ≠ l) (hlj : l ≠ j)
    (hkj : k ≠ j) (h1 : δ k - δ l ∈ E) (h2 : δ l - δ j ∈ E) : δ k - δ j ∈ E := by
  have hN := hf.norm_eq_of_sub_mem hkl h1
  have := hf.laws.refl_even _ h1 _ h2 (-1) (by
    simp only [map_sub, LinearMap.sub_apply, hf.orth k l hkl, hf.orth l k (Ne.symm hkl),
      hf.orth j k (Ne.symm hkj), hf.orth j l (Ne.symm hlj)]
    push_cast
    linear_combination hN)
  have e : δ l - δ j - (-1 : ℤ) • (δ k - δ l) = δ k - δ j := by module
  rwa [e] at this

/-- A root that is not orthogonal to two vectors of the frame: their difference is an even
root. -/
theorem IsFrame.sub_mem_of_form_ne_zero (hf : IsFrame F E O δ) (hn : 0 < n) {b : V}
    (hb : b ∈ E ∪ O) {l j : Fin n} (hlj : l ≠ j) (hl : F b (δ l) ≠ 0) (hj : F b (δ j) ≠ 0) :
    δ l - δ j ∈ E := by
  have one : ∀ (c : K) (i : Fin n), b = c • δ i → False := by
    intro c i hbi
    rw [hbi] at hl hj
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hl hj
    have h1 : i = l := by
      by_contra h
      exact hl (by rw [hf.orth i l h, mul_zero])
    have h2 : i = j := by
      by_contra h
      exact hj (by rw [hf.orth i j h, mul_zero])
    exact hlj (h1.symm.trans h2)
  rcases hb with hb | hb
  · rcases hf.even_shape hn hb with ⟨i, hi | hi⟩ | ⟨i, i', hii', hform⟩
    · exact (one 2 i (by rw [hi]; module)).elim
    · exact (one (-2) i (by rw [hi]; module)).elim
    · have key : ∀ j, j ≠ i → j ≠ i' → F b (δ j) = 0 := by
        intro j h1 h2
        rcases hform with rfl | rfl | rfl | rfl <;>
          simp [hf.orth i j (Ne.symm h1), hf.orth i' j (Ne.symm h2)]
      have hadj : δ i - δ i' ∈ E := by
        rcases hform with rfl | rfl | rfl | rfl
        · exact hb
        · exact hf.sub_mem_of_add_mem hii' hb
        · have := hf.laws.neg_mem_even hb
          rwa [neg_neg] at this
        · have := hf.laws.neg_mem_even hb
          rw [neg_neg] at this
          exact hf.sub_mem_of_add_mem hii' this
      have hl' : l = i ∨ l = i' := by
        by_contra h
        push Not at h
        exact hl (key l h.1 h.2)
      have hj' : j = i ∨ j = i' := by
        by_contra h
        push Not at h
        exact hj (key j h.1 h.2)
      rcases hl' with rfl | rfl <;> rcases hj' with rfl | rfl
      · exact absurd rfl hlj
      · exact hadj
      · exact hf.sub_mem_symm hadj
      · exact absurd rfl hlj
  · obtain ⟨i, hi | hi⟩ := hf.cover b hb
    · exact (one 1 i (by rw [hi, one_smul])).elim
    · exact (one (-1) i (by rw [hi]; module)).elim

/-- Any two vectors of a frame of the odd roots differ by an even root. -/
theorem IsFrame.sub_mem (hf : IsFrame F E O δ) {k j : Fin n} (hkj : k ≠ j) : δ k - δ j ∈ E := by
  have hn : 0 < n := k.pos
  let A : Set (Fin n) := {j | j = k ∨ δ k - δ j ∈ E}
  have hS := hf.laws.irr {b | b ∈ E ∪ O ∧ ∀ j, j ∉ A → F b (δ j) = 0} (fun b hb => hb.1)
    ⟨δ k, Or.inr (hf.mem k), fun j hj => hf.orth k j fun h => hj (Or.inl h.symm)⟩ ?_
  · have hj : δ j ∈ {b | b ∈ E ∪ O ∧ ∀ j, j ∉ A → F b (δ j) = 0} := by
      rw [hS]
      exact Or.inr (hf.mem j)
    by_contra hc
    exact hf.norm_ne j (hj.2 j fun h => h.elim (fun h => hkj h.symm) hc)
  · rintro a ⟨ha, ha'⟩ b hb hbS
    have hbS' : ∃ j, j ∉ A ∧ F b (δ j) ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hbS ⟨hb, hc⟩
    obtain ⟨j, hjA, hj⟩ := hbS'
    rw [← hf.proj_eq hn ha, form_proj]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : l ∈ A
    · have hlb : F (δ l) b = 0 := by
        by_contra hlb
        rw [hf.laws.symm] at hlb
        have hlj : l ≠ j := fun h => hjA (h ▸ hl)
        have hadj := hf.sub_mem_of_form_ne_zero hn hb hlj hlb hj
        apply hjA
        rcases hl with rfl | hl
        · exact Or.inr hadj
        · by_cases hlk : k = l
          · exact Or.inr (hlk ▸ hadj)
          · by_cases hkj' : k = j
            · exact Or.inl hkj'.symm
            · exact Or.inr (hf.sub_mem_trans hlk hlj hkj' hl hadj)
      rw [hlb, mul_zero]
    · rw [ha' l hl, zero_div, zero_mul]

/-- All the vectors of a frame of the odd roots have the same length. -/
theorem IsFrame.norm_eq (hf : IsFrame F E O δ) (k j : Fin n) :
    F (δ k) (δ k) = F (δ j) (δ j) := by
  by_cases hkj : k = j
  · rw [hkj]
  · exact hf.norm_eq_of_sub_mem hkj (hf.sub_mem hkj)

/-- The even roots are the vectors `±δ j ± δ l` and `±2 δ j` of a frame of the odd roots. -/
theorem IsFrame.mem_even_iff (hf : IsFrame F E O δ) (hn : 0 < n) (v : V) :
    v ∈ E ↔ (∃ j l, ∃ s t : K, j ≠ l ∧ IsSign s ∧ IsSign t ∧ v = s • δ j + t • δ l) ∨
      ∃ j, ∃ s : K, IsSign s ∧ v = (2 * s) • δ j := by
  constructor
  · intro hv
    rcases hf.even_shape hn hv with ⟨k, hk | hk⟩ | ⟨k, j, hkj, hform⟩
    · exact Or.inr ⟨k, 1, Or.inl rfl, by rw [hk]; module⟩
    · exact Or.inr ⟨k, -1, Or.inr rfl, by rw [hk]; module⟩
    · rcases hform with h | h | h | h
      · exact Or.inl ⟨k, j, 1, -1, hkj, Or.inl rfl, Or.inr rfl, by rw [h]; module⟩
      · exact Or.inl ⟨k, j, 1, 1, hkj, Or.inl rfl, Or.inl rfl, by rw [h]; module⟩
      · exact Or.inl ⟨k, j, -1, 1, hkj, Or.inr rfl, Or.inl rfl, by rw [h]; module⟩
      · exact Or.inl ⟨k, j, -1, -1, hkj, Or.inr rfl, Or.inr rfl, by rw [h]; module⟩
  · rintro (⟨j, l, s, t, hjl, hs, ht, rfl⟩ | ⟨j, s, hs, rfl⟩)
    · have h1 := hf.sub_mem hjl
      have h2 := hf.add_mem_of_sub_mem hjl h1
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
      · simpa using h2
      · simpa [sub_eq_add_neg] using h1
      · have := hf.sub_mem_symm h1
        have e : (-1 : K) • δ j + (1 : K) • δ l = δ l - δ j := by module
        rw [e]
        exact this
      · have := hf.laws.neg_mem_even h2
        have e : (-1 : K) • δ j + (-1 : K) • δ l = -(δ j + δ l) := by module
        rw [e]
        exact this
    · have h1 := (hf.laws.odd _ (hf.mem j)).2
      rcases hs with rfl | rfl
      · have e : ((2 : K) * 1) • δ j = δ j + δ j := by module
        rw [e]
        exact h1
      · have e : ((2 : K) * -1) • δ j = -(δ j + δ j) := by module
        rw [e]
        exact hf.laws.neg_mem_even h1

end NoIsotropic

namespace SuperRootDatum

variable {K : Type*} [Field K] [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]

/-- A root datum without isotropic odd roots satisfies the laws used in this file. -/
theorem laws_of_forall_form_self_ne_zero (D : SuperRootDatum K V)
    (hni : ∀ a ∈ D.odd, D.form a a ≠ 0) : NoIsotropic.Laws D.form D.even D.odd where
  symm := D.form_symm
  finite := D.finite_even.union D.finite_odd
  int := by
    intro e he b hb
    rcases hb with hb | hb
    · by_cases h1 : b = e
      · exact ⟨2, by rw [h1]; push_cast; ring⟩
      · by_cases h2 : b = -e
        · exact ⟨-2, by rw [h2, map_neg, LinearMap.neg_apply]; push_cast; ring⟩
        · obtain ⟨p, q, -, h⟩ := D.string_even e he b hb h1 h2
          exact ⟨q - p, by push_cast; exact h⟩
    · obtain ⟨p, q, -, h⟩ := D.string_odd e he b hb
      exact ⟨q - p, by push_cast; exact h⟩
  refl_even := by
    intro e he b hb m hm
    have hee := D.form_self_ne_zero e he
    by_cases h1 : b = e
    · have hm2 : m = 2 := by
        rw [h1] at hm
        have : ((m : K) - 2) * D.form e e = 0 := by linear_combination -hm
        have := (mul_eq_zero.1 this).resolve_right hee
        exact_mod_cast sub_eq_zero.1 this
      have e' : b - m • e = -e := by
        rw [h1, hm2]
        module
      rw [e']
      exact D.neg_mem_even e he
    · by_cases h2 : b = -e
      · have hm2 : m = -2 := by
          rw [h2, map_neg, LinearMap.neg_apply] at hm
          have : ((m : K) + 2) * D.form e e = 0 := by linear_combination -hm
          have := (mul_eq_zero.1 this).resolve_right hee
          exact_mod_cast eq_neg_of_add_eq_zero_left this
        have e' : b - m • e = e := by
          rw [h2, hm2]
          module
        rw [e']
        exact he
      · obtain ⟨p, q, hstr, h⟩ := D.string_even e he b hb h1 h2
        have hm' : m = q - p := by
          have : ((m : K) - (q - p)) * D.form e e = 0 := by linear_combination h - hm
          have := (mul_eq_zero.1 this).resolve_right hee
          exact_mod_cast sub_eq_zero.1 this
        have e' : b - m • e = b + ((p : ℤ) - q) • e := by
          rw [hm']
          module
        rw [e']
        exact (hstr _).2 ⟨by omega, by omega⟩
  refl_odd := by
    intro e he b hb m hm
    have hee := D.form_self_ne_zero e he
    obtain ⟨p, q, hstr, h⟩ := D.string_odd e he b hb
    have hm' : m = q - p := by
      have : ((m : K) - (q - p)) * D.form e e = 0 := by linear_combination h - hm
      have := (mul_eq_zero.1 this).resolve_right hee
      exact_mod_cast sub_eq_zero.1 this
    have e' : b - m • e = b + ((p : ℤ) - q) • e := by
      rw [hm']
      module
    rw [e']
    exact (hstr _).2 ⟨by omega, by omega⟩
  mul := D.smul_mem_even
  even := D.form_self_ne_zero
  odd := fun c hc => ⟨hni c hc, by
    have := D.two_smul_mem_even c hc (hni c hc)
    rwa [two_smul] at this⟩
  irr := by
    intro S hS hSne horth
    obtain ⟨a, ha⟩ := hSne
    refine Set.Subset.antisymm hS fun b hb => ?_
    exact D.mem_of_orthogonal S (fun a ha _ b hb hbR => horth a ha b hbR hb) a ha (hS ha) b hb

/-- **Root data without isotropic odd roots.**  A root datum that has odd roots, all of non-zero
length, is of type `osp(1 | 2n)` for some `n ≥ 1`: the odd roots are the `±δ j` for an
orthogonal frame `δ` of one length, and the even roots are the `±δ j ± δ l` and the `±2 δ j`. -/
theorem exists_isTypeB_zero (D : SuperRootDatum K V) (hodd : D.odd.Nonempty)
    (hni : ∀ a ∈ D.odd, D.form a a ≠ 0) : ∃ n ε δ c, 0 < n ∧ D.IsTypeB 0 n ε δ c := by
  have hL := D.laws_of_forall_form_self_ne_zero hni
  obtain ⟨z, hz⟩ := hodd
  obtain ⟨n, δ, k₀, -, hmem, horth, hcover⟩ := hL.exists_frame hz
  have hf : NoIsotropic.IsFrame D.form D.even D.odd δ := ⟨hL, hmem, horth, hcover⟩
  refine ⟨n, Fin.elim0, δ, -D.form (δ k₀) (δ k₀), k₀.pos, ?_⟩
  refine ⟨neg_ne_zero.2 (hf.norm_ne _), fun i => i.elim0, ?_, fun i => i.elim0, ?_, ?_⟩
  · intro j l
    rw [neg_neg, hf.apply_eq, hf.norm_eq j k₀]
  · intro v
    rw [hf.mem_even_iff k₀.pos]
    constructor
    · exact fun hv => Or.inr (Or.inr hv)
    · rintro (⟨i, -⟩ | ⟨i, -⟩ | hv)
      · exact i.elim0
      · exact i.elim0
      · exact hv
  · intro v
    constructor
    · intro hv
      obtain ⟨k, hk | hk⟩ := hcover v hv
      · exact Or.inl ⟨k, 1, Or.inl rfl, by rw [hk, one_smul]⟩
      · exact Or.inl ⟨k, -1, Or.inr rfl, by rw [hk]; module⟩
    · rintro (⟨j, s, hs, rfl⟩ | ⟨i, -⟩)
      · rcases hs with rfl | rfl
        · simpa using hf.mem j
        · simpa using hL.neg_mem_odd (hf.mem j)
      · exact i.elim0

end SuperRootDatum

end LieSuperalgebraB
