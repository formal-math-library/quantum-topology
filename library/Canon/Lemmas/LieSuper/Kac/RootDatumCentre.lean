/-
The root data whose odd roots all have length zero and are not spanned by the even roots.
-/
import Canon.Lemmas.LieSuper.Kac.IsotropicGrid
import Canon.Lemmas.LieSuper.Kac.RootDatumBasic
import Canon.Lemmas.LieSuper.Kac.RootDatumIsotropic

/-!
# Root data with an odd root outside the span of the even roots

Let all odd roots of a root datum have length zero, and let some odd root `a` lie outside the
span of the even roots.  The odd roots congruent to `a` modulo this span form an isotropic
system, every odd root or its opposite is one of them, and every even root is the difference of
two of them.  The two shapes of an isotropic system give the two root data of this kind: the
grid gives `sl(a + 1 | b + 1)` with `a ≠ b`, and the frame gives `osp(2 | 2n)`.

## Main definitions and statements

* `LieSuperalgebraB.SuperRootDatum.oddCoset`: the odd roots congruent to a given one modulo the
  span of the even roots.
* `LieSuperalgebraB.SuperRootDatum.isIsotropicSystem_oddCoset`: they form an isotropic system.
* `LieSuperalgebraB.SuperRootDatum.exists_isTypeA_or_isTypeD_one`: the root datum is of type
  `sl(a + 1 | b + 1)` with `a ≠ b`, or of type `osp(2 | 2n)`.
-/

namespace LieSuperalgebraB

namespace SuperRootDatum

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
  (D : SuperRootDatum K V) {a b g x y : V}

/-- The odd roots congruent to `a` modulo the span of the even roots. -/
def oddCoset (a : V) : Set V :=
  {b | b ∈ D.odd ∧ b - a ∈ Submodule.span K D.even}

/-- An odd root lies in its own coset. -/
theorem self_mem_oddCoset (ha : a ∈ D.odd) : a ∈ D.oddCoset a :=
  ⟨ha, by rw [sub_self]; exact Submodule.zero_mem _⟩

/-- The sum of two members of the coset of `a` is congruent to `2 a` modulo the span of the even
roots; it does not lie in this span when `a` does not. -/
theorem add_notMem_span_of_mem_oddCoset [CharZero K] (hz : a ∉ Submodule.span K D.even)
    (hx : x ∈ D.oddCoset a) (hy : y ∈ D.oddCoset a) : x + y ∉ Submodule.span K D.even := by
  intro hxy
  apply hz
  have h1 : (2 : K) • a ∈ Submodule.span K D.even := by
    have := Submodule.sub_mem _ hxy (Submodule.add_mem _ hx.2 hy.2)
    have e : x + y - (x - a + (y - a)) = (2 : K) • a := by rw [two_smul]; abel
    rwa [e] at this
  have := Submodule.smul_mem _ (2 : K)⁻¹ h1
  rwa [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at this

/-- The opposite of a member of the coset of `a` is not in the coset, if `a` is not in the span
of the even roots. -/
theorem neg_notMem_oddCoset [CharZero K] (hz : a ∉ Submodule.span K D.even)
    (hx : x ∈ D.oddCoset a) : -x ∉ D.oddCoset a := by
  intro hx'
  apply D.add_notMem_span_of_mem_oddCoset hz hx hx'
  rw [add_neg_cancel]
  exact Submodule.zero_mem _

/-- Two members of the coset of `a` that are not orthogonal differ by an even root. -/
theorem sub_mem_even_of_mem_oddCoset [CharZero K] (h : ∀ c ∈ D.odd, D.form c c = 0)
    (hz : a ∉ Submodule.span K D.even) (hx : x ∈ D.oddCoset a) (hy : y ∈ D.oddCoset a)
    (hxy : D.form x y ≠ 0) : x - y ∈ D.even := by
  have hyx : D.form y x ≠ 0 := by rwa [D.form_symm]
  rcases D.isotropic_odd y hy.1 (h y hy.1) x hx.1 hyx with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact absurd (Submodule.subset_span h1) (D.add_notMem_span_of_mem_oddCoset hz hx hy)
  · exact h1

/-- Every odd root or its opposite lies in the coset of a given odd root, when all odd roots
have length zero. -/
theorem mem_oddCoset_or_neg_mem (h : ∀ c ∈ D.odd, D.form c c = 0) (ha : a ∈ D.odd)
    (hb : b ∈ D.odd) : b ∈ D.oddCoset a ∨ -b ∈ D.oddCoset a := by
  refine (D.odd_subset_and_exists_form_ne_zero h
    (O := {b | b ∈ D.oddCoset a ∨ -b ∈ D.oddCoset a}) ha (Or.inl (D.self_mem_oddCoset ha))
    ?_).1 hb
  intro b hbO hb b' hb' hbb'
  have hsp : ∀ v ∈ D.even, v ∈ Submodule.span K D.even := fun v hv => Submodule.subset_span hv
  rcases D.sub_mem_even_or_add_mem_even hb (h b hb) hb' (h b' hb') hbb' with ⟨h1, -⟩ | ⟨h1, -⟩
  · rcases hbO with hbO | hbO
    · left
      refine ⟨hb', ?_⟩
      have := Submodule.add_mem _ (hsp _ h1) hbO.2
      have e : b' - b + (b - a) = b' - a := by abel
      rwa [e] at this
    · right
      refine ⟨D.neg_mem_odd b' hb', ?_⟩
      have := Submodule.sub_mem _ hbO.2 (hsp _ h1)
      have e : -b - a - (b' - b) = -b' - a := by abel
      rwa [e] at this
  · rcases hbO with hbO | hbO
    · right
      refine ⟨D.neg_mem_odd b' hb', ?_⟩
      have := Submodule.sub_mem _ hbO.2 (hsp _ h1)
      have e : b - a - (b' + b) = -b' - a := by abel
      rwa [e] at this
    · left
      refine ⟨hb', ?_⟩
      have := Submodule.add_mem _ (hsp _ h1) hbO.2
      have e : b' + b + (-b - a) = b' - a := by abel
      rwa [e] at this

/-- Every even root is the difference of two members of the coset of `a` that are not
orthogonal, when all odd roots have length zero. -/
theorem exists_oddCoset_sub_eq_of_mem_even (h : ∀ c ∈ D.odd, D.form c c = 0) (ha : a ∈ D.odd)
    (hg : g ∈ D.even) :
    ∃ x ∈ D.oddCoset a, ∃ y ∈ D.oddCoset a, D.form x y ≠ 0 ∧ g = x - y := by
  obtain ⟨b, hb, b', hb', hbb', rfl⟩ := D.exists_odd_sub_eq_of_mem_even h ⟨a, ha⟩ hg
  have hsp : b' - b ∈ Submodule.span K D.even := Submodule.subset_span hg
  rcases D.mem_oddCoset_or_neg_mem h ha hb with hbO | hbO
  · refine ⟨b', ⟨hb', ?_⟩, b, hbO, by rwa [D.form_symm], rfl⟩
    have := Submodule.add_mem _ hsp hbO.2
    have e : b' - b + (b - a) = b' - a := by abel
    rwa [e] at this
  · refine ⟨-b, hbO, -b', ⟨D.neg_mem_odd b' hb', ?_⟩, ?_, by abel⟩
    · have := Submodule.sub_mem _ hbO.2 hsp
      have e : -b - a - (b' - b) = -b' - a := by abel
      rwa [e] at this
    · simpa using hbb'

/-- The odd roots congruent to an odd root `a` modulo the span of the even roots form an isotropic
system, when all odd roots have length zero and `a` is not in the span of the even roots. -/
theorem isIsotropicSystem_oddCoset [CharZero K] (h : ∀ c ∈ D.odd, D.form c c = 0)
    (ha : a ∈ D.odd) (hz : a ∉ Submodule.span K D.even) :
    IsIsotropicSystem D.form (D.oddCoset a) where
  finite := D.finite_odd.subset fun _ hb => hb.1
  symm := D.form_symm
  isotropic := fun x hx => h x hx.1
  rule := by
    intro x hx y hy u hu hxy
    have he := D.sub_mem_even_of_mem_oddCoset h hz hx hy hxy
    have hsp : x - y ∈ Submodule.span K D.even := Submodule.subset_span he
    have hee : D.form (x - y) (x - y) = -2 * D.form x y := by
      simp only [map_sub, LinearMap.sub_apply, h x hx.1, h y hy.1, D.form_symm y x]
      ring
    have hue : D.form u (x - y) = D.form u x - D.form u y := by rw [map_sub]
    obtain ⟨n, hn, hmem⟩ := D.exists_int_odd he hu.1
    rcases D.two_mul_form_eq_of_forall_isotropic h hu.1 he with h0 | h0 | h0
    · left
      rw [hue] at h0
      exact (sub_eq_zero.1 h0).symm
    · right; left
      have hn1 : n = 1 := D.int_eq_of_mul_form_eq he (by rw [← hn, h0]; simp)
      subst hn1
      rw [one_zsmul] at hmem
      refine ⟨?_, hmem, ?_⟩
      · rw [hue, hee] at h0
        linear_combination (-1 / 2 : K) * h0
      · have := Submodule.sub_mem _ hu.2 hsp
        have e : u - a - (x - y) = u - (x - y) - a := by abel
        rwa [e] at this
    · right; right
      have hn1 : n = -1 := D.int_eq_of_mul_form_eq he (by rw [← hn, h0]; simp)
      subst hn1
      rw [neg_one_zsmul, sub_neg_eq_add] at hmem
      refine ⟨?_, hmem, ?_⟩
      · rw [hue, hee] at h0
        linear_combination (-1 / 2 : K) * h0
      · have := Submodule.add_mem _ hu.2 hsp
        have e : u - a + (x - y) = u + (x - y) - a := by abel
        rwa [e] at this
  connected := by
    rintro S ⟨x₀, hx₀, hx₀S⟩ hclosed x hx
    have key := (D.odd_subset_and_exists_form_ne_zero h
      (O := {b | (b ∈ D.oddCoset a ∧ b ∈ S) ∨ (-b ∈ D.oddCoset a ∧ -b ∈ S)}) hx₀.1
      (Or.inl ⟨hx₀, hx₀S⟩) ?_).1 hx.1
    · rcases key with h1 | h1
      · exact h1.2
      · exact absurd h1.1 (D.neg_notMem_oddCoset hz hx)
    · intro b hbO hb b' hb' hbb'
      rcases D.mem_oddCoset_or_neg_mem h ha hb' with hb'X | hb'X
      · left
        refine ⟨hb'X, ?_⟩
        rcases hbO with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hclosed b h1 h2 b' hb'X hbb'
        · exact hclosed (-b) h1 h2 b' hb'X (by simpa using hbb')
      · right
        refine ⟨hb'X, ?_⟩
        rcases hbO with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hclosed b h1 h2 (-b') hb'X (by simpa using hbb')
        · exact hclosed (-b) h1 h2 (-b') hb'X (by simpa using hbb')

/-- If the coset of `a` consists of the vectors `ε ± δ j` of an orthogonal frame, the root datum
is that of `osp(2 | 2n)`. -/
theorem isTypeD_one_of_frame [CharZero K] (h : ∀ c ∈ D.odd, D.form c c = 0) (ha : a ∈ D.odd)
    (hz : a ∉ Submodule.span K D.even) {n : ℕ} {ε : V} {δ : Fin n → V} {c : K} (hc : c ≠ 0)
    (hεε : D.form ε ε = c) (hεδ : ∀ j, D.form ε (δ j) = 0)
    (hδδ : ∀ j l, D.form (δ j) (δ l) = if j = l then -c else 0)
    (hX : ∀ v, v ∈ D.oddCoset a ↔ ∃ j, v = ε + δ j ∨ v = ε - δ j) :
    D.IsTypeD 1 n (fun _ => ε) δ c := by
  have hδε : ∀ j, D.form (δ j) ε = 0 := fun j => by rw [D.form_symm, hεδ]
  have hneg : ∀ {t : K}, IsSign t → IsSign (-t) := by
    rintro t (rfl | rfl)
    · exact Or.inr rfl
    · exact Or.inl (neg_neg 1)
  have hXs : ∀ v, v ∈ D.oddCoset a ↔ ∃ j, ∃ t : K, IsSign t ∧ v = ε + t • δ j := by
    intro v
    rw [hX]
    constructor
    · rintro ⟨j, rfl | rfl⟩
      · exact ⟨j, 1, Or.inl rfl, by rw [one_smul]⟩
      · exact ⟨j, -1, Or.inr rfl, by rw [neg_one_smul, sub_eq_add_neg]⟩
    · rintro ⟨j, t, rfl | rfl, rfl⟩
      · exact ⟨j, Or.inl (by rw [one_smul])⟩
      · exact ⟨j, Or.inr (by rw [neg_one_smul, sub_eq_add_neg])⟩
  have hpair : ∀ (j l : Fin n) (s t : K), D.form (ε + s • δ j) (ε + t • δ l) =
      c + s * t * (if j = l then -c else 0) := by
    intro j l s t
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hεε,
      hεδ, hδε, hδδ]
    ring
  refine ⟨hc, fun i k => by rw [if_pos (Subsingleton.elim i k)]; exact hεε, hδδ,
    fun _ j => hεδ j, ?_, ?_⟩
  · intro v
    constructor
    · intro hv
      obtain ⟨x, hx, y, hy, hxy, rfl⟩ := D.exists_oddCoset_sub_eq_of_mem_even h ha hv
      obtain ⟨j, s, hs, rfl⟩ := (hXs x).1 hx
      obtain ⟨l, t, ht, rfl⟩ := (hXs y).1 hy
      by_cases hjl : j = l
      · subst hjl
        right; right
        refine ⟨j, s, hs, ?_⟩
        rw [hpair, if_pos rfl] at hxy
        have hts : t = -s := by
          rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
          · exact absurd (by ring) hxy
          · rfl
          · exact (neg_neg 1).symm
          · exact absurd (by ring) hxy
        subst hts
        rw [neg_smul, two_mul, add_smul]; abel
      · right; left
        exact ⟨j, l, s, -t, hjl, hs, hneg ht, by rw [neg_smul]; abel⟩
    · rintro (⟨i, k, s, t, hik, -⟩ | ⟨j, l, s, t, hjl, hs, ht, rfl⟩ | ⟨j, s, hs, rfl⟩)
      · exact absurd (Subsingleton.elim i k) hik
      · have hx : ε + s • δ j ∈ D.oddCoset a := (hXs _).2 ⟨j, s, hs, rfl⟩
        have hy : ε + (-t) • δ l ∈ D.oddCoset a := (hXs _).2 ⟨l, -t, hneg ht, rfl⟩
        have := D.sub_mem_even_of_mem_oddCoset h hz hx hy
          (by rw [hpair, if_neg hjl, mul_zero, add_zero]; exact hc)
        have e : ε + s • δ j - (ε + (-t) • δ l) = s • δ j + t • δ l := by
          rw [neg_smul]; abel
        rwa [e] at this
      · have hx : ε + s • δ j ∈ D.oddCoset a := (hXs _).2 ⟨j, s, hs, rfl⟩
        have hy : ε + (-s) • δ j ∈ D.oddCoset a := (hXs _).2 ⟨j, -s, hneg hs, rfl⟩
        have hss : s * s = 1 := by rcases hs with rfl | rfl <;> ring
        have := D.sub_mem_even_of_mem_oddCoset h hz hx hy (by
          rw [hpair, if_pos rfl]
          have e : c + s * -s * -c = 2 * c := by linear_combination c * hss
          rw [e]
          exact mul_ne_zero two_ne_zero hc)
        have e : ε + s • δ j - (ε + (-s) • δ j) = (2 * s) • δ j := by
          rw [neg_smul, two_mul, add_smul]; abel
        rwa [e] at this
  · intro v
    constructor
    · intro hv
      rcases D.mem_oddCoset_or_neg_mem h ha hv with hvX | hvX
      · obtain ⟨j, t, ht, rfl⟩ := (hXs v).1 hvX
        exact ⟨0, j, 1, t, Or.inl rfl, ht, by rw [one_smul]⟩
      · obtain ⟨j, t, ht, hv'⟩ := (hXs (-v)).1 hvX
        refine ⟨0, j, -1, -t, Or.inr rfl, hneg ht, ?_⟩
        rw [← neg_neg v, hv', neg_one_smul, neg_smul]; abel
    · rintro ⟨i, j, s, t, rfl | rfl, ht, rfl⟩
      · have : ε + t • δ j ∈ D.oddCoset a := (hXs _).2 ⟨j, t, ht, rfl⟩
        simpa using this.1
      · have : ε + (-t) • δ j ∈ D.oddCoset a := (hXs _).2 ⟨j, -t, hneg ht, rfl⟩
        have e : (-1 : K) • ε + t • δ j = -(ε + (-t) • δ j) := by
          rw [neg_one_smul, neg_smul]; abel
        rw [e]
        exact D.neg_mem_odd _ this.1

/-- If the coset of `a` is a grid `γ i k` with `(γ i k, γ j l) = s ([i = j] - [k = l])`, the root
datum is that of `sl(M + 1 | N + 1)`, with `ε i = γ i 0` and `δ k = γ 0 0 - γ 0 k`. -/
theorem isTypeA_of_grid [CharZero K] (h : ∀ c ∈ D.odd, D.form c c = 0) (ha : a ∈ D.odd)
    (hz : a ∉ Submodule.span K D.even) {M N : ℕ} {γ : Fin (M + 1) → Fin (N + 1) → V} {s : K}
    (hs : s ≠ 0) (hγ : ∀ i j k l, γ i k + γ j l = γ i l + γ j k)
    (hB : ∀ i j k l, D.form (γ i k) (γ j l) =
      s * ((if i = j then 1 else 0) - (if k = l then 1 else 0)))
    (hX : ∀ v, v ∈ D.oddCoset a ↔ ∃ i k, v = γ i k) :
    D.IsTypeA M N (fun i => γ i 0) (fun k => γ 0 0 - γ 0 k) s := by
  have hεδ : ∀ i k, γ i 0 - (γ 0 0 - γ 0 k) = γ i k := by
    intro i k
    have e : γ i 0 - (γ 0 0 - γ 0 k) = γ i 0 + γ 0 k - γ 0 0 := by abel
    rw [e, ← hγ i 0 k 0]; abel
  have hmem : ∀ i k, γ i k ∈ D.oddCoset a := fun i k => (hX _).2 ⟨i, k, rfl⟩
  refine ⟨hs, fun i j k l => by simp only [hεδ]; exact hB i k j l, ?_, ?_⟩
  · intro v
    constructor
    · intro hv
      obtain ⟨x, hx, y, hy, hxy, rfl⟩ := D.exists_oddCoset_sub_eq_of_mem_even h ha hv
      obtain ⟨i, j, rfl⟩ := (hX x).1 hx
      obtain ⟨k, l, rfl⟩ := (hX y).1 hy
      rw [hB i k j l] at hxy
      by_cases hik : i = k <;> by_cases hjl : j = l
      · subst hik; subst hjl
        simp at hxy
      · subst hik
        right
        refine ⟨l, j, Ne.symm hjl, ?_⟩
        have e : γ 0 0 - γ 0 l - (γ 0 0 - γ 0 j) = γ 0 j - γ 0 l := by abel
        rw [e, sub_eq_sub_iff_add_eq_add]
        exact (hγ i 0 j l).trans (add_comm _ _)
      · subst hjl
        left
        refine ⟨i, k, hik, ?_⟩
        rw [sub_eq_sub_iff_add_eq_add]
        exact hγ i k j 0
      · simp [hik, hjl] at hxy
    · rintro (⟨i, k, hik, rfl⟩ | ⟨j, l, hjl, rfl⟩)
      · exact D.sub_mem_even_of_mem_oddCoset h hz (hmem i 0) (hmem k 0)
          (by rw [hB i k 0 0]; simp [hik, hs])
      · have := D.sub_mem_even_of_mem_oddCoset h hz (hmem 0 l) (hmem 0 j)
          (by rw [hB 0 0 l j]; simp [Ne.symm hjl, hs])
        have e : γ 0 0 - γ 0 j - (γ 0 0 - γ 0 l) = γ 0 l - γ 0 j := by abel
        rwa [e]
  · intro v
    constructor
    · intro hv
      rcases D.mem_oddCoset_or_neg_mem h ha hv with hvX | hvX
      · obtain ⟨i, j, rfl⟩ := (hX v).1 hvX
        exact ⟨i, j, Or.inl (hεδ i j).symm⟩
      · obtain ⟨i, j, hv'⟩ := (hX (-v)).1 hvX
        refine ⟨i, j, Or.inr ?_⟩
        rw [← neg_sub, hεδ i j, ← hv', neg_neg]
    · rintro ⟨i, j, rfl | rfl⟩
      · simp only [hεδ]
        exact (hmem i j).1
      · rw [← neg_sub]
        simp only [hεδ]
        exact D.neg_mem_odd _ (hmem i j).1

/-- A grid with as many rows as columns cannot be the coset of an odd root outside the span of
the even roots: the sum of its members would be orthogonal to all roots. -/
theorem ne_of_grid [CharZero K] (h : ∀ c ∈ D.odd, D.form c c = 0) (ha : a ∈ D.odd)
    (hz : a ∉ Submodule.span K D.even) {M N : ℕ} {γ : Fin (M + 1) → Fin (N + 1) → V} {s : K}
    (hB : ∀ i j k l, D.form (γ i k) (γ j l) =
      s * ((if i = j then 1 else 0) - (if k = l then 1 else 0)))
    (hX : ∀ v, v ∈ D.oddCoset a ↔ ∃ i k, v = γ i k) : M ≠ N := by
  rintro rfl
  have hw : ∀ j l, D.form (∑ i, ∑ k, γ i k) (γ j l) = 0 := by
    intro j l
    simp only [map_sum, LinearMap.sum_apply, hB, mul_sub, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, nsmul_eq_mul]
    simp
  have hwX : ∀ x ∈ D.oddCoset a, D.form (∑ i, ∑ k, γ i k) x = 0 := by
    intro x hx
    obtain ⟨j, l, rfl⟩ := (hX x).1 hx
    exact hw j l
  have hw0 : ∑ i, ∑ k, γ i k = 0 := by
    apply D.eq_zero_of_forall_form
    rintro b (hb | hb)
    · obtain ⟨x, hx, y, hy, -, rfl⟩ := D.exists_oddCoset_sub_eq_of_mem_even h ha hb
      rw [map_sub, hwX x hx, hwX y hy, sub_zero]
    · rcases D.mem_oddCoset_or_neg_mem h ha hb with hbX | hbX
      · exact hwX b hbX
      · have := hwX (-b) hbX
        rwa [map_neg, neg_eq_zero] at this
  have hsum : ∑ i : Fin (M + 1), ∑ k : Fin (M + 1), (γ i k - a) ∈ Submodule.span K D.even :=
    Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ => ((hX _).2 ⟨i, k, rfl⟩).2
  have e : ∑ i : Fin (M + 1), ∑ k : Fin (M + 1), (γ i k - a) =
      -((((M + 1) * (M + 1) : ℕ) : K) • a) := by
    simp only [Finset.sum_sub_distrib, hw0, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      zero_sub, smul_smul, Nat.cast_smul_eq_nsmul]
  rw [e] at hsum
  have h1 := Submodule.smul_mem _ ((((M + 1) * (M + 1) : ℕ) : K)⁻¹) (Submodule.neg_mem _ hsum)
  rw [neg_neg, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.mul_ne_zero
    (Nat.succ_ne_zero M) (Nat.succ_ne_zero M))), one_smul] at h1
  exact hz h1

/-- **Root data with an odd root outside the span of the even roots.**  A root datum all of
whose odd roots have length zero, with an odd root outside the span of the even roots, is that
of `sl(a + 1 | b + 1)` with `a ≠ b` or that of `osp(2 | 2n)`. -/
theorem exists_isTypeA_or_isTypeD_one [CharZero K] (h : ∀ a ∈ D.odd, D.form a a = 0)
    (hz : ∃ a ∈ D.odd, a ∉ Submodule.span K D.even) :
    (∃ a b ε δ c, a ≠ b ∧ D.IsTypeA a b ε δ c) ∨ ∃ n ε δ c, 0 < n ∧ D.IsTypeD 1 n ε δ c := by
  obtain ⟨a, ha, hz⟩ := hz
  have hX := D.isIsotropicSystem_oddCoset h ha hz
  by_cases hlong : ∃ x ∈ D.oddCoset a, ∃ y ∈ D.oddCoset a, ∃ z ∈ D.oddCoset a,
      D.form y z ≠ 0 ∧ D.form x y = 2 * D.form y z ∧ D.form x z = D.form y z
  · obtain ⟨x, hx, y, hy, z, hz', hyz, hxy, hxz⟩ := hlong
    obtain ⟨n, ε, δ, c, hc, hn, hεε, hεδ, hδδ, hmem⟩ := hX.exists_frame hx hy hz' hyz hxy hxz
    exact Or.inr ⟨n, fun _ => ε, δ, c, by omega,
      D.isTypeD_one_of_frame h ha hz hc hεε hεδ hδδ hmem⟩
  · have htri : ∀ x ∈ D.oddCoset a, ∀ y ∈ D.oddCoset a, ∀ z ∈ D.oddCoset a, D.form x y ≠ 0 →
        D.form y z ≠ 0 → D.form x z ≠ 0 → D.form x y = D.form y z := by
      intro x hx y hy z hz' hxy hyz hxz
      rcases hX.triangle hx hy hz' hxy hyz hxz with h1 | h1 | h1 | h1
      · exact h1.1
      · exact absurd ⟨x, hx, y, hy, z, hz', hyz, h1.1, h1.2⟩ hlong
      · refine absurd ⟨z, hz', y, hy, x, hx, by rwa [D.form_symm], ?_, ?_⟩ hlong
        · rw [D.form_symm z y, D.form_symm y x]; exact h1.1
        · rw [D.form_symm z x, D.form_symm y x]; exact h1.2
      · refine absurd ⟨z, hz', x, hx, y, hy, hxy, ?_, ?_⟩ hlong
        · rw [D.form_symm z x]; exact h1.1
        · rw [D.form_symm z y]; exact h1.2
    obtain ⟨M, N, γ, s, hγ, hB, hmem, hs⟩ := hX.exists_grid ⟨a, D.self_mem_oddCoset ha⟩ htri
    have hadj : ∃ x ∈ D.oddCoset a, ∃ y ∈ D.oddCoset a, D.form x y ≠ 0 := by
      by_contra hcon
      have h0 : ∀ u ∈ D.oddCoset a, D.form a u = 0 := fun u hu =>
        not_not.1 fun hne => hcon ⟨a, D.self_mem_oddCoset ha, u, hu, hne⟩
      apply D.zero_notMem_odd
      have : a = 0 := by
        apply D.eq_zero_of_forall_form
        rintro b (hb | hb)
        · obtain ⟨x, hx, y, hy, -, rfl⟩ := D.exists_oddCoset_sub_eq_of_mem_even h ha hb
          rw [map_sub, h0 x hx, h0 y hy, sub_zero]
        · rcases D.mem_oddCoset_or_neg_mem h ha hb with hbX | hbX
          · exact h0 b hbX
          · have := h0 (-b) hbX
            rwa [map_neg, neg_eq_zero] at this
      rw [← this]; exact ha
    exact Or.inl ⟨M, N, fun i => γ i 0, fun k => γ 0 0 - γ 0 k, s,
      D.ne_of_grid h ha hz hB hmem, D.isTypeA_of_grid h ha hz (hs hadj) hγ hB hmem⟩

end SuperRootDatum

end LieSuperalgebraB
