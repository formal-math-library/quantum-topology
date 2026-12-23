import Canon.Lemmas.LinearAlgebra.PositiveLinearForm
import Canon.Lemmas.Lie.TwistedRMatrix.Lines

/-!
# The positive weights of a family of operators

The nonzero weights, with their degrees, of the lines that lie in `one` for a family of operators
with the equations of a trigonometric r-matrix form, with the positive multiples of the degree, a
positive system: no sum of them vanishes, for two of them with negative pairing can be replaced by
their sum. So there is an additive function on the weights with degrees that is positive on exactly
these.

## Main definitions

* `LieAlgebra.IsUpperWeight`: the nonzero weights of `one`.

## Main results

* `LieAlgebra.IsLoopTorus.exists_height`: the additive function.
-/

noncomputable section

open Module Module.End LieModule
open LieAlgebra.BelavinDrinfeld

/-- A sum over a multiset given by its multiplicities. -/
theorem Multiset.sum_map_sum_nsmul {α A : Type*} [AddCommMonoid A] (I : Finset α) (c : α → ℕ)
    (g : α → A) : ((∑ p ∈ I, c p • ({p} : Multiset α)).map g).sum = ∑ p ∈ I, c p • g p := by
  change Multiset.sumAddMonoidHom (Multiset.mapAddMonoidHom g _) = _
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by simp [_root_.map_nsmul]

namespace LieAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {h : LieSubalgebra K L} {N : ℕ}
  {V : ℤ → Submodule K L} {F : ℤ → Module.End K L} {m n : ℤ} {s t e f u v x : L}

/-- A nonzero weight with its degree whose vectors lie in `one`. -/
structure IsUpperWeight (V : ℤ → Submodule K L) (F : ℤ → Module.End K L) (h : LieSubalgebra K L)
    (t : L) (n : ℤ) : Prop where
  ne_zero : t ≠ 0
  isLoopWeight : IsLoopWeight V h t n
  le_one : loopWeight V h t n ≤ loopOne V F n

namespace IsLoopTorus

variable [CharZero K] [IsAlgClosed K] [FiniteDimensional K L] [IsKilling K L]

variable (hV : IsLoopTorus N V h)
include hV

/-- The bracket of weight vectors with negative pairing does not vanish. -/
theorem lie_ne_zero_of_neg (ht : t ∈ h) (ht0 : t ≠ 0) (he : e ∈ loopWeight V h t n) (he0 : e ≠ 0)
    (hv : v ∈ loopWeight V h s m) (hv0 : v ≠ 0) {c : ℤ} (hc0 : c < 0)
    (hc : 2 * killingForm K L s t = c * killingForm K L t t) : ⁅e, v⁆ ≠ 0 := by
  have hw := isLoopWeight_of_mem ht he he0
  obtain ⟨f, hf, hef⟩ := hV.exists_killingForm_ne_zero ht he he0
  have hf0 : f ≠ 0 := fun h0 ↦ hef (by rw [h0, map_zero])
  obtain ⟨e', he', hsl⟩ := hV.exists_isSl2Triple (hV.isLoopWeight_neg hw) (neg_ne_zero.2 ht0) hf hf0
  rw [neg_neg, neg_neg] at he'
  obtain ⟨a, rfl⟩ := hV.exists_eq_smul ht ht0 he he0 he'
  obtain ⟨k, hk⟩ : ∃ k : ℕ, c = -(k : ℤ) := ⟨(-c).toNat, by omega⟩
  have h1 := hV.pow_ad_ne_zero (hV.isLoopWeight_neg hw) (neg_ne_zero.2 ht0) hsl hv hv0 (c := k)
    (k := 1) (by
      rw [hk] at hc
      simp only [map_neg, LinearMap.neg_apply, neg_neg]
      push_cast at hc
      linear_combination -hc) (by omega)
  rw [pow_one, ad_apply, smul_lie] at h1
  exact fun h0 ↦ h1 (by rw [h0, smul_zero])

omit [CharZero K] in
/-- There are finitely many weights. -/
theorem finite_weights : {t | ∃ n, IsLoopWeight V h t n}.Finite := by
  have : IsLieAbelian h := ⟨fun x y ↦ Subtype.ext (hV.lie_eq_zero x x.2 y y.2)⟩
  refine Set.Finite.of_injOn (f := fun t (x : h) ↦ killingForm K L t x)
    (t := Set.range fun χ : Weight K h L ↦ (χ : h → K)) ?_ ?_ (Set.finite_range _)
  · rintro t ⟨n, ht⟩
    obtain ⟨v, hv, hv0⟩ := ht.exists_mem
    refine ⟨⟨fun x ↦ killingForm K L t x, fun h0 ↦ hv0 ?_⟩, rfl⟩
    rw [← LieSubmodule.mem_bot (R := K) (L := h) v, ← h0]
    refine LieModule.weightSpace_le_genWeightSpace L _ ?_
    rw [mem_weightSpace]
    exact fun x ↦ (mem_loopWeight.1 hv).2 x x.2
  · rintro s ⟨m, hs⟩ t ⟨n, ht⟩ hst
    exact hV.eq_of_forall_killingForm hs.1 ht.1 fun x hx ↦ congrFun hst ⟨x, hx⟩

variable (hH : IsFramedBy h V F) (hF : IsLoopCayley (killingForm K L) N V F)
include hH hF

/-- A vector of weight zero in `one` has nonnegative degree. -/
theorem nonneg_of_mem_one (hx : x ∈ loopWeight V h 0 n) (hx0 : x ≠ 0) (h1 : x ∈ loopOne V F n) :
    0 ≤ n := by
  by_contra! hn
  have h2 := hV.reverse.mem_one_of_pos hH.dual hF.dual (n := -n) (x := x) (by omega)
    (by change x ∈ loopWeight V h 0 (- -n); rwa [neg_neg])
  rw [loopOne, IsLoopCayley.eigen_dual, neg_neg, sub_self] at h2
  exact hx0 (IsLoopCayley.one_inf_zero n h1 h2)

/-- The sum of two weights of `one` with negative pairing is one, or a positive multiple of the
degree. -/
theorem isUpperWeight_add (ht : IsUpperWeight V F h t n) (hs : IsUpperWeight V F h s m) {c : ℤ}
    (hc0 : c < 0) (hc : 2 * killingForm K L s t = c * killingForm K L t t) :
    (t + s = 0 ∧ 0 < n + m) ∨ IsUpperWeight V F h (t + s) (n + m) := by
  obtain ⟨e, he, he0⟩ := ht.isLoopWeight.exists_mem
  obtain ⟨v, hv, hv0⟩ := hs.isLoopWeight.exists_mem
  have h1 := hV.lie_mem_loopWeight he hv
  have h0 := hV.lie_ne_zero_of_neg ht.isLoopWeight.1 ht.ne_zero he he0 hv hv0 hc0 hc
  have hone : ⁅e, v⁆ ∈ loopOne V F (n + m) :=
    hF.lie_mem_one (IsLoopCayley.one_le_upper n (ht.le_one he)) (hs.le_one hv)
  by_cases hts : t + s = 0
  · refine Or.inl ⟨hts, lt_of_le_of_ne (hV.nonneg_of_mem_one hH hF (hts ▸ h1) h0 hone) ?_⟩
    intro hnm
    have hs' : s = -t := eq_neg_of_add_eq_zero_right hts
    have hm : m = -n := by omega
    subst hs' hm
    refine h0 ?_
    rw [hV.lie_eq_smul ht.isLoopWeight.1 he hv, hF.form_one_upper (ht.le_one he)
      (IsLoopCayley.one_le_upper _ (hs.le_one hv)), zero_smul]
  · refine Or.inr ⟨hts, isLoopWeight_of_mem (add_mem ht.isLoopWeight.1 hs.isLoopWeight.1) h1 h0,
      fun y hy ↦ ?_⟩
    obtain ⟨a, rfl⟩ :=
      hV.exists_eq_smul (add_mem ht.isLoopWeight.1 hs.isLoopWeight.1) hts h1 h0 hy
    exact Submodule.smul_mem _ _ hone

/-- A nonempty sum of weights of `one` and positive multiples of the degree that is zero on the
torus has positive degree. -/
theorem sum_snd_pos (S : Multiset (L × ℤ))
    (hS : ∀ p ∈ S, (p.1 = 0 ∧ 0 < p.2) ∨ IsUpperWeight V F h p.1 p.2) (hne : S ≠ 0)
    (h0 : (S.map Prod.fst).sum = 0) : 0 < (S.map Prod.snd).sum := by
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    subst hcard
    by_cases hall : ∀ p ∈ S, p.1 = 0
    · have h1 := Multiset.card_nsmul_le_sum (s := S.map Prod.snd) (a := (1 : ℤ)) fun x hx ↦ by
        obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hx
        exact ((hS p hp).resolve_right fun h1 ↦ h1.ne_zero (hall p hp)).2
      have h2 := Multiset.card_pos.2 hne
      rw [Multiset.card_map] at h1
      simp only [nsmul_eq_mul, mul_one] at h1
      omega
    push Not at hall
    obtain ⟨p, hp, hp0⟩ := hall
    obtain ⟨S', rfl⟩ := Multiset.exists_cons_of_mem hp
    have hpw := (hS p hp).resolve_left fun h1 ↦ hp0 h1.1
    have hn := hV.killingForm_self_ne_zero hpw.isLoopWeight hp0
    have hex : ∀ q ∈ S', ∃ c : ℤ, 2 * killingForm K L q.1 p.1 = c * killingForm K L p.1 p.1 :=
      fun q hq ↦ by
        rcases hS q (Multiset.mem_cons_of_mem hq) with h1 | h1
        · exact ⟨0, by simp [h1.1]⟩
        · exact hV.exists_int_killingForm hpw.isLoopWeight hp0 h1.isLoopWeight
    choose! c hc using hex
    have hsum : (S'.map c).sum = -2 := by
      let φ : L →+ K := (AddMonoidHom.mulRight (2 / killingForm K L p.1 p.1)).comp
        ((killingForm K L).flip p.1).toAddMonoidHom
      have h1 : ((S'.map c).sum : K) = φ (S'.map Prod.fst).sum := by
        rw [map_multiset_sum, Multiset.map_map]
        refine (map_multiset_sum (Int.castRingHom K) (S'.map c)).trans ?_
        rw [Multiset.map_map]
        refine congrArg Multiset.sum (Multiset.map_congr rfl fun q hq ↦ ?_)
        change (c q : K) = killingForm K L q.1 p.1 * (2 / killingForm K L p.1 p.1)
        rw [← mul_div_assoc, eq_div_iff hn, ← hc q hq, mul_comm]
      have h2 : (S'.map Prod.fst).sum = -p.1 := by
        rw [Multiset.map_cons, Multiset.sum_cons] at h0
        exact eq_neg_of_add_eq_zero_right h0
      have h3 : φ (-p.1) = -2 := by
        change killingForm K L (-p.1) p.1 * (2 / killingForm K L p.1 p.1) = -2
        rw [map_neg, LinearMap.neg_apply]
        field_simp
      rw [h2, h3] at h1
      exact_mod_cast h1
    obtain ⟨q, hq, hq0⟩ : ∃ q ∈ S', c q < 0 := by
      by_contra! hpos
      have := Multiset.sum_nonneg (s := S'.map c) fun x hx ↦ by
        obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hx
        exact hpos q hq
      omega
    have hqc := hc q hq
    clear hc hsum
    have hqw := (hS q (Multiset.mem_cons_of_mem hq)).resolve_left fun h1 ↦ by
      rw [h1.1, map_zero, LinearMap.zero_apply, mul_zero, eq_comm, mul_eq_zero] at hqc
      exact hqc.elim (fun h2 ↦ hq0.ne (by exact_mod_cast h2)) hn
    obtain ⟨S'', rfl⟩ := Multiset.exists_cons_of_mem hq
    have := ih (S''.card + 1) (by simp) ((p + q) ::ₘ S'') (fun x hx ↦ by
      rcases Multiset.mem_cons.1 hx with rfl | hx
      · exact hV.isUpperWeight_add hH hF hpw hqw hq0 hqc
      · exact hS x (by simp [hx])) (Multiset.cons_ne_zero) (by
        simpa [add_assoc] using h0) (by simp)
    simpa [add_assoc] using this

/-- An additive function on the weights with degrees, with integer values on them, that is positive
on the weights of `one` and on the degree, and negative on the other nonzero weights. -/
theorem exists_height : ∃ f : L × ℤ →+ ℚ, 0 < f (0, 1) ∧
    (∀ t n, IsLoopWeight V h t n → ∃ k : ℤ, f (t, n) = k) ∧
    (∀ t n, IsUpperWeight V F h t n → 0 < f (t, n)) ∧
    ∀ t n, IsLoopWeight V h t n → t ≠ 0 → ¬IsUpperWeight V F h t n → f (t, n) < 0 := by
  classical
  let : Module ℚ L := Module.compHom L (algebraMap ℚ K)
  obtain ⟨D, hD⟩ := hF.eventually_mem
  have hT := hV.finite_weights
  set T := hT.toFinset with hTdef
  have hfin : {p : L × ℤ | IsUpperWeight V F h p.1 p.2 ∧ p.2 ≤ D + N}.Finite := by
    refine (T ×ˢ Finset.Icc (-(D : ℤ)) (D + N)).finite_toSet.subset fun p hp ↦ ?_
    have h1 : p.1 ∈ T := hT.mem_toFinset.2 ⟨p.2, hp.1.isLoopWeight⟩
    refine Finset.mem_coe.2 (Finset.mem_product.2 ⟨h1, Finset.mem_Icc.2 ⟨?_, hp.2⟩⟩)
    by_contra! hlt
    obtain ⟨v, hv, hv0⟩ := hp.1.isLoopWeight.exists_mem
    exact hv0 (IsLoopCayley.one_inf_zero _ (hp.1.le_one hv) ((hD _ v hv.1).2 hlt))
  set I : Finset (L × ℤ) := insert (0, 1) hfin.toFinset with hI
  have hIS : ∀ p ∈ I, (p.1 = 0 ∧ 0 < p.2) ∨ IsUpperWeight V F h p.1 p.2 := fun p hp ↦ by
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact Or.inl ⟨rfl, one_pos⟩
    · exact Or.inr ((Set.Finite.mem_toFinset hfin).1 hp).1
  obtain ⟨f₀, hf₀⟩ := Module.exists_forall_pos_of_sum_ne_zero I
    (fun p : L × ℤ ↦ (p.1, (p.2 : ℚ))) fun c hc ↦ by
      by_contra! hne
      obtain ⟨p₀, hp₀, hc₀⟩ := hne
      set S : Multiset (L × ℤ) := ∑ p ∈ I, c p • {p} with hS
      have h1 : (S.map Prod.fst).sum = 0 := by
        rw [hS, Multiset.sum_map_sum_nsmul]
        simpa [Prod.fst_sum] using congrArg Prod.fst hc
      have h2 : (S.map Prod.snd).sum = 0 := by
        rw [hS, Multiset.sum_map_sum_nsmul]
        have := congrArg Prod.snd hc
        simp only [Prod.snd_sum, Prod.smul_snd, nsmul_eq_mul, Prod.snd_zero] at this ⊢
        exact_mod_cast this
      refine (hV.sum_snd_pos hH hF S (fun p hp ↦ hIS p ?_) ?_ h1).ne' h2
      · obtain ⟨q, hq, hpq⟩ := Multiset.mem_sum.1 hp
        rw [Multiset.mem_nsmul, Multiset.mem_singleton] at hpq
        exact hpq.2 ▸ hq
      · intro hS0
        have : p₀ ∈ S := Multiset.mem_sum.2 ⟨p₀, hp₀, by simp [Multiset.mem_nsmul, hc₀]⟩
        rw [hS0] at this
        exact Multiset.notMem_zero _ this
  have hN : (0 : ℤ) < N := by have := hV.grading.ne_zero; omega
  have h01 : 0 < f₀ (0, 1) := by simpa using hf₀ (0, 1) (Finset.mem_insert_self _ _)
  have hadd : ∀ (t : L) (a b : ℚ), f₀ (t, a + b) = f₀ (t, a) + b * f₀ (0, 1) := fun t a b ↦ by
    rw [← smul_eq_mul, ← map_smul, ← map_add]
    simp
  -- positive on all weights of `one`
  have hpos : ∀ t n, IsUpperWeight V F h t n → 0 < f₀ (t, (n : ℚ)) := fun t n ht ↦ by
    by_cases hn : n ≤ D + N
    · exact hf₀ (t, n) (Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset hfin).2 ⟨ht, hn⟩))
    set k := (n - D - 1) / N
    have hk1 : n - D - 1 = N * k + (n - D - 1) % N := (Int.mul_ediv_add_emod _ _).symm
    have hk2 := Int.emod_nonneg (n - D - 1) hN.ne'
    have hk3 := Int.emod_lt_of_pos (n - D - 1) hN
    have hk0 : 0 ≤ k := Int.ediv_nonneg (by omega) hN.le
    have hup : IsUpperWeight V F h t (n - N * k) :=
      ⟨ht.ne_zero, (hV.isLoopWeight_iff_of_dvd (by simp)).2 ht.isLoopWeight, fun v hv ↦
        (hD _ v hv.1).1 (by omega)⟩
    have h1 := hf₀ (t, n - N * k)
      (Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset hfin).2 ⟨hup, by dsimp only; omega⟩))
    have h2 := hadd t ((n - N * k : ℤ) : ℚ) (N * k : ℤ)
    rw [← Int.cast_add, sub_add_cancel] at h2
    rw [h2]
    exact add_pos_of_pos_of_nonneg h1 (by positivity)
  -- clear the denominators
  set M : ℕ := (f₀ (0, 1)).den * ∏ t ∈ T, (f₀ (t, 0)).den with hM
  have hM0 : (0 : ℚ) < M := by
    have : M ≠ 0 := mul_ne_zero (Rat.den_nz _) (Finset.prod_ne_zero_iff.2 fun t _ ↦ Rat.den_nz _)
    exact_mod_cast Nat.pos_of_ne_zero this
  have hint : ∀ q : ℚ, q.den ∣ M → ∃ k : ℤ, M * q = k := fun q ⟨a, ha⟩ ↦
    ⟨a * q.num, by rw [ha]; push_cast; rw [mul_comm (q.den : ℚ), mul_assoc, mul_comm (q.den : ℚ),
      Rat.mul_den_eq_num]⟩
  refine ⟨AddMonoidHom.mk' (fun p ↦ M * f₀ (p.1, (p.2 : ℚ))) fun p q ↦ ?_, ?_, fun t n ht ↦ ?_,
    fun t n ht ↦ mul_pos hM0 (hpos t n ht), fun t n ht ht0 hno ↦ ?_⟩
  · rw [← mul_add, ← map_add]
    simp
  · simpa using mul_pos hM0 h01
  · obtain ⟨a, ha⟩ := hint (f₀ (0, 1)) ⟨_, hM⟩
    obtain ⟨b, hb⟩ := hint (f₀ (t, 0))
      ((Finset.dvd_prod_of_mem _ (hT.mem_toFinset.2 ⟨n, ht⟩)).mul_left _)
    refine ⟨b + n * a, ?_⟩
    change M * f₀ (t, (n : ℚ)) = _
    rw [← zero_add (n : ℚ), hadd, mul_add, hb]
    push_cast
    rw [← ha]
    ring
  · have hneg : IsUpperWeight V F h (-t) (-n) := by
      refine ⟨neg_ne_zero.2 ht0, hV.isLoopWeight_neg ht, fun v hv ↦ ?_⟩
      rcases eq_or_ne v 0 with rfl | hv0
      · exact zero_mem _
      refine (hV.mem_one_or_zero hH hF (neg_mem ht.1) (neg_ne_zero.2 ht0) hv).resolve_right
        fun hv1 ↦ hno ⟨ht0, ht, fun w hw ↦ ?_⟩
      rcases eq_or_ne w 0 with rfl | hw0
      · exact zero_mem _
      refine (hV.mem_one_or_zero hH hF ht.1 ht0 hw).resolve_right fun hw1 ↦ ?_
      obtain ⟨v', hv', hwv⟩ := hV.exists_killingForm_ne_zero ht.1 hw hw0
      obtain ⟨a, rfl⟩ := hV.exists_eq_smul (neg_mem ht.1) (neg_ne_zero.2 ht0) hv hv0 hv'
      refine hwv ?_
      rw [map_smul, hF.form_eq_zero_of_add_ne_one (by simp) hw1 hv1, smul_zero]
    have h1 := hpos _ _ hneg
    have h2 : f₀ (-t, ((-n : ℤ) : ℚ)) = -f₀ (t, (n : ℚ)) := by
      rw [← map_neg]
      simp
    rw [h2] at h1
    change M * f₀ (t, (n : ℚ)) < 0
    nlinarith

end IsLoopTorus

end LieAlgebra
