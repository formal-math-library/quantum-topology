/-
The exponent of an involutory triangular complex Hopf algebra divides its dimension.
-/
import Canon.Lemmas.Hopf.Triangular.InvariantForm
import Canon.Lemmas.Hopf.Triangular.SweedlerComparison
import Canon.Lemmas.LinearAlgebra.FiniteOrderTrace

/-!
# Periods in the transmutation of a triangular complex Hopf algebra

Let `A` be an involutory triangular complex Hopf algebra of dimension `n` with some trivial
Sweedler power of positive index. In the transmuted coalgebra the invariant idempotent forms
`powForm hR m` detect the fixed parts of the powers of the identity. An invariant idempotent
which is fixed by the `d`-th power and by no smaller one gives representations of dimensions
`t (n / d) ^ j` for all `j`, so `d ∣ n`.

* `Hopf.Triangular.dvd_finrank_of_powForm`: this divisibility.
* `Hopf.Triangular.convPow_id_finrank_eq_one`: the `n`-th Sweedler power is trivial.
-/

open Coalgebra TensorProduct HopfAlgebra WithConv Module

namespace Hopf.Triangular

/-- The average of `B Y ^ m` over `m < d` is idempotent when `B` is an idempotent commuting with
`Y` and absorbing `Y ^ d`. -/
theorem isIdempotentElem_average {k S : Type*} [Field k] [Ring S] [Algebra k S] {B Y : S} {d : ℕ}
    (hd : (d : k) ≠ 0) (hB : IsIdempotentElem B) (hc : Commute B Y) (h : B * Y ^ d = B) :
    IsIdempotentElem ((d : k)⁻¹ • ∑ m ∈ Finset.range d, B * Y ^ m) := by
  set G := ∑ m ∈ Finset.range d, B * Y ^ m with hG
  have hBG : B * G = G := by
    rw [hG, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [← mul_assoc, hB.eq]
  have hYG : Y * G = G := by
    have e : Y * G = ∑ m ∈ Finset.range d, B * Y ^ (m + 1) := by
      rw [hG, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by rw [← mul_assoc, ← hc.eq, mul_assoc, ← pow_succ']
    have e2 := (Finset.sum_range_succ' (fun m => B * Y ^ m) d).symm.trans
      (Finset.sum_range_succ (fun m => B * Y ^ m) d)
    rw [← e, h, pow_zero, mul_one] at e2
    exact add_right_cancel e2
  have hpow : ∀ m : ℕ, Y ^ m * G = G := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, mul_assoc, hYG, ih]
  have hGG : G * G = (d : k) • G := by
    calc G * G = ∑ m ∈ Finset.range d, B * (Y ^ m * G) := by
          conv_lhs => enter [1]; rw [hG]
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun m _ => mul_assoc _ _ _
      _ = (d : k) • G := by simp [hpow, hBG, Nat.cast_smul_eq_nsmul]
  rw [IsIdempotentElem, smul_mul_smul_comm, hGG, smul_smul, mul_assoc, inv_mul_cancel₀ hd, mul_one]

/-- If `T (n / d) ^ j` is a natural number for every `j` and `T ≠ 0` then `d ∣ n`. -/
theorem dvd_of_forall_pow_dvd {d n T : ℕ} (hd : 0 < d) (hT : T ≠ 0)
    (h : ∀ j, d ^ j ∣ T * n ^ j) : d ∣ n := by
  obtain ⟨d', n', hco, hd', hn'⟩ := Nat.exists_coprime d n
  have hg : 0 < d.gcd n := Nat.gcd_pos_of_pos_left n hd
  have hgn : d.gcd n ∣ n := Nat.gcd_dvd_right d n
  generalize d.gcd n = g at hg hgn hd' hn'
  have h1 : ∀ j, d' ^ j ∣ T := by
    intro j
    have hj := h j
    rw [hd', hn', mul_pow, mul_pow, ← mul_assoc,
      Nat.mul_dvd_mul_iff_right (pow_pos hg j)] at hj
    exact (hco.pow j j).dvd_of_dvd_mul_right hj
  have h2 : d' = 1 := by
    by_contra hne
    have hd2 : 2 ≤ d' := by
      rcases Nat.eq_zero_or_pos d' with h0 | hpos
      · simp [h0] at hd'; omega
      · omega
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hT) (h1 T)
    have := Nat.lt_pow_self (n := T) hd2
    omega
  rw [hd', h2, one_mul]
  exact hgn

universe u

variable {A : Type u} [Ring A] [HopfAlgebra ℂ A] [FiniteDimensional ℂ A] [Nontrivial A]
  {R : A ⊗[ℂ] A} (hR : IsTriangular ℂ R) (hS : IsInvolutory ℂ A)

include hR hS

/-- An invariant idempotent form which absorbs `powForm hR m` absorbs the `m`-th power. -/
theorem scalar_mul_toSelf_pow {g : WithConv (Transmuted hR →ₗ[ℂ] ℂ)}
    (hg : g ∈ invariantForms hR) (hgi : IsIdempotentElem g) {m : ℕ}
    (hm : g * powForm hR m = g) {N : ℕ} (hN : 0 < N) (hNP : toSelf hR ^ N = 1) :
    scalar hR A g * toSelf hR ^ m = scalar hR A g := by
  set L := convComp hR (Algebra.lmul ℂ A) with hL
  set x := L (toSelf hR ^ m) with hx
  set e := scalar hR (Module.End ℂ A) g with he
  have hce : Commute x e := (commute_ofId hg x).symm
  have h1 : traceForm hR x = (finrank ℂ A : ℂ) • powForm hR m := by
    refine (ev hR).injective (LinearMap.ext fun c => ?_)
    rw [ev_traceForm, LinearMap.comp_apply, map_smul, LinearMap.smul_apply, ev_powForm,
      LinearMap.comp_apply]
    simp only [hx, hL, ev_convComp, LinearMap.comp_apply, AlgHom.toLinearMap_apply, lam,
      LinearMap.smul_apply, smul_eq_mul, traceFunctional_apply,
      antipode_comp_antipode_of_involutive hS, LinearMap.comp_id]
    rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr finrank_pos.ne'), one_mul]
    rfl
  have h0 : traceForm hR (1 : WithConv (Transmuted hR →ₗ[ℂ] Module.End ℂ A)) =
      (finrank ℂ A : ℂ) • 1 := by
    refine (ev hR).injective (LinearMap.ext fun c => ?_)
    simp [ev_one, Algebra.algebraMap_eq_smul_one, mul_comm]
  have htr : traceForm hR (x * e) = (1 : ℂ) • traceForm hR e := by
    rw [one_smul, he, traceForm_mul_scalar, h1, ← one_mul (scalar hR (Module.End ℂ A) g),
      traceForm_mul_scalar, h0, smul_mul_assoc, smul_mul_assoc, one_mul,
      (commute_of_mem hR (powForm_mem hR hS m) g).eq, hm]
  have hpow : comulOperator ℂ (Transmuted hR) A x ^ N = 1 := by
    rw [hx, ← map_pow, ← map_pow, ← pow_mul, mul_comm, pow_mul, hNP, one_pow, map_one, map_one]
  have key := Module.End.mul_eq_self_of_pow_eq_one_of_trace_mul_eq hN hpow
    ((hgi.map (scalar hR (Module.End ℂ A))).map (comulOperator ℂ (Transmuted hR) A))
    (hce.map (comulOperator ℂ (Transmuted hR) A))
    (by rw [← map_mul, trace_comulOperator_eq hR _ _ 1 htr, one_mul])
  rw [← map_mul] at key
  have h2 : x * e = e := comulOperator_injective key
  have hinj : Function.Injective L := by
    intro p q hpq
    refine (ev hR).injective (LinearMap.ext fun c => ?_)
    have h3 := congrArg
      (fun r : WithConv (Transmuted hR →ₗ[ℂ] Module.End ℂ A) => ev hR r c (1 : A)) hpq
    simpa [hL] using h3
  refine hinj ?_
  rw [map_mul, hL, convComp_scalar, ← hL, ← hx, ← he, ← hce.eq, h2]

/-- An invariant idempotent with absorbed `d`-th power, orthogonal to the smaller ones, gives
natural numbers `(n / d) ^ j tr β` for each equivariant idempotent `β` under it. -/
theorem exists_natCast_eq_pow_mul_trace {f : WithConv (Transmuted hR →ₗ[ℂ] ℂ)}
    (hf : f ∈ invariantForms hR) {d : ℕ} (hd : 0 < d)
    (hfd : scalar hR A f * toSelf hR ^ d = scalar hR A f)
    (hlt : ∀ m, 0 < m → m < d → f * powForm hR m = 0) :
    ∀ (j : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : A →ₐ[ℂ] Module.End ℂ V) (β : WithConv (Transmuted hR →ₗ[ℂ] Module.End ℂ V)),
      IsEquivariant hR ρ β → IsIdempotentElem β → β * scalar hR (Module.End ℂ V) f = β →
      ∃ t : ℕ, (t : ℂ) = ((finrank ℂ A : ℂ) / d) ^ j *
        LinearMap.trace ℂ _ (comulOperator ℂ (Transmuted hR) V β) := by
  intro j
  induction j with
  | zero =>
    intro V _ _ _ ρ β _ hβ _
    obtain ⟨t, ht, -⟩ := Module.End.exists_trace_eq_natCast_of_isIdempotentElem
      (hβ.map (comulOperator ℂ (Transmuted hR) V))
    exact ⟨t, by rw [pow_zero, one_mul, ht]⟩
  | succ j ih =>
    intro V _ _ _ ρ β hρβ hβ hβf
    set r := convComp hR (Module.End.rTensorAlgHom ℂ V A) with hr
    set bl := convComp hR (braidLeftHom hR ρ) with hbl
    set B := r β with hB
    set Y := bl (toSelf hR) with hY
    have hYm : ∀ m : ℕ, Y ^ m = bl (toSelf hR ^ m) := fun m => (map_pow bl _ m).symm
    have hBY : Commute B Y := commute_rTensor_braidLeft hρβ isAdjointHom_toSelf
    have hBf : B * scalar hR _ f = B := by
      rw [hB, ← convComp_scalar hR (Module.End.rTensorAlgHom ℂ V A) f, ← hr, ← map_mul, hβf]
    have hYd : B * Y ^ d = B := by
      have e : scalar hR _ f * Y ^ d = scalar hR _ f := by
        rw [hYm, ← convComp_scalar hR (braidLeftHom hR ρ) f, ← hbl, ← map_mul, hfd]
      calc B * Y ^ d = B * (scalar hR _ f * Y ^ d) := by rw [← mul_assoc, hBf]
        _ = B := by rw [e, hBf]
    have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    set β' := (d : ℂ)⁻¹ • ∑ m ∈ Finset.range d, B * Y ^ m with hβ'
    have h1 : IsEquivariant hR (tensorRep ρ) β' :=
      (IsEquivariant.sum hR fun m _ => hρβ.rTensor.mul
        (by rw [hYm]; exact (isAdjointHom_toSelf.pow m).braidLeft ρ)).smul hR _
    have h2 : IsIdempotentElem β' := isIdempotentElem_average hd' (hβ.map r) hBY hYd
    have h3 : β' * scalar hR _ f = β' := by
      rw [hβ', smul_mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_assoc, ← (commute_ofId hf (Y ^ m)).eq, ← mul_assoc, hBf]
    obtain ⟨t, ht⟩ := ih (V ⊗[ℂ] A) (tensorRep ρ) β' h1 h2 h3
    refine ⟨t, ?_⟩
    have hsum : ∑ m ∈ Finset.range d, traceForm hR β * powForm hR m = traceForm hR β := by
      have hff : traceForm hR β * f = traceForm hR β := by
        rw [← traceForm_mul_scalar, hβf]
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hd) fun m hm hm0 => ?_,
        powForm_eq_one hR hS (pow_zero _), mul_one]
      rw [← hff, mul_assoc, hlt m (Nat.pos_of_ne_zero hm0) (Finset.mem_range.mp hm), mul_zero]
    have htr : traceForm hR β' = ((finrank ℂ A : ℂ) / d) • traceForm hR β := by
      simp only [hβ', map_smul, map_sum, hYm, hB, hr, hbl,
        traceForm_rTensor_mul_braidLeft hR hS, ← Finset.smul_sum, hsum, smul_smul]
      rw [inv_mul_eq_div]
    rw [ht, trace_comulOperator_eq hR β' β _ htr, pow_succ, mul_assoc]

/-- An invariant idempotent form `f ≠ 0` absorbing `powForm hR d` and orthogonal to the forms of
smaller index forces `d ∣ dim A`. -/
theorem dvd_finrank_of_powForm {f : WithConv (Transmuted hR →ₗ[ℂ] ℂ)}
    (hf : f ∈ invariantForms hR) (hfi : IsIdempotentElem f) (hf0 : f ≠ 0) {d : ℕ} (hd : 0 < d)
    (hfd : scalar hR A f * toSelf hR ^ d = scalar hR A f)
    (hlt : ∀ m, 0 < m → m < d → f * powForm hR m = 0) : d ∣ finrank ℂ A := by
  set β := scalar hR (Module.End ℂ A) f with hβ
  have hβi : IsIdempotentElem β := hfi.map _
  obtain ⟨T, hT, hT0⟩ := Module.End.exists_trace_eq_natCast_of_isIdempotentElem
    (hβi.map (comulOperator ℂ (Transmuted hR) A))
  refine dvd_of_forall_pow_dvd hd (hT0 fun h => hf0 ?_) fun j => ?_
  · have h' : β = 0 := comulOperator_injective (h.trans (map_zero _).symm)
    refine (ev hR).injective (LinearMap.ext fun c => ?_)
    have h'' := congrArg
      (fun r : WithConv (Transmuted hR →ₗ[ℂ] Module.End ℂ A) => ev hR r c (1 : A)) h'
    simpa [hβ, Algebra.algebraMap_eq_smul_one] using h''
  · obtain ⟨t, ht⟩ := exists_natCast_eq_pow_mul_trace hR hS hf hd hfd hlt j A adjointRep β
      (isEquivariant_ofId adjointRep hf) hβi hβi
    refine ⟨t, ?_⟩
    have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    rw [hT, div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hd')] at ht
    exact_mod_cast (by linear_combination -ht :
      (T : ℂ) * (finrank ℂ A : ℂ) ^ j = (d : ℂ) ^ j * (t : ℂ))

/-- If some positive transmuted power of the identity is trivial, so is the `dim A`-th. -/
theorem toSelf_pow_finrank_eq_one {N : ℕ} (hN : 0 < N) (hNP : toSelf hR ^ N = 1) :
    toSelf hR ^ finrank ℂ A = 1 := by
  set φ := powForm hR with hφ
  let H : ℕ → WithConv (Transmuted hR →ₗ[ℂ] ℂ) :=
    fun m => Nat.rec 1 (fun i h => h * (1 - φ (i + 1))) m
  have hHs : ∀ m, H (m + 1) = H m * (1 - φ (m + 1)) := fun m => rfl
  have hφc : ∀ m x, Commute (φ m) x := fun m x => commute_of_mem hR (powForm_mem hR hS m) x
  have hφi : ∀ m, φ m * φ m = φ m := powForm_mul_self hR hS
  have hmem : ∀ m, H m ∈ invariantForms hR := by
    intro m
    induction m with
    | zero => exact one_mem _
    | succ m ih => exact mul_mem ih (sub_mem (one_mem _) (powForm_mem hR hS _))
  have hidem : ∀ m, IsIdempotentElem (H m) := by
    intro m
    induction m with
    | zero => exact IsIdempotentElem.one
    | succ m ih =>
      exact ih.mul_of_commute (commute_of_mem hR (hmem m) _) (IsIdempotentElem.one_sub (hφi _))
  have horth : ∀ m i, 0 < i → i ≤ m → H m * φ i = 0 := by
    intro m
    induction m with
    | zero => intro i h0 h1; omega
    | succ m ih =>
      intro i h0 h1
      rw [hHs, mul_assoc]
      rcases Nat.lt_or_ge i (m + 1) with hlt | hge
      · rw [(hφc i (1 - φ (m + 1))).symm.eq, ← mul_assoc, ih i h0 (by omega), zero_mul]
      · rw [le_antisymm h1 hge, sub_mul, one_mul, hφi, sub_self, mul_zero]
  have hHN : H N = 0 := by
    obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    rw [hHs, hφ, powForm_eq_one hR hS hNP, sub_self, mul_zero]
  have hfix : ∀ m, scalar hR A (H m * φ (m + 1)) * toSelf hR ^ finrank ℂ A =
      scalar hR A (H m * φ (m + 1)) := by
    intro m
    set f := H m * φ (m + 1) with hf
    rcases eq_or_ne f 0 with h0 | h0
    · simp [h0]
    · have hfm : f ∈ invariantForms hR := mul_mem (hmem m) (powForm_mem hR hS _)
      have hfi : IsIdempotentElem f :=
        (hidem m).mul_of_commute (commute_of_mem hR (hmem m) _) (hφi _)
      have hfd : scalar hR A f * toSelf hR ^ (m + 1) = scalar hR A f :=
        scalar_mul_toSelf_pow hR hS hfm hfi (by rw [hf, mul_assoc, hφi]) hN hNP
      obtain ⟨q, hq⟩ := dvd_finrank_of_powForm hR hS hfm hfi h0 (Nat.succ_pos m) hfd
        fun i h1 h2 => by
          rw [hf, mul_assoc, (hφc (m + 1) (φ i)).eq, ← mul_assoc,
            horth m i h1 (by omega), zero_mul]
      rw [hq, pow_mul]
      clear hq
      induction q with
      | zero => simp
      | succ q ih => rw [pow_succ, ← mul_assoc, ih, hfd]
  have main : ∀ j, j ≤ N →
      scalar hR A (H (N - j)) * toSelf hR ^ finrank ℂ A = scalar hR A (H (N - j)) := by
    intro j
    induction j with
    | zero => simp [hHN]
    | succ j ih =>
      intro hj
      obtain ⟨m, hm⟩ : ∃ m, N - j = m + 1 := ⟨N - j - 1, by omega⟩
      have hm' : N - (j + 1) = m := by omega
      have hsplit : H m = H (m + 1) + H m * φ (m + 1) := by
        rw [hHs, mul_sub, mul_one, sub_add_cancel]
      rw [hm', hsplit, map_add, add_mul, hfix m]
      rw [hm] at ih
      rw [ih (by omega)]
  simpa [H] using main N le_rfl

/-- The `dim A`-th Sweedler power of an involutory triangular complex Hopf algebra is trivial, when
some positive one is. -/
theorem convPow_id_finrank_eq_one {N : ℕ} (hN : 0 < N)
    (hNP : toConv (LinearMap.id (R := ℂ) (M := A)) ^ N = 1) :
    toConv (LinearMap.id (R := ℂ) (M := A)) ^ finrank ℂ A = 1 := by
  exact (toSelf_pow_eq_one_iff hR hS _).mp
    (toSelf_pow_finrank_eq_one hR hS hN ((toSelf_pow_eq_one_iff hR hS N).mpr hNP))

end Hopf.Triangular
