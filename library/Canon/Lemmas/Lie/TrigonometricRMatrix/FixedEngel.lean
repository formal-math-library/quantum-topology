/-
The fixed part of an Engel subalgebra under a periodic automorphism.
-/
import Canon.Lemmas.Lie.CartanConjugacy
import Canon.Lemmas.Lie.TrigonometricRMatrix.Monodromy

/-!
# Periodic automorphisms on an entire path from the identity

For such an automorphism and a fixed `x` the composite with a small exponential of `ad x` is again
on a path of this kind, and its generalised fixed vectors are the fixed vectors of the Engel
subalgebra of `x`; so these have at least the dimension of a Cartan subalgebra.

## Main results

* `LieAlgebra.finrank_cartan_eq_rank`: the dimension of a Cartan subalgebra is the rank.
* `LieAlgebra.rank_le_finrank_fixed_engel`: the bound for the fixed part of an Engel subalgebra.
-/

noncomputable section

open Module Module.End Filter Topology

namespace Module.End

variable {K M : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]

/-- An endomorphism of finite order fixes its generalised fixed vectors. -/
theorem apply_eq_self_of_pow_eq_one (T : Module.End K M) {m : ℕ} (hm : m ≠ 0) (hT : T ^ m = 1)
    {y : M} (hy : y ∈ T.maxGenEigenspace 1) : T y = y := by
  obtain ⟨k, hk⟩ := (mem_maxGenEigenspace _ _ _).1 hy
  rw [one_smul] at hk
  clear hy
  induction k generalizing y with
  | zero => simp_all
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply] at hk
    have hz : T (T y - y) = T y - y := ih hk
    have hpow : ∀ i : ℕ, (T ^ i) y = y + (i : K) • (T y - y) := by
      intro i
      induction i with
      | zero => simp
      | succ i hi =>
        rw [pow_succ', Module.End.mul_apply, hi, map_add, map_smul, hz, Nat.cast_succ, add_smul,
          one_smul]
        abel
    have := hpow m
    rw [hT, Module.End.one_apply, left_eq_add] at this
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 hm))

end Module.End

namespace LieAlgebra

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]

/-- The dimension of a Cartan subalgebra is the rank. -/
theorem finrank_cartan_eq_rank (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] :
    finrank ℂ H = rank ℂ L := by
  obtain ⟨x, hx⟩ := exists_isRegular ℂ L
  have := CartanConjugacy.isCartanSubalgebra_engel_of_isRegular hx
  obtain ⟨φ, hφ⟩ := exists_lieEquiv_map_cartan_eq H (LieSubalgebra.engel ℂ x)
  rw [← (isRegular_iff_finrank_engel_eq_rank ℂ x).1 hx, ← hφ]
  exact (LieEquiv.toLinearEquiv φ).finrank_map_eq (LieSubalgebra.engel ℂ x).toSubmodule

/-- The fixed part of the Engel subalgebra of a fixed element has at least the dimension of the
rank. -/
theorem rank_le_finrank_fixed_engel (A : ℂ → L ≃ₗ⁅ℂ⁆ L) (h0 : ∀ x, A 0 x = x)
    (hA : ∀ (x : L) (ξ : Dual ℂ L), Differentiable ℂ fun u => ξ (A u x)) {m : ℕ} (hm : m ≠ 0)
    (hAm : (A 1 : L →ₗ[ℂ] L) ^ m = 1) {x : L} (hx : A 1 x = x) :
    rank ℂ L ≤ finrank ℂ (eigenspace (A 1 : L →ₗ[ℂ] L) 1 ⊓ (ad ℂ L x).maxGenEigenspace 0 :
      Submodule ℂ L) := by
  classical
  set V := (ad ℂ L x).maxGenEigenspace
  set B : Module.End ℂ L := (A 1 : L →ₗ[ℂ] L)
  have hi : iSupIndep V := independent_maxGenEigenspace _
  have ht : ⨆ a, V a = ⊤ := iSup_maxGenEigenspace_eq_top _
  have hmem : ∀ y, y ∈ ⨆ a, V a := fun y => by rw [ht]; trivial
  choose G hG using fun u : ℂ => exists_lieEquiv_eq_smul V hi ht (fun a => Complex.exp (u * a))
    (fun _ => Complex.exp_ne_zero _) fun a b v hv w hw _ =>
      ⟨a + b, LieModule.lie_mem_maxGenEigenspace_toEnd hv hw, by rw [mul_add, Complex.exp_add]⟩
  have hG0 : ∀ y, G 0 y = y := fun y => by
    change (G 0 : L →ₗ[ℂ] L) y = y
    induction hmem y using Submodule.iSup_induction' with
    | zero => simp
    | add v w _ _ hv hw => rw [map_add, hv, hw]
    | mem a v hv => simpa using hG 0 a v hv
  have hGd : ∀ (y : L) (ξ : Dual ℂ L), Differentiable ℂ fun u => ξ (G u y) := fun y ξ => by
    change Differentiable ℂ fun u => ξ ((G u : L →ₗ[ℂ] L) y)
    induction hmem y using Submodule.iSup_induction' with
    | zero => simp [differentiable_const]
    | add v w _ _ hv hw => simpa using hv.fun_add hw
    | mem a v hv =>
      have : (fun u => ξ ((G u : L →ₗ[ℂ] L) v)) = fun u => Complex.exp (u * a) * ξ v :=
        funext fun u => by simp [hG u a v hv]
      rw [this]
      exact ((differentiable_id.mul_const a).cexp).mul_const _
  -- the eigenvalues of `ad x` are small against `1 / ε`
  have hfin : {a : ℂ | V a ≠ ⊥}.Finite :=
    (Module.End.finite_hasEigenvalue (ad ℂ L x)).subset fun a ha =>
      HasUnifEigenvalue.lt zero_lt_one (k := ⊤) ha
  let d : ℝ := 1 + m * ∑ a ∈ hfin.toFinset, ‖a‖
  have hd : 0 < d := by positivity
  let ε : ℂ := ((d⁻¹ : ℝ) : ℂ)
  have hsmall : ∀ a, a ≠ 0 → V a ≠ ⊥ → Complex.exp (m * (ε * a)) ≠ 1 := by
    intro a ha hV he
    have hlt : ‖(m : ℂ) * (ε * a)‖ < 1 := by
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hd), mul_left_comm, inv_mul_lt_iff₀ hd, mul_one]
      have hsum : ‖a‖ ≤ ∑ a ∈ hfin.toFinset, ‖a‖ :=
        Finset.single_le_sum (fun a _ => norm_nonneg a) (hfin.mem_toFinset.2 hV)
      calc (m : ℝ) * ‖a‖ ≤ m * ∑ a ∈ hfin.toFinset, ‖a‖ :=
            mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg m)
        _ < d := lt_one_add _
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 he
    have hn0 : n ≠ 0 := fun e => by
      rw [e, Int.cast_zero, zero_mul] at hn
      rcases mul_eq_zero.1 hn with h | h
      · exact hm (Nat.cast_eq_zero.1 h)
      · exact ha ((mul_eq_zero.1 h).resolve_left (by simp [ε, hd.ne']))
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    rw [hn] at hlt
    simp [abs_of_pos Real.pi_pos] at hlt
    nlinarith [Real.two_le_pi]
  set g : Module.End ℂ L := (G ε : L →ₗ[ℂ] L) with hgdef
  have hadB : Commute B (ad ℂ L x) := LinearMap.ext fun y => by
    change A 1 ⁅x, y⁆ = ⁅x, A 1 y⁆
    rw [LieEquiv.map_lie, hx]
  have hBV : ∀ a, ∀ y ∈ V a, B y ∈ V a := fun a y hy =>
    mapsTo_maxGenEigenspace_of_comm hadB.symm a hy
  have hgv : ∀ a, ∀ y ∈ V a, g y = Complex.exp (ε * a) • y := fun a y hy => hG ε a y hy
  have hBg : Commute B g := LinearMap.ext fun y => by
    simp only [Module.End.mul_apply]
    induction hmem y using Submodule.iSup_induction' with
    | zero => simp
    | add v w _ _ hv hw => simp only [map_add, hv, hw]
    | mem a v hv => rw [hgv a v hv, hgv a _ (hBV a v hv), map_smul]
  have hgm : ∀ a, ∀ y ∈ V a, (g ^ m) y = Complex.exp (m * (ε * a)) • y := by
    intro a y hy
    have hgp : ∀ i : ℕ, (g ^ i) y = Complex.exp (ε * a) ^ i • y := by
      intro i
      induction i with
      | zero => simp
      | succ i hi => rw [pow_succ', Module.End.mul_apply, hi, map_smul, hgv a y hy, smul_smul,
          pow_succ]
    rw [hgp m, Complex.exp_nat_mul]
  have hTm : (B * g) ^ m = g ^ m := by rw [hBg.mul_pow, hAm, one_mul]
  have h1 : (B * g).maxGenEigenspace 1 ≤ V 0 := by
    refine fun y hy => Module.End.maxGenEigenspace_le_of_eq_smul (g ^ m) V ht
      (fun a => Complex.exp (m * (ε * a))) hgm 0 1 (fun a ha hb => hsmall a ha hb)
      (fun z hz => by simpa using hgm 0 z hz) ?_
    obtain ⟨k, hk⟩ := (mem_maxGenEigenspace _ _ _).1 hy
    refine (mem_maxGenEigenspace _ _ _).2 ⟨k, ?_⟩
    rw [one_smul] at hk ⊢
    rw [← hTm, ← geom_sum_mul,
      (show Commute (∑ i ∈ Finset.range m, (B * g) ^ i) (B * g - 1) from
        Commute.sum_left _ _ _ fun i _ =>
          ((Commute.refl _).pow_left i).sub_right (Commute.one_right _)).mul_pow,
      Module.End.mul_apply, hk, map_zero]
  have h2 : (B * g).maxGenEigenspace 1 ≤ eigenspace B 1 ⊓ V 0 := by
    intro y hy
    refine ⟨?_, h1 hy⟩
    obtain ⟨k, hk⟩ := (mem_maxGenEigenspace _ _ _).1 hy
    rw [one_smul] at hk
    have hstep : ∀ i : ℕ, ((B * g - 1) ^ i) y = ((B - 1) ^ i) y ∧ ((B - 1) ^ i) y ∈ V 0 := by
      intro i
      induction i with
      | zero => exact ⟨rfl, h1 hy⟩
      | succ i hi =>
        obtain ⟨e, hV⟩ := hi
        constructor
        · rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, e]
          simp [hgv 0 _ hV]
        · rw [pow_succ', Module.End.mul_apply]
          exact sub_mem (hBV 0 _ hV) hV
    rw [SetLike.mem_coe, mem_eigenspace_iff, one_smul]
    refine Module.End.apply_eq_self_of_pow_eq_one B hm hAm ((mem_maxGenEigenspace _ _ _).2 ⟨k, ?_⟩)
    rw [one_smul, ← (hstep k).1, hk]
  have h3 := rank_le_finrank_maxGenEigenspace_one
    (fun u => (G (u * ε)).trans (A u))
    (fun y => by simp [hG0, h0])
    (fun y ξ => differentiable_comp_path A (fun u => G (u * ε)) hA
      (differentiable_comp_affine G hGd ε) y ξ) 1
  refine h3.trans (Submodule.finrank_mono (le_trans (le_of_eq ?_) h2))
  congr 1
  ext y
  simp [B, g]

end LieAlgebra
