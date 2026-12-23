/-
Linear maps of finite order and positive determinant of a three-dimensional real vector space.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Linear maps of finite order in dimension three are rotations

A linear map `A` of a three-dimensional real vector space with `A ^ n = 1` and positive
determinant that is not the identity is, in suitable coordinates `ℝ × ℂ`, the rotation
`(t, z) ↦ (t, ζ z)` for an `n`-th root of unity `ζ ≠ 1`.  No inner product is used.

## Main results

* `LinearMap.exists_fixed_of_pow_eq_one`: in odd dimension a linear map of finite order and
  positive determinant fixes a non-zero vector.
* `LinearMap.exists_rotation_coordinates`: the coordinates `ℝ × ℂ`.
-/

open Module

namespace LinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In odd dimension a linear map of finite order and positive determinant fixes a non-zero
vector: its characteristic polynomial changes sign on the positive reals, and the only positive
real `λ` with `λ ^ n = 1` is `1`. -/
theorem exists_fixed_of_pow_eq_one (hodd : Odd (finrank ℝ E)) {A : E →ₗ[ℝ] E} {n : ℕ}
    (hn : n ≠ 0) (hA : A ^ n = 1) (hdet : 0 < A.det) : ∃ v, v ≠ 0 ∧ A v = v := by
  have hc : Continuous fun t : ℝ => (t • (1 : E →ₗ[ℝ] E) - A).det := by
    let b := Module.finBasis ℝ E
    simp only [← LinearMap.det_toMatrix b, map_sub, map_smul]
    fun_prop
  have hc' : Continuous fun s : ℝ => ((1 : E →ₗ[ℝ] E) - s • A).det := by
    let b := Module.finBasis ℝ E
    simp only [← LinearMap.det_toMatrix b, map_sub, map_smul]
    fun_prop
  set f : ℝ → ℝ := fun t => (t • (1 : E →ₗ[ℝ] E) - A).det with hf
  have h0 : f 0 < 0 := by
    have : f 0 = (-1) ^ finrank ℝ E * A.det := by
      rw [← LinearMap.det_smul, hf]; simp
    rw [this, hodd.neg_one_pow]; linarith
  obtain ⟨t, ht0, htpos⟩ : ∃ t : ℝ, 0 < t ∧ 0 < f t := by
    have h1 : ∀ᶠ s in nhds (0 : ℝ), 0 < ((1 : E →ₗ[ℝ] E) - s • A).det :=
      hc'.continuousAt.eventually (lt_mem_nhds (by simp))
    obtain ⟨s, hs, hs0⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), s ∈ Set.Ioi 0)).exists
    refine ⟨s⁻¹, inv_pos.2 hs0, ?_⟩
    have : s⁻¹ • (1 : E →ₗ[ℝ] E) - A = s⁻¹ • ((1 : E →ₗ[ℝ] E) - s • A) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ (ne_of_gt hs0), one_smul]
    show 0 < (s⁻¹ • (1 : E →ₗ[ℝ] E) - A).det
    rw [this, LinearMap.det_smul]
    have : 0 < s⁻¹ := inv_pos.2 hs0
    positivity
  obtain ⟨r, ⟨hr0, -⟩, hr⟩ := intermediate_value_Ioo ht0.le hc.continuousOn ⟨h0, htpos⟩
  have hker : LinearMap.ker (r • (1 : E →ₗ[ℝ] E) - A) ≠ ⊥ := (LinearMap.bot_lt_ker_of_det_eq_zero hr).ne'
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hAv : A v = r • v := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      sub_eq_zero] at hv
    exact hv.symm
  have hpow : ∀ k : ℕ, (A ^ k) v = r ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hAv, smul_smul, pow_succ]
  have hrn : r ^ n = 1 := by
    have h := hpow n
    rw [hA, Module.End.one_apply] at h
    exact (smul_left_injective ℝ hv0 ((one_smul ℝ v).trans h)).symm
  exact ⟨v, hv0, by rw [hAv, (pow_eq_one_iff_of_nonneg hr0.le hn).1 hrn, one_smul]⟩

/-- **A linear map of finite order and positive determinant in dimension three is a rotation.**
There are coordinates in `ℝ × ℂ` in which it multiplies `ℂ` by an `n`-th root of unity other than
`1`, written `exp (2πi k / n)`, unless it is the identity. -/
theorem exists_rotation_coordinates (hdim : finrank ℝ E = 3) {A : E →ₗ[ℝ] E} {n : ℕ}
    (hn : n ≠ 0) (hA : A ^ n = 1) (hdet : 0 < A.det) (hne : A ≠ 1) :
    ∃ (L : E ≃L[ℝ] ℝ × ℂ) (k : ℕ), k ≠ 0 ∧ k < n ∧ ∀ v, L (A v) =
      ((L v).1, Complex.exp (2 * Real.pi * Complex.I * (k / n)) * (L v).2) := by
  -- the projection onto the fixed vectors
  set P : E →ₗ[ℝ] E := (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, A ^ i with hP
  have hAP : A * P = P := by
    have h1 : (A - 1) * ∑ i ∈ Finset.range n, A ^ i = 0 := by rw [mul_geom_sum, hA, sub_self]
    rw [sub_mul, one_mul, sub_eq_zero] at h1
    rw [hP, mul_smul_comm, h1]
  have hPA : P * A = P := by
    have h1 : (∑ i ∈ Finset.range n, A ^ i) * (A - 1) = 0 := by rw [geom_sum_mul, hA, sub_self]
    rw [mul_sub, mul_one, sub_eq_zero] at h1
    rw [hP, smul_mul_assoc, h1]
  have hfix : ∀ v, A v = v → P v = v := by
    intro v hv
    have : ∀ i : ℕ, (A ^ i) v = v := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih => rw [pow_succ', Module.End.mul_apply, ih, hv]
    rw [hP, LinearMap.smul_apply, LinearMap.sum_apply]
    simp only [this, Finset.sum_const, Finset.card_range]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hn), one_smul]
  have hAPv : ∀ v, A (P v) = P v := fun v => LinearMap.congr_fun hAP v
  have hPAv : ∀ v, P (A v) = P v := fun v => LinearMap.congr_fun hPA v
  have hPP : ∀ v, P (P v) = P v := fun v => hfix _ (hAPv v)
  set V := LinearMap.range P with hV
  set W := LinearMap.ker P with hW
  have hrank : finrank ℝ V + finrank ℝ W = 3 := hdim ▸ P.finrank_range_add_finrank_ker
  have hWA : ∀ w ∈ W, A w ∈ W := fun w hw => by
    rw [hW, LinearMap.mem_ker, hPAv]; exact hw
  have hW0 : ∀ w ∈ W, A w = w → w = 0 := fun w hw h => (hfix w h).symm.trans hw
  -- a fixed vector
  obtain ⟨e, he0, hAe⟩ := exists_fixed_of_pow_eq_one (by rw [hdim]; decide) hn hA hdet
  have hPe : P e = e := hfix e hAe
  -- the rotated plane is two-dimensional
  have hW2 : finrank ℝ W = 2 := by
    have hVpos : 1 ≤ finrank ℝ V :=
      Submodule.one_le_finrank_iff.2 fun h => he0 (by
        have : e ∈ V := ⟨e, hPe⟩
        rw [h] at this
        exact this)
    by_contra hcon
    have hW1 : finrank ℝ W ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hW1 with h | h
    · apply hne
      ext v
      have : v - P v ∈ W := by rw [hW, LinearMap.mem_ker, map_sub, hPP, sub_self]
      rw [Submodule.finrank_eq_zero.1 h, Submodule.mem_bot, sub_eq_zero] at this
      rw [this, hAPv, Module.End.one_apply]
    · obtain ⟨z, hz, hspan⟩ := finrank_eq_one_iff'.1 h
      obtain ⟨c, hc⟩ := hspan ⟨A z, hWA z z.2⟩
      have hc' : A z = c • (z : E) := (congrArg Subtype.val hc).symm
      have hz' : (z : E) ≠ 0 := fun h => hz (Subtype.ext h)
      have hpow : ∀ i : ℕ, (A ^ i) z = c ^ i • (z : E) := by
        intro i
        induction i with
        | zero => simp
        | succ i ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hc', smul_smul, pow_succ]
      have hcn : c ^ n = 1 := by
        have h := hpow n
        rw [hA, Module.End.one_apply] at h
        exact (smul_left_injective ℝ hz' ((one_smul ℝ (z : E)).trans h)).symm
      have hc1 : c ≠ 1 := fun h1 => hz' (hW0 z z.2 (by rw [hc', h1, one_smul]))
      have hcm : c = -1 := ((pow_eq_one_iff_cases.1 hcn).resolve_left hn).resolve_left hc1 |>.1
      obtain ⟨f₁, f₂, hf⟩ : ∃ f₁ f₂ : E, LinearIndependent ℝ ![(z : E), f₁, f₂] ∧
          A f₁ = f₁ ∧ A f₂ = f₂ := by
        have hV2 : finrank ℝ V = 2 := by omega
        let b := Module.finBasisOfFinrankEq ℝ V hV2
        refine ⟨b 0, b 1, ?_, ?_, ?_⟩
        · refine LinearIndependent.finCons ?_ ?_
          · rw [show ![(b 0 : E), b 1] = V.subtype ∘ b by funext i; fin_cases i <;> rfl]
            exact b.linearIndependent.map' V.subtype V.ker_subtype
          · intro hmem
            have : (z : E) ∈ V := Submodule.span_le.2 (by
              rintro _ ⟨i, rfl⟩; fin_cases i <;> simp) hmem
            obtain ⟨y, hy⟩ := this
            have hz0 : P (z : E) = 0 := z.2
            rw [← hy, hPP, hy] at hz0
            exact hz' hz0
        · obtain ⟨y, hy⟩ := (b 0).2; rw [← hy]; exact hAPv y
        · obtain ⟨y, hy⟩ := (b 1).2; rw [← hy]; exact hAPv y
      let B := basisOfLinearIndependentOfCardEqFinrank hf.1 (by simp [hdim])
      have hB : ⇑B = ![(z : E), f₁, f₂] := coe_basisOfLinearIndependentOfCardEqFinrank _ _
      have hM : LinearMap.toMatrix B B A = Matrix.diagonal ![-1, 1, 1] := by
        apply Matrix.ext
        intro i j
        rw [LinearMap.toMatrix_apply]
        have hj : A (B j) = (![-1, 1, 1] : Fin 3 → ℝ) j • B j := by
          rw [hB]; fin_cases j <;> simp [hc', hcm, hf.2.1, hf.2.2]
        rw [hj, map_smul, B.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
          Matrix.diagonal_apply]
        by_cases hij : j = i
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      rw [← LinearMap.det_toMatrix B, hM, Matrix.det_diagonal, Fin.prod_univ_three] at hdet
      simp at hdet; linarith
  -- `u`, `v` in the plane with `A u = a u - b v`, `A v = b u + a v`
  obtain ⟨u, v, a, b, hu, hv, hind, hAu, hAv⟩ : ∃ (u v : E) (a b : ℝ), u ∈ W ∧ v ∈ W ∧
      LinearIndependent ℝ ![u, v] ∧ A u = a • u - b • v ∧ A v = b • u + a • v := by
    by_cases hscalar : ∀ w ∈ W, ∃ c : ℝ, A w = c • w
    · let B := Module.finBasisOfFinrankEq ℝ W hW2
      have hind : LinearIndependent ℝ ![(B 0 : E), B 1] := by
        rw [show ![(B 0 : E), B 1] = W.subtype ∘ B by funext i; fin_cases i <;> rfl]
        exact B.linearIndependent.map' W.subtype W.ker_subtype
      have hval : ∀ w ∈ W, A w = (-1 : ℝ) • w := by
        intro w hw
        rcases eq_or_ne w 0 with rfl | hw0
        · simp
        obtain ⟨c, hc⟩ := hscalar w hw
        have hpow : ∀ i : ℕ, (A ^ i) w = c ^ i • w := by
          intro i
          induction i with
          | zero => simp
          | succ i ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hc, smul_smul, pow_succ]
        have hcn : c ^ n = 1 := by
          have h := hpow n
          rw [hA, Module.End.one_apply] at h
          exact (smul_left_injective ℝ hw0 ((one_smul ℝ w).trans h)).symm
        have hc1 : c ≠ 1 := fun h1 => hw0 (hW0 w hw (by rw [hc, h1, one_smul]))
        rw [hc, ((pow_eq_one_iff_cases.1 hcn).resolve_left hn).resolve_left hc1 |>.1]
      exact ⟨_, _, -1, 0, (B 0).2, (B 1).2, hind, by simp [hval _ (B 0).2],
        by simp [hval _ (B 1).2]⟩
    push Not at hscalar
    obtain ⟨w, hw, hwc⟩ := hscalar
    have hw0 : w ≠ 0 := fun h => hwc 0 (by simp [h])
    have hind : LinearIndependent ℝ ![w, A w] :=
      (LinearIndependent.pair_iff' hw0).2 fun c h => hwc c h.symm
    have hmem : A (A w) ∈ Submodule.span ℝ {w, A w} := by
      have hle : Submodule.span ℝ {w, A w} ≤ W :=
        Submodule.span_le.2 (Set.insert_subset hw (Set.singleton_subset_iff.2 (hWA w hw)))
      rw [Submodule.eq_of_le_of_finrank_le hle]
      · exact hWA _ (hWA w hw)
      · rw [hW2, ← Matrix.range_cons_cons_empty w (A w) ![], finrank_span_eq_card hind]
        simp
    obtain ⟨p, q, hpq⟩ := Submodule.mem_span_pair.1 hmem
    have hfree : LinearIndependent ℝ ![e, w, A w] := by
      refine LinearIndependent.finCons hind fun hm => he0 ?_
      have : e ∈ W := Submodule.span_le.2 (by
        rintro _ ⟨i, rfl⟩; fin_cases i
        · exact hw
        · exact hWA w hw) hm
      rw [← hPe]; exact this
    let B := basisOfLinearIndependentOfCardEqFinrank hfree (by simp [hdim])
    have hB : ⇑B = ![e, w, A w] := coe_basisOfLinearIndependentOfCardEqFinrank _ _
    have hM : LinearMap.toMatrix B B A = !![1, 0, 0; 0, 0, p; 0, 1, q] := by
      have h0 : A (B 0) = B 0 := by rw [hB]; exact hAe
      have h1 : A (B 1) = B 2 := by rw [hB]; rfl
      have h2 : A (B 2) = p • B 1 + q • B 2 := by rw [hB]; exact hpq.symm
      apply Matrix.ext
      intro i j
      rw [LinearMap.toMatrix_apply]
      fin_cases j <;> fin_cases i <;> simp [h0, h1, h2, B.repr_self]
    have hp : A.det = -p := by
      rw [← LinearMap.det_toMatrix B, hM, Matrix.det_fin_three]; simp
    have hp1 : p = -1 := by
      have h : A.det ^ n = 1 := by rw [← map_pow, hA, map_one]
      have := (pow_eq_one_iff_of_nonneg hdet.le hn).1 h
      linarith [hp ▸ this]
    rw [hp1] at hpq
    have hA2 : A (A w) = -w + q • A w := by rw [← hpq]; simp
    have hq : q ^ 2 < 4 := by
      by_contra hge
      push Not at hge
      set r : ℝ := (q + Real.sqrt (q ^ 2 - 4)) / 2 with hr
      have hs : Real.sqrt (q ^ 2 - 4) ^ 2 = q ^ 2 - 4 := Real.sq_sqrt (by linarith)
      have hrq : r * r - q * r + 1 = 0 := by rw [hr]; linear_combination hs / 4
      set z : E := A w - (q - r) • w with hz
      have hzW : z ∈ W := W.sub_mem (hWA w hw) (W.smul_mem _ hw)
      have hz0 : z ≠ 0 := fun h => hwc _ (sub_eq_zero.1 h)
      have hAz : A z = r • z := by
        rw [hz, map_sub, map_smul, hA2, smul_sub, smul_smul,
          show r * (q - r) = 1 by linear_combination -hrq, one_smul, sub_smul]
        abel
      have hpow : ∀ i : ℕ, (A ^ i) z = r ^ i • z := by
        intro i
        induction i with
        | zero => simp
        | succ i ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hAz, smul_smul, pow_succ]
      have hrn : r ^ n = 1 := by
        have h := hpow n
        rw [hA, Module.End.one_apply] at h
        exact (smul_left_injective ℝ hz0 ((one_smul ℝ z).trans h)).symm
      have hr1 : r ≠ 1 := fun h1 => hz0 (hW0 z hzW (by rw [hAz, h1, one_smul]))
      have hrm : r = -1 := ((pow_eq_one_iff_cases.1 hrn).resolve_left hn).resolve_left hr1 |>.1
      have hqm : q = -2 := by rw [hrm] at hrq; linarith
      have hw' : ∀ i : ℕ, (A ^ i) w = ((-1 : ℝ) ^ i * (1 - i)) • w - ((-1 : ℝ) ^ i * i) • A w := by
        intro i
        induction i with
        | zero => simp
        | succ i ih =>
          rw [pow_succ', Module.End.mul_apply, ih, map_sub, map_smul, map_smul, hA2, hqm,
            pow_succ]
          push_cast
          module
      have h := hw' n
      rw [hA, Module.End.one_apply] at h
      have h2 := LinearIndependent.pair_iff.1 hind ((-1 : ℝ) ^ n * (1 - n) - 1)
        (-((-1 : ℝ) ^ n * n)) (by rw [sub_smul, neg_smul, one_smul]; linear_combination (norm := module) -h)
      rw [neg_eq_zero, mul_eq_zero] at h2
      exact h2.2.elim (pow_ne_zero _ (by norm_num)) (by exact_mod_cast hn)
    set a : ℝ := q / 2 with ha
    set s : ℝ := Real.sqrt (1 - a ^ 2) with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 (by rw [ha]; linarith)
    have hs2 : s ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by rw [ha]; linarith)
    refine ⟨w, s⁻¹ • (a • w - A w), a, s, hw,
      W.smul_mem _ (W.sub_mem (W.smul_mem _ hw) (hWA w hw)), ?_, ?_, ?_⟩
    · rw [LinearIndependent.pair_iff]
      intro x y hxy
      have h := LinearIndependent.pair_iff.1 hind (x + y * s⁻¹ * a) (-(y * s⁻¹))
        (by linear_combination (norm := module) hxy)
      have hy : y = 0 := by simpa [hs0.ne'] using h.2
      exact ⟨by simpa [hy] using h.1, hy⟩
    · rw [smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]; abel
    · have hs' : s = s⁻¹ * (1 - a ^ 2) := by rw [← hs2]; field_simp
      rw [map_smul, map_sub, map_smul, hA2, show q = 2 * a by rw [ha]; ring]
      nth_rw 2 [hs']
      module
  -- the coordinates
  let J : ℝ × ℂ →ₗ[ℝ] E :=
    { toFun := fun p => p.1 • e + (p.2.re • u - p.2.im • v)
      map_add' := fun p p' => by
        simp only [Prod.fst_add, Prod.snd_add, Complex.add_re, Complex.add_im]
        module
      map_smul' := fun c p => by
        simp only [Prod.smul_fst, Prod.smul_snd, Complex.smul_re, Complex.smul_im, smul_eq_mul,
          RingHom.id_apply]
        module }
  have hinj : Function.Injective J := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    have hp' : p.1 • e + (p.2.re • u - p.2.im • v) = 0 := hp
    have h1 := congrArg P hp'
    rw [map_add, map_sub, map_smul, map_smul, map_smul, hPe, show P u = 0 from hu,
      show P v = 0 from hv, map_zero] at h1
    have ht : p.1 = 0 := by simpa [he0] using h1
    rw [ht, zero_smul, zero_add] at hp'
    have h2 := LinearIndependent.pair_iff.1 hind p.2.re (-p.2.im)
      (by rw [neg_smul]; linear_combination (norm := module) hp')
    exact Prod.ext ht (Complex.ext h2.1 (neg_eq_zero.1 h2.2))
  have hdim' : finrank ℝ (ℝ × ℂ) = finrank ℝ E := by
    rw [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex, hdim]
  let L : E ≃L[ℝ] ℝ × ℂ := (LinearEquiv.ofInjectiveOfFinrankEq J hinj hdim').toContinuousLinearEquiv.symm
  have hJ : ∀ p, L (J p) = p := fun p => L.apply_symm_apply p
  have hL : ∀ x, L (A x) = ((L x).1, (⟨a, b⟩ : ℂ) * (L x).2) := by
    intro x
    obtain ⟨p, rfl⟩ : ∃ p, J p = x := ⟨L x, show L.symm (L x) = x from L.symm_apply_apply x⟩
    have h1 : L (J p) = p := hJ p
    have h2 : A (J p) = J (p.1, (⟨a, b⟩ : ℂ) * p.2) := by
      show A (p.1 • e + (p.2.re • u - p.2.im • v)) = _
      simp only [map_add, map_sub, map_smul, hAe, hAu, hAv, J, LinearMap.coe_mk, AddHom.coe_mk,
        Complex.mul_re, Complex.mul_im]
      module
    rw [h2, h1]
    exact hJ _
  have hpow : ∀ (i : ℕ) x, L ((A ^ i) x) = ((L x).1, (⟨a, b⟩ : ℂ) ^ i * (L x).2) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro x
      rw [pow_succ', Module.End.mul_apply, hL, ih, pow_succ', mul_assoc]
  have hζ : (⟨a, b⟩ : ℂ) ^ n = 1 := by
    have := hpow n (L.symm (0, 1))
    rw [hA, Module.End.one_apply, L.apply_symm_apply] at this
    simpa using (congrArg Prod.snd this).symm
  have : NeZero n := ⟨hn⟩
  obtain ⟨k, hk, hk'⟩ := (Complex.mem_rootsOfUnity n
    (Units.mk0 _ (fun h : (⟨a, b⟩ : ℂ) = 0 => by rw [h, zero_pow hn] at hζ; exact zero_ne_one hζ))).1
    (Units.ext hζ)
  refine ⟨L, k, ?_, hk, fun x => by rw [hL]; simp only [Units.val_mk0] at hk'; rw [hk']⟩
  rintro rfl
  apply hne
  ext x
  apply L.injective
  rw [hL, Module.End.one_apply]
  simp only [Units.val_mk0] at hk'
  rw [← hk']
  simp

end LinearMap
