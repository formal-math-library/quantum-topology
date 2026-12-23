/-
The inverse of a conditional expectation at the operators of Connes.
-/
import Canon.Lemmas.FurtherNotions.KosakiIndex.Weight

/-!
# The inverse at the operators of Connes

For a weight `φ` on `N` and a vector `ξ` the inverse of `E` carries `θ^φ(ξ, ξ)` to
`θ^(φ ∘ E)(ξ, ξ)`.

## Main results

* `FurtherNotions.kosakiIndex.inverseWeight_eq_spatialForm`: this formula.
-/

open scoped InnerProductSpace ENNReal NNReal
open Filter Topology VonNeumannAlgebra

noncomputable section

namespace FurtherNotions.kosakiIndex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)}
  {φ : (H →L[ℂ] H) → ℝ≥0∞} {ι : Type*}

namespace IsNormalWeight

/-- A weight vanishes at `0`. -/
theorem map_zero (hφ : IsNormalWeight N φ) : φ 0 = 0 := by
  simpa using hφ.map_smul 0 (zero_mem N) le_rfl

/-- A weight is monotone. -/
theorem mono (hφ : IsNormalWeight N φ) {x y : H →L[ℂ] H} (hx : x ∈ N) (hy : y ∈ N) (h0 : 0 ≤ x)
    (h : x ≤ y) : φ x ≤ φ y := by
  have := hφ.map_add hx (sub_mem hy hx) h0 (sub_nonneg.2 h)
  rw [add_sub_cancel] at this
  exact this ▸ le_self_add

/-- A weight of a finite sum. -/
theorem map_sum (hφ : IsNormalWeight N φ) (s : Finset ι) {x : ι → H →L[ℂ] H}
    (hx : ∀ i ∈ s, x i ∈ N) (h0 : ∀ i ∈ s, 0 ≤ x i) : φ (∑ i ∈ s, x i) = ∑ i ∈ s, φ (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hφ.map_zero
  | insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at hx h0
    rw [Finset.sum_insert hi, Finset.sum_insert hi, hφ.map_add hx.1 (sum_mem hx.2)
      h0.1 (Finset.sum_nonneg h0.2), ih hx.2 h0.2]

end IsNormalWeight

variable [Fintype ι]

/-- A finite sum of suprema is bounded by a bound for all choices. -/
theorem sum_iSup_le {J : Type*} [Nonempty J] {f : ι → J → ℝ≥0∞} {S : ℝ≥0∞}
    (h : ∀ g : ι → J, ∑ i, f i (g i) ≤ S) : ∑ i, ⨆ j, f i j ≤ S := by
  classical
  have h1 : ∀ i, ⨆ j, f i j = ⨆ g : ι → J, f i (g i) := fun i =>
    ((Function.surjective_eval (β := fun _ => J) i).iSup_comp (f i)).symm
  simp only [h1]
  rw [ENNReal.finsetSum_iSup fun g g' => ?_]
  · exact iSup_le h
  · refine ⟨fun i => if f i (g i) ≤ f i (g' i) then g' i else g i, fun i => ?_⟩
    by_cases hi : f i (g i) ≤ f i (g' i)
    · simp only [hi, if_true, le_refl, and_self]
    · simp only [hi, if_false, le_refl, true_and]
      exact (not_le.1 hi).le

/-- The defining inequality of a contractive row for coefficients in `N`. -/
theorem IsContractiveRow.map_star_sum_mul_sum_le (hE : Subfactor.IsExpectation N M E)
    {b : ι → H →L[ℂ] H} (hb : IsContractiveRow M E b) {m : ι → H →L[ℂ] H} (hm : ∀ i, m i ∈ N) :
    E (star (∑ i, b i * m i) * ∑ i, b i * m i) ≤ ∑ i, star (m i) * m i := by
  have hx : ∑ i, b i * m i ∈ M := sum_mem fun i _ => mul_mem (hb.mem i) (hE.le (hm i))
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  refine ⟨(isSelfAdjoint_sum _ fun i _ => IsSelfAdjoint.star_mul_self _).sub
    (hE.isSelfAdjoint_map (mul_mem (star_mem hx) hx) (IsSelfAdjoint.star_mul_self _)), fun η => ?_⟩
  have h1 : ⟪η, E (star (∑ i, b i * m i) * ∑ i, b i * m i) η⟫_ℂ =
      ∑ i, ∑ j, ⟪m i η, E (star (b i) * b j) (m j η)⟫_ℂ := by
    rw [map_star_sum_mul_sum hE hb.mem hm hm, sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint (m i),
      ContinuousLinearMap.adjoint_inner_right]
  have h2 : (⟪η, (∑ i, star (m i) * m i) η⟫_ℂ).re = ∑ i, ‖m i η‖ ^ 2 := by
    rw [sum_apply, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint (m i),
      ContinuousLinearMap.adjoint_inner_right]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  have h3 := hb.le fun i => m i η
  rw [← h1, ← h2] at h3
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, inner_re_symm, inner_sub_right,
    map_sub]
  exact sub_nonneg.2 h3

/-- The operators of Connes for the composite with `E` bound the inverse from above. -/
theorem ofReal_rowForm_le_spatialForm (hE : Subfactor.IsExpectation N M E)
    (hφ : IsNormalWeight N φ) {ξ : H} {a : H →L[ℂ] H} (ha : 0 ≤ a)
    (h : ∀ η, ENNReal.ofReal (a.reApplyInnerSelf η) = spatialForm N φ ξ η)
    {b : ι → H →L[ℂ] H} (hb : IsContractiveRow M E b) (ζ : H) :
    ENNReal.ofReal (rowForm b a ζ) ≤ spatialForm M (φ ∘ E) ξ ζ := by
  let J := {n : H →L[ℂ] H // n ∈ N ∧ φ (star n * n) ≤ 1}
  have hJ : ∀ η, spatialForm N φ ξ η = ⨆ n : J, ‖⟪η, n.1 ξ⟫_ℂ‖ₑ ^ 2 := fun η => by
    simp only [spatialForm, J, iSup_subtype, iSup_and]
  have : Nonempty J := ⟨⟨0, zero_mem N, by simp [hφ.map_zero]⟩⟩
  rw [rowForm, ENNReal.ofReal_sum_of_nonneg fun i _ =>
    ((ContinuousLinearMap.nonneg_iff_isPositive _).1 ha).2 _]
  simp only [h, hJ]
  refine sum_iSup_le fun n => ?_
  -- the combination of the `bᵢ nᵢ` for which the bound is attained
  set t : ι → ℂ := fun i => ⟪star (b i) ζ, (n i).1 ξ⟫_ℂ with ht
  set W : ℝ := ∑ i, ‖t i‖ ^ 2 with hW
  have hsum : ∑ i, ‖t i‖ₑ ^ 2 = ENNReal.ofReal W := by
    rw [hW, ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [hsum]
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases hW0.eq_or_lt with h0 | h0
  · rw [← h0, ENNReal.ofReal_zero]; exact zero_le
  set c : ι → ℂ := fun i => starRingEnd ℂ (t i) / (√W : ℝ) with hc
  set m : ι → H →L[ℂ] H := fun i => c i • (n i).1 with hm
  have hmN : ∀ i, m i ∈ N := fun i => Subfactor.smul_mem_vonNeumann N _ (n i).2.1
  have hxM : ∑ i, b i * m i ∈ M := sum_mem fun i _ => mul_mem (hb.mem i) (hE.le (hmN i))
  have hW2 : (√W : ℝ) * √W = W := Real.mul_self_sqrt h0.le
  have hW3 : √W ≠ 0 := (Real.sqrt_pos.2 h0).ne'
  refine le_iSup₂_of_le (∑ i, b i * m i) hxM (le_iSup_of_le ?_ ?_)
  · have hmm : ∀ i, star (m i) * m i = ((‖c i‖₊ ^ 2 : ℝ≥0) : ℂ) • (star (n i).1 * (n i).1) := by
      intro i
      rw [hm, star_smul, smul_mul_smul_comm, ← starRingEnd_apply, Complex.conj_mul']
      push_cast
      rfl
    calc φ (E (star (∑ i, b i * m i) * ∑ i, b i * m i)) ≤ φ (∑ i, star (m i) * m i) :=
          hφ.mono (hE.map_mem (mul_mem (star_mem hxM) hxM))
            (sum_mem fun i _ => mul_mem (star_mem (hmN i)) (hmN i))
            (hE.map_nonneg (mul_mem (star_mem hxM) hxM) (star_mul_self_nonneg _))
            (hb.map_star_sum_mul_sum_le hE hmN)
      _ = ∑ i, φ (star (m i) * m i) := hφ.map_sum _
          (fun i _ => mul_mem (star_mem (hmN i)) (hmN i)) fun i _ => star_mul_self_nonneg _
      _ ≤ ∑ i, ((‖c i‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) := Finset.sum_le_sum fun i _ => by
          rw [hmm, hφ.map_smul _ (mul_mem (star_mem (n i).2.1) (n i).2.1)
            (star_mul_self_nonneg _)]
          exact mul_le_of_le_one_right' (n i).2.2
      _ = 1 := by
          have h1 : ∑ i, ‖c i‖₊ ^ 2 = 1 := NNReal.eq <| by
            push_cast
            simp only [hc, norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (Real.sqrt_nonneg W), div_pow, Real.sq_sqrt hW0, ← Finset.sum_div]
            exact div_self h0.ne'
          exact_mod_cast h1
  · have h1 : ⟪ζ, (∑ i, b i * m i) ξ⟫_ℂ = (√W : ℝ) := by
      have h2 : ∀ i, ⟪ζ, (b i * m i) ξ⟫_ℂ = ((‖t i‖ ^ 2 / √W : ℝ) : ℂ) := fun i => by
        rw [mul_apply_eq_comp, hm, smul_apply, map_smul, inner_smul_right,
          ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hc]
        change starRingEnd ℂ (t i) / (√W : ℝ) * t i = _
        rw [div_mul_eq_mul_div, Complex.conj_mul']
        push_cast
        rfl
      rw [sum_apply, inner_sum, Finset.sum_congr rfl fun i _ => h2 i, ← Complex.ofReal_sum,
        ← Finset.sum_div, ← hW, div_eq_of_eq_mul hW3 hW2.symm]
    rw [h1, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg W),
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg W), Real.sq_sqrt hW0]

open scoped ComplexOrder in
/-- The operators `1 - (1 - c h)^m` for a positive `h` and a small `c > 0` converge to a
projection onto the complement of the kernel of `h`. -/
private theorem exists_tendsto_one_sub_pow {h : H →L[ℂ] H} (hN : h ∈ N) (h0 : 0 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ (∀ m : ℕ, ‖1 - (1 - (c : ℂ) • h) ^ m‖ ≤ 1) ∧ ∃ q ∈ N, h * (1 - q) = 0 ∧
      ∀ ξ, Tendsto (fun m : ℕ => (1 - (1 - (c : ℂ) • h) ^ m) ξ) atTop (𝓝 (q ξ)) := by
  set c : ℝ := (‖h‖ + 1)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  set u : H →L[ℂ] H := 1 - (c : ℂ) • h with hu
  have hch0 : 0 ≤ (c : ℂ) • h := (ContinuousLinearMap.nonneg_iff_isPositive _).2
    (((ContinuousLinearMap.nonneg_iff_isPositive _).1 h0).smul_of_nonneg
      (Complex.zero_le_real.2 hc0.le))
  have hu0 : 0 ≤ u := by
    refine sub_nonneg.2 ((CStarAlgebra.norm_le_one_iff_of_nonneg _ hch0).1 ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0, hc, inv_mul_le_iff₀
      (by positivity)]
    linarith
  have hu1 : u ≤ 1 := sub_le_self _ hch0
  have hanti := CStarAlgebra.pow_antitone hu0 hu1
  have hp0 : ∀ m : ℕ, 0 ≤ u ^ m := CStarAlgebra.pow_nonneg hu0
  have hp1 : ∀ m : ℕ, u ^ m ≤ 1 := fun m => by simpa using hanti (Nat.zero_le m)
  refine ⟨c, hc0, fun m => (CStarAlgebra.norm_le_one_iff_of_nonneg _ (sub_nonneg.2 (hp1 m))).2
    (sub_le_self _ (hp0 m)), ?_⟩
  set s : Set (H →L[ℂ] H) := Set.range fun m : ℕ => 1 - u ^ m with hs
  have hmono : Monotone fun m : ℕ => 1 - u ^ m := fun m n hmn => sub_le_sub_left (hanti hmn) 1
  have huN : u ∈ N := sub_mem (one_mem N) (N.toStarSubalgebra.smul_mem hN _)
  have hsN : s ⊆ N := by
    rintro _ ⟨m, rfl⟩
    exact sub_mem (one_mem N) (pow_mem huN m)
  have hne : s.Nonempty := Set.range_nonempty _
  have hdir : DirectedOn (· ≤ ·) s := hmono.directed_le.directedOn_range
  obtain ⟨q, hq, hlim⟩ := exists_isLUB_and_tendsto_apply hne hdir
    ⟨1, by rintro _ ⟨m, rfl⟩; exact sub_le_self _ (hp0 m)⟩
  have hseq : ∀ ξ, Tendsto (fun m : ℕ => (1 - u ^ m) ξ) atTop (𝓝 (q ξ)) := fun ξ =>
    (hlim ξ).comp (tendsto_atTop_atTop.2 (fun ⟨_, m, hm⟩ => ⟨m, fun n hn =>
      Subtype.coe_le_coe.1 (hm ▸ hmono hn)⟩) :
      Tendsto (fun m : ℕ => (⟨1 - u ^ m, m, rfl⟩ : s)) atTop atTop)
  refine ⟨q, mem_of_isLUB N hsN hne hdir hq, ?_, hseq⟩
  ext ξ
  have h1 : q ξ = ξ - u (ξ - q ξ) := by
    refine tendsto_nhds_unique ((hseq ξ).comp (tendsto_add_atTop_nat 1)) ?_
    refine (tendsto_const_nhds.sub ((u.continuous.tendsto _).comp
      (tendsto_const_nhds.sub (hseq ξ)))).congr fun m => ?_
    simp only [Function.comp_apply, pow_succ', sub_apply, one_apply_eq_self, mul_apply_eq_comp,
      sub_sub_cancel]
  have h2 : (c : ℂ) • h (ξ - q ξ) = 0 := by
    have h3 : u (ξ - q ξ) = ξ - q ξ - (c : ℂ) • h (ξ - q ξ) := by
      rw [hu, sub_apply, one_apply_eq_self, smul_apply]
    rw [h3] at h1
    exact left_eq_add.1 (h1.trans (by abel))
  exact (smul_eq_zero.1 h2).resolve_left (Complex.ofReal_ne_zero.2 hc0.ne')

/-- A single element of `M` as a contractive row. -/
theorem isContractiveRow_unit {b : H →L[ℂ] H} (hb : b ∈ M)
    (h : ∀ v, (⟪v, E (star b * b) v⟫_ℂ).re ≤ ‖v‖ ^ 2) : IsContractiveRow M E fun _ : Unit => b where
  mem _ := hb
  le v := by simpa using h (v ())

/-- The operators of Connes for the composite with `E` bound the inverse from below. -/
theorem le_inverseWeight (hE : Subfactor.IsExpectation N M E) (hf : Subfactor.IsFaithfulOn M E)
    {ξ : H} {a : H →L[ℂ] H}
    (h : ∀ η, ENNReal.ofReal (a.reApplyInnerSelf η) = spatialForm N φ ξ η) {x : H →L[ℂ] H}
    (hx : x ∈ M) (hφx : φ (E (star x * x)) ≤ 1) (ζ : H) :
    ‖⟪ζ, x ξ⟫_ℂ‖ₑ ^ 2 ≤ inverseWeight M E a ζ := by
  have hxx : star x * x ∈ M := mul_mem (star_mem hx) hx
  set g := E (star x * x) with hg
  have hgN : g ∈ N := hE.map_mem hxx
  have hg0 : 0 ≤ g := hE.map_nonneg hxx (star_mul_self_nonneg x)
  obtain ⟨c, -, hc1, q, hqN, hgq, hlim⟩ := exists_tendsto_one_sub_pow hgN hg0
  set u : H →L[ℂ] H := 1 - (c : ℂ) • g with hu
  set k := CFC.sqrt g with hk
  have hkk : k * k = g := CFC.sqrt_mul_sqrt_self g hg0
  have hks : star k = k := (CFC.sqrt_nonneg g).isSelfAdjoint
  have hkN : k ∈ N := sqrt_mem _ hgN
  have hgs : star g = g := IsSelfAdjoint.of_nonneg hg0
  have huN : u ∈ N := sub_mem (one_mem N) (N.toStarSubalgebra.smul_mem hgN _)
  have hus : star u = u := by
    rw [hu, star_sub, star_one, star_smul, hgs, ← starRingEnd_apply, Complex.conj_ofReal]
  have hku : Commute k u := (Commute.one_right k).sub_right
    (Commute.smul_right (show k * g = g * k by rw [← hkk, mul_assoc]) _)
  have hxq : x * (1 - q) = 0 := by
    refine hf _ (mul_mem hx (sub_mem (one_mem M) (hE.le hqN))) ?_
    have h1 : 1 - q ∈ N := sub_mem (one_mem N) hqN
    rw [star_mul, show star (1 - q) * star x * (x * (1 - q)) = star (1 - q) * (star x * x) * (1 - q)
      by simp only [mul_assoc], hE.map_mul_mul (star_mem h1) hxx h1, ← hg, mul_assoc, hgq, mul_zero]
  have hstep : ∀ m : ℕ, ‖⟪ζ, x ((1 - u ^ m) ξ)⟫_ℂ‖ₑ ^ 2 ≤ inverseWeight M E a ζ := by
    intro m
    set S : H →L[ℂ] H := ∑ i ∈ Finset.range m, u ^ i
    have hSN : S ∈ N := sum_mem fun i _ => pow_mem huN i
    have hkS : Commute k S := Commute.sum_right _ _ _ fun i _ => hku.pow_right i
    set y : H →L[ℂ] H := (c : ℂ) • (S * k) with hy
    have hyN : y ∈ N := N.toStarSubalgebra.smul_mem (mul_mem hSN hkN) _
    have hys : star y = y := by
      have hSs : star S = S := by
        simp only [S, star_sum, star_pow, hus]
      rw [hy, star_smul, star_mul, hSs, hks, ← starRingEnd_apply, Complex.conj_ofReal, hkS.eq]
    have hyk : y * k = 1 - u ^ m := by
      rw [hy, smul_mul_assoc, mul_assoc, hkk, ← mul_smul_comm, ← geom_sum_mul_neg u m, hu,
        sub_sub_cancel]
    have hrow : IsContractiveRow M E fun _ : Unit => x * y := by
      have hky : k * y = 1 - u ^ m := by
        have h1 := congrArg star hyk
        rwa [star_mul, hys, hks, star_sub, star_one, star_pow, hus] at h1
      refine isContractiveRow_unit (mul_mem hx (hE.le hyN)) fun v => ?_
      have h1 : E (star (x * y) * (x * y)) = star (1 - u ^ m) * (1 - u ^ m) := by
        rw [star_mul, show star y * star x * (x * y) = star y * (star x * x) * y by
          simp only [mul_assoc], hE.map_mul_mul (star_mem hyN) hxx hyN, ← hg, ← hkk, ← hky,
          star_mul, hks]
        simp only [mul_assoc]
      rw [h1, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
      refine (inner_self_eq_norm_sq (𝕜 := ℂ) _).trans_le ?_
      exact pow_le_pow_left₀ (norm_nonneg _) (((1 - u ^ m).le_opNorm v).trans
        (mul_le_of_le_one_left (norm_nonneg _) (hc1 m))) 2
    have h1 : ⟪ζ, x ((1 - u ^ m) ξ)⟫_ℂ = ⟪star (x * y) ζ, k ξ⟫_ℂ := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left, ← hyk]
      rfl
    rw [h1]
    refine le_trans ?_ (hrow.ofReal_rowForm_le a ζ)
    rw [rowForm, Fintype.sum_unique, h]
    refine le_iSup₂_of_le k hkN (le_iSup_of_le ?_ le_rfl)
    rwa [hks, hkk]
  have hlim' : Tendsto (fun m : ℕ => ‖⟪ζ, x ((1 - u ^ m) ξ)⟫_ℂ‖ₑ ^ 2) atTop
      (𝓝 (‖⟪ζ, x (q ξ)⟫_ℂ‖ₑ ^ 2)) :=
    (((ENNReal.continuous_pow 2).comp continuous_enorm).tendsto _).comp
      (tendsto_const_nhds.inner ((x.continuous.tendsto _).comp (hlim ξ)))
  have hxξ : x (q ξ) = x ξ := by
    have h1 := congrArg (fun A : H →L[ℂ] H => A ξ) hxq
    exact (sub_eq_zero.1 (by simpa using h1)).symm
  rw [← hxξ]
  exact le_of_tendsto' hlim' hstep

/-- **The formula of Kosaki.** The inverse of `E` carries `θ^φ(ξ, ξ)` to `θ^(φ ∘ E)(ξ, ξ)`. -/
theorem inverseWeight_eq_spatialForm (hE : Subfactor.IsExpectation N M E)
    (hf : Subfactor.IsFaithfulOn M E) (hφ : IsNormalWeight N φ) {ξ : H} {a : H →L[ℂ] H}
    (ha : 0 ≤ a) (h : ∀ η, ENNReal.ofReal (a.reApplyInnerSelf η) = spatialForm N φ ξ η) :
    inverseWeight M E a = spatialForm M (φ ∘ E) ξ := by
  funext ζ
  exact le_antisymm (iSup_le fun b => ofReal_rowForm_le_spatialForm hE hφ ha h b.2.2 ζ)
    (iSup₂_le fun x hx => iSup_le fun hφx => le_inverseWeight hE hf h hx hφx ζ)

end FurtherNotions.kosakiIndex

end
