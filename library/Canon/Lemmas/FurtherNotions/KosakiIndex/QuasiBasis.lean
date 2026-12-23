/-
Finite quasi-bases from the complete inequality of Pimsner and Popa.
-/
import Canon.Lemmas.FurtherNotions.KosakiIndex.Dilation
import Canon.Lemmas.FurtherNotions.KosakiIndex.OrthogonalFamily
import Canon.Lemmas.VonNeumann.FiniteFactor.AdjointContinuity
import Canon.Lemmas.VonNeumann.IsometryFamily

/-!
# The complete inequality gives a finite quasi-basis

Let `E` be a normal conditional expectation of `M` onto a factor `N` of any type, on a Hilbert
space of any size. If `E` satisfies the complete inequality of Pimsner and Popa, then `M` has a
finite quasi-basis for `E`.

A maximal orthonormal set in `M` is completed by one more element. If it is finite, this is the
quasi-basis. If it is infinite and `N` is an infinite factor, isometries of `N` put it together to
one element. It cannot be infinite over a finite factor: an orthonormal sequence tends strongly to
zero, because the adjoint is strongly continuous on bounded parts of `N`, and `E` is normal.

## Main results

* `FurtherNotions.kosakiIndex.exists_isQuasiBasis`: the quasi-basis.
-/

universe u

open Filter VonNeumannAlgebra Subfactor
open scoped InnerProductSpace Topology

namespace FurtherNotions.kosakiIndex

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)} {C : ℝ}

/-- Under the complete inequality the action of `M` on `H` is a bounded map of the dilation. -/
theorem IsDilation.exists_action {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {π : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K)} {V : H →L[ℂ] K}
    (D : IsDilation E π V) (hC : CompleteInequality M E C) (hC0 : 0 ≤ C) :
    ∃ T : K →L[ℂ] H, ∀ x v, T (π x (V v)) = (x : H →L[ℂ] H) v :=
  D.exists_extension (L := H) (fun x => (x : H →L[ℂ] H).toLinearMap) (C := Real.sqrt C)
    fun n x v => by
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
      rw [mul_pow, Real.sq_sqrt hC0, D.norm_sum_sq]
      exact hC n (fun i => x i) (fun i => (x i).2) v

/-- **Over a finite factor there is no orthonormal sequence.** -/
theorem IsOrthogonalFamily.false_of_isFiniteFactor [Nontrivial H] (hE : IsExpectation N M E)
    (hn : IsNormalOn M E) (hC : CompleteInequality M E C) (hC0 : 0 ≤ C) (hN : N.IsFiniteFactor)
    {m : ℕ → H →L[ℂ] H} (hm : IsOrthogonalFamily M E m) (h1 : ∀ i, E (star (m i) * m i) = 1) :
    False := by
  obtain ⟨K, _, _, _, π, V, D⟩ := exists_isDilation hE
  obtain ⟨T, hT⟩ := D.exists_action hC hC0
  let a : ℕ → M.toStarSubalgebra := fun i => ⟨m i, hm.mem i⟩
  have hEV : ∀ (x : M.toStarSubalgebra) v, E x v = V.adjoint (π x (V v)) := fun x v =>
    ext_inner_left ℂ fun w => by rw [ContinuousLinearMap.adjoint_inner_right, D.inner_eq]
  have hbound : ∀ i, ‖m i‖ ≤ Real.sqrt C := fun i => by
    refine (m i).opNorm_le_bound (Real.sqrt_nonneg _) fun v => ?_
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
    rw [mul_pow, Real.sq_sqrt hC0]
    simpa using hm.norm_sum_apply_sq_le hC hC0 {i} fun _ => v
  -- the adjoints tend to zero in the dilation
  have hstar : ∀ ξ : K, Tendsto (fun i => π (star (a i)) ξ) atTop (𝓝 0) := by
    intro ξ
    have hle : ∀ t : Finset ℕ, ∑ i ∈ t, ‖π (star (a i)) ξ‖ ^ 2 ≤ C * ‖ξ‖ ^ 2 := by
      intro t
      have e1 : ‖((∑ i ∈ t, a i * star (a i) : M.toStarSubalgebra) : H →L[ℂ] H)‖ ≤ C := by
        rw [AddSubmonoidClass.coe_finsetSum]
        exact hm.norm_sum_mul_star_le hC hC0 t
      have e3 : ⟪ξ, π (∑ i ∈ t, a i * star (a i)) ξ⟫_ℂ =
          ((∑ i ∈ t, ‖π (star (a i)) ξ‖ ^ 2 : ℝ) : ℂ) := by
        rw [map_sum, sum_apply, inner_sum, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
          ← ContinuousLinearMap.star_eq_adjoint, ← map_star, inner_self_eq_norm_sq_to_K]
        norm_cast
      have e4 := norm_inner_le_norm (𝕜 := ℂ) ξ (π (∑ i ∈ t, a i * star (a i)) ξ)
      rw [e3, Complex.norm_real, Real.norm_eq_abs] at e4
      calc ∑ i ∈ t, ‖π (star (a i)) ξ‖ ^ 2 ≤ _ := (le_abs_self _).trans e4
        _ ≤ ‖ξ‖ * (C * ‖ξ‖) := by
          gcongr
          exact ((π _).le_opNorm ξ).trans (mul_le_mul_of_nonneg_right
            ((norm_starAlgHom_le π _).trans e1) (norm_nonneg _))
        _ = C * ‖ξ‖ ^ 2 := by ring
    have hs := (summable_of_sum_le (fun i => sq_nonneg ‖π (star (a i)) ξ‖) hle).tendsto_atTop_zero
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have h2 := (Real.continuous_sqrt.tendsto 0).comp hs
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h2
  -- hence so do the compressions of the sequence
  have hcomp : ∀ ξ : K, Tendsto (fun i => V.adjoint (π (a i) ξ)) atTop (𝓝 0) := by
    have hπ : ∀ i, ‖π (a i)‖ ≤ Real.sqrt C := fun i => (norm_starAlgHom_le π _).trans (hbound i)
    refine tendsto_apply_zero_of_dense (T := fun i => V.adjoint ∘L π (a i))
      (r := ‖V.adjoint‖ * Real.sqrt C) (fun i => (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (hπ i) (norm_nonneg _))) D.dense_span fun ξ hξ => ?_
    change ξ ∈ Submodule.span ℂ _ at hξ
    induction hξ using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => simpa using hx.add hy
    | smul c x _ hx => simpa using hx.const_smul c
    | mem ξ h =>
      obtain ⟨⟨x, v⟩, rfl⟩ := h
      have e1 : ∀ i w, E (m i * x) w = V.adjoint (π (a i) (π x (V w))) := fun i w => by
        rw [← mul_apply_eq_comp, ← map_mul, ← hEV]
        rfl
      have hax : ∀ i, m i * (x : H →L[ℂ] H) ∈ M := fun i => mul_mem (hm.mem i) x.2
      refine (hN.tendsto_apply_of_tendsto_star_apply (y := fun i => E (m i * x))
        (C := ‖V.adjoint‖ * (Real.sqrt C * (‖π x‖ * ‖V‖))) (fun i => hE.map_mem (hax i))
        (fun i => ?_) (fun w => ?_) v).congr fun i => e1 i v
      · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
        rw [e1]
        calc ‖V.adjoint (π (a i) (π x (V w)))‖
            ≤ ‖V.adjoint‖ * (‖π (a i)‖ * (‖π x‖ * (‖V‖ * ‖w‖))) := by
              refine (V.adjoint.le_opNorm _).trans ?_
              gcongr
              refine ((π (a i)).le_opNorm _).trans ?_
              gcongr
              refine ((π x).le_opNorm _).trans ?_
              gcongr
              exact V.le_opNorm w
          _ ≤ ‖V.adjoint‖ * (Real.sqrt C * (‖π x‖ * (‖V‖ * ‖w‖))) := by
              gcongr
              exact hπ i
          _ = ‖V.adjoint‖ * (Real.sqrt C * (‖π x‖ * ‖V‖)) * ‖w‖ := by ring
      · have e2 : ∀ i, star (E (m i * x)) w = V.adjoint (π (star x) (π (star (a i)) (V w))) := by
          intro i
          rw [← hE.map_star (hax i), ← mul_apply_eq_comp, ← map_mul, ← hEV, star_mul]
          rfl
        simp only [e2]
        have h3 := ((V.adjoint ∘L π (star x)).continuous.tendsto 0).comp (hstar (V w))
        rwa [map_zero] at h3
  -- hence the sequence itself
  have hzero : ∀ ζ : H, Tendsto (fun i => m i ζ) atTop (𝓝 0) := by
    intro ζ
    refine (hcomp (T.adjoint ζ)).congr fun i => ?_
    refine ext_inner_left ℂ fun w => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, ← map_star, ContinuousLinearMap.adjoint_inner_right,
      hT]
    change ⟪star (m i) w, ζ⟫_ℂ = _
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  -- and the square lengths, which are one
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hlim := (D.isNormalMap hE hn).tendsto π (l := atTop) (g := fun i => star (a i) * a i)
    (g₀ := 0) (r := Real.sqrt C * Real.sqrt C) (Eventually.of_forall fun i => ?_) ?_ (V v) (V v)
  · have h2 : ∀ i, ⟪V v, π (star (a i) * a i) (V v)⟫_ℂ = ⟪v, v⟫_ℂ := fun i => by
      rw [D.inner_eq]
      change ⟪v, E (star (m i) * m i) v⟫_ℂ = _
      rw [h1, one_apply_eq_self]
    simp only [h2, map_zero, zero_apply, inner_zero_right] at hlim
    exact hv (inner_self_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hlim))
  · refine (norm_mul_le (star (m i)) (m i)).trans ?_
    rw [norm_star]
    exact mul_le_mul (hbound i) (hbound i) (norm_nonneg _) (Real.sqrt_nonneg _)
  · rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]
    intro x y
    have h3 := (hzero y).inner (hzero x) (𝕜 := ℂ)
    rw [inner_zero_left] at h3
    have h4 : ∀ i, ⟪m i y, m i x⟫_ℂ = ⟪y, (star (m i) * m i) x⟫_ℂ := fun i => by
      rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
    simp only [h4] at h3
    show Tendsto (fun i => ⟪y, (star (m i) * m i) x⟫_ℂ) atTop (𝓝 ⟪y, (0 : H →L[ℂ] H) x⟫_ℂ)
    rwa [zero_apply, inner_zero_right]

/-- Over an infinite factor an orthonormal family has isometries of `N` with orthogonal ranges as
indices. -/
theorem IsOrthogonalFamily.exists_isometries [Nontrivial H] (hE : IsExpectation N M E)
    (hC : CompleteInequality M E C) (hC0 : 0 ≤ C) (hN : N.IsFactorB) {v : H →L[ℂ] H} (hvN : v ∈ N)
    (hv : star v * v = 1) (hv' : v * star v ≠ 1) {ι : Type*} {b : ι → H →L[ℂ] H}
    (hb : IsOrthogonalFamily M E b) (h1 : ∀ i, E (star (b i) * b i) = 1) :
    ∃ u : ι → H →L[ℂ] H, (∀ i, u i ∈ N ∧ star (u i) * u i = 1) ∧
      ∀ i j, i ≠ j → star (u i) * u j = 0 := by
  have hbb : ∀ i, b i * star (b i) ∈ M := fun i => mul_mem (hb.mem i) (star_mem (hb.mem i))
  refine exists_isometry_family N hN hvN hv hv' (fun i => E (b i * star (b i)))
    (fun i => hE.map_mem (hbb i)) (fun i => hE.map_nonneg (hbb i) (mul_star_self_nonneg _))
    (fun i h => ?_) fun z => summable_of_sum_le (c := C * ‖z‖ ^ 2) (fun i =>
      ((ContinuousLinearMap.nonneg_iff_isPositive _).mp (hE.map_nonneg (hbb i)
        (mul_star_self_nonneg _))).re_inner_nonneg_right z) fun t => ?_
  · have h2 := hC.isFaithfulOn (star (b i)) (star_mem (hb.mem i)) (by rwa [star_star])
    have h3 := h1 i
    rw [h2, zero_mul, hE.map_zero] at h3
    exact zero_ne_one h3
  · have h4 : ∑ i ∈ t, b i * star (b i) ≤ algebraMap ℝ (H →L[ℂ] H) C :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ =>
        mul_star_self_nonneg (b i))).le_algebraMap_norm_self.trans
        (algebraMap_le_algebraMap.mpr (hb.norm_sum_mul_star_le hC hC0 t))
    have h5 : algebraMap ℝ (H →L[ℂ] H) C ∈ N := by
      rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul]
      exact smul_mem_vonNeumann N _ (one_mem N)
    have h6 := expectation_le_expectation hE (sum_mem fun i _ => hbb i) (hE.le h5) h4
    rw [hE.map_of_mem h5, hE.map_sum _ fun i _ => hbb i, ← sub_nonneg,
      ContinuousLinearMap.nonneg_iff_isPositive] at h6
    have h7 := h6.re_inner_nonneg_right z
    rw [sub_apply, inner_sub_right, sum_apply, inner_sum, map_sub, map_sum,
      Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, ← Complex.coe_smul,
      inner_smul_right, inner_self_eq_norm_sq_to_K, sub_nonneg] at h7
    refine h7.trans_eq ?_
    norm_cast
    exact Complex.re_ofReal_mul C _

/-- Over a factor some orthonormal set in `M` is completed by one more element. -/
theorem exists_orthonormal_set [Nontrivial H] (hE : IsExpectation N M E)
    (hC : CompleteInequality M E C) (hC0 : 0 ≤ C) (hN : N.IsFactorB) :
    ∃ (S : Set (H →L[ℂ] H)) (B : H →L[ℂ] H),
      IsOrthogonalFamily M E (fun o : Option S => o.elim B (↑)) ∧
      (∀ m ∈ S, E (star m * m) = 1) ∧
      ∀ x ∈ M, (∀ m ∈ S, E (star m * x) = 0) → E (star B * x) = 0 → x = 0 := by
  obtain ⟨S, hS⟩ := zorn_subset {S : Set (H →L[ℂ] H) | (∀ m ∈ S, m ∈ M ∧ E (star m * m) = 1) ∧
      ∀ m ∈ S, ∀ m' ∈ S, m ≠ m' → E (star m * m') = 0} fun c hc hchain => by
    refine ⟨⋃₀ c, ⟨fun p ⟨s, hs, hps⟩ => (hc hs).1 p hps, fun p hp q hq hne => ?_⟩,
      fun s hs => Set.subset_sUnion_of_mem hs⟩
    obtain ⟨s, hs, hps⟩ := hp
    obtain ⟨t, ht, hqt⟩ := hq
    rcases hchain.total hs ht with h | h
    · exact (hc ht).2 p (h hps) q hqt hne
    · exact (hc hs).2 p hps q (h hqt) hne
  obtain ⟨hS1, hS2⟩ := hS.1
  obtain ⟨B, hBM, hp, hSB, hB⟩ := exists_completing_element hE hC hC0 hN fun m hm => (hS1 m hm).1
  have hBS : ∀ m ∈ S, E (star B * m) = 0 := fun m hm => by
    have h := hE.map_star (mul_mem (star_mem (hS1 m hm).1) hBM)
    rwa [hSB m hm, star_zero, star_mul, star_star] at h
  refine ⟨S, B, ⟨?_, ?_, ?_⟩, fun m hm => (hS1 m hm).2, hB.resolve_left fun h1 => ?_⟩
  · rintro (_ | m)
    exacts [hBM, (hS1 m m.2).1]
  · rintro (_ | m)
    exacts [hp, (hS1 m m.2).2 ▸ .one _]
  · rintro (_ | m) (_ | m') h
    exacts [absurd rfl h, hBS m' m'.2, hSB m m.2,
      hS2 m m.2 m' m'.2 fun h' => h (congrArg some (Subtype.ext h'))]
  · -- an element with `E (B⋆ B) = 1` would belong to the set
    have hmem : B ∈ S := by
      refine hS.2 (y := insert B S) ⟨fun m hm => ?_, fun m hm m' hm' hne => ?_⟩
        (Set.subset_insert _ _) (Set.mem_insert _ _)
      · rcases hm with rfl | hm
        · exact ⟨hBM, h1⟩
        · exact hS1 m hm
      · rcases hm with rfl | hm <;> rcases hm' with rfl | hm'
        · exact absurd rfl hne
        · exact hBS m' hm'
        · exact hSB m hm
        · exact hS2 m hm m' hm' hne
    exact one_ne_zero (h1.symm.trans (hSB B hmem))

/-- **A finite quasi-basis from the complete inequality.** A normal conditional expectation onto a
factor of any type that satisfies the complete inequality of Pimsner and Popa has a finite
quasi-basis. -/
theorem exists_isQuasiBasis (hN : N.IsFactorB) (hE : IsExpectation N M E) (hn : IsNormalOn M E)
    (hC : CompleteInequality M E C) :
    ∃ (n : ℕ) (b : Fin n → H →L[ℂ] H), IsQuasiBasis M E b := by
  classical
  rcases subsingleton_or_nontrivial H with hH | hH
  · exact ⟨0, Fin.elim0, fun i => i.elim0, fun x _ => Subsingleton.elim _ _⟩
  suffices h : ∃ (ι : Type u) (_ : Fintype ι) (b : ι → H →L[ℂ] H), IsQuasiBasis M E b by
    obtain ⟨ι, _, b, hb⟩ := h
    exact ⟨Fintype.card ι, b ∘ (Fintype.equivFin ι).symm, hb.reindex _⟩
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  replace hC : CompleteInequality M E (max C 0) := fun n x hx v =>
    (hC n x hx v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (re_sum_inner_expectation_nonneg hE x hx v))
  obtain ⟨S, B, hfam, hS1, hB⟩ := exists_orthonormal_set hE hC hC0 hN
  rcases S.finite_or_infinite with hfin | hinf
  · have := hfin.fintype
    exact ⟨Option S, inferInstance, _, hfam.isQuasiBasis hE hC.isFaithfulOn fun x hx h =>
      hB x hx (fun m hm => h (some ⟨m, hm⟩)) (h none)⟩
  have hfamS : IsOrthogonalFamily M E fun m : S => (m : H →L[ℂ] H) :=
    ⟨fun m => hfam.mem (some m), fun m => hfam.isStarProjection (some m), fun m m' h =>
      hfam.map_eq_zero (some m) (some m') fun h' => h (Option.some_injective _ h')⟩
  -- an infinite set needs an infinite factor
  obtain ⟨v, hvN, hv, hv'⟩ : ∃ v ∈ N, star v * v = 1 ∧ v * star v ≠ 1 := by
    by_contra hcon
    push Not at hcon
    let r := Set.Infinite.natEmbedding S hinf
    exact IsOrthogonalFamily.false_of_isFiniteFactor hE hn hC hC0 ⟨hN, hcon⟩
      (m := fun n => (r n : H →L[ℂ] H)) ⟨fun n => hfamS.mem _, fun n => hfamS.isStarProjection _,
        fun i j h => hfamS.map_eq_zero _ _ fun h' => h (r.injective h')⟩ fun n => hS1 _ (r n).2
  -- isometries of `N` put the set together to one element
  obtain ⟨w, hw, hw0⟩ := hfamS.exists_isometries hE hC hC0 hN hvN hv hv' fun m => hS1 m m.2
  obtain ⟨B', hB'M, hp', hB'w, -, hB'0⟩ := hfamS.exists_assembled hE hC hC0 (w := w)
    (fun m => (hw m).1) (fun m => by rw [(hw m).2, hS1 m m.2]) hw0
  have h1 : E (star B * B') = 0 := hB'0 _ (star_mem (hfam.mem none)) fun m =>
    hfam.map_eq_zero none (some m) (Option.some_ne_none m).symm
  have h2 : E (star B' * B) = 0 := by
    have h := hE.map_star (mul_mem (star_mem (hfam.mem none)) hB'M)
    change E (star (star B * B')) = star (E (star B * B')) at h
    rwa [h1, star_zero, star_mul, star_star] at h
  refine ⟨ULift Bool, inferInstance, fun o => bif o.down then B else B',
    IsOrthogonalFamily.isQuasiBasis ⟨?_, ?_, ?_⟩ hE hC.isFaithfulOn fun x hx h =>
      hB x hx (fun m hm => ?_) (h ⟨true⟩)⟩
  · rintro ⟨_ | _⟩
    exacts [hB'M, hfam.mem none]
  · rintro ⟨_ | _⟩
    exacts [hp', hfam.isStarProjection none]
  · rintro ⟨_ | _⟩ ⟨_ | _⟩ h
    exacts [absurd rfl h, h2, h1, absurd rfl h]
  · have h3 : E (star B' * x) = 0 := h ⟨false⟩
    have h4 : star m = star (w ⟨m, hm⟩) * star B' := by rw [← star_mul, hB'w]
    rw [h4, mul_assoc, hE.map_mul_left (star_mem (hw _).1) (mul_mem (star_mem hB'M) hx), h3,
      mul_zero]

end FurtherNotions.kosakiIndex
