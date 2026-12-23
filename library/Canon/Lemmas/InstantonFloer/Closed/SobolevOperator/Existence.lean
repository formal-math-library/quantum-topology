/-
The linearised flow equation is a bounded operator between Sobolev spaces.
-/
import Canon.Lemmas.InstantonFloer.Closed.SobolevOperator
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The operator between Sobolev spaces exists

Along every trajectory and for all weights the linearised flow equation is a bounded operator from
the sections of class `L²_1` to the forms of class `L²`.

## Main results

* `InstantonFloer.Closed.exists_sobolevSpaces`: the completions of the sections.
* `InstantonFloer.Closed.exists_isSobolevOperator`: **the operator.**
-/

open Set Module Filter Topology MeasureTheory UniformSpace
open FarTopology.InstantonClosed FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace InstantonFloer.Closed

section Completion

variable {V H : Type} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Continuous paths with compact support have classes in `L²`. -/
private theorem exists_l2Map (R : V →ₗ[ℝ] ℝ → H) (hc : ∀ u, Continuous (R u))
    (hs : ∀ u, HasCompactSupport (R u)) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ∃ Λ : V →ₗ[ℝ] Lp H 2 (volume : Measure ℝ), ∀ u, ‖Λ u‖ ^ 2 = mass φ (R u) := by
  have hm (u : V) : MemLp (fun t => Real.exp (φ t) • R u t) 2 (volume : Measure ℝ) :=
    Continuous.memLp_of_hasCompactSupport (by fun_prop) (hs u).smul_left
  refine ⟨{ toFun := fun u => (hm u).toLp, map_add' := fun u v => ?_, map_smul' := fun c u => ?_ },
    fun u => ?_⟩
  · rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (.of_forall fun t => by simp)
  · rw [← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (.of_forall fun t => by simp [smul_comm c])
  · show ‖(hm u).toLp‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ((hm u).coeFn_toLp.mono fun t ht => ?_)
    simp only [ht, real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- Families of continuous paths with compact support have a completion in square mean. -/
private theorem exists_completion [CompleteSpace H] {ι : Type} [Fintype ι]
    (R : ι → V →ₗ[ℝ] ℝ → H) (hc : ∀ k u, Continuous (R k u))
    (hs : ∀ k u, HasCompactSupport (R k u)) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (J : V →ₗ[ℝ] E), DenseRange J ∧ ∀ u, ‖J u‖ ^ 2 = ∑ k, mass φ (R k u) := by
  choose Λ hΛ using fun k => exists_l2Map (R k) (hc k) (hs k) hφ
  let Φ : V →ₗ[ℝ] PiLp 2 fun _ : ι => Lp H 2 (volume : Measure ℝ) :=
    (WithLp.linearEquiv 2 ℝ (ι → Lp H 2 (volume : Measure ℝ))).symm.toLinearMap ∘ₗ LinearMap.pi Λ
  refine ⟨Φ.range.topologicalClosure, inferInstance, inferInstance,
    Φ.range.isClosed_topologicalClosure.completeSpace_coe,
    Φ.codRestrict _ fun u => Φ.range.le_topologicalClosure ⟨u, rfl⟩, ?_, fun u => ?_⟩
  · refine Subtype.dense_iff.2 fun x hx => ?_
    rw [← range_comp]
    exact hx
  · show ‖Φ u‖ ^ 2 = _
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun k _ => hΛ k u

end Completion

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

variable (e) in
/-- The fields of a section with compact support. -/
private def fields : compactSections e →ₗ[ℝ] ℝ → PairFields e where
  toFun u := (isBddPairPath_of_mem u.2.1).fieldPath
  map_add' u v := funext fun t => toPair_injective (by
    simp only [Pi.add_apply, map_add, IsBddPairPath.toPair_fieldPath]
    rfl)
  map_smul' c u := funext fun t => toPair_injective (by
    simp only [Pi.smul_apply, map_smul, IsBddPairPath.toPair_fieldPath]
    rfl)

variable (e) in
/-- The derivative in time of a section with compact support. -/
private def derivative : compactSections e →ₗ[ℝ] compactSections e where
  toFun u := ⟨timeDeriv u, mem_compactSections (isBddPairPath_of_mem u.2.1).timeDeriv
    (hasCompactSupport_timeDeriv u.2.2)⟩
  map_add' u v := Subtype.ext (timeDeriv_add ⟨u.2.1.1, u.2.1.2.1⟩ ⟨v.2.1.1, v.2.1.2.1⟩)
  map_smul' c _ := Subtype.ext (timeDeriv_smul c _)

variable (e) in
/-- The fields in the norm of class `L²_1`. -/
private def parts : Option (Option (Fin 3)) → compactSections e →ₗ[ℝ] ℝ → Completion (PairFields e)
  | none => toCompletion.compLeft ℝ ∘ₗ fields e
  | some none => toCompletion.compLeft ℝ ∘ₗ fields e ∘ₗ derivative e
  | some (some i) => (toCompletion ∘ₗ derivEnd e i).compLeft ℝ ∘ₗ fields e

variable (e) in
/-- The forms in the norm of class `L²`. -/
private def forms : compactSections e →ₗ[ℝ] ℝ → Completion (PairFields e) :=
  (toCompletion ∘ₗ formPart).compLeft ℝ ∘ₗ fields e

variable [T2Space M]

omit [T2Space M] in
/-- They have compact support. -/
private theorem hasCompactSupport_parts (u : compactSections e) :
    ∀ k, HasCompactSupport (parts e k u)
  | none => u.2.2.mono fun t ht h0 => ht (by
      show ((isBddPairPath_of_mem u.2.1).fieldPath t : Completion (PairFields e)) = 0
      rw [IsBddPairPath.fieldPath_eq_zero _ h0, Completion.coe_zero])
  | some none => (derivative e u).2.2.mono fun t ht h0 => ht (by
      show ((isBddPairPath_of_mem (derivative e u).2.1).fieldPath t : Completion (PairFields e)) = 0
      rw [IsBddPairPath.fieldPath_eq_zero _ h0, Completion.coe_zero])
  | some (some i) => u.2.2.mono fun t ht h0 => ht (by
      show (derivEnd e i ((isBddPairPath_of_mem u.2.1).fieldPath t) : Completion (PairFields e)) = 0
      rw [IsBddPairPath.fieldPath_eq_zero _ h0, map_zero, Completion.coe_zero])

/-- They are continuous. -/
private theorem continuous_parts (u : compactSections e) : ∀ k, Continuous (parts e k u) :=
  have h0 : IsConnection (0 : Form M) := fun _ => ⟨contMDiff_const, fun _ => rfl⟩
  fun
  | none => (isBddPairPath_of_mem u.2.1).continuous_coe_fieldPath h0
  | some none => (isBddPairPath_of_mem (derivative e u).2.1).continuous_coe_fieldPath h0
  | some (some i) => (isBddPairPath_of_mem u.2.1).continuous_derivEnd i

omit [T2Space M] in
/-- The forms have compact support. -/
private theorem hasCompactSupport_forms (u : compactSections e) : HasCompactSupport (forms e u) :=
  u.2.2.mono fun t ht h0 => ht (by
    show (formPart ((isBddPairPath_of_mem u.2.1).fieldPath t) : Completion (PairFields e)) = 0
    rw [IsBddPairPath.fieldPath_eq_zero _ h0, map_zero, Completion.coe_zero])

/-- The forms are continuous. -/
private theorem continuous_forms (u : compactSections e) : Continuous (forms e u) := by
  have hu := isBddPairPath_of_mem u.2.1
  have hv := (isBddPairPath_forms hu u.2.2).1
  have h0 : IsConnection (0 : Form M) := fun _ => ⟨contMDiff_const, fun _ => rfl⟩
  refine (hv.continuous_coe_fieldPath h0).congr fun t => ?_
  show _ = (formPart (hu.fieldPath t) : Completion (PairFields e))
  refine congrArg _ (toPair_injective ?_)
  rw [hv.toPair_fieldPath, toPair_formPart, hu.toPair_fieldPath]

omit [T2Space M] in
/-- The squares of their norms. -/
private theorem sum_norm_parts (u : compactSections e) (t : ℝ) :
    ∑ k, ‖parts e k u t‖ ^ 2 = ‖(isBddPairPath_of_mem u.2.1).fieldPath t‖ ^ 2 +
      (‖(isBddPairPath_of_mem u.2.1).timeDeriv.fieldPath t‖ ^ 2 +
        ∑ i, ‖derivEnd e i ((isBddPairPath_of_mem u.2.1).fieldPath t)‖ ^ 2) := by
  rw [Fintype.sum_option, Fintype.sum_option]
  simp only [parts, LinearMap.comp_apply, LinearMap.compLeft_apply, Function.comp_apply,
    toCompletion_apply, Completion.norm_coe]
  rfl

omit [T2Space M] in
/-- The norm of class `L²_1` in these parts. -/
private theorem sobolevSq_eq_sum (a b : ℝ) (u : compactSections e) :
    sobolevSq e a b u = ∑ k, mass (fun t => max (-a * t) (b * t)) (parts e k u) := by
  rw [sobolevSq_eq_mass (isBddPairPath_of_mem u.2.1), Fintype.sum_option, Fintype.sum_option,
    add_assoc]
  simp only [mass, parts, LinearMap.comp_apply, LinearMap.compLeft_apply, Function.comp_apply,
    toCompletion_apply, Completion.norm_coe]
  rfl

/-- **The Sobolev spaces.**  The sections with compact support have completions in the norm of class
`L²_1` and in the norm of class `L²`. -/
theorem exists_sobolevSpaces (a b : ℝ) :
    ∃ (E F : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (_ : CompleteSpace F)
      (J : compactSections e →ₗ[ℝ] E) (J' : compactSections e →ₗ[ℝ] F), DenseRange J ∧
        DenseRange J' ∧ (∀ u, ‖J u‖ ^ 2 = sobolevSq e a b u) ∧ ∀ w, ‖J' w‖ ^ 2 = l2Sq e a b w := by
  have hWc : Continuous fun t => max (-a * t) (b * t) := by fun_prop
  obtain ⟨E, _, _, hE, J, hJ, hJn⟩ := exists_completion (parts e) (fun k u => continuous_parts u k)
    (fun k u => hasCompactSupport_parts u k) hWc
  obtain ⟨F, _, _, hF, J', hJ', hJn'⟩ := exists_completion (fun _ : Unit => parts e none)
    (fun _ u => continuous_parts u none) (fun _ u => hasCompactSupport_parts u none) hWc
  refine ⟨E, F, _, _, hE, _, _, hF, J, J', hJ, hJ',
    fun u => (hJn u).trans (sobolevSq_eq_sum a b u).symm, fun w => ?_⟩
  rw [hJn', l2Sq_eq_mass (isBddPairPath_of_mem w.2.1), Fintype.sum_unique]
  simp only [mass, parts, LinearMap.comp_apply, LinearMap.compLeft_apply, Function.comp_apply,
    toCompletion_apply, Completion.norm_coe]
  rfl

variable [ConnectedSpace M] {P : PerturbationFamily e} {π : P.Element} {α β : Form M}
  {A : ℝ → Form M}

/-- The linearised flow equation is bounded by the norm of class `L²_1`. -/
private theorem exists_l2Sq_le (h : IsFlowLine P π α β A) (hα : IsConnection α)
    (hβ : IsConnection β) (a b : ℝ) : ∃ C, 0 ≤ C ∧ ∀ u : compactSections e,
      l2Sq e a b (fun t => (0, (linearizedOperator P π A u t).2)) ≤ C * sobolevSq e a b u := by
  obtain ⟨K, B, hB, hD⟩ := exists_isZeroOrderPath_linearizedOperator (P := P) (π := π) h hα hβ
  obtain ⟨C, hC, hT⟩ := exists_norm_extendedHessianEnd_sq_le (e := e) hα
  refine ⟨3 + 3 * ‖B‖ ^ 2 + 3 * C, by positivity, fun u => ?_⟩
  have hu := isBddPairPath_of_mem u.2.1
  have hv := isBddPairPath_of_mem
    (linearizedOperator_mem_compactSections (P := P) (π := π) h hα hβ u).1
  have hWc : Continuous fun t => max (-a * t) (b * t) := by fun_prop
  have hi (k) : Integrable fun t => Real.exp (max (-a * t) (b * t)) ^ 2 * ‖parts e k u t‖ ^ 2 := by
    have := continuous_parts u k
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
      ((hasCompactSupport_parts u k).mono fun t ht h0 => ht (by simp [h0]))
  have h1 := mass_le_mul_integral (p := fun t => formPart (hv.fieldPath t)) (c := 0)
    (K := 3 + 3 * ‖B‖ ^ 2 + 3 * C) (ψ := fun t => max (-a * t) (b * t))
    (g := fun t => ∑ k, ‖parts e k u t‖ ^ 2) (fun t => (add_zero _).ge)
    (by simpa only [Finset.mul_sum] using integrable_finsetSum _ fun k _ => hi k) fun t => ?_
  · rw [l2Sq_forms_eq_mass hv, sobolevSq_eq_sum]
    simp only [Finset.mul_sum] at h1
    rw [integral_finsetSum _ fun k _ => hi k, Real.exp_zero, one_pow, one_mul] at h1
    exact h1
  · have h2 : hv.fieldPath t = hu.timeDeriv.fieldPath t + K t (hu.fieldPath t) -
        extendedHessianEnd hα (hu.fieldPath t) := toPair_injective (by
      rw [hv.toPair_fieldPath, add_sub_assoc, map_add, hu.timeDeriv.toPair_fieldPath]
      exact hD ⟨_, ⟨hu.smooth_fst, hu.smooth_snd⟩, hu.re_eq_zero⟩ t)
    have h3 : ‖K t (hu.fieldPath t)‖ ≤ ‖B‖ * ‖hu.fieldPath t‖ := by
      have h4 := (B t).le_of_opNorm_le (B.norm_coe_le_norm t)
        (hu.fieldPath t : Completion (PairFields e))
      rwa [hB.apply_coe, Completion.norm_coe, Completion.norm_coe] at h4
    have h4 := hT (hu.fieldPath t)
    have h5 : ‖formPart (hv.fieldPath t)‖ ≤ ‖hu.timeDeriv.fieldPath t‖ +
        ‖B‖ * ‖hu.fieldPath t‖ + ‖extendedHessianEnd hα (hu.fieldPath t)‖ :=
      (norm_formPart_le _).trans (h2 ▸ (norm_sub_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl h3)) le_rfl))
    have h6 := pow_le_pow_left₀ (norm_nonneg _) h5 2
    have h7 : 0 ≤ ∑ i, ‖derivEnd e i (hu.fieldPath t)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [sum_norm_parts]
    set p := ‖hu.timeDeriv.fieldPath t‖
    set q := ‖hu.fieldPath t‖
    set r := ‖extendedHessianEnd hα (hu.fieldPath t)‖
    set s := ∑ i, ‖derivEnd e i (hu.fieldPath t)‖ ^ 2
    have h8 : (p + ‖B‖ * q + r) ^ 2 ≤ 3 * p ^ 2 + 3 * ‖B‖ ^ 2 * q ^ 2 + 3 * r ^ 2 := by
      nlinarith [sq_nonneg (p - ‖B‖ * q), sq_nonneg (p - r), sq_nonneg (‖B‖ * q - r)]
    refine h6.trans (h8.trans ?_)
    nlinarith [sq_nonneg p, sq_nonneg q, mul_nonneg hC (sq_nonneg p), mul_nonneg hC h7,
      mul_nonneg (sq_nonneg ‖B‖) (sq_nonneg p), mul_nonneg (sq_nonneg ‖B‖) h7]

variable (P π) in
/-- The linearised operator on the sections with compact support. -/
private def linearized (h : IsFlowLine P π α β A) (hα : IsConnection α) (hβ : IsConnection β) :
    compactSections e →ₗ[ℝ] compactSections e :=
  have hle : compactSections e ≤ smoothPaths M := fun _ hu =>
    sectionsSubmodule_le_smoothPaths ((Set.ext_iff.1 coe_sectionsSubmodule _).2 hu.1)
  have hlin := isLinearMap_linearizedOperator (P := P) (π := π) h.1 hle
  { toFun := fun u => ⟨_, linearizedOperator_mem_compactSections h hα hβ u⟩
    map_add' := fun u v => Subtype.ext (hlin.map_add u v)
    map_smul' := fun c u => Subtype.ext (hlin.map_smul c u) }

/-- **The linearised flow equation is a bounded operator** between Sobolev spaces. -/
theorem exists_isSobolevOperator (h : IsFlowLine P π α β A) (hα : IsConnection α)
    (hβ : IsConnection β) (a b : ℝ) :
    ∃ (E F : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (_ : CompleteSpace F) (D : E →L[ℝ] F),
      IsSobolevOperator P π A a b D := by
  have hWc : Continuous fun t => max (-a * t) (b * t) := by fun_prop
  obtain ⟨E, _, _, hE, J, hJ, hJn⟩ := exists_completion (parts e) (fun k u => continuous_parts u k)
    (fun k u => hasCompactSupport_parts u k) hWc
  obtain ⟨F, _, _, hF, J', hJ', hJn'⟩ := exists_completion (fun _ : Unit => forms e)
    (fun _ => continuous_forms) (fun _ => hasCompactSupport_forms) hWc
  have hJ1 (u : compactSections e) : ‖J u‖ ^ 2 = sobolevSq e a b u :=
    (hJn u).trans (sobolevSq_eq_sum a b u).symm
  have hJ2 (u : compactSections e) :
      ‖J' u‖ ^ 2 = l2Sq e a b fun t => (0, ((u : PairPath M) t).2) := by
    rw [hJn', l2Sq_forms_eq_mass (isBddPairPath_of_mem u.2.1), Fintype.sum_unique]
    simp only [mass, forms, LinearMap.comp_apply, LinearMap.compLeft_apply, Function.comp_apply,
      toCompletion_apply, Completion.norm_coe]
    rfl
  obtain ⟨C, hC, hle⟩ := exists_l2Sq_le h hα hβ a b
  have hbound : ∃ N, ∀ u, ‖(J' ∘ₗ linearized P π h hα hβ) u‖ ≤ N * ‖J u‖ := by
    refine ⟨√C, fun u => ?_⟩
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt hC, hJ1]
    exact (hJ2 _).trans_le (hle u)
  refine ⟨E, F, _, _, hE, _, _, hF, (J' ∘ₗ linearized P π h hα hβ).extendOfNorm J, J, J', hJ, hJ',
    hJ1, hJ2, fun u w huw => ?_⟩
  rw [LinearMap.extendOfNorm_eq hJ hbound]
  have h0 : (fun t => ((0, (((linearized P π h hα hβ u - w : compactSections e) :
      PairPath M) t).2) : Pair M)) = fun _ => 0 :=
    funext fun t => Prod.ext rfl (sub_eq_zero.2 (huw t))
  have h1 := hJ2 (linearized P π h hα hβ u - w)
  rw [h0, map_sub] at h1
  refine sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (h1.trans ?_)))
  simp [l2Sq, pairInner]

end InstantonFloer.Closed
