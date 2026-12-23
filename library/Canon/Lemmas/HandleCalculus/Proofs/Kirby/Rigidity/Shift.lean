/-
The difference of two crossing times on the sides of boxes, extended over the manifold.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.StageBoxes
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Shifts of time between boxes

For boxes above two cuts, matched by their indices, the difference of the times at which
corresponding side points have come from their cuts extends from the crossings of the inner sides
to a smooth function on the manifold, and a slow switch turns it on.

## Main results

* `HandleCalculus.AreBoxesAbove.exists_sideShift`: the smooth function.
* `HandleCalculus.exists_switch`: the switch.
-/

noncomputable section

open Set Filter Function Metric Canon Canon.FlowHandle HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus

/-- A switch from zero to one after `a` so slow that it adds less than one to the speed of time
for shifts bounded by `C`. -/
theorem exists_switch (a C : ℝ) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ s ≤ a, β s = 0) ∧ (∀ s, 0 ≤ β s ∧ β s ≤ 1) ∧
      (∃ b, a < b ∧ ∀ s, b ≤ s → β s = 1) ∧
      ∀ s, ∃ d, HasDerivAt β d s ∧ ∀ r, |r| ≤ C → 0 < 1 + r * d := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (by simp))
  have hbound : ∀ x, |deriv Real.smoothTransition x| ≤ K := fun x => by
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · exact hK x hx
    · rw [mem_Icc, not_and_or, not_le, not_le] at hx
      have h0 : deriv Real.smoothTransition x = 0 := by
        rcases hx with hx | hx
        · have e : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
            eventually_of_mem (Iio_mem_nhds hx) fun y hy =>
              Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
          rw [e.deriv_eq, deriv_const]
        · have e : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
            eventually_of_mem (Ioi_mem_nhds hx) fun y hy =>
              Real.smoothTransition.one_of_one_le (le_of_lt hy)
          rw [e.deriv_eq, deriv_const]
      rw [h0, abs_zero]
      exact hK0
  set L := K * |C| + 1
  have hL : 0 < L := by positivity
  refine ⟨fun s => Real.smoothTransition ((s - a) / L), by fun_prop, fun s hs => ?_,
    fun s => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    ⟨a + L, by linarith, fun s hs => ?_⟩,
    fun s => ⟨deriv Real.smoothTransition ((s - a) / L) * (1 / L), ?_, fun r hr => ?_⟩⟩
  · exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le)
  · exact Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hL]; linarith)
  · exact (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
      _).hasDerivAt).comp s (((hasDerivAt_id s).sub_const a).div_const L)
  · have h1 : |r * deriv Real.smoothTransition ((s - a) / L)| ≤ K * |C| := by
      rw [abs_mul, mul_comm K]
      exact mul_le_mul (hr.trans (le_abs_self C)) (hbound _) (abs_nonneg _) (abs_nonneg C)
    rw [show (1 : ℝ) + r * (deriv Real.smoothTransition ((s - a) / L) * (1 / L)) =
      (L + r * deriv Real.smoothTransition ((s - a) / L)) / L by field_simp]
    exact div_pos (by linarith [abs_le.1 h1, show L = K * |C| + 1 from rfl]) hL

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] {M' : Type*} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M'] [IsManifold (𝓡 4) ∞ M']
  {m : ℕ} {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {h : M → ℝ}
  {c : Fin m → ℂ × ℂ → M} {X' : M' → EuclideanSpace ℝ (Fin 4)} {φ' : ℝ → M' → M'} {h' : M' → ℝ}
  {c' : Fin m → ℂ × ℂ → M'}

omit [T2Space M] [CompactSpace M] in
/-- The crossings of the inner half of the sides form a compact set. -/
theorem AreBoxesAbove.isCompact_innerCrossings (H : AreBoxesAbove X φ h c) :
    IsCompact (⋃ i, (fun q => crossPoint φ h (c i q)) ''
      (sphere (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) (1 / 2))) := by
  refine isCompact_iUnion fun i => ((isCompact_sphere _ _).prod
    (isCompact_closedBall _ _)).image_of_continuousOn fun q hq => ?_
  obtain ⟨h1, h2⟩ := hq
  rw [mem_sphere_zero_iff_norm] at h1
  rw [mem_closedBall_zero_iff] at h2
  exact ((contMDiffAt_crossPoint H.isFlowCut H.isFlow
    (H.isCrossedSide i q h1 (by linarith))).continuousAt.comp
    ((H.isFlowBox i).isLocalDiffeomorphAt q ⟨by rw [h1]; exact one_lt_two,
      by linarith⟩).contMDiffAt.continuousAt).continuousWithinAt

/-- The differences of the crossing times on the inner sides extend to a smooth function. -/
theorem AreBoxesAbove.exists_sideShift (H : AreBoxesAbove X φ h c)
    (H' : AreBoxesAbove X' φ' h' c') :
    ∃ Λ : M → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ Λ ∧ ∀ i (q : ℂ × ℂ), ‖q.1‖ = 1 → ‖q.2‖ ≤ 1 / 2 →
      Λ (crossPoint φ h (c i q)) =
        IsFlowCut.crossTime φ' h' (c' i q) - IsFlowCut.crossTime φ h (c i q) := by
  set t : M → Set ℝ := fun z => ⋂ (i : Fin m) (q : ℂ × ℂ)
    (_ : ‖q.1‖ = 1 ∧ ‖q.2‖ ≤ 1 / 2 ∧ crossPoint φ h (c i q) = z),
      {IsFlowCut.crossTime φ' h' (c' i q) - IsFlowCut.crossTime φ h (c i q)}
  suffices hloc : ∀ x : M, ∃ U ∈ 𝓝 x, ∃ g : M → ℝ,
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ g U ∧ ∀ y ∈ U, g y ∈ t y by
    obtain ⟨Λ, hΛ⟩ := exists_contMDiffMap_forall_mem_convex_of_local (𝓡 4) (n := (⊤ : ℕ∞))
      (fun z => convex_iInter fun _ => convex_iInter fun _ => convex_iInter fun _ =>
        convex_singleton _) hloc
    refine ⟨Λ, Λ.contMDiff, fun i q h1 h2 => ?_⟩
    simpa [t] using mem_iInter.1 (mem_iInter.1 (mem_iInter.1 (hΛ _) i) q) ⟨h1, h2, rfl⟩
  intro x
  set K := ⋃ i, (fun q => crossPoint φ h (c i q)) ''
    (sphere (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) (1 / 2))
  by_cases hx : x ∈ K
  swap
  · refine ⟨Kᶜ, H.isCompact_innerCrossings.isClosed.isOpen_compl.mem_nhds hx, fun _ => 0,
      contMDiffOn_const, fun y hy => ?_⟩
    simp only [t, mem_iInter]
    rintro i q ⟨h1, h2, rfl⟩
    exact absurd (mem_iUnion.2 ⟨i, mem_image_of_mem _ (mk_mem_prod (mem_sphere_zero_iff_norm.2 h1)
      (mem_closedBall_zero_iff.2 h2))⟩) hy
  obtain ⟨i, q₀, ⟨h1, h2⟩, rfl⟩ := mem_iUnion.1 hx
  rw [mem_sphere_zero_iff_norm] at h1
  rw [mem_closedBall_zero_iff] at h2
  -- near the point the box coordinates give the difference
  have hside : ∀ q : ℂ × ℂ, ‖q.1‖ = 1 → ‖q.2‖ ≤ 1 / 2 → q ∈ boxOrbits ∧ q ∈ boxDomain :=
    fun q a b => ⟨show ‖q.1‖ * ‖q.2‖ < 1 by rw [a, one_mul]; linarith,
      by rw [a]; exact one_lt_two, by linarith⟩
  have hcp : ∀ (k : Fin m) (q : ℂ × ℂ), ‖q.1‖ = 1 → ‖q.2‖ ≤ 1 / 2 →
      crossPoint φ h (c k q) =
        boxExtend φ (c k) (boxFlow (-IsFlowCut.crossTime φ h (c k q)) q) := fun k q a b => by
    rw [← (H.isFlowBox k).flow_boxExtend H.isFlow (hside q a b).1,
      (H.isFlowBox k).boxExtend_of_mem H.isFlow (hside q a b).1 (hside q a b).2]
    rfl
  set p₀ := boxFlow (-IsFlowCut.crossTime φ h (c i q₀)) q₀
  have hp₀ : p₀ ∈ boxOrbits := boxFlow_mem_boxOrbits (hside q₀ h1 h2).1 _
  have hp1 : p₀.1 ≠ 0 := by
    simp only [p₀, boxFlow_apply, ne_eq, smul_eq_zero, (Real.exp_pos _).ne', false_or]
    intro e
    rw [e, norm_zero] at h1
    exact zero_ne_one h1
  obtain ⟨P, hP0, hPE⟩ := (H.isFlowBox i).isLocalDiffeomorphAt_boxExtend H.isFlow hp₀
  set O := P.source ∩ (boxOrbits ∩ {q | q.1 ≠ 0})
  have hO : IsOpen O :=
    P.open_source.inter (isOpen_boxOrbits.inter (isOpen_ne.preimage continuous_fst))
  have hPz : P p₀ = crossPoint φ h (c i q₀) := by rw [hcp i q₀ h1 h2, hPE hP0]
  refine ⟨P '' O, (P.toOpenPartialHomeomorph.isOpen_image_of_subset_source hO
    inter_subset_left).mem_nhds ⟨p₀, ⟨hP0, hp₀, hp1⟩, hPz⟩,
    fun y => IsFlowCut.crossTime φ' h' (boxExtend φ' (c' i) (P.symm y)) -
      IsFlowCut.crossTime φ h (boxExtend φ (c i) (P.symm y)), ?_, ?_⟩
  · rintro _ ⟨q, ⟨hqP, hqo, hq1⟩, rfl⟩
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hinv : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ × ℂ) ∞ P.symm (P q) :=
      P.contMDiffOn_invFun.contMDiffAt (P.open_target.mem_nhds (P.map_source hqP))
    have hq' : P.symm (P q) = q := P.left_inv hqP
    exact (((H'.isFlowCut.contMDiffAt_crossTime H'.isFlow
      (H'.crossTime_boxExtend hqo hq1).1).2.comp _
      ((H'.isFlowBox i).isLocalDiffeomorphAt_boxExtend H'.isFlow hqo).contMDiffAt).comp_of_eq
        hinv hq').sub
      (((H.isFlowCut.contMDiffAt_crossTime H.isFlow
        (H.crossTime_boxExtend hqo hq1).1).2.comp _
        ((H.isFlowBox i).isLocalDiffeomorphAt_boxExtend H.isFlow hqo).contMDiffAt).comp_of_eq
          hinv hq')
  · rintro _ ⟨q, ⟨hqP, hqo, hq1⟩, rfl⟩
    simp only [t, mem_iInter]
    rintro k r ⟨r1, r2, e⟩
    have hrm := (hside r r1 r2).1
    obtain ⟨rfl, rfl⟩ := H.eq_of_boxExtend_eq (boxFlow_mem_boxOrbits hrm _) hqo
      ((hcp k r r1 r2).symm.trans (e.trans (hPE hqP).symm))
    show _ - _ ∈ ({_} : Set ℝ)
    have hq' := P.left_inv hqP
    rw [mem_singleton_iff]
    erw [hq']
    rw [← (H'.isFlowBox k).flow_boxExtend H'.isFlow hrm,
      ← (H.isFlowBox k).flow_boxExtend H.isFlow hrm,
      (H'.isFlowBox k).boxExtend_of_mem H'.isFlow hrm (hside r r1 r2).2,
      (H.isFlowBox k).boxExtend_of_mem H.isFlow hrm (hside r r1 r2).2,
      (H'.isFlowCut.crossTime_flow H'.isFlow
        (H'.isCrossedSide k r r1 (by linarith)) _).2,
      (H.isFlowCut.crossTime_flow H.isFlow (H.isCrossedSide k r r1 (by linarith)) _).2]
    ring

end HandleCalculus

end
