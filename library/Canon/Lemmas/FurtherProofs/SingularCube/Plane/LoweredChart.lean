/-
Links over a plane which goes down in a chart.
-/
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.PlaneLinks

/-!
# Lowered planes

In a chart of a 3-manifold a plane goes down under some of the curves in it.  The growth of a region
whose curves do not go down has the same map as before.

## Main definition

* `FurtherProofs.SingularCube.loweredChart κ B`: the chart `κ` with the lowered plane.

## Main results

* `FurtherProofs.SingularCube.isChange_loweredChart`
* `FurtherProofs.SingularCube.LinkGroups.exists_eq_smul_of_loweredChart`
-/

open Set Filter Function Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

/-- The chart `κ` with a plane which goes down where `B` is positive. -/
def loweredChart {Y : Type*} (κ : ℂ × ℝ → Y) (B : ℂ → ℝ) (p : ℂ × ℝ) : Y :=
  κ (p.1, Real.arctan p.2 - 4 * B p.1)

section Mem

variable {Y : Type*} {K : Set Y} {κ : ℂ × ℝ → Y} {B : ℂ → ℝ} {W W' : Set ℂ}

/-- The chart of the lowered plane contains the points of the curves which do not go down. -/
theorem loweredChart_mem_planeLink_iff (hκ : Injective κ) (hK : Disjoint K (range κ))
    (hW : ∀ z ∈ W, B z = 0 ∨ B z = 1) {p : ℂ × ℝ} :
    loweredChart κ B p ∈ planeLink κ K W ↔ (p.1 ∈ W ∧ B p.1 = 0) ∧ p.2 = 0 := by
  rw [loweredChart, mem_planeLink_iff hκ hK, and_assoc]
  refine and_congr_right fun h => ?_
  rcases hW p.1 h with h1 | h1
  · simp [h1]
  · refine iff_of_false (fun h2 => ?_) fun h2 => one_ne_zero (h1.symm.trans h2.1)
    have h3 : Real.arctan p.2 - 4 * B p.1 = 0 := h2
    rw [h1] at h3
    linarith [Real.arctan_lt_pi_div_two p.2, Real.pi_lt_four]

/-- Curves which differ only where they do not go down. -/
theorem isChange_loweredChart (hκ : Injective κ) (hK : Disjoint K (range κ))
    (hW : ∀ z ∈ W, B z = 0 ∨ B z = 1) (hW' : ∀ z ∈ W', B z = 0 ∨ B z = 1)
    (hWW' : ∀ z, B z ≠ 0 → (z ∈ W ↔ z ∈ W')) {o f f' : ℂ → ℝ} (hf : IsPicture o f)
    (hf' : IsPicture o f') (hfW : ∀ z, f z = 0 ↔ z ∈ W ∧ B z = 0)
    (hfW' : ∀ z, f' z = 0 ↔ z ∈ W' ∧ B z = 0) :
    IsChange (loweredChart κ B) f f' (planeLink κ K W) (planeLink κ K W') where
  contDiff := hf.contDiff
  contDiff' := hf'.contDiff
  fderiv_ne_zero := hf.fderiv_ne_zero
  fderiv_ne_zero' := hf'.fderiv_ne_zero
  eventuallyEq := hf'.eventuallyEq.trans hf.eventuallyEq.symm
  mem_iff p := (loweredChart_mem_planeLink_iff hκ hK hW).trans (and_congr_left' (hfW p.1).symm)
  mem_iff' p := (loweredChart_mem_planeLink_iff hκ hK hW').trans (and_congr_left' (hfW' p.1).symm)
  mem_iff_mem {y} hy := by
    have h (z) (hz : κ (z, 0) = y) : B z ≠ 0 := fun h => hy ⟨(z, 0), by simp [loweredChart, h, hz]⟩
    exact or_congr_right (exists_congr fun z => and_congr_left fun hz => hWW' z (h z hz))

end Mem

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {U L₀ K : Set Y} {κ : ℂ × ℝ → Y} {B : ℂ → ℝ}

theorem IsChartOff.loweredChart (hκ : IsChartOff U κ) (hB : ContDiff ℝ ∞ B) :
    IsChartOff U (loweredChart κ B) := by
  refine hκ.comp (g := fun p => (p.1, Real.arctan p.2 - 4 * B p.1)) (fun p => ?_) fun p q hpq => ?_
  · have h1 : HasFDerivAt (fun p : ℂ × ℝ => (p.1, Real.arctan p.2 - 4 * B p.1))
        ((ContinuousLinearMap.fst ℝ ℂ ℝ).prod ((1 / (1 + p.2 ^ 2)) • .snd ℝ ℂ ℝ -
          (4 : ℝ) • (fderiv ℝ B p.1).comp (.fst ℝ ℂ ℝ))) p :=
      hasFDerivAt_fst.prodMk (((Real.hasDerivAt_arctan p.2).comp_hasFDerivAt p
        hasFDerivAt_snd).sub (((hB.differentiable (by simp) p.1).hasFDerivAt.comp p
          hasFDerivAt_fst).const_mul 4))
    have h2 : 0 < 1 / (1 + p.2 ^ 2) := by positivity
    refine isLocalDiffeomorphAt_of_hasFDerivAt_bijective (.of_forall fun q => ContDiff.contDiffAt
      (contDiff_fst.prodMk ((Real.contDiff_arctan.comp contDiff_snd).sub
        (contDiff_const.mul (hB.comp contDiff_fst))))) h1
      ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, fun w => ⟨(w.1, (1 / (1 + p.2 ^ 2))⁻¹ *
        (w.2 + 4 * fderiv ℝ B p.1 w.1)), Prod.ext rfl ?_⟩⟩
    · have h3 : v.1 = 0 := congrArg Prod.fst hv
      have h4 : 1 / (1 + p.2 ^ 2) * v.2 - 4 * fderiv ℝ B p.1 v.1 = 0 := congrArg Prod.snd hv
      rw [h3, map_zero, mul_zero, sub_zero] at h4
      exact Prod.ext h3 ((mul_eq_zero.1 h4).resolve_left h2.ne')
    · show 1 / (1 + p.2 ^ 2) * ((1 / (1 + p.2 ^ 2))⁻¹ * (w.2 + 4 * fderiv ℝ B p.1 w.1)) -
        4 * fderiv ℝ B p.1 w.1 = w.2
      rw [mul_inv_cancel_left₀ h2.ne', add_sub_cancel_right]
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hpq
    have h1 : p.1 = q.1 := h1
    have h2 : Real.arctan p.2 - 4 * B p.1 = Real.arctan q.2 - 4 * B q.1 := h2
    rw [h1, sub_left_inj] at h2
    exact Prod.ext h1 (Real.arctan_injective h2)

variable [T2Space Y] {T : LinkGroups U L₀}

/-- **The growth of a region** whose curves do not go down has the same map over the lowered
plane. -/
theorem LinkGroups.exists_eq_smul_of_loweredChart (hκ : IsChartOff U κ) (hK : Disjoint K (range κ))
    (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B) (hB1 : ∀ z, B z ∈ Icc (0 : ℝ) 1)
    {o f f' : ℂ → ℝ} (hf : IsPicture o f) (hf' : IsPicture o f') (hff' : f ≤ f' ∨ f' ≤ f)
    (hfB : ∀ z, f z = 0 ∨ f' z = 0 → B z = 0)
    {m m' : T.Group (planeLink κ K (f ⁻¹' {0})) →+ T.Group (planeLink κ K (f' ⁻¹' {0}))}
    (h : T.IsMap (changeSurface κ f f' (planeLink κ K (f ⁻¹' {0}))) (-1) 2 _ _ m)
    (h' : T.IsMap (changeSurface (loweredChart κ B) f f'
      (planeLink κ K (f ⁻¹' {0}))) (-1) 2 _ _ m') : ∃ s : ℤˣ, ∀ x, m' x = s • m x := by
  let Φ (p : ℝ × ℂ) : ℝ := f p.2 + Real.smoothTransition p.1 * (f' p.2 - f p.2)
  have hΦ : ContDiff ℝ ∞ Φ := (hf.contDiff.comp contDiff_snd).add
    ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((hf'.contDiff.comp contDiff_snd).sub (hf.contDiff.comp contDiff_snd)))
  have h0 (s) (p : ℝ × (ℂ × ℝ)) : (⟨Φ (p.1, p.2.1), p.2.2 + s * (4 * B p.2.1)⟩ : ℂ) = 0 ↔
      Φ (p.1, p.2.1) = 0 ∧ p.2.2 + s * (4 * B p.2.1) = 0 := Complex.ext_iff
  refine T.exists_eq_of_path hκ (K := Icc 0 1 ×ˢ tsupport B ×ˢ Icc (-4) 4)
    (F := fun s p => ⟨Φ (p.1, p.2.1), p.2.2 + s * (4 * B p.2.1)⟩) ?_ (fun s hs p hp hp0 => ?_)
    (isCompact_Icc.prod (hBc.isCompact.prod isCompact_Icc))
    (prod_mono (Icc_subset_Ioo (by norm_num) (by norm_num)) (subset_univ _)) (fun s hs p hp => ?_)
    (fun t _ q => ?_) (fun t _ q => ?_) (fun t _ y hy => ?_) h h'
  · exact Complex.equivRealProdCLM.symm.contDiff.comp ((hΦ.comp (by fun_prop)).prodMk
      (ContDiff.add (by fun_prop) (contDiff_fst.mul (contDiff_const.mul (hB.comp (by fun_prop))))))
  · have hp1 : Φ (p.1, p.2.1) = 0 := ((h0 s p).1 hp0).1
    have h1 : fderiv ℝ Φ (p.1, p.2.1) ≠ 0 := by
      have h2 : Φ = passage f f' f' 1 0 0 := funext fun p => by simp [Φ, passage]
      rw [h2] at hp1 ⊢
      exact fderiv_passage_ne_zero hf.contDiff hf'.contDiff hf'.contDiff one_pos le_rfl
        hf.fderiv_ne_zero hf'.fderiv_ne_zero hf'.fderiv_ne_zero (fun h h' =>
          (isChange_planeLink hκ.injective hK hf hf').fderiv_eq hff' (h.trans h'.symm))
        (fun _ _ => rfl) (by simp) hp1
    let A : ℝ × (ℂ × ℝ) →L[ℝ] ℝ × ℂ := (ContinuousLinearMap.id ℝ ℝ).prodMap (.fst ℝ ℂ ℝ)
    have h2 : HasFDerivAt (fun p : ℝ × (ℂ × ℝ) => Φ (p.1, p.2.1))
        ((fderiv ℝ Φ (p.1, p.2.1)).comp A) p :=
      (hΦ.differentiable (by simp) (A p)).hasFDerivAt.comp p A.hasFDerivAt
    have h3 : HasFDerivAt (fun p : ℝ × (ℂ × ℝ) => p.2.2 + s * (4 * B p.2.1))
        ((ContinuousLinearMap.snd ℝ ℂ ℝ).comp (.snd ℝ ℝ (ℂ × ℝ)) + s • (4 : ℝ) •
          (fderiv ℝ B p.2.1).comp ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp (.snd ℝ ℝ (ℂ × ℝ)))) p :=
      ((ContinuousLinearMap.snd ℝ ℂ ℝ).comp (.snd ℝ ℝ (ℂ × ℝ))).hasFDerivAt.add
        (((hB.differentiable (by simp) p.2.1).hasFDerivAt.comp p
          ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp (.snd ℝ ℝ (ℂ × ℝ))).hasFDerivAt).const_mul
            4 |>.const_mul s)
    have h4 := (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.comp p (h2.prodMk h3)
    intro w
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 h1
    set c := fderiv ℝ Φ (p.1, p.2.1) v
    refine ⟨((w.re / c) • v.1, (w.re / c) • v.2,
      w.im - s * (4 * fderiv ℝ B p.2.1 ((w.re / c) • v.2))),
      (congrArg (fun L : ℝ × (ℂ × ℝ) →L[ℝ] ℂ => L _) h4.fderiv).trans (Complex.ext ?_ ?_)⟩
    · show fderiv ℝ Φ (p.1, p.2.1) ((w.re / c) • v) = w.re
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
    · exact sub_add_cancel _ _
  · rw [h0, h0]
    refine and_congr_right fun h1 => ?_
    have h2 : B p.2.1 = 0 ∨ p.2.2 ∉ Icc (-4) 4 := by
      by_contra! h2
      refine hp ⟨by_contra fun h3 => h2.1 (hfB _ ?_), subset_closure h2.1, h2.2⟩
      rw [mem_Icc, not_and_or, not_le, not_le] at h3
      rcases h3 with h3 | h3
      · exact .inl (by simpa [Φ, Real.smoothTransition.zero_of_nonpos h3.le] using h1)
      · exact .inr (by simpa [Φ, Real.smoothTransition.one_of_one_le h3.le] using h1)
    rcases h2 with h2 | h2
    · rw [h2, mul_zero, mul_zero, mul_zero]
    · have h3 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : p.2.2 + s * (4 * B p.2.1) ≠ 0 := fun h3 => h2 (by
        have h4 := mul_nonneg hs.1 (hB1 p.2.1).1
        have h5 := mul_le_one₀ hs.2 (hB1 p.2.1).1 (hB1 p.2.1).2
        constructor <;> linarith)
      exact iff_of_false (h3 s hs) (h3 0 ⟨le_rfl, zero_le_one⟩)
  · rw [mem_changeSurface_iff hκ.injective, h0, zero_mul, add_zero]
  · rw [h0]
    have h1 (h1 : q.2 + 1 * (4 * B q.1) = 0) : loweredChart κ B (q.1, 0) = κ q :=
      congrArg κ (Prod.ext rfl (by simp only [Real.arctan_zero]; linarith))
    by_cases hq : κ q ∈ range (loweredChart κ B)
    · obtain ⟨p, hp⟩ := hq
      obtain rfl : (p.1, Real.arctan p.2 - 4 * B p.1) = q := hκ.injective hp
      rw [← hp, mem_changeSurface_iff (hκ.loweredChart hB).injective]
      exact and_congr_right fun _ => by simp
    · rw [mem_changeSurface_iff_of_notMem hq, mem_planeLink_iff hκ.injective hK]
      refine iff_of_false (fun h2 => hq ⟨_, h1 ?_⟩) fun h2 => hq ⟨_, h1 h2.2⟩
      rw [h2.2, hfB _ (.inl h2.1)]
      simp
  · rw [mem_changeSurface_iff_of_notMem hy, mem_changeSurface_iff_of_notMem]
    exact fun ⟨p, hp⟩ => hy ⟨_, hp⟩

end FurtherProofs.SingularCube
