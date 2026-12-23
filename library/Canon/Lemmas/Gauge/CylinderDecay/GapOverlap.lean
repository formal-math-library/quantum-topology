/-
The approximate primitives of a one-form agree on overlaps up to small errors.
-/
import Canon.Lemmas.Gauge.CylinderDecay.Energy
import Canon.Lemmas.Gauge.CylinderDecay.GapEnergy
import Canon.Lemmas.Gauge.CylinderDecay.GapCocycle
import Canon.Lemmas.Gauge.CylinderDecay.GapLocal

/-!
# Primitives that agree on the overlaps

In gauges `k` in which a connection is small and whose transitions are near a constant acyclic
cocycle `c`, the primitives of the boxes differ on an overlap by nearly constant functions; the
constants form a near cocycle, hence a near coboundary, and after subtracting it the primitives
agree up to the error.

## Main results

* `Gauge.CylinderDecay.Model.exists_adjusted_primitives`: the adjusted primitives.
-/

open scoped RealInnerProductSpace ContDiff Topology
open Filter Set MeasureTheory Function

noncomputable section

namespace Gauge.CylinderDecay

namespace Model

variable {ι : Type*} [Fintype ι] (Y : Model ι)

/-- Gauges on the outer boxes in which a connection is `ε`-small and whose transitions are
`ε`-near to constants. -/
structure IsNearlyFlat (c : ι → ι → (Fib →L[ℝ] Fib)) (ε : ℝ) (a : ι → Fin 3 → Coord → Fib)
    (k : ι → Coord → (Fib →L[ℝ] Fib)) (a' : ι → Fin 3 → Coord → Fib) : Prop where
  /-- The gauges are smooth. -/
  smooth : ∀ γ, ContDiff ℝ ∞ (k γ)
  /-- In the gauges the connection has the components `a'`. -/
  gauge : ∀ γ, ∀ x ∈ Icc (Y.lo' γ) (Y.hi' γ), IsRot (k γ x) ∧ ∀ i v,
    pd i (k γ) x v + br (a γ i x) (k γ x v) = k γ x (br (a' γ i x) v)
  /-- The components are small. -/
  small : ∀ γ i, ∀ x ∈ Icc (Y.lo' γ) (Y.hi' γ), ‖a' γ i x‖ ≤ ε
  /-- The transitions are near the constants. -/
  near : ∀ γ δ, Y.Meets γ δ → ∀ x ∈ Icc (Y.lo δ) (Y.hi δ),
    ‖Y.g γ δ (Y.τ δ γ x) ∘L k δ x - k γ (Y.τ δ γ x) ∘L c γ δ‖ ≤ ε

/-- The closed inner box lies in the closed outer box. -/
theorem Icc_subset_outer (γ : ι) : Icc (Y.lo γ) (Y.hi γ) ⊆ Icc (Y.lo' γ) (Y.hi' γ) :=
  (Y.Icc_subset_outerBox γ).trans (openBox_subset_Icc _ _)

/-- A change of coordinates carries the inner box of a meeting system into the closed outer box. -/
theorem mapsTo_Icc_outer {γ δ : ι} (h : Y.Meets γ δ) :
    MapsTo (Y.τ δ γ) (Icc (Y.lo δ) (Y.hi δ)) (Icc (Y.lo' γ) (Y.hi' γ)) :=
  (Y.meets_near h).2.mono_right (openBox_subset_Icc _ _)

/-- The closed boxes have positive volume. -/
theorem volume_real_Icc_pos {lo hi : Coord} (h : ∀ i, lo i < hi i) :
    0 < volume.real (Icc lo hi) := by
  rw [measureReal_def, Real.volume_Icc_pi_toReal fun i => (h i).le]
  exact Finset.prod_pos fun i _ => sub_pos.2 (h i)

/-- In nearly flat gauges the components of a one-form change almost by the constants. -/
theorem norm_transition_sub_le {c : ι → ι → (Fib →L[ℝ] Fib)} {γ δ : ι}
    (hm : Y.Meets γ δ) {ε : ℝ} {a a' : ι → Fin 3 → Coord → Fib}
    {k : ι → Coord → (Fib →L[ℝ] Fib)} {u w : ι → Fin 3 → Coord → Fib} (hu : Y.IsForm u)
    (hf : Y.IsNearlyFlat c ε a k a')
    (hkw : ∀ α, ∀ x ∈ Icc (Y.lo' α) (Y.hi' α), ∀ i, k α x (w α i x) = u α i x)
    {y : Coord} (hy : y ∈ Icc (Y.lo δ) (Y.hi δ)) (i : Fin 3) :
    ‖(∑ j, jac (Y.τ δ γ) y i j • w γ j (Y.τ δ γ y)) - c γ δ (w δ i y)‖ ≤ ε * ‖u δ i y‖ := by
  have hO := (Y.meets_near hm).1 hy
  have hy' := Y.Icc_subset_outer δ hy
  have hτ := Y.mapsTo_Icc_outer hm hy
  obtain ⟨hrγ, -⟩ := hf.gauge γ _ hτ
  obtain ⟨hrδ, -⟩ := hf.gauge δ _ hy'
  have hg : ∀ v, Y.g γ δ (Y.τ δ γ y) (Y.g δ γ y v) = v := by
    intro v
    have h1 := Y.g_trans γ δ γ (Y.τ δ γ y) (Y.τ_mem δ γ hO) (by rwa [Y.τ_τ hO])
    rw [Y.g_self γ _ (Y.O_subset γ δ (Y.τ_mem δ γ hO)), Y.τ_τ hO] at h1
    exact (congrArg (fun L : Fib →L[ℝ] Fib => L v) h1).symm
  have e : Y.g γ δ (Y.τ δ γ y) (k δ y (w δ i y)) =
      k γ (Y.τ δ γ y) (∑ j, jac (Y.τ δ γ) y i j • w γ j (Y.τ δ γ y)) := by
    rw [hkw δ y hy' i, hu.trans δ γ y hO i, hg]
    simp [map_sum, map_smul, hkw γ _ hτ]
  calc ‖(∑ j, jac (Y.τ δ γ) y i j • w γ j (Y.τ δ γ y)) - c γ δ (w δ i y)‖
      = ‖(Y.g γ δ (Y.τ δ γ y) ∘L k δ y - k γ (Y.τ δ γ y) ∘L c γ δ) (w δ i y)‖ := by
        rw [← hrγ.norm_map, map_sub, ← e]
        rfl
    _ ≤ ε * ‖w δ i y‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hf.near γ δ hm y hy) (norm_nonneg _))
    _ = _ := by rw [← hrδ.norm_map, hkw δ y hy' i]

/-- On an overlap the difference of two primitives is nearly constant. -/
theorem exists_overlap_constant {c : ι → ι → (Fib →L[ℝ] Fib)} (hc : Y.IsConstCocycle c)
    (γ δ : ι) :
    ∃ C, 0 ≤ C ∧ (Y.Meets γ δ → ∀ (ε : ℝ) (a a' : ι → Fin 3 → Coord → Fib)
      (k : ι → Coord → (Fib →L[ℝ] Fib)) (u w : ι → Fin 3 → Coord → Fib) (ξ : ι → Coord → Fib),
      Y.IsForm u → Y.IsNearlyFlat c ε a k a' → (∀ α i, ContDiff ℝ ∞ (w α i)) →
      (∀ α, ∀ x ∈ Icc (Y.lo' α) (Y.hi' α), ∀ i, k α x (w α i x) = u α i x) →
      (∀ α, ContDiff ℝ ∞ (ξ α)) →
      ∃ z : Fib,
        (∫ y in Icc (Y.lo δ) (Y.hi δ), ‖ξ γ (Y.τ δ γ y) - c γ δ (ξ δ y) - z‖ ^ 2) ≤
          C * ((∫ x in Icc (Y.lo' γ) (Y.hi' γ), ∑ i, ‖pd i (ξ γ) x - w γ i x‖ ^ 2) +
            (∫ x in Icc (Y.lo' δ) (Y.hi' δ), ∑ i, ‖pd i (ξ δ) x - w δ i x‖ ^ 2) +
            ε ^ 2 * ∫ x in Icc (Y.lo' δ) (Y.hi' δ), ∑ i, ‖u δ i x‖ ^ 2) ∧
        ‖z‖ ^ 2 ≤
          C * ((∫ x in Icc (Y.lo' γ) (Y.hi' γ), ‖ξ γ x‖ ^ 2) +
            (∫ x in Icc (Y.lo' δ) (Y.hi' δ), ‖ξ δ x‖ ^ 2) +
            (∫ x in Icc (Y.lo' γ) (Y.hi' γ), ∑ i, ‖pd i (ξ γ) x - w γ i x‖ ^ 2) +
            (∫ x in Icc (Y.lo' δ) (Y.hi' δ), ∑ i, ‖pd i (ξ δ) x - w δ i x‖ ^ 2) +
            ε ^ 2 * ∫ x in Icc (Y.lo' δ) (Y.hi' δ), ∑ i, ‖u δ i x‖ ^ 2)) := by
  by_cases hm : Y.Meets γ δ
  swap
  · exact ⟨0, le_rfl, fun h => absurd h hm⟩
  set I := Icc (Y.lo δ) (Y.hi δ) with hI
  set τ := Y.τ δ γ with hτdef
  have hIc : IsCompact I := isCompact_Icc
  have hIO : I ⊆ Y.O δ γ := (Y.meets_near hm).1
  have hmap : MapsTo τ I (Icc (Y.lo' γ) (Y.hi' γ)) := Y.mapsTo_Icc_outer hm
  have hcr : IsRot (c γ δ) := hc.isRot γ δ hm
  obtain ⟨χ, hχ, -, hχ1, L, hL, hLO, hχ0⟩ :=
    Manifold.exists_contDiff_eq_one_near hIc (Y.isOpen_O δ γ) hIO
  have hsupp : tsupport χ ⊆ Y.O δ γ :=
    (closure_minimal (fun x hx => by_contra fun hn => (mem_support.1 hx) (hχ0 x hn))
      hL.isClosed).trans hLO
  obtain ⟨Cp, hCp⟩ := exists_box_poincare (Y.lo_lt_hi δ)
  obtain ⟨Cm, hCm0, hCm⟩ := Y.exists_setIntegral_comp_le hIc hIO isCompact_Icc hmap
  choose B hB using fun i j => hIc.exists_bound_of_continuousOn
    ((Y.continuousOn_jac δ γ i j).mono hIO)
  set M := 1 + ∑ i, ∑ j, |B i j| with hMdef
  have hM1 : 1 ≤ M := le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _)
  have hV : 0 < volume.real I := volume_real_Icc_pos (Y.lo_lt_hi δ)
  set K := 27 * M ^ 2 * max Cp 0 * (1 + Cm) with hK
  have hK0 : 0 ≤ K := by positivity
  set K' := (2 * K + 4 * (1 + Cm)) / volume.real I with hK'
  refine ⟨K + K', by positivity, fun _ ε a a' k u w ξ hu hf hw hkw hξ => ?_⟩
  set κ : Coord → Fib := fun y => ξ γ (τ y) - c γ δ (ξ δ y) with hκ
  have hκO : ContDiffOn ℝ ∞ κ (Y.O δ γ) :=
    ((hξ γ).comp_contDiffOn (Y.τ_smooth δ γ)).sub
      (((c γ δ).contDiff.comp (hξ δ)).contDiffOn)
  have hκs : ContDiff ℝ ∞ fun y => χ y • κ y :=
    contDiff_smul_of_tsupport_subset (Y.isOpen_O δ γ) hχ hκO hsupp
  have hκc : ContinuousOn κ I := hκO.continuousOn.mono hIO
  set ργ : Coord → ℝ := fun x => ∑ j, ‖pd j (ξ γ) x - w γ j x‖ ^ 2 with hργ
  set ρδ : Coord → ℝ := fun x => ∑ i, ‖pd i (ξ δ) x - w δ i x‖ ^ 2 with hρδ
  set eδ : Coord → ℝ := fun x => ∑ i, ‖u δ i x‖ ^ 2 with heδ
  set Pγ := ∫ x in Icc (Y.lo' γ) (Y.hi' γ), ργ x
  set Pδ := ∫ x in Icc (Y.lo' δ) (Y.hi' δ), ρδ x
  set Uδ := ∫ x in Icc (Y.lo' δ) (Y.hi' δ), eδ x
  have cργ : Continuous ργ := continuous_finsetSum _ fun j _ =>
    ((contDiff_pd (hξ γ) j).sub (hw γ j)).continuous.norm.pow 2
  have cρδ : Continuous ρδ := continuous_finsetSum _ fun j _ =>
    ((contDiff_pd (hξ δ) j).sub (hw δ j)).continuous.norm.pow 2
  have ceδ : ContinuousOn eδ (Y.Q δ) := continuousOn_finsetSum _ fun i _ =>
    (hu.smooth δ i).continuousOn.norm.pow 2
  have hτc : ContinuousOn τ I := (Y.τ_smooth δ γ).continuousOn.mono hIO
  have hIQ : Icc (Y.lo' δ) (Y.hi' δ) ⊆ Y.Q δ := Y.outer_subset δ
  have hpoint : ∀ y ∈ openBox (Y.lo δ) (Y.hi δ),
      ∑ i, ‖pd i (fun z => χ z • κ z) y‖ ^ 2 ≤
        27 * M ^ 2 * (ργ (τ y) + ρδ y + ε ^ 2 * eδ y) := by
    intro y hy
    have hyI : y ∈ I := openBox_subset_Icc _ _ hy
    have hev : (fun z => χ z • κ z) =ᶠ[𝓝 y] κ := by
      filter_upwards [(isOpen_openBox _ _).mem_nhds hy] with z hz
      simp [hχ1.self_of_nhdsSet z (openBox_subset_Icc _ _ hz)]
    have d1 : DifferentiableAt ℝ (fun z => ξ γ (τ z)) y :=
      ((hξ γ).differentiable (by simp) _).comp y (Y.differentiableAt_τ (hIO hyI))
    have d2 : DifferentiableAt ℝ (fun z => c γ δ (ξ δ z)) y :=
      (c γ δ).differentiableAt.comp y ((hξ δ).differentiable (by simp) y)
    have hd : ∀ i, pd i (fun z => χ z • κ z) y =
        (∑ j, jac τ y i j • (pd j (ξ γ) (τ y) - w γ j (τ y))) -
          c γ δ (pd i (ξ δ) y - w δ i y) +
          ((∑ j, jac τ y i j • w γ j (τ y)) - c γ δ (w δ i y)) := by
      intro i
      rw [pd_congr hev i, hκ, pd_sub d1 d2, pd_map_comp (c γ δ) ((hξ δ).differentiable (by simp) y),
        pd_comp_smul ((hξ γ).differentiable (by simp) _) (Y.differentiableAt_τ (hIO hyI))]
      simp only [smul_sub, Finset.sum_sub_distrib, map_sub]
      abel
    have hi : ∀ i, ‖pd i (fun z => χ z • κ z) y‖ ^ 2 ≤
        9 * M ^ 2 * ργ (τ y) + 3 * ‖pd i (ξ δ) y - w δ i y‖ ^ 2 +
          3 * ε ^ 2 * ‖u δ i y‖ ^ 2 := by
      intro i
      have h1 : ‖pd i (fun z => χ z • κ z) y‖ ≤
          M * (∑ j, ‖pd j (ξ γ) (τ y) - w γ j (τ y)‖) + ‖pd i (ξ δ) y - w δ i y‖ +
            ε * ‖u δ i y‖ := by
        rw [hd i]
        refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
        · rw [Finset.mul_sum]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [norm_smul]
          refine mul_le_mul_of_nonneg_right ((hB i j y hyI).trans ?_) (norm_nonneg _)
          have h2 := Finset.single_le_sum (f := fun l => |B i l|) (fun l _ => abs_nonneg _)
            (Finset.mem_univ j)
          have h3 := Finset.single_le_sum (f := fun l => ∑ m, |B l m|)
            (fun l _ => Finset.sum_nonneg fun m _ => abs_nonneg _) (Finset.mem_univ i)
          simp only [hMdef]
          linarith [le_abs_self (B i j)]
        · exact (hcr.norm_map _).le
        · exact Y.norm_transition_sub_le hm hu hf hkw hyI i
      calc ‖pd i (fun z => χ z • κ z) y‖ ^ 2
          ≤ (M * (∑ j, ‖pd j (ξ γ) (τ y) - w γ j (τ y)‖) + ‖pd i (ξ δ) y - w δ i y‖ +
            ε * ‖u δ i y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ ≤ 3 * M ^ 2 * (∑ j, ‖pd j (ξ γ) (τ y) - w γ j (τ y)‖) ^ 2 +
            3 * ‖pd i (ξ δ) y - w δ i y‖ ^ 2 + 3 * ε ^ 2 * ‖u δ i y‖ ^ 2 := by
            set p := M * (∑ j, ‖pd j (ξ γ) (τ y) - w γ j (τ y)‖) with hp
            set q := ‖pd i (ξ δ) y - w δ i y‖
            have hp2 : M ^ 2 * (∑ j, ‖pd j (ξ γ) (τ y) - w γ j (τ y)‖) ^ 2 = p ^ 2 := by
              rw [hp]; ring
            rw [mul_assoc 3 (M ^ 2), hp2]
            nlinarith [sq_nonneg (p - q), sq_nonneg (p - ε * ‖u δ i y‖),
              sq_nonneg (q - ε * ‖u δ i y‖)]
        _ ≤ _ := by
            have h4 : (∑ j, ‖pd j (ξ γ) (τ y) - w γ j (τ y)‖) ^ 2 ≤ 3 * ργ (τ y) := by
              simp only [hργ, Fin.sum_univ_three]
              nlinarith [sq_nonneg (‖pd 0 (ξ γ) (τ y) - w γ 0 (τ y)‖ -
                  ‖pd 1 (ξ γ) (τ y) - w γ 1 (τ y)‖),
                sq_nonneg (‖pd 0 (ξ γ) (τ y) - w γ 0 (τ y)‖ -
                  ‖pd 2 (ξ γ) (τ y) - w γ 2 (τ y)‖),
                sq_nonneg (‖pd 1 (ξ γ) (τ y) - w γ 1 (τ y)‖ -
                  ‖pd 2 (ξ γ) (τ y) - w γ 2 (τ y)‖)]
            have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 3 * M ^ 2 by positivity)
            linarith
    calc ∑ i, ‖pd i (fun z => χ z • κ z) y‖ ^ 2
        ≤ ∑ i : Fin 3, (9 * M ^ 2 * ργ (τ y) + 3 * ‖pd i (ξ δ) y - w δ i y‖ ^ 2 +
          3 * ε ^ 2 * ‖u δ i y‖ ^ 2) := Finset.sum_le_sum fun i _ => hi i
      _ ≤ _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hρδ, heδ]
          have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM1
          have n1 : 0 ≤ ∑ j, ‖pd j (ξ δ) y - w δ j y‖ ^ 2 := by positivity
          have n2 : 0 ≤ ε ^ 2 * ∑ j, ‖u δ j y‖ ^ 2 := by positivity
          push_cast
          nlinarith [mul_le_mul_of_nonneg_right hM2 n1, mul_le_mul_of_nonneg_right hM2 n2]
  have hint : ∑ i, ∫ y in I, ‖pd i (fun z => χ z • κ z) y‖ ^ 2 ≤
      27 * M ^ 2 * ((1 + Cm) * (Pγ + Pδ + ε ^ 2 * Uδ)) := by
    have cg : ContinuousOn (fun y => ργ (τ y)) I := cργ.comp_continuousOn hτc
    have ce : ContinuousOn (fun y => ε ^ 2 * eδ y) I :=
      continuousOn_const.mul (ceδ.mono ((Y.Icc_subset_outer δ).trans hIQ))
    rw [← integral_finsetSum _ fun i _ =>
      ((contDiff_pd hκs i).continuous.norm.fun_pow 2).integrableOn_Icc]
    have h1 := setIntegral_box_mono
      (continuous_finsetSum _ fun i _ =>
        (contDiff_pd hκs i).continuous.norm.fun_pow 2).continuousOn
      (g := fun y => 27 * M ^ 2 * (ργ (τ y) + ρδ y + ε ^ 2 * eδ y))
      (continuousOn_const.mul ((cg.add cρδ.continuousOn).add ce)) hpoint
    refine h1.trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have cgρ : ContinuousOn (fun y => ργ (τ y) + ρδ y) I := cg.add cρδ.continuousOn
    rw [integral_add (cgρ.integrableOn_compact hIc) (ce.integrableOn_compact hIc),
      integral_add (cg.integrableOn_compact hIc) (cρδ.continuousOn.integrableOn_compact hIc),
      integral_const_mul]
    have a1 : ∫ y in I, ργ (τ y) ≤ Cm * Pγ :=
      hCm ργ cργ.continuousOn fun y _ => by positivity
    have a2 : ∫ y in I, ρδ y ≤ Pδ :=
      setIntegral_mono_set cρδ.integrableOn_Icc (Eventually.of_forall fun y => by positivity)
        (LE.le.eventuallyLE (Y.Icc_subset_outer δ))
    have a3 : ∫ y in I, eδ y ≤ Uδ :=
      setIntegral_mono_set ((ceδ.mono hIQ).integrableOn_compact isCompact_Icc)
        (Eventually.of_forall fun y => by positivity)
        (LE.le.eventuallyLE (Y.Icc_subset_outer δ))
    have n1 : 0 ≤ Pγ := integral_nonneg fun y => by positivity
    have n2 : 0 ≤ Pδ := integral_nonneg fun y => by positivity
    have n3 : 0 ≤ ε ^ 2 * Uδ := mul_nonneg (sq_nonneg ε) (integral_nonneg fun y => by positivity)
    nlinarith [mul_le_mul_of_nonneg_left a3 (sq_nonneg ε), mul_nonneg hCm0 n2, mul_nonneg hCm0 n3]
  obtain ⟨z, hz⟩ := hCp _ hκs
  have e : ∫ y in I, ‖χ y • κ y - z‖ ^ 2 = ∫ y in I, ‖κ y - z‖ ^ 2 :=
    setIntegral_congr_fun measurableSet_Icc fun y hy => by
      simp [hχ1.self_of_nhdsSet y hy]
  have hS0 : 0 ≤ Pγ + Pδ + ε ^ 2 * Uδ :=
    add_nonneg (add_nonneg (integral_nonneg fun y => by positivity)
      (integral_nonneg fun y => by positivity))
      (mul_nonneg (sq_nonneg ε) (integral_nonneg fun y => by positivity))
  have hkz : ∫ y in I, ‖κ y - z‖ ^ 2 ≤ K * (Pγ + Pδ + ε ^ 2 * Uδ) := by
    rw [← e]
    refine hz.trans ((mul_le_mul_of_nonneg_right (le_max_left Cp 0)
      (Finset.sum_nonneg fun i _ => integral_nonneg fun y => by positivity)).trans
      ((mul_le_mul_of_nonneg_left hint (le_max_right Cp 0)).trans_eq ?_))
    rw [hK]
    ring
  refine ⟨z, hkz.trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hS0
  set Zγ := ∫ x in Icc (Y.lo' γ) (Y.hi' γ), ‖ξ γ x‖ ^ 2
  set Zδ := ∫ x in Icc (Y.lo' δ) (Y.hi' δ), ‖ξ δ x‖ ^ 2
  have cg : ContinuousOn (fun y => ‖ξ γ (τ y)‖ ^ 2) I :=
    ((hξ γ).continuous.norm.pow 2).comp_continuousOn hτc
  have cd : Continuous fun y => ‖ξ δ y‖ ^ 2 := (hξ δ).continuous.norm.pow 2
  have ck : ContinuousOn (fun y => ‖κ y - z‖ ^ 2) I :=
    (hκc.sub continuousOn_const).norm.pow 2
  have hpt : ∀ y, ‖z‖ ^ 2 ≤ 2 * ‖κ y - z‖ ^ 2 + 4 * (‖ξ γ (τ y)‖ ^ 2 + ‖ξ δ y‖ ^ 2) := by
    intro y
    have h1 : ‖z‖ ≤ ‖κ y - z‖ + (‖ξ γ (τ y)‖ + ‖ξ δ y‖) := by
      have h2 := norm_sub_le (κ y) (κ y - z)
      rw [sub_sub_cancel] at h2
      have h3 := norm_sub_le (ξ γ (τ y)) (c γ δ (ξ δ y))
      rw [hcr.norm_map] at h3
      change ‖κ y‖ ≤ _ at h3
      linarith
    nlinarith [norm_nonneg z, sq_nonneg (‖κ y - z‖ - (‖ξ γ (τ y)‖ + ‖ξ δ y‖)),
      sq_nonneg (‖ξ γ (τ y)‖ - ‖ξ δ y‖)]
  have c1 : ContinuousOn (fun y => 2 * ‖κ y - z‖ ^ 2) I := continuousOn_const.mul ck
  have c2 : ContinuousOn (fun y => 4 * (‖ξ γ (τ y)‖ ^ 2 + ‖ξ δ y‖ ^ 2)) I :=
    continuousOn_const.mul (cg.add cd.continuousOn)
  have h4 : volume.real I * ‖z‖ ^ 2 ≤
      2 * (K * (Pγ + Pδ + ε ^ 2 * Uδ)) + 4 * (Cm * Zγ + Zδ) := by
    calc volume.real I * ‖z‖ ^ 2 = ∫ _ in I, ‖z‖ ^ 2 := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ y in I, (2 * ‖κ y - z‖ ^ 2 + 4 * (‖ξ γ (τ y)‖ ^ 2 + ‖ξ δ y‖ ^ 2)) :=
          setIntegral_mono_on (continuousOn_const.integrableOn_compact hIc)
            ((c1.add c2).integrableOn_compact hIc) measurableSet_Icc fun y _ => hpt y
      _ ≤ _ := by
          rw [integral_add (c1.integrableOn_compact hIc) (c2.integrableOn_compact hIc),
            integral_const_mul, integral_const_mul,
            integral_add (cg.integrableOn_compact hIc) cd.integrableOn_Icc]
          gcongr
          · exact hCm (fun x => ‖ξ γ x‖ ^ 2) ((hξ γ).continuous.norm.pow 2).continuousOn
              fun x _ => sq_nonneg _
          · exact setIntegral_mono_set cd.integrableOn_Icc
              (Eventually.of_forall fun y => sq_nonneg _)
              (LE.le.eventuallyLE (Y.Icc_subset_outer δ))
  have hZγ : 0 ≤ Zγ := integral_nonneg fun y => sq_nonneg _
  have hZδ : 0 ≤ Zδ := integral_nonneg fun y => sq_nonneg _
  have h5 : ‖z‖ ^ 2 ≤ K' * (Zγ + Zδ + Pγ + Pδ + ε ^ 2 * Uδ) := by
    rw [hK', div_mul_eq_mul_div, le_div_iff₀ hV]
    nlinarith [mul_nonneg hCm0 hZδ, mul_nonneg hCm0 hS0, mul_nonneg hK0 hZγ,
      mul_nonneg hK0 hZδ]
  exact h5.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK0)
    (by linarith))

/-- The constants of the overlaps of three boxes with a common point nearly form a cocycle. -/
theorem exists_defect_le {c : ι → ι → (Fib →L[ℝ] Fib)} (hc : Y.IsConstCocycle c) (α β γ : ι) :
    ∃ C, 0 ≤ C ∧ (Y.MeetsThree α β γ → ∀ (ξ : ι → Coord → Fib) (z : ι → ι → Fib),
      (∀ δ, ContDiff ℝ ∞ (ξ δ)) →
      ‖z α γ - z α β - c α β (z β γ)‖ ^ 2 ≤
        C * ((∫ y in Icc (Y.lo γ) (Y.hi γ), ‖ξ α (Y.τ γ α y) - c α γ (ξ γ y) - z α γ‖ ^ 2) +
          (∫ y in Icc (Y.lo β) (Y.hi β), ‖ξ α (Y.τ β α y) - c α β (ξ β y) - z α β‖ ^ 2) +
          ∫ y in Icc (Y.lo γ) (Y.hi γ), ‖ξ β (Y.τ γ β y) - c β γ (ξ γ y) - z β γ‖ ^ 2)) := by
  by_cases h3 : Y.MeetsThree α β γ
  swap
  · exact ⟨0, le_rfl, fun h => absurd h h3⟩
  obtain ⟨mab, mac, mbc⟩ := h3.meets
  obtain ⟨x, hx, ⟨hab, hb⟩, hac', hcx⟩ := id h3
  have hγα : Y.τ α γ x ∈ Y.O γ α := Y.τ_mem α γ hac'
  obtain ⟨hγβ, hyβ⟩ := Y.τ_trans γ α β (Y.τ α γ x) hγα (by rwa [Y.τ_τ hac'])
  rw [Y.τ_τ hac'] at hyβ
  have hPopen : IsOpen (Y.innerBox γ ∩ (Y.O γ β ∩ Y.τ γ β ⁻¹' Y.innerBox β)) :=
    (isOpen_openBox _ _).inter ((Y.τ_smooth γ β).continuousOn.isOpen_inter_preimage
      (Y.isOpen_O γ β) (isOpen_openBox _ _))
  have hmem : Y.τ α γ x ∈ Y.innerBox γ ∩ (Y.O γ β ∩ Y.τ γ β ⁻¹' Y.innerBox β) :=
    ⟨hcx, hγβ, by rw [mem_preimage, hyβ]; exact hb⟩
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hPopen.mem_nhds hmem)
  set B := Metric.closedBall (Y.τ α γ x) r
  have hBc : IsCompact B := isCompact_closedBall _ _
  have hBγ : B ⊆ Icc (Y.lo γ) (Y.hi γ) := fun y hy => openBox_subset_Icc _ _ (hball hy).1
  have hBO : B ⊆ Y.O γ β := fun y hy => (hball hy).2.1
  have hBβ : MapsTo (Y.τ γ β) B (Icc (Y.lo β) (Y.hi β)) := fun y hy =>
    openBox_subset_Icc _ _ (hball hy).2.2
  have hV : 0 < volume.real B :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume _ hr).ne' hBc.measure_lt_top.ne
  obtain ⟨Cm, hCm0, hCm⟩ := Y.exists_setIntegral_comp_le hBc hBO isCompact_Icc hBβ
  refine ⟨3 * (1 + Cm) / volume.real B, by positivity, fun _ ξ z hξ => ?_⟩
  set κ₁ : Coord → Fib := fun y => ξ α (Y.τ γ α y) - c α γ (ξ γ y) - z α γ with hκ₁
  set κ₂ : Coord → Fib := fun y => ξ α (Y.τ β α y) - c α β (ξ β y) - z α β with hκ₂
  set κ₃ : Coord → Fib := fun y => ξ β (Y.τ γ β y) - c β γ (ξ γ y) - z β γ with hκ₃
  have hcont : ∀ {p q : ι}, Y.Meets p q → ContinuousOn
      (fun y => ξ p (Y.τ q p y) - c p q (ξ q y) - z p q) (Icc (Y.lo q) (Y.hi q)) :=
    fun {p q} hm => (((hξ p).continuous.comp_continuousOn
      ((Y.τ_smooth q p).continuousOn.mono (Y.meets_near hm).1)).sub
        ((c p q).continuous.comp (hξ q).continuous).continuousOn).sub continuousOn_const
  have k1 : ContinuousOn (fun y => ‖κ₁ y‖ ^ 2) (Icc (Y.lo γ) (Y.hi γ)) :=
    (hcont mac).norm.pow 2
  have k2 : ContinuousOn (fun y => ‖κ₂ y‖ ^ 2) (Icc (Y.lo β) (Y.hi β)) :=
    (hcont mab).norm.pow 2
  have k3 : ContinuousOn (fun y => ‖κ₃ y‖ ^ 2) (Icc (Y.lo γ) (Y.hi γ)) :=
    (hcont mbc).norm.pow 2
  have hpt : ∀ y ∈ B, ‖z α γ - z α β - c α β (z β γ)‖ ^ 2 ≤
      3 * (‖κ₁ y‖ ^ 2 + ‖κ₂ (Y.τ γ β y)‖ ^ 2 + ‖κ₃ y‖ ^ 2) := by
    intro y hy
    have h1 := hBβ hy
    have h2 := (Y.meets_near mab).1 h1
    obtain ⟨-, h4⟩ := Y.τ_trans γ β α y (hBO hy) h2
    have e : z α γ - z α β - c α β (z β γ) =
        κ₂ (Y.τ γ β y) + c α β (κ₃ y) - κ₁ y := by
      simp only [hκ₁, hκ₂, hκ₃, h4, map_sub, hc.trans α β γ h3, ContinuousLinearMap.coe_comp,
        comp_apply]
      abel
    have h5 : ‖z α γ - z α β - c α β (z β γ)‖ ≤ ‖κ₂ (Y.τ γ β y)‖ + ‖κ₃ y‖ + ‖κ₁ y‖ := by
      rw [e]
      refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
      refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
      rw [(hc.isRot α β mab).norm_map]
    nlinarith [norm_nonneg (z α γ - z α β - c α β (z β γ)),
      sq_nonneg (‖κ₂ (Y.τ γ β y)‖ - ‖κ₃ y‖), sq_nonneg (‖κ₂ (Y.τ γ β y)‖ - ‖κ₁ y‖),
      sq_nonneg (‖κ₃ y‖ - ‖κ₁ y‖)]
  have k2' : ContinuousOn (fun y => ‖κ₂ (Y.τ γ β y)‖ ^ 2) B :=
    k2.comp ((Y.τ_smooth γ β).continuousOn.mono hBO) hBβ
  have k12 : ContinuousOn (fun y => ‖κ₁ y‖ ^ 2 + ‖κ₂ (Y.τ γ β y)‖ ^ 2) B :=
    (k1.mono hBγ).add k2'
  have h6 : volume.real B * ‖z α γ - z α β - c α β (z β γ)‖ ^ 2 ≤
      3 * ((∫ y in Icc (Y.lo γ) (Y.hi γ), ‖κ₁ y‖ ^ 2) +
        Cm * (∫ y in Icc (Y.lo β) (Y.hi β), ‖κ₂ y‖ ^ 2) +
        ∫ y in Icc (Y.lo γ) (Y.hi γ), ‖κ₃ y‖ ^ 2) := by
    calc volume.real B * ‖z α γ - z α β - c α β (z β γ)‖ ^ 2
        = ∫ _ in B, ‖z α γ - z α β - c α β (z β γ)‖ ^ 2 := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ y in B, 3 * (‖κ₁ y‖ ^ 2 + ‖κ₂ (Y.τ γ β y)‖ ^ 2 + ‖κ₃ y‖ ^ 2) :=
          setIntegral_mono_on (continuousOn_const.integrableOn_compact hBc)
            ((continuousOn_const.mul (k12.add (k3.mono hBγ))).integrableOn_compact hBc)
            hBc.measurableSet hpt
      _ ≤ _ := by
          rw [integral_const_mul, integral_add (k12.integrableOn_compact hBc)
              ((k3.mono hBγ).integrableOn_compact hBc),
            integral_add ((k1.mono hBγ).integrableOn_compact hBc)
              (k2'.integrableOn_compact hBc)]
          refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_) zero_le_three
          · exact setIntegral_mono_set (k1.integrableOn_compact isCompact_Icc)
              (Eventually.of_forall fun y => sq_nonneg _) (LE.le.eventuallyLE hBγ)
          · exact hCm (fun y => ‖κ₂ y‖ ^ 2) k2 fun y _ => sq_nonneg _
          · exact setIntegral_mono_set (k3.integrableOn_compact isCompact_Icc)
              (Eventually.of_forall fun y => sq_nonneg _) (LE.le.eventuallyLE hBγ)
  rw [div_mul_eq_mul_div, le_div_iff₀ hV]
  have n1 : 0 ≤ ∫ y in Icc (Y.lo γ) (Y.hi γ), ‖κ₁ y‖ ^ 2 := integral_nonneg fun y => sq_nonneg _
  have n2 : 0 ≤ ∫ y in Icc (Y.lo β) (Y.hi β), ‖κ₂ y‖ ^ 2 := integral_nonneg fun y => sq_nonneg _
  have n3 : 0 ≤ ∫ y in Icc (Y.lo γ) (Y.hi γ), ‖κ₃ y‖ ^ 2 := integral_nonneg fun y => sq_nonneg _
  nlinarith [mul_nonneg hCm0 n1, mul_nonneg hCm0 n3]

/-- A constant that serves for all members of a finite family. -/
theorem exists_uniform_bound {κ : Type*} [Fintype κ] (C : κ → ℝ) (h : ∀ i, 0 ≤ C i) :
    ∃ D, 0 ≤ D ∧ ∀ i, C i ≤ D :=
  ⟨∑ i, C i, Finset.sum_nonneg fun i _ => h i,
    fun i => Finset.single_le_sum (fun j _ => h j) (Finset.mem_univ i)⟩

/-- Primitives on all the outer boxes, with uniform bounds. -/
theorem exists_primitives (c : ι → ι → (Fib →L[ℝ] Fib)) :
    ∃ C, 0 ≤ C ∧ ∀ (ε : ℝ) (a a' : ι → Fin 3 → Coord → Fib)
      (k : ι → Coord → (Fib →L[ℝ] Fib)) (u : ι → Fin 3 → Coord → Fib),
      Y.IsConn a → Y.IsForm u → Y.IsNearlyFlat c ε a k a' →
      ∃ (w : ι → Fin 3 → Coord → Fib) (ξ : ι → Coord → Fib),
        (∀ γ i, ContDiff ℝ ∞ (w γ i)) ∧
        (∀ γ, ∀ x ∈ Icc (Y.lo' γ) (Y.hi' γ), ∀ i, k γ x (w γ i x) = u γ i x) ∧
        (∀ γ, ContDiff ℝ ∞ (ξ γ)) ∧
        ∀ γ, (∫ x in Icc (Y.lo' γ) (Y.hi' γ), ∑ i, ‖pd i (ξ γ) x - w γ i x‖ ^ 2) ≤
            C * ((∑ δ, ∑ i, ∫ x in Icc (Y.lo' δ) (Y.hi' δ), ‖covRot (a δ) (u δ) i x‖ ^ 2) +
              ε ^ 2 * Y.energy u) ∧
          (∫ x in Icc (Y.lo' γ) (Y.hi' γ), ‖ξ γ x‖ ^ 2) ≤ C * Y.energy u ∧
          ε ^ 2 * (∫ x in Icc (Y.lo' γ) (Y.hi' γ), ∑ i, ‖u γ i x‖ ^ 2) ≤
            C * ((∑ δ, ∑ i, ∫ x in Icc (Y.lo' δ) (Y.hi' δ), ‖covRot (a δ) (u δ) i x‖ ^ 2) +
              ε ^ 2 * Y.energy u) := by
  choose CL hCL0 hCL using fun γ => exists_local_primitive (Y.isOpen_Q γ)
    (fun i => (Y.lo'_lt γ i).trans ((Y.lo_lt_hi γ i).trans (Y.hi_lt γ i))) (Y.outer_subset γ)
  choose CE hCE0 hCE using fun γ =>
    Y.exists_setIntegral_le_energy γ isCompact_Icc (Y.outer_subset γ)
  obtain ⟨l, hl0, hlγ⟩ := exists_uniform_bound CL hCL0
  obtain ⟨e, he0, heγ⟩ := exists_uniform_bound CE hCE0
  refine ⟨l * (1 + e) + l * e + e, by positivity, fun ε a a' k u ha hu hf => ?_⟩
  set E := Y.energy u
  have hE0 : 0 ≤ E := Y.energy_nonneg u
  set R := ∑ δ, ∑ i, ∫ x in Icc (Y.lo' δ) (Y.hi' δ), ‖covRot (a δ) (u δ) i x‖ ^ 2 with hR
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun δ _ => Finset.sum_nonneg fun i _ =>
    integral_nonneg fun x => sq_nonneg _
  choose w ξ hw hξ hkw hξ1 hξ2 using fun γ => hCL γ (a γ) (a' γ) (k γ) (u γ) ε
    (ha.smooth γ) (hu.smooth γ) (hf.smooth γ) (hf.gauge γ) (hf.small γ)
  refine ⟨w, ξ, hw, hkw, hξ, fun γ => ?_⟩
  have hU : (∫ x in Icc (Y.lo' γ) (Y.hi' γ), ∑ i, ‖u γ i x‖ ^ 2) ≤ e * E :=
    (hCE γ u hu).trans (mul_le_mul_of_nonneg_right (heγ γ) hE0)
  have hU0 : 0 ≤ ∫ x in Icc (Y.lo' γ) (Y.hi' γ), ∑ i, ‖u γ i x‖ ^ 2 :=
    integral_nonneg fun x => by positivity
  have hεU := mul_le_mul_of_nonneg_left hU (sq_nonneg ε)
  have h1 : (∑ i, ∫ x in Icc (Y.lo' γ) (Y.hi' γ), ‖covRot (a γ) (u γ) i x‖ ^ 2) ≤ R :=
    Finset.single_le_sum (f := fun δ =>
      ∑ i, ∫ x in Icc (Y.lo' δ) (Y.hi' δ), ‖covRot (a δ) (u δ) i x‖ ^ 2)
      (fun δ _ => Finset.sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _)
      (Finset.mem_univ γ)
  have hεE : 0 ≤ ε ^ 2 * E := mul_nonneg (sq_nonneg ε) hE0
  refine ⟨?_, ?_, ?_⟩
  · refine (hξ2 γ).trans ((mul_le_mul (hlγ γ) (add_le_add h1 hεU) ?_ hl0).trans ?_)
    · exact add_nonneg (Finset.sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _)
        (mul_nonneg (sq_nonneg ε) hU0)
    · nlinarith [mul_nonneg he0 hR0, mul_nonneg he0 hεE, mul_nonneg (mul_nonneg hl0 he0) hR0,
        mul_nonneg (mul_nonneg hl0 he0) hεE, mul_nonneg hl0 hεE]
  · refine (hξ1 γ).trans ((mul_le_mul (hlγ γ) hU hU0 hl0).trans ?_)
    nlinarith [mul_nonneg he0 hE0, mul_nonneg hl0 hE0, mul_nonneg (mul_nonneg hl0 he0) hE0]
  · refine hεU.trans ?_
    nlinarith [mul_nonneg he0 hR0, mul_nonneg hl0 hR0, mul_nonneg (mul_nonneg hl0 he0) hR0,
      mul_nonneg hl0 hεE, mul_nonneg (mul_nonneg hl0 he0) hεE]

/-- The constants of all overlaps, with uniform bounds. -/
theorem exists_overlap_constants {c : ι → ι → (Fib →L[ℝ] Fib)} (hc : Y.IsConstCocycle c) :
    ∃ C, 0 ≤ C ∧ ∀ (ε : ℝ) (a a' : ι → Fin 3 → Coord → Fib)
      (k : ι → Coord → (Fib →L[ℝ] Fib)) (u w : ι → Fin 3 → Coord → Fib) (ξ : ι → Coord → Fib)
      (X Z : ℝ), Y.IsForm u → Y.IsNearlyFlat c ε a k a' → (∀ α i, ContDiff ℝ ∞ (w α i)) →
      (∀ α, ∀ x ∈ Icc (Y.lo' α) (Y.hi' α), ∀ i, k α x (w α i x) = u α i x) →
      (∀ α, ContDiff ℝ ∞ (ξ α)) → 0 ≤ X → 0 ≤ Z →
      (∀ α, (∫ x in Icc (Y.lo' α) (Y.hi' α), ∑ i, ‖pd i (ξ α) x - w α i x‖ ^ 2) ≤ X ∧
        (∫ x in Icc (Y.lo' α) (Y.hi' α), ‖ξ α x‖ ^ 2) ≤ Z ∧
        ε ^ 2 * (∫ x in Icc (Y.lo' α) (Y.hi' α), ∑ i, ‖u α i x‖ ^ 2) ≤ X) →
      ∃ z : ι → ι → Fib, ∀ γ δ, ‖z γ δ‖ ^ 2 ≤ C * (Z + X) ∧ (Y.Meets γ δ →
        (∫ y in Icc (Y.lo δ) (Y.hi δ), ‖ξ γ (Y.τ δ γ y) - c γ δ (ξ δ y) - z γ δ‖ ^ 2) ≤
          C * X) := by
  choose CO hCO0 hCO using fun p : ι × ι => Y.exists_overlap_constant hc p.1 p.2
  obtain ⟨o, ho0, hoγ⟩ := exists_uniform_bound CO hCO0
  refine ⟨3 * o, by positivity, fun ε a a' k u w ξ X Z hu hf hw hkw hξ hX hZ hb => ?_⟩
  have hz : ∀ γ δ, ∃ z : Fib, ‖z‖ ^ 2 ≤ 3 * o * (Z + X) ∧ (Y.Meets γ δ →
      (∫ y in Icc (Y.lo δ) (Y.hi δ), ‖ξ γ (Y.τ δ γ y) - c γ δ (ξ δ y) - z‖ ^ 2) ≤
        3 * o * X) := by
    intro γ δ
    by_cases hm : Y.Meets γ δ
    swap
    · exact ⟨0, by rw [norm_zero]; nlinarith, fun h => absurd h hm⟩
    obtain ⟨z, h1, h2⟩ := hCO (γ, δ) hm ε a a' k u w ξ hu hf hw hkw hξ
    obtain ⟨p1, z1, -⟩ := hb γ
    obtain ⟨p2, z2, u2⟩ := hb δ
    have s0 := hCO0 (γ, δ)
    refine ⟨z, h2.trans ?_, fun _ => h1.trans ?_⟩
    · refine (mul_le_mul_of_nonneg_left (c := 3 * (Z + X)) ?_ s0).trans ?_
      · linarith
      · nlinarith [hoγ (γ, δ)]
    · refine (mul_le_mul_of_nonneg_left (c := 3 * X) ?_ s0).trans ?_
      · linarith
      · nlinarith [hoγ (γ, δ)]
  choose z hz using hz
  exact ⟨z, hz⟩

/-- The constants of all overlaps are near a coboundary. -/
theorem exists_corrections {c : ι → ι → (Fib →L[ℝ] Fib)} (hc : Y.IsConstCocycle c)
    (hac : Y.IsAcyclic c) :
    ∃ C, 0 ≤ C ∧ ∀ (ξ : ι → Coord → Fib) (z : ι → ι → Fib) (X Z : ℝ),
      (∀ α, ContDiff ℝ ∞ (ξ α)) → 0 ≤ X →
      (∀ γ δ, ‖z γ δ‖ ^ 2 ≤ Z ∧ (Y.Meets γ δ →
        (∫ y in Icc (Y.lo δ) (Y.hi δ), ‖ξ γ (Y.τ δ γ y) - c γ δ (ξ δ y) - z γ δ‖ ^ 2) ≤ X)) →
      ∃ b : ι → Fib, (∀ γ, ‖b γ‖ ^ 2 ≤ C * Z) ∧
        ∀ γ δ, Y.Meets γ δ → ‖z γ δ - (b γ - c γ δ (b δ))‖ ^ 2 ≤ C * X := by
  classical
  choose CD hCD0 hCD using fun p : ι × ι × ι => Y.exists_defect_le hc p.1 p.2.1 p.2.2
  obtain ⟨d, hd0, hdγ⟩ := exists_uniform_bound CD hCD0
  obtain ⟨CB, hCB0, hCB⟩ := Y.exists_coboundary_le hac
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  refine ⟨CB * (n * n) + CB * (n * n * n * (3 * d)), by positivity,
    fun ξ z X Z hξ hX hz => ?_⟩
  obtain ⟨b, hb1, hb2⟩ := hCB z
  have hD : ∀ α β g, (if Y.MeetsThree α β g then
      ‖z α g - z α β - c α β (z β g)‖ ^ 2 else 0) ≤ 3 * d * X := by
    intro α β g
    split_ifs with h3
    · obtain ⟨m1, m2, m3⟩ := h3.meets
      refine (hCD (α, β, g) h3 ξ z hξ).trans ?_
      refine (mul_le_mul_of_nonneg_left (c := 3 * X) ?_ (hCD0 (α, β, g))).trans ?_
      · linarith [(hz α g).2 m2, (hz α β).2 m1, (hz β g).2 m3]
      · nlinarith [hdγ (α, β, g)]
    · positivity
  refine ⟨b, fun γ => (hb1 γ).trans ?_, fun γ δ hm => (hb2 γ δ hm).trans ?_⟩
  · have h1 : ∑ α, ∑ β, ‖z α β‖ ^ 2 ≤ n * (n * Z) :=
      (Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => (hz α β).1).trans_eq
        (by simp [hn])
    have hZ : 0 ≤ Z := (sq_nonneg _).trans (hz γ γ).1
    refine (mul_le_mul_of_nonneg_left h1 hCB0).trans ?_
    nlinarith [mul_nonneg (mul_nonneg hCB0 (by positivity : 0 ≤ n * n * n * (3 * d))) hZ]
  · have h1 : ∑ α, ∑ β, ∑ g, (if Y.MeetsThree α β g then
        ‖z α g - z α β - c α β (z β g)‖ ^ 2 else 0) ≤ n * (n * (n * (3 * d * X))) :=
      (Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ =>
        Finset.sum_le_sum fun g _ => hD α β g).trans_eq (by simp [hn])
    refine (mul_le_mul_of_nonneg_left h1 hCB0).trans ?_
    nlinarith [mul_nonneg (mul_nonneg hCB0 (by positivity : 0 ≤ n * n)) hX]

/-- **Primitives that agree on overlaps.**  A one-form has on the outer boxes primitives in the
gauges that fit together by the constants, all up to its rotation and the error of the gauges. -/
theorem exists_adjusted_primitives {c : ι → ι → (Fib →L[ℝ] Fib)} (hc : Y.IsConstCocycle c)
    (hac : Y.IsAcyclic c) :
    ∃ C, 0 ≤ C ∧ ∀ (ε : ℝ) (a a' : ι → Fin 3 → Coord → Fib)
      (k : ι → Coord → (Fib →L[ℝ] Fib)) (u : ι → Fin 3 → Coord → Fib),
      Y.IsConn a → Y.IsForm u → Y.IsNearlyFlat c ε a k a' →
      ∃ (w : ι → Fin 3 → Coord → Fib) (η : ι → Coord → Fib),
        (∀ γ i, ContDiff ℝ ∞ (w γ i)) ∧
        (∀ γ, ∀ x ∈ Icc (Y.lo' γ) (Y.hi' γ), ∀ i, k γ x (w γ i x) = u γ i x) ∧
        (∀ γ, ContDiff ℝ ∞ (η γ)) ∧
        (∀ γ, (∫ x in Icc (Y.lo' γ) (Y.hi' γ), ∑ i, ‖pd i (η γ) x - w γ i x‖ ^ 2) ≤
          C * ((∑ δ, ∑ i, ∫ x in Icc (Y.lo' δ) (Y.hi' δ), ‖covRot (a δ) (u δ) i x‖ ^ 2) +
            ε ^ 2 * Y.energy u)) ∧
        (∀ γ, (∫ x in Icc (Y.lo' γ) (Y.hi' γ), ‖η γ x‖ ^ 2) ≤
          C * (Y.energy u +
            ((∑ δ, ∑ i, ∫ x in Icc (Y.lo' δ) (Y.hi' δ), ‖covRot (a δ) (u δ) i x‖ ^ 2) +
              ε ^ 2 * Y.energy u))) ∧
        (∀ γ δ, Y.Meets γ δ →
          (∫ y in Icc (Y.lo δ) (Y.hi δ), ‖η γ (Y.τ δ γ y) - c γ δ (η δ y)‖ ^ 2) ≤
          C * ((∑ δ, ∑ i, ∫ x in Icc (Y.lo' δ) (Y.hi' δ), ‖covRot (a δ) (u δ) i x‖ ^ 2) +
            ε ^ 2 * Y.energy u)) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := Y.exists_primitives c
  obtain ⟨C₂, hC₂0, hC₂⟩ := Y.exists_overlap_constants hc
  obtain ⟨C₃, hC₃0, hC₃⟩ := Y.exists_corrections hc hac
  obtain ⟨V, hV0, hVγ⟩ := exists_uniform_bound
    (fun γ => volume.real (Icc (Y.lo' γ) (Y.hi' γ)) + volume.real (Icc (Y.lo γ) (Y.hi γ)))
    fun γ => add_nonneg measureReal_nonneg measureReal_nonneg
  refine ⟨C₁ + (2 * C₁ + 2 * V * (C₃ * (C₂ * C₁))) +
    (2 * (C₂ * C₁) + 2 * V * (C₃ * (C₂ * C₁))), by positivity, fun ε a a' k u ha hu hf => ?_⟩
  obtain ⟨w, ξ, hw, hkw, hξ, hb⟩ := hC₁ ε a a' k u ha hu hf
  have hE0 : 0 ≤ Y.energy u := Y.energy_nonneg u
  set R := ∑ δ, ∑ i, ∫ x in Icc (Y.lo' δ) (Y.hi' δ), ‖covRot (a δ) (u δ) i x‖ ^ 2
  set E := Y.energy u
  set X := R + ε ^ 2 * E
  have hX0 : 0 ≤ X := add_nonneg (Finset.sum_nonneg fun δ _ => Finset.sum_nonneg fun i _ =>
    integral_nonneg fun x => sq_nonneg _) (mul_nonneg (sq_nonneg ε) hE0)
  obtain ⟨z, hz⟩ := hC₂ ε a a' k u w ξ (C₁ * X) (C₁ * E) hu hf hw hkw hξ (by positivity)
    (by positivity) hb
  obtain ⟨b, hb1, hb2⟩ := hC₃ ξ z _ _ hξ (by positivity) hz
  refine ⟨w, fun γ x => ξ γ x - b γ, hw, hkw, fun γ => (hξ γ).sub contDiff_const,
    fun γ => ?_, fun γ => ?_, fun γ δ hm => ?_⟩
  · have he' : ∀ i x, pd i (fun y => ξ γ y - b γ) x = pd i (ξ γ) x := fun i x => by
      simp only [pd, fderiv_sub_const]
    simp only [he']
    refine (hb γ).1.trans (mul_le_mul_of_nonneg_right ?_ hX0)
    rw [add_assoc]
    exact le_add_of_nonneg_right (by positivity)
  · have c1 : Continuous fun x => 2 * ‖ξ γ x‖ ^ 2 :=
      continuous_const.mul ((hξ γ).continuous.norm.pow 2)
    calc ∫ x in Icc (Y.lo' γ) (Y.hi' γ), ‖ξ γ x - b γ‖ ^ 2
        ≤ ∫ x in Icc (Y.lo' γ) (Y.hi' γ), (2 * ‖ξ γ x‖ ^ 2 + 2 * ‖b γ‖ ^ 2) := by
          refine setIntegral_mono_on
            (((hξ γ).sub contDiff_const).continuous.norm.pow 2).integrableOn_Icc
            (c1.add continuous_const).integrableOn_Icc measurableSet_Icc fun x _ => ?_
          nlinarith [norm_sub_le (ξ γ x) (b γ), norm_nonneg (ξ γ x - b γ),
            sq_nonneg (‖ξ γ x‖ - ‖b γ‖)]
      _ ≤ (2 * C₁ + 2 * V * (C₃ * (C₂ * C₁))) * (E + X) := by
          rw [integral_add c1.integrableOn_Icc continuous_const.integrableOn_Icc,
            integral_const_mul, setIntegral_const, smul_eq_mul]
          have h1 : volume.real (Icc (Y.lo' γ) (Y.hi' γ)) * (2 * ‖b γ‖ ^ 2) ≤
              V * (2 * (C₃ * (C₂ * (C₁ * E + C₁ * X)))) :=
            mul_le_mul (le_trans (le_add_of_nonneg_right measureReal_nonneg) (hVγ γ))
              (by linarith [hb1 γ]) (by positivity) hV0
          nlinarith [(hb γ).2.1, mul_nonneg hC₁0 hX0]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (add_nonneg hE0 hX0)
          linarith [show (0 : ℝ) ≤ 2 * (C₂ * C₁) + 2 * V * (C₃ * (C₂ * C₁)) by positivity]
  · have hI : IsCompact (Icc (Y.lo δ) (Y.hi δ)) := isCompact_Icc
    have hτc := (Y.τ_smooth δ γ).continuousOn.mono (Y.meets_near hm).1
    have c2 : ContinuousOn (fun y => ξ γ (Y.τ δ γ y) - c γ δ (ξ δ y)) (Icc (Y.lo δ) (Y.hi δ)) :=
      ((hξ γ).continuous.comp_continuousOn hτc).sub
        ((c γ δ).continuous.comp (hξ δ).continuous).continuousOn
    have c3 : ContinuousOn (fun y => 2 * ‖ξ γ (Y.τ δ γ y) - c γ δ (ξ δ y) - z γ δ‖ ^ 2)
        (Icc (Y.lo δ) (Y.hi δ)) :=
      continuousOn_const.mul ((c2.sub continuousOn_const).norm.pow 2)
    have e1 : ∀ y, (ξ γ (Y.τ δ γ y) - b γ) - c γ δ (ξ δ y - b δ) =
        (ξ γ (Y.τ δ γ y) - c γ δ (ξ δ y) - z γ δ) + (z γ δ - (b γ - c γ δ (b δ))) := fun y => by
      rw [map_sub]; abel
    calc ∫ y in Icc (Y.lo δ) (Y.hi δ), ‖(ξ γ (Y.τ δ γ y) - b γ) - c γ δ (ξ δ y - b δ)‖ ^ 2
        ≤ ∫ y in Icc (Y.lo δ) (Y.hi δ), (2 * ‖ξ γ (Y.τ δ γ y) - c γ δ (ξ δ y) - z γ δ‖ ^ 2 +
            2 * ‖z γ δ - (b γ - c γ δ (b δ))‖ ^ 2) := by
          simp only [e1]
          refine setIntegral_mono_on ?_ ((c3.add continuousOn_const).integrableOn_compact hI)
            measurableSet_Icc fun y _ => norm_add_sq_le_two _ _
          exact (((c2.sub continuousOn_const).add continuousOn_const).norm.pow
            2).integrableOn_compact hI
      _ ≤ (2 * (C₂ * C₁) + 2 * V * (C₃ * (C₂ * C₁))) * X := by
          rw [integral_add (c3.integrableOn_compact hI)
            continuous_const.integrableOn_Icc, integral_const_mul, setIntegral_const, smul_eq_mul]
          have h1 : volume.real (Icc (Y.lo δ) (Y.hi δ)) *
              (2 * ‖z γ δ - (b γ - c γ δ (b δ))‖ ^ 2) ≤ V * (2 * (C₃ * (C₂ * (C₁ * X)))) :=
            mul_le_mul (le_trans (le_add_of_nonneg_left measureReal_nonneg) (hVγ δ))
              (by linarith [hb2 γ δ hm]) (by positivity) hV0
          nlinarith [(hz γ δ).2 hm]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hX0

end Model

end Gauge.CylinderDecay

end
