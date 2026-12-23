/-
Wedge products over the edges of a graph near the strata of the compactified configurations.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Extension.PairExtension
import Canon.Manifold.ConfigurationExtension
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Edges near a stratum

Near a point of the stratum of a nested family two points in a common set differ by the product
of the scales above the smallest such set times a smooth vector, which at the stratum is the
difference of their screens there and so is not zero.  Two-forms that are smooth off the diagonal
and extend to the blow-up over the coinciding points therefore give wedge products over the edges
that extend smoothly to the compactification.

## Main results

* `Gauge.AxelrodSinger.exists_stratum_factor`: the factorisation.
* `Gauge.AxelrodSinger.exists_contDiffOn_edgePull_stratum`: the extension near a point of a stratum.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Manifold Jacobi Jacobi.PointClusters
open scoped Manifold ContDiff Topology

noncomputable section

namespace Gauge.AxelrodSinger

variable {m : ℕ} {M : Type*} {𝒮 : Finset (Finset (Fin m))} {x : Fin m → M}
  {u : ↥𝒮 → Fin m → E3}

/-- The points with an element of a common set of a nested family have one block. -/
theorem nestedBlock_congr (hn : ∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T)
    {A : Finset (Fin m)} (hA : A ∈ 𝒮) {i j : Fin m} (hi : i ∈ A) (hj : j ∈ A) :
    nestedBlock 𝒮 i = nestedBlock 𝒮 j := by
  have key : ∀ {a b : Fin m}, a ∈ A → b ∈ A → nestedBlock 𝒮 a ⊆ nestedBlock 𝒮 b := by
    intro a b ha hb k hk
    simp only [nestedBlock, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_filter, id_eq] at hk ⊢
    rcases hk with rfl | ⟨T, ⟨hT, haT⟩, hkT⟩
    · exact Or.inr ⟨A, ⟨hA, hb⟩, ha⟩
    rcases hn T hT A hA with h | h | h
    · exact Or.inr ⟨A, ⟨hA, hb⟩, h hkT⟩
    · exact Or.inr ⟨T, ⟨hT, h hb⟩, hkT⟩
    · exact absurd ha (Finset.disjoint_left.1 h haT)
  exact (key hi hj).antisymm (key hj hi)

/-- The mean of a vector constant on a nonempty set. -/
theorem blockMean_eq_of_const {A : Finset (Fin m)} {v : Fin m → E3} {i : Fin m} (hi : i ∈ A)
    (h : ∀ j ∈ A, v j = v i) : blockMean A v = v i := by
  rw [blockMean, Finset.sum_congr rfl h, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast (Finset.card_ne_zero_of_mem hi)), one_smul]

/-- The projection to a screen leaves the screen of a stratum point as it is. -/
theorem screenProjection_screen (h : IsStratumPoint 𝒮 x u) (S : ↥𝒮) :
    screenProjection 𝒮 S.1 (u S) = u S := by
  funext i
  unfold screenProjection
  split
  · next hi =>
    rw [blockMean_eq_of_const (A := nestedChild 𝒮 S.1 i) (Finset.mem_insert_self i _)
        fun j hj => ?_,
      show blockMean S.1 (u S) = 0 from ?_, sub_zero]
    · rw [blockMean, h.sum_eq_zero S, smul_zero]
    · simp only [nestedBlock, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_filter, id_eq,
        nestedChild] at hj
      rcases hj with rfl | ⟨T, ⟨⟨hT, hTS⟩, hiT⟩, hjT⟩
      · rfl
      · exact h.constant S T hT hTS j hjT i hiT
  · next hi => exact (h.eq_zero S i hi).symm

/-- The normalised screen of a stratum point is the screen. -/
theorem normalisedScreen_screen (h : IsStratumPoint 𝒮 x u) (S : ↥𝒮) :
    normalisedScreen 𝒮 S.1 (u S) = u S := by
  funext i
  unfold normalisedScreen
  rw [screenProjection_screen h S, h.norm_eq_one S, Real.sqrt_one, inv_one, one_smul]

/-- The parameters at which no screen degenerates. -/
def screenDomain (𝒮 : Finset (Finset (Fin m))) : Set (StratumParameters 𝒮) :=
  {q | ∀ S : ↥𝒮, ∑ j ∈ S.1, ‖screenProjection 𝒮 S.1 (q.2.1 S) j‖ ^ 2 ≠ 0}

theorem contDiff_screenProjection (S : Finset (Fin m)) (i : Fin m) :
    ContDiff ℝ ∞ fun v : Fin m → E3 => screenProjection 𝒮 S v i := by
  have hmean : ∀ A : Finset (Fin m), ContDiff ℝ ∞ fun v : Fin m → E3 => blockMean A v := fun A =>
    (ContDiff.sum fun j _ => contDiff_apply ℝ E3 j).const_smul _
  unfold screenProjection
  by_cases hi : i ∈ S
  · simp only [if_pos hi]
    exact (hmean _).sub (hmean _)
  · simp only [if_neg hi]
    exact contDiff_const

theorem contDiff_screenNormSq (S : ↥𝒮) : ContDiff ℝ ∞ fun q : StratumParameters 𝒮 =>
    ∑ j ∈ S.1, ‖screenProjection 𝒮 S.1 (q.2.1 S) j‖ ^ 2 :=
  ContDiff.sum fun j _ => ((contDiff_screenProjection S.1 j).comp
    ((contDiff_apply ℝ (Fin m → E3) S).comp (contDiff_fst.comp contDiff_snd))).norm_sq ℝ

theorem isOpen_screenDomain : IsOpen (screenDomain 𝒮) := by
  simp only [screenDomain, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun S =>
    isOpen_ne_fun (contDiff_screenNormSq S).continuous continuous_const

theorem mem_screenDomain (h : IsStratumPoint 𝒮 x u) (y : Fin m → E3) (t : ↥𝒮 → ℝ) :
    ((y, u, t) : StratumParameters 𝒮) ∈ screenDomain 𝒮 := fun S => by
  show ∑ j ∈ S.1, ‖screenProjection 𝒮 S.1 (u S) j‖ ^ 2 ≠ 0
  rw [screenProjection_screen h S, h.norm_eq_one S]
  exact one_ne_zero

theorem contDiffOn_normalisedScreen (S : ↥𝒮) (i : Fin m) :
    ContDiffOn ℝ ∞ (fun q : StratumParameters 𝒮 => normalisedScreen 𝒮 S.1 (q.2.1 S) i)
      (screenDomain 𝒮) := by
  intro q hq
  have hpos : 0 < ∑ j ∈ S.1, ‖screenProjection 𝒮 S.1 (q.2.1 S) j‖ ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun j _ => sq_nonneg _) (Ne.symm (hq S))
  exact ((((contDiff_screenNormSq S).contDiffAt.sqrt hpos.ne').inv
    (Real.sqrt_pos.2 hpos).ne').smul (((contDiff_screenProjection S.1 i).comp
      ((contDiff_apply ℝ (Fin m → E3) S).comp
        (contDiff_fst.comp contDiff_snd))).contDiffAt)).contDiffWithinAt

theorem contDiff_scaleProduct (S : ↥𝒮) :
    ContDiff ℝ ∞ fun q : StratumParameters 𝒮 => scaleProduct q.2.2 S := by
  refine contDiff_prod fun T _ => ?_
  by_cases hT : S.1 ⊆ T.1
  · simp only [if_pos hT]
    exact (contDiff_apply ℝ ℝ T).comp (contDiff_snd.comp contDiff_snd)
  · simp only [if_neg hT]
    exact contDiff_const

theorem contDiffOn_stratumDisplacement (i : Fin m) :
    ContDiffOn ℝ ∞ (fun q : StratumParameters 𝒮 => stratumDisplacement q i) (screenDomain 𝒮) :=
  (((ContDiff.sum fun j _ => contDiff_apply ℝ E3 j).const_smul _).comp
    contDiff_fst).contDiffOn.add (ContDiffOn.sum fun S _ =>
      (contDiff_scaleProduct S).contDiffOn.smul (contDiffOn_normalisedScreen S i))

/-- At a stratum point the coordinates are those of the points themselves. -/
theorem stratumDisplacement_stratum (h : IsStratumPoint 𝒮 x u) {y : Fin m → E3}
    (hy : ∀ i j, x i = x j → y i = y j) (i : Fin m) :
    stratumDisplacement ((y, u, 0) : StratumParameters 𝒮) i = y i := by
  have hz : ∀ S : ↥𝒮, scaleProduct (0 : ↥𝒮 → ℝ) S = 0 := fun S =>
    Finset.prod_eq_zero (Finset.mem_univ S) (by simp)
  simp only [stratumDisplacement, hz, zero_smul, Finset.sum_const_zero, add_zero]
  refine blockMean_eq_of_const (Finset.mem_insert_self i _) fun j hj => ?_
  simp only [nestedBlock, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_filter, id_eq] at hj
  rcases hj with rfl | ⟨T, ⟨hT, hiT⟩, hjT⟩
  · rfl
  · exact hy j i ((h.eq_iff j i).2 (Or.inr ⟨T, hT, hjT, hiT⟩))

/-- Two points in a common set differ by a scale times a vector that does not vanish at the
stratum. -/
theorem exists_stratum_factor (h : IsStratumPoint 𝒮 x u) {i j : Fin m} (hij : i ≠ j)
    (hx : x i = x j) :
    ∃ (A : ↥𝒮) (U : StratumParameters 𝒮 → E3), ContDiffOn ℝ ∞ U (screenDomain 𝒮) ∧
      (∀ q, stratumDisplacement q j = stratumDisplacement q i + scaleProduct q.2.2 A • U q) ∧
      ∀ y, U ((y, u, 0) : StratumParameters 𝒮) ≠ 0 := by
  classical
  obtain ⟨B, hB, hiB, hjB⟩ := ((h.eq_iff i j).1 hx).resolve_left hij
  obtain ⟨A, hA', hmin⟩ := (𝒮.filter fun S => i ∈ S ∧ j ∈ S).exists_min_image Finset.card
    ⟨B, Finset.mem_filter.2 ⟨hB, hiB, hjB⟩⟩
  obtain ⟨hA, hiA, hjA⟩ := Finset.mem_filter.1 hA'
  have hout : ∀ S : ↥𝒮, ¬ S.1 ⊆ A →
      ∀ v, normalisedScreen 𝒮 S.1 v j = normalisedScreen 𝒮 S.1 v i := by
    intro S hS v
    rcases h.nested S.1 S.2 A hA with h1 | h1 | h1
    · exact absurd h1 hS
    · have hc : nestedChild 𝒮 S.1 j = nestedChild 𝒮 S.1 i :=
        nestedBlock_congr (fun R hR T hT => h.nested R (Finset.mem_filter.1 hR).1 T
          (Finset.mem_filter.1 hT).1) (Finset.mem_filter.2 ⟨hA, h1.ssubset_of_not_subset hS⟩)
          hjA hiA
      simp only [normalisedScreen, screenProjection, h1 hiA, h1 hjA, if_true, hc]
    · have hi' : i ∉ S.1 := fun e => Finset.disjoint_left.1 h1 e hiA
      have hj' : j ∉ S.1 := fun e => Finset.disjoint_left.1 h1 e hjA
      simp only [normalisedScreen, screenProjection, hi', hj', if_false]
  let w : ↥𝒮 → (↥𝒮 → ℝ) → ℝ := fun S t =>
    if S.1 ⊆ A then ∏ T : ↥𝒮, if S.1 ⊆ T.1 ∧ ¬ A ⊆ T.1 then t T else 1 else 0
  have hw : ∀ (S : ↥𝒮), S.1 ⊆ A → ∀ t, scaleProduct t S = scaleProduct t ⟨A, hA⟩ * w S t := by
    intro S hS t
    simp only [w, if_pos hS, scaleProduct, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun T _ => ?_
    by_cases h1 : A ⊆ T.1
    · simp [h1, hS.trans h1]
    · simp [h1]
  refine ⟨⟨A, hA⟩, fun q => ∑ S : ↥𝒮, w S q.2.2 •
    (normalisedScreen 𝒮 S.1 (q.2.1 S) j - normalisedScreen 𝒮 S.1 (q.2.1 S) i), ?_, fun q => ?_,
    fun y => ?_⟩
  · refine ContDiffOn.sum fun S _ =>
      ContDiffOn.smul (f := fun q : StratumParameters 𝒮 => w S q.2.2) ?_
      ((contDiffOn_normalisedScreen S j).sub (contDiffOn_normalisedScreen S i))
    by_cases hS : S.1 ⊆ A
    · simp only [w, if_pos hS]
      refine (contDiff_prod fun T _ => ?_).contDiffOn
      by_cases hT : S.1 ⊆ T.1 ∧ ¬ A ⊆ T.1
      · simp only [if_pos hT]
        exact (contDiff_apply ℝ ℝ T).comp (contDiff_snd.comp contDiff_snd)
      · simp only [if_neg hT]
        exact contDiff_const
    · simp only [w, if_neg hS]
      exact contDiffOn_const
  · have hblock : nestedBlock 𝒮 j = nestedBlock 𝒮 i := nestedBlock_congr h.nested hA hjA hiA
    simp only [stratumDisplacement, hblock, Finset.smul_sum, smul_smul, add_assoc,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : S.1 ⊆ A
    · rw [← hw S hS, smul_sub]
      abel
    · rw [hout S hS, sub_self, smul_zero, add_zero]
  · show ∑ S : ↥𝒮, w S (0 : ↥𝒮 → ℝ) •
      (normalisedScreen 𝒮 S.1 (u S) j - normalisedScreen 𝒮 S.1 (u S) i) ≠ 0
    rw [Finset.sum_eq_single (⟨A, hA⟩ : ↥𝒮) (fun S _ hne => ?_)
      (fun he => absurd (Finset.mem_univ _) he)]
    · have hwA : w ⟨A, hA⟩ (0 : ↥𝒮 → ℝ) = 1 := by
        simp only [w, subset_refl, if_true]
        exact Finset.prod_eq_one fun T _ => if_neg fun e => e.2 e.1
      rw [hwA, one_smul, normalisedScreen_screen h, sub_ne_zero]
      intro he
      rcases h.separates ⟨A, hA⟩ j hjA i hiA he with e | ⟨T, hT, hTA, hjT, hiT⟩
      · exact hij e.symm
      · exact absurd (hmin T (Finset.mem_filter.2 ⟨hT, hiT, hjT⟩))
          (not_le.2 (Finset.card_lt_card hTA))
    · by_cases hS : S.1 ⊆ A
      · have hwS : w S (0 : ↥𝒮 → ℝ) = 0 := by
          simp only [w, if_pos hS]
          refine Finset.prod_eq_zero (Finset.mem_univ S) ?_
          rw [if_pos ⟨subset_rfl, fun e => hne (Subtype.ext (hS.antisymm e))⟩]
          rfl
        rw [hwS, zero_smul]
      · simp only [w, if_neg hS, zero_smul]

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {D : Diagram (Fin m) Empty}
  {ζ : Fin m × Fin 3 → (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}

/-- The parameters near a point of a stratum at which the coordinates are smooth. -/
theorem exists_stratumChartDomain (h : IsStratumPoint 𝒮 x u) {c : Fin m → M}
    (hc : ∀ i, x i ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) (c i)).source)
    (hceq : ∀ i j, x i = x j → c i = c j) :
    ∃ Ω : Set (StratumParameters 𝒮), IsOpen Ω ∧
      ((fun i => extChartAt (𝓡 3) (c i) (x i), u, 0) : StratumParameters 𝒮) ∈ Ω ∧
      Ω ⊆ screenDomain 𝒮 ∧
      (∀ i, stratumDisplacement ((fun i => extChartAt (𝓡 3) (c i) (x i), u, 0) :
        StratumParameters 𝒮) i = extChartAt (𝓡 3) (c i) (x i)) ∧
      (∀ i, ∀ q ∈ Ω, ContMDiffAt 𝓘(ℝ, StratumParameters 𝒮) (𝓡 3) ∞
        (fun q => stratumCoordinates c q i) q) ∧
      ∀ i, stratumCoordinates c ((fun i => extChartAt (𝓡 3) (c i) (x i), u, 0) :
        StratumParameters 𝒮) i = x i := by
  set q₀ : StratumParameters 𝒮 := (fun i => extChartAt (𝓡 3) (c i) (x i), u, 0)
  have hsrc : ∀ i, x i ∈ (extChartAt (𝓡 3) (c i)).source := fun i => by
    rw [extChartAt_source]
    exact hc i
  have hd₀ : ∀ i, stratumDisplacement q₀ i = extChartAt (𝓡 3) (c i) (x i) := fun i =>
    stratumDisplacement_stratum h (y := fun i => extChartAt (𝓡 3) (c i) (x i))
      (fun a b e => by simp only [hceq a b e, e]) i
  let Ω : Set (StratumParameters 𝒮) := screenDomain 𝒮 ∩
    ⋂ i, {q ∈ screenDomain 𝒮 | stratumDisplacement q i ∈ (extChartAt (𝓡 3) (c i)).target}
  have hΩ : IsOpen Ω := isOpen_screenDomain.inter (isOpen_iInter_of_finite fun i =>
    (contDiffOn_stratumDisplacement i).continuousOn.isOpen_inter_preimage isOpen_screenDomain
      (isOpen_extChartAt_target _))
  have hq₀ : q₀ ∈ Ω := ⟨mem_screenDomain h _ _, mem_iInter.2 fun i => ⟨mem_screenDomain h _ _, by
    rw [hd₀]
    exact (extChartAt (𝓡 3) (c i)).map_source (hsrc i)⟩⟩
  have hsm : ∀ i, ∀ q ∈ Ω, ContMDiffAt 𝓘(ℝ, StratumParameters 𝒮) (𝓡 3) ∞
      (fun q => stratumCoordinates c q i) q := fun i q hq =>
    ((contMDiffOn_extChartAt_symm (n := ∞) (c i)).contMDiffAt
      ((isOpen_extChartAt_target _).mem_nhds (mem_iInter.1 hq.2 i).2)).comp q
      (((contDiffOn_stratumDisplacement i).contDiffAt
        (isOpen_screenDomain.mem_nhds hq.1)).contMDiffAt)
  have hval : ∀ i, stratumCoordinates c q₀ i = x i := fun i => by
    rw [stratumCoordinates, hd₀, (extChartAt (𝓡 3) (c i)).left_inv (hsrc i)]
  exact ⟨Ω, hΩ, hq₀, inter_subset_left, hd₀, hsm, hval⟩

/-- Near a point of a stratum, at positive scales the coordinates are distinct points. -/
theorem eventually_injective_stratumCoordinates [T2Space M] (h : IsStratumPoint 𝒮 x u)
    {c : Fin m → M} (hc : ∀ i, x i ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) (c i)).source)
    (hceq : ∀ i j, x i = x j → c i = c j) :
    ∀ᶠ q in 𝓝 ((fun i => extChartAt (𝓡 3) (c i) (x i), u, 0) : StratumParameters 𝒮),
      (∀ S, 0 < q.2.2 S) → Function.Injective (stratumCoordinates c q) := by
  obtain ⟨Ω, hΩ, hq₀, hΩs, hd₀, hsm, hval⟩ := exists_stratumChartDomain h hc hceq
  have htgt : ∀ i, ∀ᶠ q in 𝓝 ((fun i => extChartAt (𝓡 3) (c i) (x i), u, 0) : StratumParameters 𝒮),
      stratumDisplacement q i ∈ (extChartAt (𝓡 3) (c i)).target := fun i =>
    ((contDiffOn_stratumDisplacement i).continuousOn.continuousAt
      (isOpen_screenDomain.mem_nhds (hΩs hq₀))).preimage_mem_nhds
      ((isOpen_extChartAt_target _).mem_nhds (by
        rw [hd₀]
        exact (extChartAt (𝓡 3) (c i)).map_source (by rw [extChartAt_source]; exact hc i)))
  have key : ∀ i j,
      ∀ᶠ q in 𝓝 ((fun i => extChartAt (𝓡 3) (c i) (x i), u, 0) : StratumParameters 𝒮),
        i ≠ j → (∀ S, 0 < q.2.2 S) → stratumCoordinates c q i ≠ stratumCoordinates c q j := by
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · exact Eventually.of_forall fun q hne => absurd rfl hne
    by_cases he : x i = x j
    · obtain ⟨A, V, hV, hfac, hne⟩ := exists_stratum_factor h hij he
      filter_upwards [htgt i, htgt j,
        (hV.continuousOn.continuousAt (isOpen_screenDomain.mem_nhds (hΩs hq₀))).eventually_ne
          (hne _)] with q hi hj hVq _ hpos heq
      rw [hceq i j he] at hi
      have h1 : stratumDisplacement q i = stratumDisplacement q j :=
        (extChartAt (𝓡 3) (c j)).symm.injOn hi hj
          (by simpa only [stratumCoordinates, hceq i j he] using heq)
      refine smul_ne_zero (Finset.prod_pos fun T _ => ?_).ne' hVq
        (left_eq_add.1 (h1.trans (hfac q)))
      split
      · exact hpos T
      · exact one_pos
    · exact (((hsm i _ hq₀).continuousAt.prodMk (hsm j _ hq₀).continuousAt).eventually
        ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds
          (show stratumCoordinates c _ i ≠ stratumCoordinates c _ j by rwa [hval, hval]))).mono
        fun q hne _ _ => hne
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => key i j] with
    q hq hpos i j hij
  exact by_contra fun hne => hq i j hne hpos hij

/-- **The wedge product over the edges extends near a point of a stratum.**  Where the ends of an
edge are apart its form is smooth, where two vertices coincide it extends to the blow-up, and for an
edge from a vertex to itself it is smooth along the diagonal. -/
theorem exists_contDiffOn_edgePull_stratum (h : IsStratumPoint 𝒮 x u) {c : Fin m → M}
    (hc : ∀ i, x i ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) (c i)).source)
    (hceq : ∀ i j, x i = x j → c i = c j)
    (happ : ∀ t ∈ D.tailSlots, x t.1 ≠ x (D.slotPair t).1 →
      ∃ S : Set (M × M), IsOpen S ∧ (x t.1, x (D.slotPair t).1) ∈ S ∧
        ∀ p₀ : M × M, ContDiffOn ℝ ∞ (formInChartB ((𝓡 3).prod (𝓡 3)) p₀ (ζ t))
          ((extChartAt ((𝓡 3).prod (𝓡 3)) p₀).target ∩
            (extChartAt ((𝓡 3).prod (𝓡 3)) p₀).symm ⁻¹' S))
    (hblow : ∀ t ∈ D.tailSlots, t.1 ≠ (D.slotPair t).1 → x t.1 = x (D.slotPair t).1 →
      ExtendsToBlowupAt (ζ t) (x t.1))
    (hself : ∀ t ∈ D.tailSlots, t.1 = (D.slotPair t).1 →
      ExtendsAlong (ζ t) (extChartAt (𝓡 3) (c t.1)).symm (extChartAt (𝓡 3) (c t.1)).symm univ
        (extChartAt (𝓡 3) (c t.1) (x t.1))) :
    ∃ N ∈ 𝓝 ((fun i => extChartAt (𝓡 3) (c i) (x i), u, 0) : StratumParameters 𝒮),
      ∀ a : Fin m × Fin 3 → StratumParameters 𝒮,
        ∃ f : StratumParameters 𝒮 → ℝ, ContDiffOn ℝ ∞ f N ∧ ∀ q ∈ N, (∀ S, 0 < q.2.2 S) →
          f q = edgePull D ζ (fun i q => stratumCoordinates c q i) q a := by
  set q₀ : StratumParameters 𝒮 := (fun i => extChartAt (𝓡 3) (c i) (x i), u, 0)
  have hsrc : ∀ i, x i ∈ (extChartAt (𝓡 3) (c i)).source := fun i => by
    rw [extChartAt_source]
    exact hc i
  obtain ⟨Ω, hΩ, hq₀, hΩs, hd₀, hsm, hval⟩ := exists_stratumChartDomain h hc hceq
  refine exists_contDiffOn_edgePull (D := D) (ζ := ζ)
    (A := fun i q => stratumCoordinates c q i) (s := {q | ∀ S, 0 < q.2.2 S}) (q₀ := q₀)
    fun t ht => ?_
  by_cases hloop : t.1 = (D.slotPair t).1
  · rw [← hloop]
    have hT := (isOpen_extChartAt_target (I := 𝓡 3) (c t.1)).eventually_mem
      ((extChartAt (𝓡 3) (c t.1)).map_source (hsrc t.1))
    have hself' := hself t ht hloop
    rw [← hd₀ t.1] at hself' hT
    obtain ⟨N, hN, f, hf, hfeq⟩ := ExtendsAlong.comp (Φ := fun q => stratumDisplacement q t.1)
      hself' (hT.mono fun z hz => and_self_iff.2
        (((contMDiffOn_extChartAt_symm (n := ∞) (c t.1)).contMDiffAt
          ((isOpen_extChartAt_target _).mem_nhds hz)).mdifferentiableAt (by simp))) hΩ hq₀
      ((contDiffOn_stratumDisplacement t.1).mono hΩs)
    exact ⟨N, hN, f, hf, fun q hq => hfeq ⟨hq.1, trivial⟩⟩
  by_cases he : x t.1 = x (D.slotPair t).1
  · obtain ⟨A, U, hU, hfac, hne⟩ := exists_stratum_factor h hloop he
    let Φ : StratumParameters 𝒮 → E3 × ℝ × E3 := fun q =>
      (stratumDisplacement q t.1, scaleProduct q.2.2 A, U q)
    obtain ⟨V, hV, f, hfs, hfeq⟩ := extendsAlong_of_polar (Φ := Φ) (c := c t.1)
      (hblow t ht hloop he) (hsrc t.1) hΩ hq₀ ((((contDiffOn_stratumDisplacement t.1)).prodMk
        ((contDiff_scaleProduct A).contDiffOn.prodMk hU)).mono hΩs)
      (hd₀ t.1) (Finset.prod_eq_zero (Finset.mem_univ A) (by simp)) (hne _)
    have hY : (fun q => (chartPair (c t.1) (Φ q)).2) =
        fun q => stratumCoordinates c q (D.slotPair t).1 := funext fun q => by
      show (extChartAt (𝓡 3) (c t.1)).symm (stratumDisplacement q t.1 +
          scaleProduct q.2.2 A • U q) = _
      rw [← hfac, hceq _ _ he]
      rfl
    refine ⟨V, hV, f, hfs, fun q hq => ?_⟩
    have hpos : 0 < (Φ q).2.1 := Finset.prod_pos fun T _ => by
      split
      · exact hq.2 T
      · exact one_pos
    rw [← hfeq ⟨hq.1, hpos⟩, hY]
    rfl
  · obtain ⟨S, hS, hmem, hη⟩ := happ t ht he
    exact extendsAlong_of_apart hS hη hΩ hq₀ (hsm t.1) (hsm (D.slotPair t).1)
      (by simpa only [hval] using hmem) _

end Gauge.AxelrodSinger

end
