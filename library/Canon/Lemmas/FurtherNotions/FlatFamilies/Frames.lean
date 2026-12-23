/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Frames between nearby cocycles

Let `g i j` be functions with values in a Lie group on the overlaps of a finite cover, smooth in
the point and in a parameter `v`.  They need be a cocycle for some parameters only.  For the
parameters near `v₀` where they are one, smooth functions that are `1` at `v₀` carry the cocycle to
that of `v₀`.  They are built member by member, by moving values near `1` to `1` in a chart.

## Main results

* `LieGroup.exists_contraction`: moving a neighbourhood of `1` to `1`.
* `LieGroup.exists_frames`: the functions that carry nearby cocycles to a given one.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]

/-- A smooth family `m c` of maps of a Lie group to itself that fix `1`, from the identity at
`c = 0` to a map at `c = 1` that is constant near `1`. -/
theorem exists_contraction :
    ∃ m : ℝ → G → G, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (uncurry m) ∧ (∀ a, m 0 a = a) ∧
      (∀ᶠ a in 𝓝 1, m 1 a = 1) ∧ ∀ c, m c 1 = 1 := by
  classical
  have : IsManifold I ∞ G := inferInstance
  set φ := extChartAt I (1 : G) with hφ
  obtain ⟨b⟩ : Nonempty (SmoothBumpFunction I (1 : G)) := inferInstance
  set θ : ℝ → ℝ := Real.smoothTransition with hθ
  let m : ℝ → G → G := fun c a =>
    if a ∈ φ.source then φ.symm (φ 1 + (1 - θ c * b a) • (φ a - φ 1)) else a
  have h1 : (1 : G) ∈ φ.source := mem_extChartAt_source 1
  have hb0 : ∀ c, ∀ a, b a = 0 → m c a = a := fun c a ha => by
    by_cases h : a ∈ φ.source
    · simp only [m, if_pos h, ha, mul_zero, sub_zero, one_smul, add_sub_cancel]
      exact φ.left_inv h
    · exact if_neg h
  refine ⟨m, fun z => ?_, fun a => ?_, ?_, fun c => ?_⟩
  · by_cases hz : z.2 ∈ φ.source
    · have hn : (univ ×ˢ φ.source : Set (ℝ × G)) ∈ 𝓝 z :=
        (isOpen_univ.prod (isOpen_extChartAt_source _)).mem_nhds ⟨mem_univ _, hz⟩
      have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) ∞ (fun w : ℝ × G => φ w.2)
          (univ ×ˢ φ.source) := (contMDiffOn_extChartAt (n := ∞) (x := (1 : G))).comp
        contMDiffOn_snd fun w hw => by rw [← extChartAt_source I]; exact hw.2
      have h3 : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ fun w : ℝ × G => 1 - θ w.1 * b w.2 :=
        contMDiff_const.sub ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).mul
          (b.contMDiff.comp contMDiff_snd))
      refine (((contMDiffOn_extChartAt_symm (1 : G)).comp (contMDiffOn_const.add
        (h3.contMDiffOn.smul (h2.sub contMDiffOn_const))) fun w hw => ?_).congr
          fun w hw => if_pos hw.2).contMDiffAt hn
      have hr : φ w.2 ∈ range I := extChartAt_target_subset_range _ (φ.map_source hw.2)
      by_cases hw0 : b w.2 = 0
      · show φ 1 + (1 - θ w.1 * b w.2) • (φ w.2 - φ 1) ∈ φ.target
        rw [hw0, mul_zero, sub_zero, one_smul, add_sub_cancel]
        exact φ.map_source hw.2
      · have hs : w.2 ∈ support b := hw0
        rw [b.support_eq_inter_preimage] at hs
        refine b.closedBall_subset (((convex_closedBall _ _).inter I.convex_range).add_smul_sub_mem
          ⟨Metric.mem_closedBall_self b.rOut_pos.le, mem_range_self _⟩
          ⟨Metric.ball_subset_closedBall hs.2, hr⟩ ⟨?_, ?_⟩)
        · exact sub_nonneg.2 (mul_le_one₀ (Real.smoothTransition.le_one _) b.nonneg b.le_one)
        · exact sub_le_self _ (mul_nonneg (Real.smoothTransition.nonneg _) b.nonneg)
    · have hz' : z.2 ∈ (tsupport b)ᶜ := fun h => hz (b.tsupport_subset_extChartAt_source h)
      refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [((isClosed_tsupport b).isOpen_compl.preimage continuous_snd).mem_nhds hz']
        with w hw
      exact hb0 _ _ (image_eq_zero_of_notMem_tsupport hw)
  · by_cases h : a ∈ φ.source
    · simp only [m, if_pos h, hθ, Real.smoothTransition.zero, zero_mul, sub_zero, one_smul,
        add_sub_cancel]
      exact φ.left_inv h
    · exact if_neg h
  · filter_upwards [b.eventuallyEq_one, (isOpen_extChartAt_source _).mem_nhds h1] with a ha hs
    refine (if_pos hs).trans ?_
    rw [hθ, Real.smoothTransition.one, ha, Pi.one_apply, mul_one, sub_self, zero_smul, add_zero]
    exact φ.left_inv h1
  · simp only [m, if_pos h1, sub_self, smul_zero, add_zero]
    exact φ.left_inv h1

variable {I G}
variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
  {HX : Type*} [TopologicalSpace HX] {J : ModelWithCorners ℝ EX HX}
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold J ∞ X] [T2Space X]
  [SigmaCompactSpace X] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [FiniteDimensional ℝ E] [T2Space G] in
/-- A smooth function that is `1` near a compact subset of an open set and `0` away from another
one. -/
theorem exists_cutoff {U K : Set X} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (ψ : X → ℝ) (L : Set X), ContMDiff J 𝓘(ℝ, ℝ) ∞ ψ ∧ IsCompact L ∧ L ⊆ U ∧
      (∀ x ∈ K, ψ x = 1) ∧ ∀ x ∉ L, ψ x = 0 := by
  have : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional J
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨ψ, hψ0, hψ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := (⊤ : ℕ∞)) J
    (isOpen_interior (s := L)).isClosed_compl hK.isClosed (disjoint_compl_left_iff_subset.2 hKL)
  exact ⟨ψ, L, ψ.contMDiff, hL, hLU, fun x hx => hψ1 hx,
    fun x hx => hψ0 fun h => hx (interior_subset h)⟩

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] [Group G] [T2Space G] [FiniteDimensional ℝ EX]
  [IsManifold J ∞ X] [T2Space X] [SigmaCompactSpace X] in
/-- Two smooth families that agree off a closed subset of `U` give a smooth family together. -/
theorem contMDiffOn_ite {D U L : Set X} (hD : IsOpen D) (hU : IsOpen U) (hL : IsClosed L)
    (hLU : L ⊆ U) {a b : V × X → G}
    (ha : ContMDiffOn (𝓘(ℝ, V).prod J) I ∞ a (univ ×ˢ (D ∩ U)))
    (hb : ContMDiffOn (𝓘(ℝ, V).prod J) I ∞ b (univ ×ˢ D))
    (h : ∀ v, ∀ x ∈ D ∩ U, x ∉ L → a (v, x) = b (v, x)) [DecidablePred (· ∈ U)] :
    ContMDiffOn (𝓘(ℝ, V).prod J) I ∞ (fun z => if z.2 ∈ U then a z else b z) (univ ×ˢ D) := by
  intro z hz
  refine ContMDiffAt.contMDiffWithinAt ?_
  by_cases hzU : z.2 ∈ U
  · have hn : (univ ×ˢ (D ∩ U) : Set (V × X)) ∈ 𝓝 z :=
      (isOpen_univ.prod (hD.inter hU)).mem_nhds ⟨mem_univ _, hz.2, hzU⟩
    exact (ha.congr fun w hw => if_pos hw.2.2).contMDiffAt hn
  · have hn : (univ ×ˢ (D ∩ Lᶜ) : Set (V × X)) ∈ 𝓝 z :=
      (isOpen_univ.prod (hD.inter hL.isOpen_compl)).mem_nhds
        ⟨mem_univ _, hz.2, fun h => hzU (hLU h)⟩
    refine ((hb.mono (prod_mono_right inter_subset_left)).congr fun w hw => ?_).contMDiffAt hn
    by_cases hwU : w.2 ∈ U
    · exact (if_pos hwU).trans (h w.1 w.2 ⟨hw.2.1, hwU⟩ hw.2.2)
    · exact if_neg hwU

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G] [FiniteDimensional ℝ EX]
  [IsManifold J ∞ X] [T2Space X] [SigmaCompactSpace X] in
/-- Near the parameter where a family is `1` its values on a compact set are near `1`. -/
theorem eventually_forall_mem {C U : Set X} (hC : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U)
    {h : V × X → G} (hh : ContMDiffOn (𝓘(ℝ, V).prod J) I ∞ h (univ ×ˢ U)) {v₀ : V}
    (h1 : ∀ x ∈ C, h (v₀, x) = 1) {p : G → Prop} (hp : ∀ᶠ a in 𝓝 1, p a) :
    ∀ᶠ v in 𝓝 v₀, ∀ x ∈ C, p (h (v, x)) := by
  refine hC.eventually_forall_of_forall_eventually fun x hx => ?_
  have hc : ContinuousAt h (v₀, x) := (hh.contMDiffAt
    ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hCU hx⟩)).continuousAt
  rw [ContinuousAt, h1 x hx] at hc
  exact hc.eventually hp

/-- **Frames between nearby cocycles.** See the module documentation. -/
theorem exists_frames {ι : Type*} [Finite ι] {U K : ι → Set X} (hU : ∀ i, IsOpen (U i))
    (hK : ∀ i, IsCompact (K i)) (hKU : ∀ i, K i ⊆ U i) {g : ι → ι → V × X → G} {v₀ : V}
    (hg : ∀ i j, ContMDiffOn (𝓘(ℝ, V).prod J) I ∞ (g i j) (univ ×ˢ (U i ∩ U j)))
    (hg₀ : ∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, g i j (v₀, x) * g j k (v₀, x) = g i k (v₀, x)) :
    ∃ f : ι → V × X → G, (∀ i, ContMDiff (𝓘(ℝ, V).prod J) I ∞ (f i)) ∧
      (∀ i x, f i (v₀, x) = 1) ∧ (∀ i, ∃ L, IsCompact L ∧ L ⊆ U i ∧ ∀ v, ∀ x ∉ L, f i (v, x) = 1) ∧
      ∀ᶠ v in 𝓝 v₀,
        (∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, g i j (v, x) * g j k (v, x) = g i k (v, x)) →
          ∀ i j, ∀ x ∈ K i ∩ K j, g i j (v₀, x) * f j (v, x) = f i (v, x) * g i j (v, x) := by
  classical
  cases nonempty_fintype ι
  obtain ⟨m, hm, hm0, hm1, hmone⟩ := exists_contraction I G
  choose ψ L hψ hL hLU hψ1 hψ0 using fun i => exists_cutoff (J := J) (hU i) (hK i) (hKU i)
  suffices ∀ S : Finset ι, ∃ f : ι → V × X → G,
      (∀ i, ContMDiffOn (𝓘(ℝ, V).prod J) I ∞ (f i) (univ ×ˢ U i)) ∧
      (∀ i, ∀ x ∈ U i, f i (v₀, x) = 1) ∧ ∀ᶠ v in 𝓝 v₀,
        (∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, g i j (v, x) * g j k (v, x) = g i k (v, x)) →
          ∀ i j, ∀ l ∈ S, ∀ x ∈ K i ∩ K j ∩ K l,
            g i j (v₀, x) * f j (v, x) = f i (v, x) * g i j (v, x) by
    obtain ⟨f, hf, hf1, hfg⟩ := this Finset.univ
    have hs : ∀ i, ContMDiffOn (𝓘(ℝ, V).prod J) I ∞
        (fun z => f i z * (m (ψ i z.2) (f i z))⁻¹) (univ ×ˢ (univ ∩ U i)) := fun i => by
      rw [univ_inter]
      exact (hf i).mul (hm.comp_contMDiffOn
        (((hψ i).comp contMDiff_snd).contMDiffOn.prodMk (hf i))).inv
    refine ⟨fun i z => if z.2 ∈ U i then f i z * (m (ψ i z.2) (f i z))⁻¹ else 1, fun i => ?_,
      fun i x => ?_, fun i => ⟨L i, hL i, hLU i, fun v x hx => ?_⟩, ?_⟩
    · rw [← contMDiffOn_univ, ← univ_prod_univ]
      refine contMDiffOn_ite isOpen_univ (hU i) (hL i).isClosed (hLU i) (hs i) contMDiffOn_const
        fun v x _ hx => ?_
      simp only [hψ0 i x hx, hm0, mul_inv_cancel]
    · by_cases hx : x ∈ U i
      · simp only [if_pos hx, hf1 i x hx, hmone, inv_one, mul_one]
      · exact if_neg hx
    · simp only [hψ0 i x hx, hm0, mul_inv_cancel, ite_self]
    · filter_upwards [hfg, eventually_all.2 fun i => eventually_forall_mem (hK i) (hU i) (hKU i)
        (hf i) (fun x hx => hf1 i x (hKU i hx)) hm1] with v hv hv1 hc i j x hx
      simp only [if_pos (hKU i hx.1), if_pos (hKU j hx.2), hψ1 i x hx.1, hψ1 j x hx.2,
        hv1 i x hx.1, hv1 j x hx.2, inv_one, mul_one]
      exact hv hc i j i (Finset.mem_univ i) x ⟨hx, hx.1⟩
  intro S
  induction S using Finset.induction with
  | empty => exact ⟨fun _ _ => 1, fun i => contMDiffOn_const, fun _ _ _ => rfl, by simp⟩
  | insert a S _ ih =>
    obtain ⟨f, hf, hf1, hfg⟩ := ih
    -- the old function read over the new member
    let c : ι → V × X → G := fun i z => (g i a (v₀, z.2))⁻¹ * f i z * g i a z
    have hg0 : ∀ i, ContMDiffOn (𝓘(ℝ, V).prod J) I ∞ (fun z : V × X => g i a (v₀, z.2))
        (univ ×ˢ (U i ∩ U a)) := fun i =>
      (hg i a).comp (contMDiffOn_const.prodMk contMDiffOn_snd) fun w hw => ⟨mem_univ _, hw.2⟩
    have hc : ∀ i, ContMDiffOn (𝓘(ℝ, V).prod J) I ∞ (c i) (univ ×ˢ (U i ∩ U a)) := fun i =>
      ((hg0 i).inv.mul ((hf i).mono (prod_mono_right inter_subset_left))).mul (hg i a)
    have hc1 : ∀ i, ∀ x ∈ U i ∩ U a, c i (v₀, x) = 1 := fun i x hx => by
      simp only [c, hf1 i x hx.1, mul_one, inv_mul_cancel]
    refine ⟨fun i z => if z.2 ∈ U a then
      g i a (v₀, z.2) * m (ψ a z.2) (c i z) * (g i a z)⁻¹ else f i z, fun i => ?_,
      fun i x hx => ?_, ?_⟩
    · refine contMDiffOn_ite (hU i) (hU a) (hL a).isClosed (hLU a) (((hg0 i).mul
        (hm.comp_contMDiffOn (((hψ a).comp contMDiff_snd).contMDiffOn.prodMk (hc i)))).mul
          (hg i a).inv) (hf i) fun v x _ hx => ?_
      show g i a (v₀, x) * m (ψ a x) (c i (v, x)) * (g i a (v, x))⁻¹ = f i (v, x)
      rw [hψ0 a x hx, hm0]
      simp only [c]
      group
    · by_cases hxa : x ∈ U a
      · simp only [if_pos hxa, hc1 i x ⟨hx, hxa⟩, hmone, mul_one, mul_inv_cancel]
      · exact (if_neg hxa).trans (hf1 i x hx)
    · filter_upwards [hfg, eventually_all.2 fun i => eventually_forall_mem
        ((hK i).inter_right (hK a).isClosed) ((hU i).inter (hU a))
        (inter_subset_inter (hKU i) (hKU a)) (hc i)
        (fun x hx => hc1 i x ⟨hKU i hx.1, hKU a hx.2⟩) hm1] with v hv hv1 hcoc i j l hl x hx
      have hi := hKU i hx.1.1
      have hj := hKU j hx.1.2
      have hold : l ∈ S → g i j (v₀, x) * f j (v, x) = f i (v, x) * g i j (v, x) := fun hlS =>
        hv hcoc i j l hlS x hx
      by_cases hxa : x ∈ U a
      · have e₀ := hg₀ i j a x ⟨⟨hi, hj⟩, hxa⟩
        have e := hcoc i j a x ⟨⟨hi, hj⟩, hxa⟩
        have key : m (ψ a x) (c i (v, x)) = m (ψ a x) (c j (v, x)) := by
          rcases Finset.mem_insert.1 hl with rfl | hlS
          · rw [hψ1 l x hx.2, hv1 i x ⟨hx.1.1, hx.2⟩, hv1 j x ⟨hx.1.2, hx.2⟩]
          · congr 1
            show (g i a (v₀, x))⁻¹ * f i (v, x) * g i a (v, x) =
              (g j a (v₀, x))⁻¹ * f j (v, x) * g j a (v, x)
            rw [← e₀, ← e, eq_inv_mul_of_mul_eq (hold hlS)]
            group
        simp only [if_pos hxa, key]
        rw [← e₀, ← e]
        group
      · simp only [if_neg hxa]
        refine hold ((Finset.mem_insert.1 hl).resolve_left ?_)
        rintro rfl
        exact hxa (hKU l hx.2)

end LieGroup
