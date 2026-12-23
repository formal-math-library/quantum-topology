/-
A strand passes through a set which sees weighted meridians as a scalar.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Sliding.Cut
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Sliding.Stages

/-!
# Sliding over the Kirby colour

Let an invariant of graphs off `A` see weighted meridians of `A` as the scalar
`∑ d_i ^ 2 ≠ 0`. The two graphs of a passage are isotopic off `A` to the graphs of two standard
lines in a box. Beside either line the ring of a stage may be traded for this scalar, and the two
weighted stages have one value, because a line passes through the Kirby loop. So the invariant
does not see the passage.

## Main results

* `LatticeConjectures.Skein.IsRegionInvariant.map_eq_of_isPassage`: the sliding identity.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB TensorCat
open RibbonSkein LatticeConjectures.Removal
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace LatticeConjectures.Skein

/-- The line on the right is at rest near the bottom. -/
theorem lineProfile_of_le {t : ℝ} (h : t ≤ 1 / 8) : lineProfile t = 1 / 2 := by
  rw [lineProfile, slideStep, spread_of_le (by linarith), smoothStep_of_le (by norm_num)
    (by linarith), smoothStep_of_le (by norm_num) (by linarith)]
  ring

/-- The line on the right is at rest near the top. -/
theorem lineProfile_of_ge {t : ℝ} (h : 7 / 8 ≤ t) : lineProfile t = 1 / 2 := by
  rw [lineProfile, slideStep, spread_of_ge (by linarith), smoothStep_of_ge (by norm_num)
    (by linarith), smoothStep_of_ge (by norm_num) (by linarith)]
  ring

/-- The line on the right passes the middle on the right. -/
theorem lineProfile_half : lineProfile (1 / 2) = 15 / 16 := by
  rw [lineProfile_of_mem ⟨by norm_num, by norm_num⟩, spread_of_mem ⟨by norm_num, by norm_num⟩]
  norm_num

/-- The values of the line on the right. -/
theorem lineProfile_mem (t : ℝ) : lineProfile t ∈ Icc (1 / 4 : ℝ) (15 / 16) := by
  obtain ⟨h0, h1⟩ := spread_mem t
  have ha := smoothStep_nonneg (1 / 3) (2 / 3) (16 * t - 2)
  have hb := smoothStep_le_one (1 / 3) (2 / 3) (16 * t - 2)
  have hc := smoothStep_nonneg (1 / 3) (2 / 3) (16 * t - 13)
  have hd := smoothStep_le_one (1 / 3) (2 / 3) (16 * t - 13)
  rw [lineProfile]
  constructor <;> linarith

/-- The line on the right is an admitted line. -/
theorem isLineProfile_lineProfile : IsLineProfile lineProfile where
  contDiff := contDiff_lineProfile
  mem_Ioo t _ := ⟨by linarith [(lineProfile_mem t).1], by linarith [(lineProfile_mem t).2]⟩
  near_zero := Filter.eventually_of_mem (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
    fun _ h => lineProfile_of_le h
  near_one := Filter.eventually_of_mem (Ici_mem_nhds (by norm_num : (7 / 8 : ℝ) < 1))
    fun _ h => lineProfile_of_ge h

/-- The line on the left is an admitted line. -/
theorem isLineProfile_one_sub_lineProfile : IsLineProfile fun t => 1 - lineProfile t where
  contDiff := contDiff_const.sub contDiff_lineProfile
  mem_Ioo t ht := ⟨by linarith [(isLineProfile_lineProfile.mem_Ioo t ht).2],
    by linarith [(isLineProfile_lineProfile.mem_Ioo t ht).1]⟩
  near_zero := isLineProfile_lineProfile.near_zero.mono fun _ h => by rw [h]; norm_num
  near_one := isLineProfile_lineProfile.near_one.mono fun _ h => by rw [h]; norm_num

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] {k : Type*} [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [Fintype (SimpleClass C)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {o : Manifold.Orientation I M} {θ : 𝟭 C ≅ 𝟭 C}
  {Z : Type*} [AddCommGroup Z] [Module k Z] {f : InManifold C o → Z} {W A : Set M}

/-- **Sliding over the Kirby colour.** An invariant of graphs off `A` which sees weighted
meridians of `A` as a nonzero scalar is unchanged when a strand passes through `A`. -/
theorem IsRegionInvariant.map_eq_of_isPassage (hf : IsRegionInvariant k θ (W \ A) f)
    (hm : IsMeridianScalar k θ W A f) (hC : IsPremodular k θ)
    (hd : (∑ i : SimpleClass C, ribbonScalarDim k θ i.out ^ 2) ≠ 0) {T T' : InManifold C o}
    (h : IsPassage W A T T') : f T = f T' := by
  obtain ⟨ψ, N, β, S, r, γ, a, b, v, v', c, h, hT, hT'⟩ := h
  obtain ⟨e, he, x, S₀, hσ, hS, hN, hSA, hgraph, hiso, w, w', hw, hw', hlo, hhi, hfig, hfig'⟩ :=
    h.exists_cut
  set τ := β ∘ cutBox e with hτdef
  have hσN : ∀ _ : Unit, range τ ⊆ N := fun _ => by
    rintro _ ⟨p, rfl⟩
    exact h.box_mem _
  have hW : (ψ ∘ τ) '' Icc 0 1 ⊆ W := by
    rintro _ ⟨p, -, rfl⟩
    exact h.mapsTo (h.box_mem _)
  have hA : ∀ y ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ψ (τ y) ∈ A ↔ y.2 = (1 / 2, 1 / 2) := fun y hy => by
    refine (h.box_axis _ (cutBox_mem he hy)).trans ?_
    simp only [cutBox, boxMap, zero_add, one_mul, Prod.ext_iff]
    refine and_congr_right fun _ => ⟨fun hz => ?_, fun hz => by rw [hz]; ring⟩
    exact mul_left_cancel₀ (by linarith [he.2] : (1 - 2 * e) ≠ 0) (by linarith)
  have hSU : ψ '' shapePoints S₀ ⊆ W \ A := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨h.mapsTo (hN hp), hSA p hp⟩
  obtain ⟨Tr, hTr, hTrU⟩ := hgraph _ isLineProfile_lineProfile
    (by rw [lineProfile_half]; norm_num)
  obtain ⟨Tl, hTl, hTlU⟩ := hgraph _ isLineProfile_one_sub_lineProfile
    (by rw [lineProfile_half]; norm_num)
  have hF := hf.isLayerLinear_boxGraph (hψ := h.chart) (hσ := hσ) (hσN := hσN) (hN := hN)
    (hS' := hS) hC.2 hSU hW fun y hy => (hA y hy).1
  have key := hF.sum_smul_passage_left_eq_right hC (fun i => stageBot x i.out)
    (fun i => stageTop x i.out) (fun i => stageBot' x i.out) (fun i => stageTop' x i.out)
    (fun i => eval_stageBot x i.out θ) (fun i => eval_stageTop x i.out θ)
    (fun i => eval_stageBot' x i.out θ) (fun i => eval_stageTop' x i.out θ)
  have hr := sum_smul_boxGraph_eq_smul (hψ := h.chart) (hσ := hσ) (hσN := hσN) (hS := hS)
    (hN := hN) hf hm hW hA
    (fun s hs => Ioo_subset_Icc_self (isLineProfile_lineProfile.mem_Ioo s hs))
    ringMapRight_embedding.1 ringMapRight_embedding.2.2 ringMapRight_embedding.2.1
    (fun p hp => ⟨(ringMapRight_mem hp).1, ⟨by linarith [(ringMapRight_mem hp).2.1.1],
      by linarith [(ringMapRight_mem hp).2.1.2]⟩, (ringMapRight_mem hp).2.2.ne⟩)
    (fun p _ => ringMapRight_snd_eq_iff p) ringMapRight_meridianPlace_embedding.2.2 hTrU hTr
    _ (fun i => figure_stage x i.out)
  have hl := sum_smul_boxGraph_eq_smul (hψ := h.chart) (hσ := hσ) (hσN := hσN) (hS := hS)
    (hN := hN) hf hm hW hA
    (fun s hs => Ioo_subset_Icc_self (isLineProfile_one_sub_lineProfile.mem_Ioo s hs))
    ringMapLeft_embedding.1 ringMapLeft_embedding.2.2 ringMapLeft_embedding.2.1
    (fun p hp => ⟨(ringMapLeft_mem hp).1, ⟨by linarith [(ringMapLeft_mem hp).2.1.1],
      by linarith [(ringMapLeft_mem hp).2.1.2]⟩, (ringMapLeft_mem hp).2.2.ne'⟩)
    (fun p _ => ringMapLeft_snd_eq_iff p) ringMapLeft_meridianPlace_embedding.2.2 hTlU hTl
    _ (fun i => figure_stage' x i.out)
  have hTT : f Tr = f Tl := by
    have := hr.symm.trans (key.trans hl)
    exact smul_right_injective Z hd this
  have h₁ := hf.map_isotopic (hiso w _ hw isLineProfile_one_sub_lineProfile
    (Or.inl ⟨hlo, by rw [lineProfile_half]; norm_num⟩) T Tl (by rw [hT, hfig]) hTl)
  have h₂ := hf.map_isotopic (hiso w' _ hw' isLineProfile_lineProfile
    (Or.inr ⟨hhi, by rw [lineProfile_half]; norm_num⟩) T' Tr (by rw [hT', hfig']) hTr)
  rw [h₁, h₂, hTT]

end LatticeConjectures.Skein
