/-
The function, the cut and the field on one side of a presentation.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.LocalField
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.HollowRates
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.Inverse
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.Rate
import Canon.Other.Proofs.Lemmas.Manifold.Disc.Morse
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# One side of a presentation

A field on a closed manifold that crosses the boundary of a copy of a hollow ball outwards has a
cut in the copy close to the boundary; above it the field increases the barrier, and below it the
field can be changed into one increasing the barrier with linear zeros of index at most one.

## Main definitions

* `HandleCalculus.IsInverseNhds.pull`: the field read in the hollow ball.

## Main results

* `HandleCalculus.exists_sideModel`.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology
open Kirby (secondCoord hollowBall IsDotConfiguration)
open HandleCalculus.HollowCut (cutFun IsCutData contDiff_cutFun)
open HandleCalculus.HollowModel (hollowFun barrier openHollow contDiffOn_barrier)

namespace HandleCalculus

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {g : E4 → M} {H U : Set E4} {e : M → E4}

/-- A field read in the coordinates of an inverse. -/
def IsInverseNhds.pull (_ : IsInverseNhds 4 g H U e) (V : M → E4) (q : E4) : E4 :=
  differential (𝓡 4) (𝓡 4) e (g q) (V (g q))

namespace IsInverseNhds

variable (hg : IsInverseNhds 4 g H U e) {V : M → E4}
include hg

/-- The field read in the coordinates is continuous. -/
theorem continuousOn_pull
    (hV : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, V x⟩ : TangentBundle (𝓡 4) M)) :
    ContinuousOn (hg.pull V) U := by
  have h := (contMDiff_snd_tangentBundle_modelSpace E4 (𝓡 4) (n := ∞)).continuous.comp_continuousOn
    ((hg.contMDiffOn_inv.continuousOn_tangentMapWithin le_rfl
      hg.isOpen_image.uniqueMDiffOn).comp hV.continuous.continuousOn fun x hx => hx)
  refine (h.comp hg.contMDiffOn.continuousOn (mapsTo_image g U)).congr fun q hq => ?_
  show differential (𝓡 4) (𝓡 4) e (g q) (V (g q)) =
    (tangentMapWithin (𝓡 4) (𝓡 4) e (g '' U) ⟨g q, V (g q)⟩).2
  rw [tangentMapWithin_eq_tangentMap (p := ⟨g q, V (g q)⟩)
    (hg.isOpen_image.uniqueMDiffOn _ (mem_image_of_mem g hq)) (hg.mdifferentiableAt_inv hq)]
  rfl

omit [IsManifold (𝓡 4) ∞ M] in
/-- Near the image of a point every function of the coordinates is read off the inverse. -/
theorem eventuallyEq_comp {q : E4} (hq : q ∈ U) {F : M → ℝ} {G : E4 → ℝ}
    (h : ∀ᶠ x in 𝓝 (g q), F x = G (e x)) : (fun p => F (g p)) =ᶠ[𝓝 q] G := by
  have hc : ContinuousAt g q := (hg.contMDiffOn.continuousOn q hq).continuousAt
    (hg.isOpen.mem_nhds hq)
  filter_upwards [hc.eventually h, hg.isOpen.mem_nhds hq] with p hp hpU
  rw [hp, hg.leftInvOn hpU]

end IsInverseNhds

variable [T2Space M] [CompactSpace M] {k : ℕ} {c : Fin k → ℂ} {ε : ℝ}

/-- The function, the cut and the field of one side. -/
theorem exists_sideModel (hc : IsDotConfiguration (range c) ε) (hinj : Injective c)
    (hg : IsInverseNhds 4 g (hollowBall (range c) ε) U e) {V : M → E4}
    (hV : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, V x⟩ : TangentBundle (𝓡 4) M))
    (hpos : ∀ q ∈ hollowBall (range c) ε, ∀ a, hollowFun c ε a q = 0 →
      0 < fderiv ℝ (hollowFun c ε a) q (hg.pull V q))
    {ρ₀ ν₀ : ℝ} (hρ₀ : ρ₀ < 1) (hν₀ : ε ^ 2 < ν₀) :
    ∃ (μ ν ρ : ℝ) (ℓ : E4 →L[ℝ] ℝ) (h F : M → ℝ) (Y : M → E4),
      IsCutData c ε μ ν ρ ∧ ρ₀ < ρ ∧ ν < ν₀ ∧
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h ∧ ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ F ∧
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 4) M)) ∧
      {x | h x ≤ 0} = g '' {q | cutFun c μ ν ρ q ≤ 0} ∧
      {x | h x = 0} = g '' {q | cutFun c μ ν ρ q = 0} ∧
      (∀ q, cutFun c μ ν ρ q ≤ 0 → (fun p => h (g p)) =ᶠ[𝓝 q] cutFun c μ ν ρ ∧
        (fun p => F (g p)) =ᶠ[𝓝 q] barrier c ε ℓ) ∧
      (∀ x ∉ g '' openHollow c ε, F x = 0) ∧
      EqOn Y V {x | 0 ≤ h x} ∧
      (∀ x, h x = 0 → 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) h x (V x)) ∧
      (∀ q ∈ openHollow c ε, 0 ≤ cutFun c μ ν ρ q →
        0 < fderiv ℝ (barrier c ε ℓ) q (hg.pull V q)) ∧
      (∀ x, h x ≤ 0 → ¬IsCriticalPoint (𝓡 4) F x →
        0 < differential (𝓡 4) 𝓘(ℝ, ℝ) F x (Y x)) ∧
      ∀ x, h x ≤ 0 → IsCriticalPoint (𝓡 4) F x →
        h x < 0 ∧ Y x = 0 ∧ IsNondegenerateCriticalPoint (𝓡 4) F x ∧
        (∃ i, i ≤ 1 ∧ IsLinearZero Y x i) ∧
        ∀ᶠ y in 𝓝[≠] x, 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) F y (Y y) := by
  classical
  obtain ⟨ℓ, hℓ⟩ := HollowModel.exists_regular_barrier c ε
  set Hb := hollowBall (range c) ε
  set W₀ := openHollow c ε
  set Φ := barrier c ε ℓ
  have hε := hc.2.1
  have hW₀H : W₀ ⊆ Hb := fun q hq => (HollowModel.mem_hollowBall_iff hε).2 fun a => (hq a).le
  have hW₀U : W₀ ⊆ U := hW₀H.trans hg.subset
  have hW₀int : W₀ ⊆ interior Hb := interior_maximal hW₀H HollowModel.isOpen_openHollow
  set G := g '' W₀
  have hG : IsOpen G := by
    have : G = g '' U ∩ e ⁻¹' W₀ := by
      ext x
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨mem_image_of_mem g (hW₀U hq), by simpa [hg.leftInvOn (hW₀U hq)] using hq⟩
      · rintro ⟨⟨q, hq, rfl⟩, hx⟩
        exact ⟨q, by simpa [hg.leftInvOn hq] using hx, rfl⟩
    rw [this]
    exact hg.contMDiffOn_inv.continuousOn.isOpen_inter_preimage hg.isOpen_image
      HollowModel.isOpen_openHollow
  have heG : ∀ x ∈ G, ContMDiffAt (𝓡 4) (𝓡 4) ∞ e x ∧ e x ∈ W₀ ∧ g (e x) = x := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨hg.contMDiffAt_inv q (hW₀H hq), by rwa [hg.leftInvOn (hW₀U hq)],
      by rw [hg.leftInvOn (hW₀U hq)]⟩
  have hξ := (hg.continuousOn_pull hV).mono hg.subset
  -- where the field may fail to increase the barrier
  set Bad : Set E4 := {q | q ∈ W₀ ∧ fderiv ℝ Φ q (hg.pull V q) ≤ 0}
  have hK₀H : closure Bad ⊆ Hb :=
    closure_minimal (fun q hq => hW₀H hq.1) (Kirby.isClosed_hollowBall _ _)
  have hK₀W : closure Bad ⊆ W₀ := fun p hp => by
    by_contra hpW
    obtain ⟨a₀, ha₀⟩ : ∃ a, hollowFun c ε a p = 0 := by
      simp only [W₀, openHollow, mem_ofPred_eq, not_forall, not_lt] at hpW
      obtain ⟨a, ha⟩ := hpW
      exact ⟨a, le_antisymm ((HollowModel.mem_hollowBall_iff hε).1 (hK₀H hp) a) ha⟩
    have hev := HollowModel.eventually_barrier_rate_pos (ℓ := ℓ) hε hξ (hK₀H hp) ha₀
      (hpos p (hK₀H hp))
    rw [eventually_nhdsWithin_iff] at hev
    obtain ⟨q, hq, hqB⟩ := (mem_closure_iff_frequently.1 hp).and_eventually hev |>.exists
    exact (hqB hq.1).not_ge hq.2
  have hK₀ : IsCompact (closure Bad) :=
    (Kirby.isCompact_hollowBall _ _).of_isClosed_subset isClosed_closure hK₀H
  obtain ⟨μ, ν, ρ, hcut, hρ, hν, hKneg, hlevel⟩ :=
    HollowModel.exists_cutData_rate_pos hc hinj hξ hpos hK₀ hK₀W hρ₀ hν₀
  set C₁ := cutFun c μ ν ρ
  have hSW : {q | C₁ q ≤ 0} ⊆ W₀ := fun q hq a => by
    have h := hcut.setOf_le_subset hq
    rcases a with _ | i
    · simp only [hollowFun, sub_neg]
      exact (sq_lt_one_iff₀ (norm_nonneg _)).2 h.1
    · simp only [hollowFun, sub_neg]
      exact pow_lt_pow_left₀ (h.2 i) hε.le two_ne_zero
  set S := g '' {q | C₁ q ≤ 0}
  have hS : IsCompact S := hcut.isCompact_setOf_le.image_of_continuousOn
    (hg.contMDiffOn.continuousOn.mono (hSW.trans hW₀U))
  -- the cut-off
  obtain ⟨O₁, hO₁, hSO₁, hO₁G⟩ :=
    normal_exists_closure_subset hS.isClosed hG (image_mono hSW)
  obtain ⟨O₂, hO₂, hO₁O₂, hO₂G⟩ := normal_exists_closure_subset isClosed_closure hG hO₁G
  obtain ⟨β, hβ0, hβ1, hβI⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 4) (n := (⊤ : ℕ∞))
    hO₂.isClosed_compl isClosed_closure (disjoint_compl_left_iff_subset.2 hO₁O₂)
  have hβn : ∀ x ∉ closure O₂, (β : M → ℝ) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := fun x hx => by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
    exact hβ0 fun h => hy (subset_closure h)
  have hblend : ∀ G₁ : E4 → ℝ, ContDiffOn ℝ ∞ G₁ W₀ → ∀ b : ℝ,
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ fun x => β x * G₁ (e x) + (1 - β x) * b := fun G₁ hG₁ b x => by
    by_cases hx : x ∈ closure O₂
    · obtain ⟨he, heW, -⟩ := heG x (hO₂G hx)
      exact (β.contMDiff.contMDiffAt.mul (((hG₁.contDiffAt
        (HollowModel.isOpen_openHollow.mem_nhds heW)).contMDiffAt).comp x he)).add
        ((contMDiffAt_const.sub β.contMDiff.contMDiffAt).mul contMDiffAt_const)
    · exact (contMDiffAt_const (c := b)).congr_of_eventuallyEq
        ((hβn x hx).mono fun y hy => by simp [hy])
  set h : M → ℝ := fun x => β x * C₁ (e x) + (1 - β x) * 1
  set F : M → ℝ := fun x => β x * Φ (e x) + (1 - β x) * 0
  have hF : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ F := hblend Φ contDiffOn_barrier 0
  have hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h := hblend C₁ contDiff_cutFun.contDiffOn 1
  have hone : ∀ q, C₁ q ≤ 0 → ∀ᶠ x in 𝓝 (g q), h x = C₁ (e x) ∧ F x = Φ (e x) := fun q hq => by
    filter_upwards [hO₁.mem_nhds (hSO₁ (mem_image_of_mem g hq))] with x hx
    simp [h, F, hβ1 (subset_closure hx)]
  have heq : ∀ q, C₁ q ≤ 0 → h (g q) = C₁ q := fun q hq => by
    rw [(hone q hq).self_of_nhds.1, hg.leftInvOn (hW₀U (hSW hq))]
  have hle : ∀ x, h x ≤ 0 → ∃ q, C₁ q ≤ 0 ∧ g q = x := fun x hx => by
    by_cases hxc : x ∈ closure O₂
    · obtain ⟨-, -, hge⟩ := heG x (hO₂G hxc)
      refine ⟨e x, not_lt.1 fun hlt => hx.not_gt ?_, hge⟩
      rcases eq_or_lt_of_le (hβI x).1 with h0 | h0
      · simp [h, ← h0]
      · exact add_pos_of_pos_of_nonneg (mul_pos h0 hlt) (by linarith [(hβI x).2])
    · have hb : β x = 0 := (hβn x hxc).self_of_nhds
      exact absurd hx (by simp [h, hb])
  have hset : {x | h x ≤ 0} = S := by
    ext x
    exact ⟨fun hx => (hle x hx).imp fun q hq => ⟨hq.1, hq.2⟩,
      fun ⟨q, hq, hqx⟩ => by rw [← hqx, mem_ofPred_eq, heq q hq]; exact hq⟩
  have hpull : ∀ q, C₁ q ≤ 0 → ∀ v : E4,
      differential (𝓡 4) 𝓘(ℝ, ℝ) h (g q) v =
          fderiv ℝ C₁ q (differential (𝓡 4) (𝓡 4) e (g q) v) ∧
        differential (𝓡 4) 𝓘(ℝ, ℝ) F (g q) v =
          fderiv ℝ Φ q (differential (𝓡 4) (𝓡 4) e (g q) v) := fun q hq v => by
    have e1 : h =ᶠ[𝓝 (g q)] C₁ ∘ e := (hone q hq).mono fun x hx => hx.1
    have e2 : F =ᶠ[𝓝 (g q)] Φ ∘ e := (hone q hq).mono fun x hx => hx.2
    constructor
    · rw [← hg.differential_comp (hW₀U (hSW hq)) (contDiff_cutFun.differentiable (by simp) q)]
      exact DFunLike.congr_fun e1.mfderiv_eq v
    · rw [← hg.differential_comp (hW₀U (hSW hq)) ((contDiffOn_barrier.differentiableOn
        (by simp)).differentiableAt (HollowModel.isOpen_openHollow.mem_nhds (hSW hq)))]
      exact DFunLike.congr_fun e2.mfderiv_eq v
  -- the field below the cut
  obtain ⟨O, hO, hKO, hOlt⟩ : ∃ O : Set M, IsOpen O ∧ g '' closure Bad ⊆ O ∧
      closure O ⊆ {x | h x < 0} := by
    refine normal_exists_closure_subset
      ((hK₀.image_of_continuousOn (hg.contMDiffOn.continuousOn.mono
        (hK₀W.trans hW₀U))).isClosed) (isOpen_lt hh.continuous continuous_const) ?_
    rintro _ ⟨q, hq, rfl⟩
    rw [mem_ofPred_eq, heq q (hKneg q hq).le]
    exact hKneg q hq
  have hgood : ∀ q, C₁ q ≤ 0 → q ∉ closure Bad → 0 < fderiv ℝ Φ q (hg.pull V q) :=
    fun q hq hqK => not_le.1 fun hle => hqK (subset_closure ⟨hSW hq, hle⟩)
  have hcrit : ∀ q, C₁ q ≤ 0 → IsCriticalPoint (𝓡 4) F (g q) → fderiv ℝ Φ q = 0 :=
    fun q hq hc' => by
      refine ContinuousLinearMap.ext fun v => ?_
      have h1 := (hpull q hq (mfderiv (𝓡 4) (𝓡 4) g q v)).2
      have h2 : mfderiv (𝓡 4) 𝓘(ℝ, ℝ) F (g q) = 0 := hc'.2
      rw [show differential (𝓡 4) (𝓡 4) e (g q) (mfderiv (𝓡 4) (𝓡 4) g q v) = v from
        hg.mfderiv_inv_apply (hW₀U (hSW hq)) v,
        show differential (𝓡 4) 𝓘(ℝ, ℝ) F (g q) = 0 from h2] at h1
      exact h1.symm
  have hcritnd : ∀ q, C₁ q ≤ 0 → IsCriticalPoint (𝓡 4) F (g q) →
      IsNondegenerateCriticalPoint (𝓡 4) F (g q) := fun q hq hc' => by
    have hqW := hSW hq
    have h0 : e (g q) = q := hg.leftInvOn (hW₀U hqW)
    have he := (heG _ (mem_image_of_mem g hqW)).1
    have hbij : Bijective (differential (𝓡 4) (𝓡 4) e (g q)) := by
      have hs : Surjective (differential (𝓡 4) (𝓡 4) e (g q)) := fun v =>
        ⟨mfderiv (𝓡 4) (𝓡 4) g q v, hg.mfderiv_inv_apply (hW₀U hqW) v⟩
      exact ⟨(LinearMap.injective_iff_surjective
        (f := (differential (𝓡 4) (𝓡 4) e (g q)).toLinearMap)).2 hs, hs⟩
    refine (isNondegenerateCriticalPoint_comp (g := Φ) BoundarylessManifold.isInteriorPoint
      (he.of_le (WithTop.coe_le_coe.2 le_top)) hbij ?_ ?_ ?_).congr_of_eventuallyEq
        ((hone q hq).mono fun x hx => hx.2)
    · rw [h0]
      exact ((contDiffOn_barrier.contDiffAt (HollowModel.isOpen_openHollow.mem_nhds hqW))).of_le
        (WithTop.coe_le_coe.2 le_top)
    · rw [h0]; exact hcrit q hq hc'
    · rw [h0]
      intro u hu
      refine hℓ q hqW (hcrit q hq hc') ?_
      rw [map_zero]
      exact ContinuousLinearMap.ext hu
  obtain ⟨Y, hY, hYV, hYpos, hYcrit⟩ := exists_field_of_nondegenerate hF
    (R := {x | h x ≤ 0}) (L := Oᶜ) (hset ▸ hS) hO.isClosed_compl (fun x hx hc' => by
      obtain ⟨q, hq, rfl⟩ := hle x hx
      exact hcritnd q hq hc') hV fun x hx hxO => by
      obtain ⟨q, hq, rfl⟩ := hle x hx
      rw [(hpull q hq _).2]
      exact hgood q hq fun hqK => hxO (hKO (mem_image_of_mem g hqK))
  refine ⟨μ, ν, ρ, ℓ, h, F, Y, hcut, hρ, hν, hh, hF, hY, hset, ?_, fun q hq => ?_,
    fun x hx => ?_,
    fun x (hx : 0 ≤ h x) => hYV fun hxO => hx.not_gt (hOlt (subset_closure hxO)), fun x hx => ?_,
    fun q hqW hq => ?_, hYpos, fun x hx hc' => ?_⟩
  · ext x
    refine ⟨fun hx => ?_, fun ⟨q, hq, hqx⟩ => ?_⟩
    · obtain ⟨q, hq, rfl⟩ := hle x (le_of_eq hx)
      exact ⟨q, (heq q hq).symm.trans hx, rfl⟩
    · rw [← hqx, mem_ofPred_eq, heq q (le_of_eq hq)]
      exact hq
  · exact ⟨hg.eventuallyEq_comp (hW₀U (hSW hq)) ((hone q hq).mono fun x hx => hx.1),
      hg.eventuallyEq_comp (hW₀U (hSW hq)) ((hone q hq).mono fun x hx => hx.2)⟩
  · have hb : β x = 0 := (hβn x fun h' => hx (hO₂G h')).self_of_nhds
    simp [F, hb]
  · obtain ⟨q, hq, rfl⟩ := hle x hx.le
    rw [(hpull q hq _).1]
    exact hlevel q ((heq q hq).symm.trans hx)
  · exact not_le.1 fun hle' => (hKneg q (subset_closure ⟨hqW, hle'⟩)).not_ge hq
  · obtain ⟨q, hq, rfl⟩ := hle x hx
    have hqK : q ∈ closure Bad := subset_closure ⟨hSW hq, by rw [hcrit q hq hc']; simp⟩
    obtain ⟨hY0, i, ch, hch, hlin, hev⟩ := hYcrit _ hx hc'
    refine ⟨by rw [heq q hq]; exact hKneg q hqK, hY0, hcritnd q hq hc', ⟨i, ?_, hlin⟩, hev⟩
    -- the index is that of the barrier
    have hqW := hSW hq
    set ψ := ch ∘ g
    have hqs : g q ∈ ch.source := hch.mem_source
    have hgd : ContMDiffAt (𝓡 4) (𝓡 4) ∞ g q := hg.contMDiffAt q (hW₀H hqW)
    have hψ : ContDiffAt ℝ 2 ψ q := (contMDiffAt_iff_contDiffAt.1
      ((contMDiffAt_of_mem_maximalAtlas hch.mem_atlas hqs).comp q hgd)).of_le
        (WithTop.coe_le_coe.2 le_top)
    have hψ0 : ψ q = 0 := hch.map_center
    have hsym : ch.symm 0 = g q := by rw [← hψ0]; exact ch.left_inv hqs
    have hev2 : Φ =ᶠ[𝓝 q] (F ∘ ch.symm) ∘ ψ := by
      filter_upwards [hg.eventuallyEq_comp (hW₀U hqW) ((hone q hq).mono fun x hx => hx.2),
        hgd.continuousAt.eventually_mem (ch.open_source.mem_nhds hqs)] with p hp hps
      rw [← hp]
      exact congrArg F (ch.left_inv hps).symm
    have hFc : ContDiffAt ℝ 2 (F ∘ ch.symm) (ψ q) :=
      contDiffAt_comp_symm hF hch.mem_atlas (ch.map_source hqs)
    have hd0 : fderiv ℝ (F ∘ ch.symm) (ψ q) = 0 := by
      rw [hψ0, ← hch.map_center]
      exact (fderiv_comp_symm_eq_zero_iff hch.mem_atlas hF hqs).1 hc'
    have hinjD : Injective (fderiv ℝ ψ q) := by
      have hback : ContDiffAt ℝ 2 (e ∘ ch.symm) (ψ q) := by
        refine (contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (ψ q) ?_
          (contMDiffAt_symm_of_mem_maximalAtlas hch.mem_atlas (ch.map_source hqs)))).of_le
            (WithTop.coe_le_coe.2 le_top)
        rw [show ch.symm (ψ q) = g q from ch.left_inv hqs]
        exact hg.contMDiffAt_inv q (hW₀H hqW)
      have hid : (e ∘ ch.symm) ∘ ψ =ᶠ[𝓝 q] id := by
        filter_upwards [hgd.continuousAt.eventually_mem (ch.open_source.mem_nhds hqs),
          hg.isOpen.mem_nhds (hW₀U hqW)] with p hp hpU
        show e (ch.symm (ch (g p))) = p
        rw [ch.left_inv hp, hg.leftInvOn hpU]
      have hd := (hback.differentiableAt (by simp)).hasFDerivAt.comp q
        (hψ.differentiableAt (by simp)).hasFDerivAt
      have hh' := (hd.congr_of_eventuallyEq hid.symm).unique (hasFDerivAt_id q)
      exact Injective.of_comp (f := fderiv ℝ (e ∘ ch.symm) (ψ q)) fun u v huv => by
        simpa using (DFunLike.congr_fun hh' u).symm.trans (huv.trans (DFunLike.congr_fun hh' v))
    let A : E4 ≃L[ℝ] E4 :=
      (LinearEquiv.ofInjectiveEndo (fderiv ℝ ψ q).toLinearMap hinjD).toContinuousLinearEquiv
    obtain ⟨P, hP⟩ := HollowModel.exists_pos_subspace (ℓ := ℓ) hqW
    refine HollowModel.index_le_one (A := A) (fun y => ?_) hP
    have key := fderiv_fderiv_comp_apply hFc hψ hd0 y y
    rw [← hev2.fderiv.fderiv_eq, hψ0, hch.hessian] at key
    show morseForm i (fderiv ℝ ψ q y) = _
    rw [key]
    ring

end HandleCalculus

end
