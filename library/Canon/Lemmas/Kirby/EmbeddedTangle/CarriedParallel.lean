/-
Kirby tangles and their parallels are carried along by isotopies.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.FlatStrip
import Canon.Lemmas.Kirby.EmbeddedTangle.PushedArc
import Canon.Lemmas.Kirby.EmbeddedTangle.Rim
import Canon.Lemmas.Tangle.ClosedCurves

/-!
# Kirby tangles with parallels that are carried by isotopies

An isotopy of the cube that keeps the direction of the blackboard framing carries a Kirby tangle to
a Kirby tangle, and it carries the parallels of its closed components along.

## Main results

* `Kirby.CubeTangle.exists_isIsotopic_image_of_fderiv`: Kirby tangles.
* `Kirby.CubeTangle.IsParallel.carried`: parallels.
-/

open Set Function Manifold TangleB StatementNotions Metric
open scoped ContDiff Topology

noncomputable section

namespace Kirby.CubeTangle

variable {X Y : Finset ℝ} {K K' : CubeTangle X Y} {Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- **A Kirby tangle is carried to a Kirby tangle** by an isotopy of the cube that keeps the
direction of the blackboard framing. -/
theorem exists_isIsotopic_image_of_fderiv (K : CubeTangle X Y)
    (hΘ : IsSupportedFamily (openBox 1 1) Θ)
    (hf : ∀ q ∈ K.undotted, ∃ r : ℝ, 0 < r ∧ fderiv ℝ (Θ 1) q (0, 1, 0) = (0, r, 0)) :
    ∃ K' : CubeTangle X Y, K.IsIsotopic K' ∧ K'.undotted = Θ 1 '' K.undotted ∧
      K'.disks = (Θ 1 '' ·) '' K.disks := by
  refine K.exists_isIsotopic_image hΘ fun p hp => ?_
  obtain ⟨r, hr, e⟩ := hf p hp
  obtain ⟨ν, v, hν, hv, s, k, hs, e'⟩ :=
    mem_halfPlanes_of_isBlackboard K.toKirbyTangle.isBlackboard hp
  refine ⟨(p, r⁻¹ • (0, -1, 0)), ⟨ν, v, hν, hv, r⁻¹ * s, r⁻¹ * k, by positivity, ?_⟩, ?_⟩
  · simp only at e' ⊢
    rw [e', smul_add, smul_smul, smul_smul]
  · rw [pushPair, show ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) = -(0, 1, 0) by simp]
    simp only [map_smul, map_neg, e]
    simp [hr.ne']

/-- Isotopies carry closed components to closed components. -/
theorem image_mem_closedComponents (hΘ : IsSupportedFamily (openBox 1 1) Θ)
    (hu : K'.undotted = Θ 1 '' K.undotted) {C : Set (ℝ × ℝ × ℝ)} (hC : C ∈ K.closedComponents) :
    Θ 1 '' C ∈ K'.closedComponents := by
  obtain ⟨h1, h2, h3, U, hU, rfl⟩ := K.toKirbyTangle.toTangleB.exists_range_circle_eq_iff.1 hC
  rw [K.width_eq, K.height_eq] at h1
  have hΘc := (hΘ.contDiff 1).continuous
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  refine K'.toKirbyTangle.toTangleB.exists_range_circle_eq_iff.2 ⟨?_, h2.image _ hΘc.continuousOn,
    ((K.isCompact_undotted.of_isClosed_subset h3 inter_subset_left).image hΘc).isClosed,
    Θ' 1 ⁻¹' U, hU.preimage (hΘ'.contDiff 1).continuous, ?_⟩
  · rw [K'.width_eq, K'.height_eq]
    exact ((hΘ.mapsTo 1).mono_left h1).image_subset
  · rw [image_inter (hΘ.bijective 1).1,
      ← image_eq_preimage_of_inverse (fun x => (hinv 1 x).1) fun x => (hinv 1 x).2]
    exact congrArg (· ∩ _) hu

/-- Flat pieces of surfaces are carried along by isotopies that keep the lines in the direction of
the blackboard framing. -/
theorem IsFlatPiece.carried {p : ℝ × ℝ → ℝ × ℝ × ℝ} {R : Set (ℝ × ℝ)} (hp : IsFlatPiece p R)
    (hΘ : IsSupportedFamily (openBox 1 1) Θ)
    (hf : ∀ q ∈ R, ∃ r : ℝ, r ≠ 0 ∧ fderiv ℝ (Θ 1) (p q) (0, 1, 0) = (0, r, 0)) :
    IsFlatPiece (Θ 1 ∘ p) R := by
  obtain ⟨hps, hpi, hpm, hpd⟩ := hp
  have hΘs := hΘ.contDiff 1
  refine ⟨hΘs.comp hps, (hΘ.bijective 1).1.comp_injOn hpi, (hΘ.mapsTo 1).comp hpm, fun q hq => ?_⟩
  have hpd' := hps.differentiable (by simp)
  refine (injective_iff_map_eq_zero _).2 fun v hv => hpd q hq ?_
  obtain ⟨r, hr, e⟩ := hf q hq
  rw [fderiv_proj_comp ((hΘs.comp hps).differentiable (by simp)),
    fderiv_comp _ (hΘs.differentiable (by simp) _) (hpd' _)] at hv
  obtain ⟨y, hy⟩ : ∃ y, fderiv ℝ (Θ 1) (p q) (fderiv ℝ p q v) = (0, y, 0) :=
    ⟨_, Prod.ext (Prod.mk_eq_zero.1 hv).1 (Prod.ext rfl (Prod.mk_eq_zero.1 hv).2)⟩
  have h1 : fderiv ℝ p q v = (y / r) • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) := by
    refine (hΘ.bijective_fderiv 1 (p q)).1 ?_
    rw [map_smul, e, hy]
    simp [div_mul_cancel₀ _ hr]
  rw [fderiv_proj_comp hpd', h1, map_zero]
  simp

/-- **Parallels are carried along** by isotopies that keep the lines in the direction of the
blackboard framing. -/
theorem IsParallel.carried {a : ℝ × ℝ → ℝ × ℝ × ℝ} (ha : K.IsParallel a)
    (hΘ : IsSupportedFamily (openBox 1 1) Θ)
    (hf : ∀ t, ∀ u ∈ Icc (0 : ℝ) 1, ∃ r : ℝ, r ≠ 0 ∧
      fderiv ℝ (Θ 1) (a (t, u)) (0, 1, 0) = (0, r, 0))
    (hu : K'.undotted ∩ Θ 1 '' (a '' (univ ×ˢ Icc 0 1)) = Θ 1 '' range fun t => a (t, 0))
    (hd : K'.disks = (Θ 1 '' ·) '' K.disks)
    (hc : Θ 1 '' (range fun t => a (t, 0)) ∈ K'.closedComponents) :
    K'.IsParallel (Θ 1 ∘ a) := by
  obtain ⟨hp, hper, -, -, hr, hdi⟩ := ha
  have hΘs := hΘ.contDiff 1
  have hi := (hΘ.bijective 1).1
  have hΘd := fun p => (hΘ.bijective_fderiv 1 p).1
  have hrange : range (fun t => (Θ 1 ∘ a) (t, 0)) = Θ 1 '' range fun t => a (t, 0) :=
    range_comp (Θ 1) fun t => a (t, 0)
  have hr' : Disjoint K'.dotted ((Θ 1 ∘ a) '' (univ ×ˢ Icc 0 1)) := by
    rw [image_comp, dotted_eq_image hΘs hi hΘd hd]
    exact (disjoint_image_iff hi).2 hr
  refine ⟨hp.carried hΘ fun q hq => hf q.1 q.2 hq.2, fun t u => congrArg (Θ 1) (hper t u),
    hrange ▸ hc, ?_, hr', fun i w hw t u hu' e => ?_⟩
  · rw [image_comp, hu, hrange]
  · have hw1 : ‖w‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 hw) fun e' =>
      disjoint_left.1 hr' (mem_iUnion.2 ⟨i, w, mem_sphere_zero_iff_norm.2 e', e⟩)
        ⟨(t, u), ⟨trivial, hu'⟩, rfl⟩
    have hΔ : K'.toKirbyTangle.disk i '' closedBall 0 1 ∈ K'.disks := mem_range_self i
    rw [hd] at hΔ
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hΔ
    obtain ⟨w', hw', e', hv⟩ := (K.isDiskEmbedding j).exists_of_image_eq (K'.isDiskEmbedding i)
      hΘs hi hΘd hj hw1 e
    obtain ⟨h1, h2⟩ := hdi j w' hw' t u hu' e'
    refine ⟨fun h3 => h1 (hv _ ?_), fun v hv => hj.subset (mem_image_of_mem (Θ 1) (h2 v hv))⟩
    rwa [fderiv_comp _ (hΘs.differentiable (by simp) _) (hp.1.differentiable (by simp) _)] at h3

end Kirby.CubeTangle

end
