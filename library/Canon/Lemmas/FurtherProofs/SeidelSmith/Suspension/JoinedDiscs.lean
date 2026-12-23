/-
Holomorphic discs in products with joined charts.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Components
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Velocity

/-!
# Discs in a product

A disc in a product of manifolds is a pair of discs.  It joins two points with its edges in two
products of subsets when its components do, and for multiplication by `i` it is holomorphic exactly
when they are.

## Main results

* `SeidelSmith.isHolomorphicDisk_joined_iff`: the equation for a disc in a product.
* `SeidelSmith.isDiscBetween_prodMk_iff`: discs between products of subsets.
-/

open Set Metric HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d n : ℕ} {M B : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [TopologicalSpace B] [ChartedSpace (Fin n → ℂ) B] {w : C(closedBall (0 : ℂ) 1, M)}
  {v : C(closedBall (0 : ℂ) 1, B)}

/-- **The equation for a disc in a product.** -/
theorem isHolomorphicDisk_joined_iff {A : EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B)} :
    IsHolomorphicDisk 𝓘(ℝ, Fin (d + n) → ℂ) A (w.prodMk v) ↔
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension w) (ball 0 1) ∧
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ (diskExtension v) (ball 0 1) ∧
        ∀ z ∈ ball (0 : ℂ) 1,
          joinEquiv d n (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension w) z Complex.I,
            mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin n → ℂ) (diskExtension v) z Complex.I) =
          A (stripCoordinate z) (diskExtension w z, diskExtension v z)
            (joinEquiv d n (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension w) z (1 : ℂ),
              mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin n → ℂ) (diskExtension v) z (1 : ℂ))) := by
  have hext : diskExtension (w.prodMk v) = fun z => (diskExtension w z, diskExtension v z) :=
    funext fun z => by
      unfold diskExtension
      split_ifs <;> rfl
  have hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + n) → ℂ) ∞
      (fun z => (diskExtension w z, diskExtension v z)) (ball 0 1) ↔
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension w) (ball 0 1) ∧
          ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ (diskExtension v) (ball 0 1) := by
    refine ⟨fun h => ?_, fun h => contMDiff_toJoined.comp_contMDiffOn (h.1.prodMk h.2)⟩
    have h' := fun z (hz : z ∈ ball (0 : ℂ) 1) =>
      contMDiffAt_joined (h.contMDiffAt (isOpen_ball.mem_nhds hz))
    exact ⟨fun z hz => (h' z hz).1.contMDiffWithinAt, fun z hz => (h' z hz).2.contMDiffWithinAt⟩
  unfold IsHolomorphicDisk
  rw [hext, ← and_assoc, ← hsm]
  refine and_congr_right fun h => forall₂_congr fun z hz => ?_
  have hd := (h.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)
  have h1 := (ContinuousLinearEquiv.symm_apply_eq _).1 (mfderiv_joined hd Complex.I)
  have h2 := (ContinuousLinearEquiv.symm_apply_eq _).1 (mfderiv_joined hd (1 : ℂ))
  exact ⟨fun h => h1.symm.trans (h.trans (congrArg _ h2)),
    fun h => h1.trans (h.trans (congrArg _ h2.symm))⟩

/-- For multiplication by `i` a disc in a product is holomorphic when its components are. -/
theorem isHolomorphicDisk_prodMk_iff :
    IsHolomorphicDisk 𝓘(ℝ, Fin (d + n) → ℂ) (complexStructurePath (M × B)) (w.prodMk v) ↔
      IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (complexStructurePath M) w ∧
        IsHolomorphicDisk 𝓘(ℝ, Fin n → ℂ) (complexStructurePath B) v := by
  rw [isHolomorphicDisk_joined_iff]
  have key : ∀ (a a' : Fin d → ℂ) (b b' : Fin n → ℂ), joinEquiv d n (a, b) =
      Complex.I • joinEquiv d n (a', b') ↔ a = Complex.I • a' ∧ b = Complex.I • b' := by
    intro a a' b b'
    rw [← joinEquiv_smul, (joinEquiv d n).injective.eq_iff, Prod.smul_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h⟩
    exact ⟨⟨h1, fun z hz => ((key _ _ _ _).1 (h z hz)).1⟩,
      h2, fun z hz => ((key _ _ _ _).1 (h z hz)).2⟩
  · rintro ⟨⟨h1, h⟩, h2, h'⟩
    exact ⟨h1, h2, fun z hz => (key _ _ _ _).2 ⟨h z hz, h' z hz⟩⟩

variable {Tα Tβ : Set M} {Tα' Tβ' : Set B} {x y : M} {x' y' : B}

omit [ChartedSpace (Fin d → ℂ) M] [ChartedSpace (Fin n → ℂ) B] in
/-- Whitney discs between products of subsets are pairs of Whitney discs. -/
theorem isWhitneyDisk_prodMk_iff :
    IsWhitneyDisk (Tα ×ˢ Tα') (Tβ ×ˢ Tβ') (x, x') (y, y') (w.prodMk v) ↔
      IsWhitneyDisk Tα Tβ x y w ∧ IsWhitneyDisk Tα' Tβ' x' y' v := by
  simp only [IsWhitneyDisk, ContinuousMap.prod_eval, Prod.mk.injEq, mem_prod]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨fun z hz => (h1 z hz).1, fun z hz => (h2 z hz).1, fun z hz hz' => (h3 z hz hz').1,
      fun z hz hz' => (h4 z hz hz').1⟩, fun z hz => (h1 z hz).2, fun z hz => (h2 z hz).2,
      fun z hz hz' => (h3 z hz hz').2, fun z hz hz' => (h4 z hz hz').2⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, h1', h2', h3', h4'⟩
    exact ⟨fun z hz => ⟨h1 z hz, h1' z hz⟩, fun z hz => ⟨h2 z hz, h2' z hz⟩,
      fun z hz hz' => ⟨h3 z hz hz', h3' z hz hz'⟩, fun z hz hz' => ⟨h4 z hz hz', h4' z hz hz'⟩⟩

/-- **Discs between products of subsets** are pairs of discs. -/
theorem isDiscBetween_prodMk_iff :
    IsDiscBetween (Tα ×ˢ Tα') (Tβ ×ˢ Tβ') (complexStructurePath (d := d + n) (M × B))
        (x, x') (y, y') (w.prodMk v) ↔
      IsDiscBetween Tα Tβ (complexStructurePath (d := d) M) x y w ∧
        IsDiscBetween Tα' Tβ' (complexStructurePath (d := n) B) x' y' v := by
  constructor
  · rintro ⟨hx, hy, hw, hh⟩
    obtain ⟨hw1, hw2⟩ := isWhitneyDisk_prodMk_iff.1 hw
    obtain ⟨hh1, hh2⟩ := isHolomorphicDisk_prodMk_iff.1 hh
    exact ⟨⟨⟨hx.1.1, hx.2.1⟩, ⟨hy.1.1, hy.2.1⟩, hw1, hh1⟩,
      ⟨⟨hx.1.2, hx.2.2⟩, ⟨hy.1.2, hy.2.2⟩, hw2, hh2⟩⟩
  · rintro ⟨⟨hx, hy, hw, hh⟩, hx', hy', hw', hh'⟩
    exact ⟨⟨⟨hx.1, hx'.1⟩, ⟨hx.2, hx'.2⟩⟩, ⟨⟨hy.1, hy'.1⟩, ⟨hy.2, hy'.2⟩⟩,
      isWhitneyDisk_prodMk_iff.2 ⟨hw, hw'⟩, isHolomorphicDisk_prodMk_iff.2 ⟨hh, hh'⟩⟩

end SeidelSmith
