/-
The critical points and the levels of necks which consist of tori with half translations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.TorusCharge

/-!
# Necks which consist of tori with half translations

The flat connections on tori with half translations are the critical points of a neck.  They are
regular without perturbation, and all of them have the same level.  So data in general position
exist on all halves with this neck.

## Main results

* `FurtherProofs.PropertyP.IsHalfTorusUnion.exists_isNeckSystem`: the critical points.
* `FurtherProofs.PropertyP.IsHalfTorusUnion.degree_neg_eq`: the degree of the other half.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP.IsHalfTorusUnion

open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  [MulAction (Fin 2 → ℤˣ) N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  {ν κ : Type*} {p : ν → (Fin 3 → ℝ) → N} {x : κ → Fin 3 → N → ℍ[ℝ]}

/-- **The critical points of the neck** have the same level `a`. -/
theorem exists_isNeckSystem (h : IsHalfTorusUnion p f.toFun)
    (hx : (0 : SliceTerm f.isFrame pairTwist).IsQuietSystem x)
    (hxs : (0 : SliceTerm f.isFrame pairTwist).IsSteep x fun _ => 0)
    (hxe : ∀ k k', IsGaugeEquivalent f.toFun pairTwist (x k) (x k') → k = k') :
    ∃ (δ a : ℝ) (hS : (0 : SliceTerm f.isFrame pairTwist).IsNeckSystem univ x fun _ => a),
      Function.Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms f.isFrame)
        (sliceOperator h.isTwist f.isFrame) (δ • ContinuousLinearMap.id ℝ _)) ∧
      (∀ k, (0 : SliceTerm f.isFrame pairTwist).HasNoKernel h.isTwist
        (hS.isQuietSystem.isCritical k).1) ∧
      ∀ k, a = (0 : SliceTerm f.isFrame pairTwist).level h.isTwist
        (δ • ContinuousLinearMap.id ℝ _) (hS.isQuietSystem.isCritical k).1 := by
  obtain ⟨δ, hδ0, hδ⟩ := exists_forall_injective_sliceOperator_add h.isTwist f.isFrame
  have hF := fun k i j y => (hx.isCritical k).curvature_eq_zero (x := y) (fun _ => rfl) i j
  refine ⟨δ, _, ⟨hx, hxe _ _, fun ε hε => by simpa using hxs ε hε, ⟨0, fun B _ => ?_⟩,
    fun y => ⟨y, trivial, mem_connectedComponent⟩⟩, hδ δ ⟨hδ0, le_rfl⟩,
    fun k => h.hasNoKernel (hx.isCritical k).1 (hF k),
    fun k => (h.level_eq (hx.isCritical k).1 (hF k) (smul_id_mem_symmOps δ)).symm⟩
  have h1 : ∀ B, (0 : SliceTerm f.isFrame pairTwist).toFun B = 0 := fun _ => rfl
  simp [SliceTerm.function, h1]

/-- **The degree of the other half** is the level of the critical points if the trivial connection
has the index zero. -/
theorem degree_neg_eq (h : IsHalfTorusUnion p f.toFun) {A : N → Matrix (Fin 4) (Fin 4) ℝ}
    {c : N → ℍ[ℝ]} (R : TwistedHalf (fun i y => -f.toFun i y) A c) [MeasurableSpace R.toPiece]
    [BorelSpace R.toPiece] (h0 : ∀ D, IsLinearization R.toPiece.isLocalFrameOn
      (0 : Perturbation (I := 𝓡 4) R.toPiece.frame pairTwist) 0 D → D.toLinearMap.index = 0)
    {δ a : ℝ} (hδ : Function.Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator h.isTwist f.isFrame) (δ • ContinuousLinearMap.id ℝ _)))
    {β : Fin 3 → N → ℍ[ℝ]} (hβ : (0 : SliceTerm f.isFrame pairTwist).IsCritical β)
    (ha : a = (0 : SliceTerm f.isFrame pairTwist).level h.isTwist
      (δ • ContinuousLinearMap.id ℝ _) hβ.1) : (R.degree (-δ) : ℝ) = a := by
  obtain ⟨o', ⟨e, he, he'⟩, hff⟩ := exists_orientedFrame (isLocalFrameOn_neg_fun f.isFrame)
  obtain rfl : e = _ := hff
  exact (TwistedHalf.degree_neg_eq_level (f' := ⟨_, he, he'⟩) R rfl h h0 hδ hβ.1
    (fun i j y => hβ.curvature_eq_zero (fun _ => rfl) i j)).trans ha.symm

end FurtherProofs.PropertyP.IsHalfTorusUnion
