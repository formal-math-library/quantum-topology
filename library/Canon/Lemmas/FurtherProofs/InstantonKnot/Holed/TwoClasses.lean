/-
Flat connections over a manifold with three periods.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.FixedMaps

/-!
# Two classes of flat connections

Let a flat connection have twisted parallel sections along a map `f : X → M`, where `X` is simply
connected, and let the two translations and a third one generate the fibres of `f`.  Then there are
at most two classes of flat connections.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsFixedAlong.star`: conjugates of homomorphisms.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsTwistedCover.isGaugeEquivalent_or`: the theorem.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {A B C : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {hA : F.IsConnection A} {hB : F.IsConnection B}
  {hC : F.IsConnection C} {X : Type*} [TopologicalSpace X] {f : X → M} {τ τ' : X → X}
  {u : X → ℍ[ℝ]}

/-- The conjugates of homomorphisms go the other way. -/
theorem isParallel_between_star (hA : F.IsConnection A) (hB : F.IsConnection B) :
    IsParallel (F.between hA hB) (F.between hB hA)
      { toFun := star, map_add' := star_add, map_smul' := Quaternion.star_smul } where
  turn _ p := F.turn_star _ _ p
  form {k x} hk i p := by
    have h (A B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (hA : F.IsConnection A)
        (hB : F.IsConnection B) (p : ℍ[ℝ]) : (F.between hA hB).form k i x p = F.form k i x p +
          F.turn k x (A x i * (F.turn k x).symm p - (F.turn k x).symm p * B x i) := rfl
    have h1 : (F.turn k x).symm (star p) = star ((F.turn k x).symm p) := by
      rw [LinearIsometryEquiv.symm_apply_eq, F.turn_star, LinearIsometryEquiv.apply_symm_apply]
    show (F.between hB hA).form k i x (star p) = star ((F.between hA hB).form k i x p)
    rw [h, h, F.form_star, star_add, ← F.turn_star, h1, star_sub, star_mul, star_mul,
      Quaternion.star_eq_neg.2 (hA.2 x i), Quaternion.star_eq_neg.2 (hB.2 x i)]
    congr 2
    noncomm_ring

/-- **The conjugate** of a fixed homomorphism is fixed. -/
theorem IsFixedAlong.star (hu : IsFixedAlong hA hB f τ τ' u) :
    IsFixedAlong hB hA f τ τ' fun x => star (u x) where
  isParallelAlong x := by
    have hL := isParallel_between_star hA hB
    obtain ⟨s, hs, hus⟩ := hu.isParallelAlong x
    refine ⟨fun y => Star.star (s y), hs.mono fun y h => ⟨hL.isSmoothAt h.1, PiLp.ext fun i => ?_⟩,
      hus.mono fun z => congrArg Star.star⟩
    have h1 : (F.between hA hB).deriv i s y = 0 :=
      congrArg (fun a : PiLp 2 fun _ : Fin n => ℍ[ℝ] => a i) h.2
    exact (hL.deriv h.1.isDiffAt i).trans (by rw [h1, map_zero]; rfl)
  norm_eq x := (norm_star _).trans (hu.norm_eq x)
  apply_left x := congrArg Star.star (hu.apply_left x)
  apply_right x := congrArg Star.star (hu.apply_right x)

/-- **Of three flat connections two are gauge equivalent** if functions which do not change under
the two translations and a third one come from the manifold. -/
theorem IsTwistedCover.isGaugeEquivalent_or [I.Boundaryless] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (h : IsTwistedCover hB f τ τ') (hf : Function.Surjective f)
    (hA : F.IsConnection A) (hC : F.IsConnection C) (hA0 : ∀ i j x, F.curvature A i j x = 0)
    (hB0 : ∀ i j x, F.curvature B i j x = 0) (hC0 : ∀ i j x, F.curvature C i j x = 0) {σ : X → X}
    (hσ : Continuous σ) (hfσ : ∀ x, f (σ x) = f x) (hc : ∀ x, σ (τ x) = τ (σ x))
    (hc' : ∀ x, σ (τ' x) = τ' (σ x)) (hfib : ∀ v : X → ℍ[ℝ], (∀ x, v (τ x) = v x) →
      (∀ x, v (τ' x) = v x) → (∀ x, v (σ x) = v x) → ∀ x z, f x = f z → v x = v z) :
    F.IsGaugeEquivalent A B ∨ F.IsGaugeEquivalent C B ∨ F.IsGaugeEquivalent A C := by
  have ho := h.isLocalHomeomorph.isOpenMap
  obtain ⟨u, hu⟩ := h.exists_isFixedAlong (hA := hA) hB0 hA0
  obtain ⟨v, hv⟩ := h.exists_isFixedAlong (hA := hC) hB0 hC0
  obtain h1 | h1 := h.apply_eq_or hB0 hA0 hB0 hσ hfσ hc hc' hu
  · exact .inl (hu.isGaugeEquivalent ho hf (hfib u hu.apply_left hu.apply_right h1))
  obtain h2 | h2 := h.apply_eq_or hB0 hC0 hB0 hσ hfσ hc hc' hv
  · exact .inr (.inl (hv.isGaugeEquivalent ho hf (hfib v hv.apply_left hv.apply_right h2)))
  have h3 := hu.mul hv.star
  refine .inr (.inr (h3.isGaugeEquivalent ho hf (hfib _ h3.apply_left h3.apply_right fun x => ?_)))
  show u (σ x) * star (v (σ x)) = u x * star (v x)
  rw [h1, h2, star_neg, neg_mul_neg]

end FurtherProofs.InstantonKnot.QuaternionBundle
