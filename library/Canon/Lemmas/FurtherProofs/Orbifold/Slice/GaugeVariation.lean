/-
Variations of gauge transformations over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.GaugeVariation
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Minimiser

/-!
# Variations of gauge transformations over an orbifold

The Cayley transforms of imaginary sections are gauge transformations near the identity.  They may
be multiplied to weak gauge transformations.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.isParallelMap_cayley`: the Cayley transform of
  sections.
* `FurtherProofs.Orbifold.QuaternionBundle.IsWeakTransform.variedForm`: the product is a weak
  gauge transformation.
-/

open scoped Quaternion ENNReal
open MeasureTheory FurtherProofs.PropertyP

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}

/-- **The Cayley transform of sections** is parallel. -/
theorem isParallelMap_cayley (F : QuaternionBundle T) (s : ℝ) :
    IsParallelMap F.toMetricBundle F.toMetricBundle (cayley s) :=
  F.onCover.isParallelMap_cayley s

open InstantonKnot (contDiff_top_cayley unit_mul_cayley_identity)

variable [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
  [MeasurableSpace M] [BorelSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {A₀ A b ζ : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}
  {u η : M → ℍ[ℝ]}

/-- **The product with the Cayley transform** is a weak gauge transformation. -/
theorem IsWeakTransform.variedForm (hA : ∀ K : Set M, IsCompact K → MemLp A ∞ (T.volume.restrict K))
    (hu : F.IsWeakTransform A₀ A b u) (hη : F.IsCovariantJet A η ζ) (s : ℝ)
    (hs : eLpNorm (variedForm s η ζ b) 2 T.volume < ⊤) :
    F.IsWeakTransform A₀ A (variedForm s η ζ b) fun x => u x * cayley s (η x) where
  memLp := ⟨aestronglyMeasurable_variedForm hη.memLp.1 hu.memLp.1 hη.memLp_deriv.1 s, hs⟩
  re_eq_zero x i := by
    have h1 : ∀ v w : ℍ[ℝ], w.re = 0 → (v * w * star v).re = 0 := fun v w hw => by
      rw [re_mul_comm, ← mul_assoc, Quaternion.star_mul_self, Quaternion.coe_mul_eq_smul,
        Quaternion.re_smul, hw, smul_zero]
    have h2 := h1 (star (cayley s (η x)))
      (b x i - (2 * s) • (cayleyInv s (η x) * ζ x i * star (cayleyInv s (η x)))) (by
        rw [Quaternion.re_sub, Quaternion.re_smul, h1 _ _ (hη.re_deriv_eq_zero x i),
          hu.re_eq_zero x, smul_zero, sub_zero])
    rwa [star_star] at h2
  isWeakGauge := by
    refine ⟨fun x => by rw [norm_mul, hu.isWeakGauge.norm_eq_one, norm_cayley, one_mul], ?_⟩
    have h1 := (hη.isLocalJet hA).comp (F.isParallelMap_cayley s) (contDiff_top_cayley s)
      (C := ⟨2 * |s|, by positivity⟩) fun v => norm_fderiv_cayley_le s v
    refine (hu.isWeakGauge.isLocalJet.pairing F.isParallelPairing_mul h1 (C := 1)
      (fun x => (hu.isWeakGauge.norm_eq_one x).le) fun x => (norm_cayley s _).le).congr
        (ae_eq_refl _) (ae_of_all _ fun x => ?_)
    ext i : 1
    exact unit_mul_cayley_identity s (hη.re_deriv_eq_zero x i) _ _ _ _

end FurtherProofs.Orbifold.QuaternionBundle
