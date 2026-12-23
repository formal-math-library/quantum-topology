/-
Multiples of perturbations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Operators
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LocalSum
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Gauge

/-!
# Multiples of perturbations

The derivative of a multiple of a perturbation is the multiple of its derivative, and the conditions
of insertions and the dependence on the slices are those of the perturbation.

## Main results

* `FurtherProofs.PropertyP.perturbationDeriv_smul`: the derivative.
* `FurtherProofs.PropertyP.Perturbation.IsTermOver.smul`: terms of the slices.
* `FurtherProofs.PropertyP.Insertions.IsAdmissible.smul`: insertions.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {τ : M → ℝ} {P : Perturbation (I := I) e q}

/-- **Multiples** of terms of the slices. -/
theorem Perturbation.IsTermOver.smul (hP : P.IsTermOver τ) (c : ℝ) : (c • P).IsTermOver τ where
  exists_isLocalOver := hP.exists_isLocalOver.imp fun _ h => h.smul c
  isLocalOver_or x := (hP.isLocalOver_or x).imp (fun ⟨π, h, h'⟩ => ⟨π, h.smul c, h'⟩)
    fun h _ _ i hA ha => (congrArg (c • ·) (h i hA ha)).trans (smul_zero c)

/-- **Insertions for a multiple** of a perturbation. -/
theorem Insertions.IsAdmissible.smul {ι κ Φ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    {C : Insertions e G ι κ Φ} (hC : C.IsAdmissible P) (c : ℝ) : C.IsAdmissible (c • P) :=
  { hC with disjoint_support := hC.disjoint_support }

/-- Insertions without perturbation. -/
theorem Insertions.IsAdmissible.zero {ι κ Φ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    {C : Insertions e G ι κ Φ} (hC : C.IsAdmissible P) :
    C.IsAdmissible (0 : Perturbation (I := I) e q) :=
  { hC with disjoint_support := fun _ => disjoint_bot_right }

variable [BoundarylessManifold I M] {he : IsLocalFrameOn I E ∞ e univ} {A : Fin 4 → M → ℍ[ℝ]}
  {C : ℝ≥0} (ht : IsTwist e q) (hA : IsConnection I q A) (hC : IsEmbedded he q C)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))

/-- **The derivative of a multiple** of a perturbation. -/
theorem perturbationDeriv_smul (c : ℝ) (J : TwistedJets (twistForm q) imaginaryForms he) :
    perturbationDeriv (c • P) hA hC ht hd J = c • perturbationDeriv P hA hC ht hd J := by
  refine (hasFDerivAt_perturbationMap (P := c • P) hA hC ht hd J).unique ?_
  have hc := fun {P : Perturbation (I := I) e q} => (continuous_iff_continuousAt.2 fun J =>
    (hasFDerivAt_perturbationMap (P := P) hA hC ht hd J).continuousAt)
  have h1 : perturbationMap (c • P) hA hC ht hd = c • perturbationMap P hA hC ht hd := by
    refine hd.equalizer hc (hc.const_smul c) (funext fun v => Subtype.ext (Lp.ext ?_))
    have hv := isSmoothJet_smoothJet v
    filter_upwards [coeFn_perturbationMap (P := c • P) hA hC ht hd hv,
      coeFn_perturbationMap (P := P) hA hC ht hd hv, Lp.coeFn_smul c
        (perturbationMap P hA hC ht hd (smoothJet _ _ he v)).1] with x h2 h3 h4
    refine h2.trans (Eq.trans ?_ h4.symm)
    rw [Pi.smul_apply, h3, variation, variation, Perturbation.smul_toFun, Perturbation.smul_toFun,
      ← smul_sub, selfDualForm_smul]
  rw [h1]
  exact (hasFDerivAt_perturbationMap (P := P) hA hC ht hd J).const_smul c

end FurtherProofs.PropertyP
