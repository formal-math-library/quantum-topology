/-
The kernel of the linearised equation with gauge fixing lies in the slice.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.SliceSolutions
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Divergence

/-!
# The gauge condition

The first component of the linearised equation with gauge fixing is the divergence alone.  So its
kernel lies in the slice through the solution.

## Main definition

* `FurtherProofs.PropertyP.slicePart e q`: the first component.

## Main result

* `FurtherProofs.PropertyP.SolutionSpace.isCoclosed_of_linearisation_eq_zero`: the kernel.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

variable (e q) in
/-- The first component of twisted forms of class `L²`. -/
def slicePart : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) →L[ℝ]
    Lp ℍ[ℝ] 2 (frameVolume e) :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) 0).compLpL 2 (frameVolume e) ∘L
    (twistedLp (twistForm q) imaginaryForms 2 (frameVolume e)).subtypeL

theorem slicePart_eq_zero_iff {F : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)} :
    slicePart e q F = 0 ↔ ∀ᵐ x ∂frameVolume e, F.1 x 0 = 0 := by
  have h := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) 0).coeFn_compLp F.1
  refine (Lp.eq_zero_iff_ae_eq_zero (f := slicePart e q F)).trans ⟨fun h1 => ?_, fun h1 => ?_⟩
  · filter_upwards [h, h1] with x h2 h3 using h2.symm.trans h3
  · filter_upwards [h, h1] with x h2 h3 using h2.trans h3

variable {A : Fin 4 → M → ℍ[ℝ]} (hA : IsConnection I q A)

theorem slicePart_perturbationForm {Q : Perturbation (I := I) e q}
    (hQ : frameVolume e Q.support ≠ ⊤) : slicePart e q (perturbationForm hA hQ) = 0 := by
  refine slicePart_eq_zero_iff.2 ?_
  filter_upwards [(memLp_perturbation hA hQ).coeFn_toLp] with x hx
  exact congrArg (fun a : FormSpace => a 0) hx

variable [BoundarylessManifold I M] {he : IsLocalFrameOn I E ∞ e univ} {C : ℝ≥0}
  (ht : IsTwist e q) (hC : IsEmbedded he q C)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) (P : Perturbation (I := I) e q)

theorem slicePart_perturbationMap (J : TwistedJets (twistForm q) imaginaryForms he) :
    slicePart e q (perturbationMap P hA hC ht hd J) = 0 := by
  refine congrFun (hd.equalizer ((slicePart e q).continuous.comp
    (contDiff_perturbationMap ht hA hC hd P).continuous) continuous_const (funext fun w => ?_)) J
  refine slicePart_eq_zero_iff.2 ?_
  filter_upwards [coeFn_perturbationMap (P := P) hA hC ht hd (isSmoothJet_smoothJet w)] with x hx
  exact congrArg (fun a : FormSpace => a 0) hx

theorem slicePart_perturbationDeriv (J K : TwistedJets (twistForm q) imaginaryForms he) :
    slicePart e q (perturbationDeriv P hA hC ht hd J K) = 0 := by
  have h1 := (slicePart e q).hasFDerivAt.comp J
    (hasFDerivAt_perturbationMap (P := P) hA hC ht hd J)
  have h2 : slicePart e q ∘ perturbationMap P hA hC ht hd = fun _ => 0 :=
    funext (slicePart_perturbationMap hA ht hC hd P)
  rw [h2] at h1
  exact DFunLike.congr_fun (h1.unique (hasFDerivAt_const _ J)) K

variable [SigmaCompactSpace M] [T2Space M] [Fintype G]
  {hm : MemLp (deformationPotential he A) ∞ (frameVolume e)}

/-- **Forms in the slice** in terms of the deformation operator. -/
theorem isCoclosed_of_slicePart_eq_zero {J : TwistedJets (twistForm q) imaginaryForms he}
    (h : slicePart e q (deformationOperator ht hA hm J) = 0) :
    IsCoclosed e q A fun x => (J.1.1 x).1 := by
  refine isCoclosed_of_divergence_eq_zero hA ?_
  filter_upwards [slicePart_eq_zero_iff.1 h, coeFn_deformationOperator ht hA hm J] with x h1 h2
  rwa [h2] at h1

namespace SolutionSpace

variable {κ Λ : Type*} [Fintype κ] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {P : Λ → Perturbation (I := I) e q} {Q : κ → Perturbation (I := I) e q} {c : κ → Λ → ℝ}
  (hP : IsPerturbationPath P Q c)
  (hN : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N) {A₀ : Fin 4 → M → ℍ[ℝ]}
  (hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K) (z : SolutionSpace he P A₀)
  {x : Λ × TwistedJets (twistForm q) imaginaryForms he}

/-- **The kernel of the linearised equation lies in the slice.** -/
theorem isCoclosed_of_linearisation_eq_zero (h : z.linearisation hP hN hA₀ ht hC hd x = 0) :
    IsCoclosed e q z.form fun p => (x.2.1.1 p).1 := by
  refine isCoclosed_of_slicePart_eq_zero z.isSolution.isConnection ht
    (hm := z.memLp_deformationPotential hN hA₀) ?_
  have h1 := congrArg (slicePart e q) h
  rw [linearisation, pathDeriv_apply] at h1
  simpa only [map_add, map_smul, map_sum, slicePart_perturbationDeriv,
    slicePart_perturbationForm, smul_zero, Finset.sum_const_zero, add_zero, map_zero] using h1

end SolutionSpace

end FurtherProofs.PropertyP
