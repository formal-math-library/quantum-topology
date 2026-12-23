/-
Zeros of the equation with gauge fixing are bounded, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.Pointwise
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.FarOut
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Coulomb

/-!
# Bounded zeros over orbifolds

On an orbifold with cylindrical ends the zeros of class `L²_1` of the equation with gauge fixing go
to zero, since they solve an elliptic equation with a quadratic term and lie in `L⁴`.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.deformation_components`: the deformation operators
  for two metrics agree where the metrics do.
* `FurtherProofs.Orbifold.QuaternionBundle.tendsto_cocompact_of_equation`: they tend to zero.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_norm_le_of_equation`: zeros are bounded.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.InstantonKnot (valueSymbol)
open FurtherProofs.PropertyP (FormSpace formBracket)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {G : T.Stretch} {K U : Set M} {F : QuaternionBundle T}
  {A a : M → FormSpace} {x : M}

/-- **The deformation operators for two metrics** agree where the metrics do. -/
theorem deformation_components [I.Boundaryless] (hU : IsOpen U) (h : ∀ x ∈ U, G.toFun x = 1)
    (ha : F.forms.IsSmoothAt a x) (hx : x ∈ U) :
    (F.stretch G).deformation (G.components A) (G.components a) x = F.deformation A a x := by
  have h1 := F.toMetricBundle.gradient_components hU h ha hx
  have h2 (i : Fin 4) : (F.stretch G).forms.deriv i (G.components a) x = F.forms.deriv i a x :=
    congrArg (fun b : PiLp 2 fun _ : Fin 4 => FormSpace => b i) h1
  rw [deformation_eq, deformation_eq, G.components_of_eq_one A (h x hx),
    G.components_of_eq_one a (h x hx)]
  simp only [h2]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {κ : Type*}
  [Finite κ] {τ : M → ℝ} {Φ : κ → T.End J} {F' : ∀ k, MetricBundle (Φ k).frame ℍ[ℝ]}
  {P : Perturbation F}

section

variable [I.Boundaryless] (hτ : IsEndSystem τ Φ)
  (hF : ∀ k, (F' k).cylinder.IsIdentification F.toMetricBundle (Φ k).map) (hK : IsCompact K)
  (h1 : ∀ x ∉ K, G.toFun x = 1) (hA : F.theory.IsField A)
  (hL : ∃ L, ∀ x, ‖F.theory.equation G A x‖ ≤ L) (ha : F.IsConnection a) (ha4 : MemLp a 4 T.volume)
  (h : ∀ x ∉ K, F.theory.equation G (A + a) x + P.toFun (A + a) x + F.theory.fixing G A a x = 0)
include hτ hF hK h1 hA hL ha ha4 h

/-- **Zeros of the equation with gauge fixing tend to zero** on the ends.  It is enough that they
solve the equation off a compact set. -/
theorem tendsto_cocompact_of_equation [T2Space M] [J.Boundaryless] :
    Tendsto a (cocompact M) (𝓝 0) := by
  obtain ⟨N, hN⟩ := hA.2
  obtain ⟨L, hL⟩ := hL
  obtain ⟨R, hR⟩ := (hK.image hτ.contMDiff.continuous).bddAbove
  refine hτ.tendsto_cocompact_of_memLp hF ha.1 ha4 (R := R + 1)
    (B := L + P.bound + 32 * N + 2) fun x hx => ?_
  have hx' : x ∈ Kᶜ := fun h => by linarith [hR (mem_image_of_mem τ h)]
  have h2 := h x hx'
  rw [add_right_comm, equation_add_fixing G (hA.1.1.isSmoothAt x) (ha.1.isSmoothAt x),
    deformation_components hK.isClosed.isOpen_compl h1 (ha.1.isSmoothAt x) hx',
    G.components_of_eq_one a (h1 x hx'), deformation_eq] at h2
  have h3 : ∑ i, valueSymbol ℍ[ℝ] i (F.forms.deriv i a x) = -F.theory.equation G A x -
      P.toFun (A + a) x - (1 / 2 : ℝ) • formBracket (a x) (a x) - formBracket (A x) (a x) := by
    rw [← sub_eq_zero, ← h2]
    abel
  have h4 : ‖P.toFun (A + a) x‖ ≤ P.bound :=
    NNReal.coe_le_coe.2 (enorm_le_coe.1 (P.enorm_le x (hA.1.add ha)))
  have h5 : ‖formBracket (A x) (a x)‖ ≤ 32 * (N * ‖a x‖) :=
    (PropertyP.norm_formBracket_le _ _).trans (by gcongr; exact hN x)
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN x)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL x)
  have hP0 : (0 : ℝ) ≤ P.bound := P.bound.coe_nonneg
  rw [h3]
  refine (norm_sub_le_of_le (norm_sub_le_of_le (norm_sub_le_of_le ((norm_neg _).trans_le (hL x))
    h4) (PropertyP.norm_half_formBracket_self_le _)) h5).trans ?_
  have h6 : 0 ≤ ‖a x‖ := norm_nonneg _
  nlinarith [mul_nonneg hN0 (sq_nonneg ‖a x‖), mul_nonneg hL0 h6, mul_nonneg hP0 h6,
    mul_nonneg hL0 (sq_nonneg ‖a x‖), mul_nonneg hP0 (sq_nonneg ‖a x‖)]

/-- **Zeros of the equation with gauge fixing are bounded** on an orbifold with cylindrical ends. -/
theorem exists_norm_le_of_equation [T2Space M] [J.Boundaryless] : ∃ B, ∀ x, ‖a x‖ ≤ B := by
  have h2 := tendsto_cocompact_of_equation hτ hF hK h1 hA hL ha ha4 h
  obtain ⟨K', hK', h3⟩ := mem_cocompact.1 (h2.norm.eventually_lt_const (norm_zero.trans_lt one_pos))
  obtain ⟨B, hB⟩ := hK'.exists_bound_of_continuousOn ha.1.continuous_norm.continuousOn
  refine ⟨max 1 B, fun x => ?_⟩
  by_cases hx : x ∈ K'
  · exact (le_abs_self _).trans ((hB x hx).trans (le_max_right _ _))
  · exact (h3 hx : ‖a x‖ < 1).le.trans (le_max_left _ _)

end

end FurtherProofs.Orbifold.QuaternionBundle
