/-
Two complex framings of one complex linear map give one orientation, also when the complex
structure of the target keeps only a part of the admitted right-hand sides.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.OrbitSign

/-!
# The canonical orientation of a complex linear map

A complex border has its vectors in pairs `ψ, JT ψ`, so a complex framing for the right-hand sides
`T0` is one for those right-hand sides whose image under `JT` lies in `T0`, which `JT` keeps.  So
any two complex framings of a complex linear map give one orientation, without asking that `JT`
keeps `T0`.

## Main results

* `GaugeAnalysis.ComplexOrientation.relSign_eq_one_of_complex`.
-/

noncomputable section

namespace GaugeAnalysis.ComplexOrientation

open SingularInstanton (Border relSign isFraming_of_relSign_ne_zero)

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] {D : U → T}
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {J : U → U} {JT : T → T}

/-- The vectors of a complex framing lie in the part of the right-hand sides which the complex
structure keeps. -/
theorem isComplexFraming_inf_comap (hJT : IsLinearMap ℝ JT)
    (hJT2 : ∀ w ∈ T0, JT (JT w) = -w) {f : Border U T}
    (hf : f.IsComplexFraming D J JT U0 T0 Q0) :
    f.IsComplexFraming D J JT U0 (T0 ⊓ T0.comap (IsLinearMap.mk' JT hJT) : Submodule ℝ T) Q0 := by
  obtain ⟨k, l, ψ, Q, M, rfl, hQ, hψ, hQ0, hadd, hsmul, hsol⟩ := hf
  refine ⟨k, l, ψ, Q, M, rfl, hQ, fun j => ⟨hψ j, ?_⟩, hQ0, hadd, hsmul, fun t ht => hsol t ht.1⟩
  show JT ((Border.ofComplex JT k l ψ Q M).ψ j) ∈ T0
  obtain ⟨⟨c, b⟩, rfl⟩ := finProdFinEquiv.surjective j
  have hd : ∀ b : Fin 2, (finProdFinEquiv (c, b)).divNat = c := fun b =>
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (c, b))
  have h0 : ψ c ∈ T0 := by simpa [Border.ofComplex, Border.ψ, hd] using hψ (finProdFinEquiv (c, 0))
  have h1 : JT (ψ c) ∈ T0 := by simpa [Border.ofComplex, Border.ψ, hd] using hψ (finProdFinEquiv (c, 1))
  fin_cases b
  · simpa [Border.ofComplex, Border.ψ, hd] using h1
  · simpa [Border.ofComplex, Border.ψ, hd, hJT2 _ h0] using h0

/-- Two complex framings of a complex linear map give one orientation. -/
theorem relSign_eq_one_of_complex (hD : IsLinearMap ℝ fun u : U0 => D u)
    (hJ : ∀ u ∈ U0, J u ∈ U0) (hcomm : ∀ u ∈ U0, D (J u) = JT (D u))
    (hJT : IsLinearMap ℝ JT) (hJT2 : ∀ w ∈ T0, JT (JT w) = -w) {f g : Border U T}
    (hf : f.IsComplexFraming D J JT U0 T0 Q0) (hg : g.IsComplexFraming D J JT U0 T0 Q0) :
    relSign D U0 T0 Q0 f g = 1 := by
  set T0' : Submodule ℝ T := T0 ⊓ T0.comap (IsLinearMap.mk' JT hJT) with hT0'
  have h := FarTopology.InstantonClosed.relSign_eq_one_of_isComplexFraming (T0 := T0') hD hJ hcomm
    hJT (fun w hw => ⟨hw.2, by
      show JT (JT w) ∈ T0
      rw [hJT2 w hw.1]
      exact T0.neg_mem hw.1⟩) (fun w hw => hJT2 w hw.1)
    (isComplexFraming_inf_comap hJT hJT2 hf) (isComplexFraming_inf_comap hJT hJT2 hg)
  obtain ⟨-, -, hidx⟩ := isFraming_of_relSign_ne_zero (h.trans_ne one_ne_zero)
  obtain ⟨_, _, _, _, _, _, _, hf⟩ := hf
  obtain ⟨_, _, _, _, _, _, _, hg⟩ := hg
  unfold relSign at h ⊢
  have hf' := isFraming_of_relSign_ne_zero (h.trans_ne one_ne_zero : relSign D U0 T0' Q0 f g ≠ 0)
  rw [if_pos ⟨hf, hg, hidx⟩]
  rwa [if_pos hf'] at h

end GaugeAnalysis.ComplexOrientation

end
