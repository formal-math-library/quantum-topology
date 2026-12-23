import Canon.Lemmas.Links2.Proofs.Subfactor.BasicConstruction
import Canon.Lemmas.Links2.Proofs.Subfactor.FiniteVonNeumann
import Canon.Lemmas.Links2.VonNeumann.FiniteOfTrace
import Canon.Other.Proofs.Lemmas.Subfactor.RightFrame

/-!
# The trace of the basic construction

A right frame of a subfactor `N` of `M` makes the basic construction of the proofs a finite von
Neumann algebra. Its trace is an official trace of this von Neumann algebra on `L²(M)`, and there is
no other.

## Main results

* `Published2.Links.Subfactor.isTrace_state`: the functional of a right frame is an official trace.
* `Published2.Links.Subfactor.finiteEquiv_rightFrame`: the finite von Neumann algebras agree.
* `Published2.Links.Subfactor.trace_conj_eq`: every trace of the official basic construction is that
  of the right frame.
-/

open ContinuousLinearMap Function Set
open scoped InnerProductSpace ComplexOrder

universe u

namespace Published2.Links.Subfactor

open Canon.FiniteVonNeumannAlgebra Canon.Subfactor

attribute [local instance] VonNeumann.cstarAlgebra

/-- A family of vectors with summable squared lengths has the same vector functionals as a sequence
of vectors. -/
theorem exists_seq_tsum_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ι : Type*}
    {v : ι → H} (hv : Summable fun i => ‖v i‖ ^ 2) :
    ∃ ξ : ℕ → H, Summable (fun n => ‖ξ n‖ ^ 2) ∧
      ∀ x : H →L[ℂ] H, ∑' i, ⟪v i, x (v i)⟫_ℂ = ∑' n, ⟪ξ n, x (ξ n)⟫_ℂ := by
  have hc := hv.countable_support
  set S := support fun i => ‖v i‖ ^ 2 with hS
  have := hc.to_subtype
  obtain ⟨g, hg⟩ := exists_injective_nat S
  have h0 : ∀ i ∉ S, v i = 0 := fun i hi => by simpa [hS] using hi
  let ξ : ℕ → H := extend g (fun i : S => v i) 0
  have h1 : ∀ i : S, ξ (g i) = v i := hg.extend_apply _ _
  have h2 : ∀ n ∉ range g, ξ n = 0 := fun n hn => extend_apply' _ _ _ hn
  refine ⟨ξ, ?_, fun x => ?_⟩
  · refine (hg.summable_iff fun n hn => by simp [h2 n hn]).1 ?_
    simp only [comp_def, h1]
    exact hv.subtype S
  · rw [← hg.tsum_eq (support_subset_iff'.2 fun n hn => by simp [h2 n hn])]
    simp only [h1]
    exact (tsum_subtype_eq_of_support_subset (f := fun i => ⟪v i, x (v i)⟫_ℂ)
      (support_subset_iff'.2 fun i hi => by simp [h0 i hi])).symm

variable {M : Type u} [CStarAlgebra M] [Canon.FiniteVonNeumannAlgebra M] [Canon.IIOneFactor M]
  {N : Canon.Subfactor M} (F : N.RightFrame)

/-- The functional that the proofs attach to a right frame is an official trace of the basic
construction. -/
theorem isTrace_state : N.basicConstruction.IsTrace F.state := by
  have hd := F.dim_pos
  set c : ℝ := (√F.dim)⁻¹ with hc
  have hc2 : c * c = F.dim⁻¹ := by rw [hc, ← mul_inv, Real.mul_self_sqrt hd.le]
  obtain ⟨ξ, hξ, hx⟩ := exists_seq_tsum_inner (v := fun i => (c : ℂ) • F.vec i)
    ((F.summable.mul_left (c ^ 2)).congr fun i => by
      rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rfl)
  refine ⟨⟨ξ, hξ, fun T _ => Eq.trans ?_ (hx T)⟩, F.state_one, fun S hS T hT =>
    F.state_mul_comm hS hT, fun T hT h => F.eq_zero_of_state_le_zero hT (le_of_eq h)⟩
  show (F.dim : ℂ)⁻¹ * ∑' i, ⟪F.vec i, T (F.vec i)⟫_ℂ = _
  rw [← tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_ofReal,
    ← Complex.ofReal_mul, hc2, Complex.ofReal_inv]

/-- **The basic construction as a finite von Neumann algebra**: the one that the proofs attach to a
right frame is the official one of its trace. -/
theorem finiteEquiv_rightFrame :
    finiteEquiv N.basicConstruction.toStarSubalgebra F.finiteVonNeumannAlgebra =
      FiniteVonNeumannAlgebra.ofIsTrace (isTrace_state F) :=
  rfl

/-- The basic construction has no other trace: on the isomorphic official basic construction every
official trace has the values of the trace of the right frame. -/
theorem trace_conj_eq {τ : ((traceState M).L2 →L[ℂ] (traceState M).L2) → ℂ}
    (hτ : ((traceState M).basicConstruction N.toStarSubalgebra).IsTrace τ) {T : L2 M →L[ℂ] L2 M}
    (hT : T ∈ N.basicConstruction) :
    τ ((l2Equiv M).conjStarAlgEquiv T) = F.state T := by
  have hmem {T : L2 M →L[ℂ] L2 M} := conj_mem_basicConstruction_iff N (T := T)
  have hf : N.basicConstruction.IsFactorB := fun z hz hz' =>
    N.exists_eq_smul_one_of_central hz fun S hS => VonNeumannAlgebra.mem_commutant_iff.1 hz' S hS
  refine VonNeumannAlgebra.IsTrace.eq_of_isFactor hf (isTrace_state F)
    (τ' := fun T => τ ((l2Equiv M).conjStarAlgEquiv T)) ?_ hT
  obtain ⟨⟨ξ, hξ, hx⟩, h1, h2, h3⟩ := hτ
  refine ⟨⟨fun n => (l2Equiv M).symm (ξ n), by simpa using hξ, fun T hT => ?_⟩, ?_,
    fun S hS T hT => ?_, fun T hT h => ?_⟩
  · refine (hx _ (hmem.2 hT)).trans (tsum_congr fun n => ?_)
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, ← (l2Equiv M).inner_map_map,
      LinearIsometryEquiv.apply_symm_apply]
  · exact (congrArg τ (map_one _)).trans h1
  · beta_reduce
    rw [map_mul, map_mul, h2 _ (hmem.2 hS) _ (hmem.2 hT)]
  · beta_reduce at h
    rw [map_mul, map_star] at h
    exact (map_eq_zero_iff _ (EquivLike.injective _)).1 (h3 _ (hmem.2 hT) h)

end Published2.Links.Subfactor
