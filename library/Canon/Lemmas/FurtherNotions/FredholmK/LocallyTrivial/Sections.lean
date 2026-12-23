import Canon.Lemmas.ComplementaryLemmas.TraceClass.HilbertSchmidt
import Canon.Lemmas.FurtherNotions.FredholmK.LocallyTrivial.Charts
import Mathlib.Topology.PartitionOfUnity

/-!
# Sections of locally trivial bundles

## Main results

* `FurtherNotions.exists_sections`: a locally trivial Hilbert bundle over a paracompact space has a
  Parseval family of continuous sections.
* `FurtherNotions.continuous_of_dense`: isometries of the fibres are continuous if their adjoints carry
  enough vectors to continuous sections.
-/

noncomputable section

open Bundle Topology
open scoped InnerProductSpace

namespace FurtherNotions

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [TopologicalSpace (Total X V)]
  (hc : ∀ x, ∃ U φ, x ∈ U ∧ IsUnitaryChart (X := X) (V := V) U φ)

include hc

/-- Combinations of continuous sections are continuous. -/
lemma continuous_comb_section {a b : ℂ} {s t : X → V}
    (hs : Continuous fun x => (⟨x, s x⟩ : Total X V))
    (ht : Continuous fun x => (⟨x, t x⟩ : Total X V)) :
    Continuous fun x => (⟨x, a • s x + b • t x⟩ : Total X V) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨U, φ, hx, h⟩ := hc x
  refine (h.continuousAt_iff hx).2 ⟨continuousAt_id, ?_⟩
  simp only [map_add, map_smul]
  exact (((h.continuousAt_iff hx).1 hs.continuousAt).2.const_smul a).add
    (((h.continuousAt_iff hx).1 ht.continuousAt).2.const_smul b)

variable [CompleteSpace V]

/-- **A locally trivial Hilbert bundle over a paracompact space has a Parseval family of continuous
sections.** -/
theorem exists_sections [T2Space X] [ParacompactSpace X] :
    ∃ (ι : Type) (s : ι → X → V), (∀ i, Continuous fun x => (⟨x, s i x⟩ : Total X V)) ∧
      ∀ x v, HasSum (fun i => ‖⟪s i x, v⟫_ℂ‖ ^ 2) (‖v‖ ^ 2) := by
  choose U φ hU h using hc
  obtain ⟨ψ, hψ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U (fun x => (h x).isOpen)
    fun x _ => Set.mem_iUnion.2 ⟨x, hU x⟩
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ V
  refine ⟨Σ _ : X, w, fun i x => (√(ψ i.1 x) : ℂ) • (φ i.1 x).symm (b i.2), fun i => ?_,
    fun x v => ?_⟩
  · refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ tsupport (ψ i.1)
    · refine ((h i.1).continuousAt_iff (hψ i.1 hx)).2 ⟨continuousAt_id, ?_⟩
      simp only [map_smul, LinearIsometryEquiv.apply_symm_apply]
      fun_prop
    · have h₀ : ContinuousAt (fun x => (⟨x, 0⟩ : Total X V)) x :=
        ((h x).continuousAt_iff (hU x)).2 ⟨continuousAt_id, by simpa using continuousAt_const⟩
      refine h₀.congr ?_
      filter_upwards [(isClosed_tsupport (ψ i.1)).isOpen_compl.mem_nhds hx] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy]
      simp
  · have h₁ : ((fun i => ψ i x).support).Finite := ψ.locallyFinite.point_finite x
    have h₂ : HasSum (fun i => ψ i x) 1 := (summable_of_hasFiniteSupport h₁).hasSum_iff.2
      ((tsum_eq_finsum h₁).trans (ψ.sum_eq_one (Set.mem_univ x)))
    have h₃ (i : X) : HasSum (fun c : w => ‖⟪(√(ψ i x) : ℂ) • (φ i x).symm (b c), v⟫_ℂ‖ ^ 2)
        (ψ i x * ‖v‖ ^ 2) := by
      have h₄ := (ComplementaryLemmas.TraceClass.hasSum_norm_inner_sq b (φ i x v)).mul_left (ψ i x)
      rw [LinearIsometryEquiv.norm_map] at h₄
      refine h₄.congr_fun fun c => ?_
      rw [inner_smul_left, norm_mul, mul_pow, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        sq_abs, Real.sq_sqrt (ψ.nonneg i x), ← (φ i x).inner_map_map,
        LinearIsometryEquiv.apply_symm_apply]
    have h₄ := h₂.mul_right (‖v‖ ^ 2)
    rw [one_mul] at h₄
    exact h₄.sigma_of_hasSum h₃ ((summable_sigma_of_nonneg fun _ => sq_nonneg _).2
      ⟨fun i => (h₃ i).summable, h₄.summable.congr fun i => (h₃ i).tsum_eq.symm⟩)

/-- Isometries of the fibres are continuous if their adjoints carry vectors that span a dense
subspace to continuous sections. -/
lemma continuous_of_dense {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [CompleteSpace W] {κ : X → V →L[ℂ] W} (hκ : ∀ x v, ‖κ x v‖ = ‖v‖) {s : Set W}
    (hs : Dense (Submodule.span ℂ s : Set W))
    (h : ∀ w ∈ s, Continuous fun x => (⟨x, (κ x).adjoint w⟩ : Total X V)) :
    (Continuous fun p : Total X V => κ p.proj p.snd) ∧
      Continuous fun p : X × W => (⟨p.1, (κ p.1).adjoint p.2⟩ : Total X V) := by
  have h₁ {U : Set X} {φ : X → V ≃ₗᵢ[ℂ] V} (hU : IsUnitaryChart U φ) {x : X} (hx : x ∈ U) :
      StrongAt (fun x => (φ x : V →L[ℂ] V) ∘L (κ x).adjoint) x := by
    refine .of_dense (C := 1) (.of_forall fun x => ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      fun w => ?_) hs fun w hw => ((hU.continuousAt_iff hx).1 (h w hw).continuousAt).2
    refine ((φ x).norm_map _).trans_le (((κ x).adjoint.le_opNorm w).trans ?_)
    gcongr
    rw [LinearIsometryEquiv.norm_map]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [hκ, one_mul]
  constructor <;> refine continuous_iff_continuousAt.2 fun p => ?_
  · obtain ⟨U, φ, hx, hU⟩ := hc p.proj
    have h₂ : StrongAt (fun x => κ x ∘L ((φ x).symm : V →L[ℂ] V)) p.proj := by
      refine .of_adjoint (fun x v => (hκ x _).trans ((φ x).symm.norm_map v)) ?_
      simp only [ContinuousLinearMap.adjoint_comp, LinearIsometryEquiv.adjoint_eq_symm]
      exact h₁ hU hx
    have h₃ := hU.continuousAt_proj hx
    simpa using h₂.apply h₃.1 h₃.2
  · obtain ⟨U, φ, hx, hU⟩ := hc p.1
    exact (hU.continuousAt_iff hx).2 ⟨continuousAt_fst, h₁ hU hx p.2⟩

end FurtherNotions
