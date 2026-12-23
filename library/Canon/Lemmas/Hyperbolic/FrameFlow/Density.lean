import Canon.Lemmas.Hyperbolic.FrameFlow.CompactOperator
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Smooth functions are dense in `L²` of a compact quotient

Periodised bump functions are smooth and separate the points of the quotient, so smooth functions
are uniformly dense among continuous ones; projecting away the constants, the smooth functions of
mean zero are dense in the mean-zero part of `L²`.
-/

noncomputable section

open MeasureTheory Filter Topology Set Matrix
open scoped RealInnerProductSpace Matrix.Norms.Elementwise ContDiff

namespace Hyperbolic.FrameFlow

lemma isClosedEmbedding_coe :
    IsClosedEmbedding (fun g : G => (g : Matrix (Fin 2) (Fin 2) ℂ)) :=
  (isClosed_singleton.preimage
    (continuous_id.matrix_det : Continuous fun A : Matrix (Fin 2) (Fin 2) ℂ => A.det))
    |>.isClosedEmbedding_subtypeVal

lemma continuousOn_nrm : ContinuousOn nrm posDet :=
  isClosedEmbedding_coe.isEmbedding.isInducing.continuousOn_iff.2 contDiffOn_coe_nrm.continuousOn

lemma contDiffOn_coe_nrm_inv :
    ContDiffOn ℝ ∞ (fun A => ((nrm A)⁻¹ : G).1) posDet := by
  have hadj : ContDiff ℝ ∞ fun A : Matrix (Fin 2) (Fin 2) ℂ => A.adjugate := by
    simp only [adjugate_fin_two]
    refine contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  refine (hadj.comp_contDiffOn contDiffOn_coe_nrm).congr fun A _ => ?_
  simp [Function.comp_def, SpecialLinearGroup.coe_inv]

variable {Γ : Subgroup G} [DiscreteTopology Γ]

/-- The periodisation of a smooth compactly supported function of the matrix is smooth. -/
lemma periodise_mem_smoothFunctions {b : Matrix (Fin 2) (Fin 2) ℂ → ℝ} (hb : ContDiff ℝ ∞ b)
    (hs : HasCompactSupport b) :
    periodise Γ (fun g : G => b g) ∈ smoothFunctions (G ⧸ Γ) := by
  intro q
  induction q using QuotientGroup.induction_on with
  | _ h =>
    refine contDiffOn_periodise (σ := fun A => (nrm A)⁻¹) continuousOn_nrm.inv
      (hs.comp_isClosedEmbedding isClosedEmbedding_coe) (fun k => ?_) h
    let R : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
      LinearMap.toContinuousLinearMap (LinearMap.mulRight ℝ (k : Matrix (Fin 2) (Fin 2) ℂ))
    refine ((hb.comp R.contDiff).comp_contDiffOn contDiffOn_coe_nrm_inv).congr fun A _ => ?_
    show b (((nrm A)⁻¹ * k : G) : Matrix (Fin 2) (Fin 2) ℂ) = _
    rw [SpecialLinearGroup.coe_mul]
    rfl

/-- Smooth functions separate the points of the quotient. -/
lemma exists_mem_smoothFunctions_ne {q₁ q₂ : G ⧸ Γ} (hne : q₁ ≠ q₂) :
    ∃ f ∈ smoothFunctions (G ⧸ Γ), Continuous f ∧ f q₁ ≠ f q₂ := by
  obtain ⟨h₁, rfl⟩ := QuotientGroup.mk_surjective q₁
  obtain ⟨h₂, rfl⟩ := QuotientGroup.mk_surjective q₂
  haveI : IsClosed (Γ : Set G) := Subgroup.isClosed_of_discrete
  have hopen : IsOpen {g : G | (g : G ⧸ Γ) ≠ h₂} :=
    (isOpen_compl_singleton (X := G ⧸ Γ)).preimage
      (f := (QuotientGroup.mk : G → G ⧸ Γ)) continuous_quotient_mk'
  obtain ⟨W, hW, hWe⟩ := isClosedEmbedding_coe.isEmbedding.isInducing.isOpen_iff.1 hopen
  have hh₁ : (h₁ : Matrix (Fin 2) (Fin 2) ℂ) ∈ W := by
    have : h₁ ∈ {g : G | (g : G ⧸ Γ) ≠ h₂} := hne
    rwa [← hWe] at this
  obtain ⟨b, hbW, hbs, hbC, hbI, hb1⟩ := exists_contDiff_tsupport_subset (hW.mem_nhds hh₁) (n := ⊤)
  have hΦ : HasCompactSupport fun g : G => b g :=
    hbs.comp_isClosedEmbedding isClosedEmbedding_coe
  refine ⟨periodise Γ (fun g : G => b g), periodise_mem_smoothFunctions hbC hbs,
    continuous_periodise (hbC.continuous.comp continuous_subtype_val) hΦ, ?_⟩
  have h2 : periodise Γ (fun g : G => b g) (h₂ : G ⧸ Γ) = 0 := by
    rw [periodise_eq_sum (s := ∅) fun γ hγ => ?_]
    · simp
    · have : h₂ * γ ∈ {g : G | (g : G ⧸ Γ) ≠ h₂} := by
        rw [← hWe]; exact hbW (subset_tsupport b hγ)
      exact (this (QuotientGroup.mk_mul_of_mem h₂ γ.2)).elim
  rw [h2, periodise_mk]
  refine ne_of_gt (lt_of_lt_of_le (by simp [hb1]) ((summable_periodise hΦ h₁).le_tsum 1
    fun γ _ => (hbI (mem_range_self _)).1))

lemma mul_mem_smoothFunctions {X : Type*} [MulAction G X] {φ ψ : X → ℝ}
    (hφ : φ ∈ smoothFunctions X) (hψ : ψ ∈ smoothFunctions X) : φ * ψ ∈ smoothFunctions X :=
  fun q => (hφ q).mul (hψ q)

variable (Γ) [CompactSpace (G ⧸ Γ)]

/-- The smooth continuous functions. -/
def smoothSubalgebra : Subalgebra ℝ C(G ⧸ Γ, ℝ) where
  carrier := {f | ⇑f ∈ smoothFunctions (G ⧸ Γ)}
  mul_mem' hf hg := mul_mem_smoothFunctions hf hg
  add_mem' hf hg := (smoothFunctions (G ⧸ Γ)).add_mem hf hg
  algebraMap_mem' c := const_mem_smoothFunctions c

variable [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)] (ν : Measure (G ⧸ Γ)) [IsFiniteMeasure ν]
  [SMulInvariantMeasure G (G ⧸ Γ) ν] [ν.IsOpenPosMeasure]

/-- Smooth functions are dense in `L²`. -/
lemma denseRange_smooth : DenseRange fun φ : smoothFunctions (G ⧸ Γ) => contToL2 ν (toContMap φ) := by
  haveI := metrizableSpace_quotient (Γ := Γ)
  have hsep : (smoothSubalgebra Γ).SeparatesPoints := fun q₁ q₂ hne => by
    obtain ⟨f, hf, hc, hfne⟩ := exists_mem_smoothFunctions_ne hne
    exact ⟨f, ⟨⟨f, hc⟩, hf, rfl⟩, hfne⟩
  have h1 : DenseRange (Subtype.val : smoothSubalgebra Γ → C(G ⧸ Γ, ℝ)) := fun f => by
    rw [Subtype.range_val, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨g, hg⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints _ hsep f ε hε
    exact ⟨g, g.2, by rwa [dist_comm, dist_eq_norm]⟩
  have h2 : DenseRange (contToL2 ν : C(G ⧸ Γ, ℝ) →L[ℝ] Lp ℝ 2 ν) :=
    ContinuousMap.toLp_denseRange _ _ _ ENNReal.ofNat_ne_top
  refine (h2.comp h1 (contToL2 ν).continuous).mono ?_
  rintro _ ⟨f, rfl⟩
  exact ⟨⟨⇑(f : C(G ⧸ Γ, ℝ)), f.2⟩, congrArg (contToL2 ν) (ContinuousMap.ext fun _ => rfl)⟩

/-- Smooth functions of mean zero are dense in the mean-zero part of `L²`. -/
theorem dense_range_smoothToL2 :
    Dense (LinearMap.range (smoothToL2 ν) : Set (meanZeroL2 ν)) := by
  have hP : DenseRange (fun φ : smoothFunctions (G ⧸ Γ) =>
      (meanZeroL2 ν).orthogonalProjectionOnto (contToL2 ν (toContMap φ))) :=
    DenseRange.comp ((Function.Surjective.denseRange fun v =>
      ⟨(v : Lp ℝ 2 ν), Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v⟩))
      (denseRange_smooth Γ ν) (meanZeroL2 ν).orthogonalProjectionOnto.continuous
  refine hP.mono ?_
  rintro _ ⟨φ, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, contToL2 ν (toContMap φ) - c • oneL2 ν ∈ meanZeroL2 ν := by
    refine ⟨⟪oneL2 ν, contToL2 ν (toContMap φ)⟫ / ⟪oneL2 ν, oneL2 ν⟫, ?_⟩
    rw [mem_meanZeroL2, inner_sub_right, real_inner_smul_right]
    rcases eq_or_ne ⟪oneL2 ν, oneL2 ν⟫ 0 with h | h
    · simp [inner_self_eq_zero (𝕜 := ℝ) |>.1 h]
    · rw [div_mul_cancel₀ _ h, sub_self]
  let one : smoothFunctions (G ⧸ Γ) := ⟨fun _ => 1, const_mem_smoothFunctions 1⟩
  have he : contToL2 ν (toContMap (φ - c • one)) = contToL2 ν (toContMap φ) - c • oneL2 ν := by
    simp only [map_sub, map_smul]; rfl
  have hm : contToL2 ν (toContMap (φ - c • one)) ∈ meanZeroL2 ν := by rw [he]; exact hc
  refine ⟨⟨φ - c • one, (mem_meanZeroSmooth ν).2 hm⟩, Subtype.ext ?_⟩
  rw [coe_smoothToL2]
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hm fun w hw => ?_).symm
  show ⟪contToL2 ν (toContMap φ) - contToL2 ν (toContMap (φ - c • one)), w⟫ = 0
  rw [he, sub_sub_cancel, real_inner_smul_left, (mem_meanZeroL2 ν).1 hw, mul_zero]

end Hyperbolic.FrameFlow
