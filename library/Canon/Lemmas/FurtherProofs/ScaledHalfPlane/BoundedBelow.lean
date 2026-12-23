/-
Sections of the half plane are bounded by a Fredholm operator and by their values.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Evaluation
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Regularity
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic

/-!
# Fredholm operators and values bound the sections

A Fredholm operator loses a space of finite dimension, and linear functions that do not all vanish
at an element of it see what is lost.  On the half plane with marked points the values of the
sections are such functions.

## Main results

* `ScaledHalfPlane.exists_norm_le_of_forall`: the same for any Fredholm operator.
* `ScaledHalfPlane.exists_norm_le_of_isFredholm`: a section with small values and a small image
  under a Fredholm operator is small.
-/

open MeasureTheory Set
open KnotContact (upperHalf)

noncomputable section

namespace ScaledHalfPlane

/-- A Fredholm operator and linear functions that separate the elements of its kernel bound the
norm. -/
theorem exists_norm_le_of_forall {ι V W Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : V →L[ℝ] W} (hT : T.IsFredholm) (e : ι → V →L[ℝ] Y)
    (h : ∀ x, T x = 0 → (∀ i, e i x = 0) → x = 0) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (x : V) (b : ℝ), 0 ≤ b → (∀ i, ‖e i x‖ ≤ b) → ‖x‖ ≤ c * (‖T x‖ + b) := by
  obtain ⟨pkg⟩ := hT.nonempty_fredholmPackage
  have := hT.finite_ker
  let f (i : ι) : Submodule ℝ T.ker := (e i).ker.comap T.ker.subtype
  obtain ⟨s, hs⟩ := Finset.exists_inf_le f
  let A : T.ker →ₗ[ℝ] s → Y := .pi fun i => (e i).toLinearMap.comp T.ker.subtype
  have hA : A.ker = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun k hk => Subtype.ext (h k k.2 fun i => ?_)
    refine hs i ?_
    rw [Submodule.mem_finsetInf]
    exact fun j hj => congrFun (show A k = 0 from hk) ⟨j, hj⟩
  obtain ⟨K, -, hK⟩ := A.exists_antilipschitzWith hA
  set P : V →L[ℝ] V := pkg.decDom.X₁.subtypeL ∘L pkg.decDom.proj
  set D : ℝ := ‖(pkg.equiv.symm : pkg.decCodom.X₁ →L[ℝ] pkg.decDom.X₁)‖
  have hT (x : V) : T x = pkg.equiv (pkg.decDom.proj x) := congrArg (· x) pkg.eq_equiv
  have hP (x : V) : ‖P x‖ ≤ D * ‖T x‖ := by
    have h1 := (pkg.equiv.symm : pkg.decCodom.X₁ →L[ℝ] pkg.decDom.X₁).le_opNorm
      (pkg.equiv (pkg.decDom.proj x))
    rw [ContinuousLinearEquiv.coe_coe, pkg.equiv.symm_apply_apply] at h1
    rw [hT]
    exact h1
  have hk (x : V) : x - P x ∈ T.ker := by
    have h1 : pkg.decDom.proj (P x) = pkg.decDom.proj x :=
      Submodule.projectionOntoL_apply_left pkg.decDom.isTopCompl (pkg.decDom.proj x)
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hT, hT (P x), h1, sub_self]
  set E : ℝ := ∑ i ∈ s, ‖e i‖
  refine ⟨D + K * (1 + E * D), by positivity, fun x b hb hx => ?_⟩
  have h1 : ‖x - P x‖ ≤ K * (b + E * ‖P x‖) := by
    refine (hK.le_mul_norm (map_zero A) ⟨x - P x, hk x⟩).trans (mul_le_mul_of_nonneg_left ?_ K.2)
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    have h2 : A ⟨x - P x, hk x⟩ i = e i x - e i (P x) := map_sub (e i) _ _
    rw [h2]
    refine (norm_sub_le _ _).trans (add_le_add (hx i) (((e i).le_opNorm _).trans ?_))
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i => ‖e i‖)
      (fun i _ => norm_nonneg _) i.2) (norm_nonneg _)
  have h2 := norm_le_norm_sub_add x (P x)
  have h3 := hP x
  have h4 : (K : ℝ) * (b + E * ‖P x‖) ≤ K * (b + E * (D * ‖T x‖)) := by gcongr
  have h5 : 0 ≤ D * b + K * ‖T x‖ + K * (E * D * b) := by positivity
  linarith

variable {d : ℕ} {X : Finset ℂ} {C : ℝ} {w : ℂ → ℝ} {F : ℝ → Submodule ℝ (Fin d → ℂ)}

/-- **Sections with small values** and a small image under a Fredholm operator are small. -/
theorem exists_norm_le_of_isFredholm (hX : IsMarking X) (hw : IsWeight X C w) {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {T : sections X w F →L[ℝ] W} (hT : T.IsFredholm) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (ξ : sections X w F) (v : ℂ → Fin d → ℂ) (b : ℝ),
      ContinuousOn v (upperHalf \ X) → (fun z => (ξ.1 z).1) =ᵐ[area X w] v → 0 ≤ b →
        (∀ z ∈ upperHalf \ X, ‖v z‖ ≤ b) → ‖ξ‖ ≤ c * (‖T ξ‖ + b) := by
  obtain ⟨_, -, hev⟩ := exists_evaluation d X.card C
  choose e _ he using fun z : ↥(upperHalf \ X) => hev X w hX le_rfl hw F z z.2
  obtain ⟨c, hc, h⟩ := exists_norm_le_of_forall hT e fun ξ _ hξ => by
    obtain ⟨_, -, hrep⟩ := exists_representative d X.card C
    obtain ⟨v, hv, -, hvξ, -⟩ := hrep X w hX le_rfl hw F ξ
    have h0 : (fun z => (ξ.1 z).1) =ᵐ[area X w] (0 : ℂ → Fin d → ℂ) := by
      filter_upwards [hvξ, ae_mem_area X w] with z hz hzX
      rw [hz, ← he ⟨z, hzX⟩ ξ v hv hvξ, hξ]
      rfl
    have h1 := ae_eq_jet hX hw h0 fun z _ => contDiffAt_const
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [h1, Lp.coeFn_zero ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) 4 (area X w)]
      with z hz hz'
    rw [hz, Submodule.coe_zero, hz']
    simp [jet]
  refine ⟨c, hc, fun ξ v b hv hvξ hb hvb => h ξ b hb fun z => ?_⟩
  rw [he z ξ v hv hvξ]
  exact hvb z z.2

end ScaledHalfPlane

end
