/-
Smooth families of finite dimensional spaces of functions have finitely many smooth generators
over a compact set of parameters.
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Complex.Basic

/-!
# Smooth generators of a family of function spaces

A family `W z` of finite dimensional spaces of functions on a set `X`, with smooth frames near
every parameter, is generated over a compact set of parameters by finitely many smooth families,
with coefficients that are smooth combinations of the values at finitely many points.
-/

open Set Topology Module
open scoped ContDiff Manifold

namespace FurtherTheory.Faithful

variable {X : Type*}

/-- Linearly independent functions have an invertible matrix of values at some points. -/
theorem exists_isUnit_values {N : ℕ} {e : Fin N → X → ℂ} (he : LinearIndependent ℂ e) :
    ∃ x : Fin N → X, IsUnit (Matrix.of fun i j => e i (x j)) := by
  let v : X → Fin N → ℂ := fun x i => e i x
  have hspan : Submodule.span ℂ (range v) = ⊤ := by
    by_contra h
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    refine hf0 (LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_)
    have h0 : ∑ i, f (fun j => if i = j then 1 else 0) • e i = 0 := by
      funext x
      have hx : f (v x) = 0 := hf (Submodule.subset_span ⟨x, rfl⟩)
      rw [LinearMap.pi_apply_eq_sum_univ f (v x)] at hx
      simpa [v, mul_comm] using hx
    have h1 := Fintype.linearIndependent_iff.1 he _ h0 i
    rw [LinearMap.comp_apply, LinearMap.zero_comp, LinearMap.zero_apply, ← h1]
    congr 1
    funext j
    simp [Pi.single_apply, eq_comm]
  obtain ⟨f, hf, -, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (range v)
  have hN : finrank ℂ (Submodule.span ℂ (range v)) = N := by
    rw [hspan, finrank_top, finrank_fin_fun]
  choose x hx using fun j : Fin N => hf (Fin.cast hN.symm j)
  refine ⟨x, Matrix.linearIndependent_cols_iff_isUnit.1 ?_⟩
  have : (Matrix.of fun i j => e i (x j)).col = f ∘ Fin.cast hN.symm := by
    funext j i
    exact congrFun (hx j) i
  rw [this]
  exact hli.comp _ (Fin.cast_injective _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Near a parameter with a smooth frame the coefficients in the frame are smooth combinations of
the values at finitely many points. -/
theorem exists_coefficients {W : E → Submodule ℂ (X → ℂ)} {z₀ : E} {N : ℕ}
    {e : Fin N → E → X → ℂ} (hs : ∀ i x, ContDiff ℝ ∞ fun z => e i z x)
    (hb : ∀ᶠ z in 𝓝 z₀, LinearIndependent ℂ (fun i => e i z) ∧
      W z ≤ Submodule.span ℂ (range fun i => e i z)) :
    ∃ (U : Set E) (x : Fin N → X) (m : Fin N → Fin N → E → ℂ), IsOpen U ∧ z₀ ∈ U ∧
      (∀ i j, ContDiffOn ℝ ∞ (m i j) U) ∧
      ∀ z ∈ U, ∀ s ∈ W z, s = ∑ i, (∑ j, m i j z * s (x j)) • e i z := by
  obtain ⟨x, hx⟩ := exists_isUnit_values hb.self_of_nhds.1
  let A : E → Matrix (Fin N) (Fin N) ℂ := fun z => Matrix.of fun i j => e i z (x j)
  have hA : ∀ i j, ContDiff ℝ ∞ fun z => A z i j := fun i j => hs i (x j)
  have hdet : ContDiff ℝ ∞ fun z => (A z).det := by
    simp only [Matrix.det_apply']
    exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hA _ _)
  have hadj : ∀ i j, ContDiff ℝ ∞ fun z => (A z).adjugate i j := fun i j => by
    simp only [Matrix.adjugate_apply, Matrix.det_apply', Matrix.updateRow_apply]
    refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun l _ => ?_)
    split_ifs
    · exact contDiff_const
    · exact hA _ _
  have hopen : IsOpen {z | (A z).det ≠ 0} := isOpen_compl_singleton.preimage hdet.continuous
  obtain ⟨V, hV, hVo, hV0⟩ := mem_nhds_iff.1 hb
  refine ⟨V ∩ {z | (A z).det ≠ 0}, x, fun i j z => ((A z).det)⁻¹ * (A z).adjugate j i,
    hVo.inter hopen, ⟨hV0, (Matrix.isUnit_iff_isUnit_det _ |>.1 hx).ne_zero⟩, fun i j => ?_,
    fun z hz s hsz => ?_⟩
  · exact (hdet.contDiffOn.inv fun z hz => hz.2).mul (hadj j i).contDiffOn
  · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 ((hV hz.1).2 hsz)
    have hcoef : ∀ i, ∑ j, ((A z).det)⁻¹ * (A z).adjugate j i * s (x j) = c i := by
      intro i
      have hval : (fun j => s (x j)) = Matrix.vecMul c (A z) := by
        funext j
        rw [← hc]
        simp [Matrix.vecMul, dotProduct, A]
      have hinv : Matrix.vecMul (fun j => s (x j)) (A z)⁻¹ = c := by
        rw [hval, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hz.2),
          Matrix.vecMul_one]
      rw [← hinv]
      simp only [Matrix.vecMul, dotProduct, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply,
        smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [hcoef]
    exact hc.symm

/-- **Smooth generators.**  A family of finite dimensional function spaces with smooth frames near
every parameter is generated, over a compact set of parameters, by finitely many smooth families,
with coefficients that are smooth combinations of the values at finitely many points. -/
theorem exists_generators {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {W : E → Submodule ℂ (X → ℂ)} {Sm : (E → X → ℂ) → Prop}
    (hSm : ∀ S, Sm S → ∀ x, ContDiff ℝ ∞ fun z => S z x)
    (hW : ∀ z₀, ∃ (N : ℕ) (e : Fin N → E → X → ℂ), (∀ i, Sm (e i)) ∧ (∀ i z, e i z ∈ W z) ∧
      ∀ᶠ z in 𝓝 z₀, LinearIndependent ℂ (fun i => e i z) ∧
        W z ≤ Submodule.span ℂ (range fun i => e i z))
    {K : Set E} (hK : IsCompact K) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → E → X → ℂ) (x : ι → X) (m : ι → ι → E → ℂ),
      (∀ i, Sm (f i)) ∧ (∀ i z, f i z ∈ W z) ∧ (∀ i j, ContDiff ℝ ∞ (m i j)) ∧
      ∀ z ∈ K, ∀ s ∈ W z, s = ∑ i, (∑ j, m i j z * s (x j)) • f i z := by
  classical
  choose N e he heW hb using hW
  choose U x m hU hzU hm hs using fun z₀ =>
    exists_coefficients (W := W) (z₀ := z₀) (fun i => hSm _ (he z₀ i)) (hb z₀)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU fun z _ => mem_iUnion.2 ⟨z, hzU z⟩
  obtain ⟨φ, hφ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) hK.isClosed
    (fun z : t => U z) (fun z => hU z) (by simpa [iUnion_subtype] using ht)
  refine ⟨Σ z : t, Fin (N z), inferInstance, fun i => e i.1 i.2, fun i => x i.1 i.2,
    fun i j z => if h : j.1 = i.1 then φ i.1 z • m i.1 i.2 (h ▸ j.2) z else 0,
    fun i => he _ _, fun i z => heW _ _ _, fun ⟨a, i⟩ ⟨b, j⟩ => ?_, fun z hz s hsz => ?_⟩
  · by_cases h : b = a
    · subst h
      simp only [dite_true]
      exact contMDiff_iff_contDiff.1 (φ.contMDiff_smul fun y hy => contMDiffAt_iff_contDiffAt.2
        ((hm b i j).contDiffAt ((hU b).mem_nhds (hφ b hy))))
    · simp only [h, dite_false]
      exact contDiff_const
  · have h1 : ∑ a : t, φ a z = 1 := by rw [← finsum_eq_sum_of_fintype, φ.sum_eq_one hz]
    have h2 : ∀ a : t, φ a z • s =
        ∑ i, (∑ j, φ a z • m a i j z * s (x a j)) • e a i z := fun a => by
      by_cases ha : φ a z = 0
      · simp [ha]
      · conv_lhs => rw [hs a z (hφ a (subset_tsupport _ ha)) s hsz, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← smul_assoc, Finset.smul_sum]
        simp only [smul_mul_assoc]
    calc s = ∑ a : t, φ a z • s := by rw [← Finset.sum_smul, h1, one_smul]
      _ = _ := by
        simp only [h2, Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
        congr 1
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hb
          exact Finset.sum_eq_zero fun j _ => by simp [hb]
        · simp

end FurtherTheory.Faithful
