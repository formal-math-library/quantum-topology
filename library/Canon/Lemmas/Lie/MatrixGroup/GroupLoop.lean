/-
Loops in a path connected group of complex matrices.
-/
import Canon.Lemmas.Lie.MatrixGroup.OneParameterLoop
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Loops in a matrix group

A path connected group is simply connected when its loops at the identity are null-homotopic, and
conjugation by an element of the group does not change the homotopy class of a one-parameter loop.

## Main results

* `Gauge.simplyConnectedSpace_of_loops_one`
* `Gauge.homotopic_refl_of_hasNullLoop_conj`
-/

open NormedSpace Topology Set
open scoped Matrix.Norms.L2Operator unitInterval

namespace Gauge

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  [PathConnectedSpace G] (hdet : ∀ g ∈ G, g.det = 1) (hadj : ∀ g ∈ G, g.adjugate ∈ G)

include hdet hadj

/-- A path connected group whose loops at the identity are null-homotopic is simply connected. -/
theorem simplyConnectedSpace_of_loops_one
    (h : ∀ γ : Path (1 : G) 1, γ.Homotopic (Path.refl 1)) : SimplyConnectedSpace G := by
  refine simply_connected_iff_loops_nullhomotopic.2 ⟨inferInstance, fun x γ => ?_⟩
  let xi : G := ⟨(x : Matrix n n ℂ).adjugate, hadj _ x.2⟩
  have hxx : x * xi = 1 := Subtype.ext (by
    show (x : Matrix n n ℂ) * (x : Matrix n n ℂ).adjugate = 1
    rw [Matrix.mul_adjugate, hdet _ x.2, one_smul])
  have hxix : xi * x = 1 := Subtype.ext (by
    show (x : Matrix n n ℂ).adjugate * (x : Matrix n n ℂ) = 1
    rw [Matrix.adjugate_mul, hdet _ x.2, one_smul])
  obtain ⟨F⟩ := h ((γ.map (continuous_const.mul continuous_id :
    Continuous fun y : G => xi * y)).cast hxix.symm hxix.symm)
  refine ⟨{ toFun := fun p => x * F p
            continuous_toFun := continuous_const.mul F.continuous
            map_zero_left := fun t => ?_
            map_one_left := fun t => ?_
            prop' := fun s t ht => ?_ }⟩
  · show x * F (0, t) = γ t
    rw [F.apply_zero]
    show x * (xi * γ t) = γ t
    rw [← mul_assoc, hxx, one_mul]
  · show x * F (1, t) = x
    rw [F.apply_one]
    exact mul_one x
  · show x * F (s, t) = γ t
    rcases ht with rfl | rfl
    · rw [Path.Homotopy.source, mul_one, γ.source]
    · rw [Path.Homotopy.target, mul_one, γ.target]

/-- A one-parameter loop is null-homotopic if the loop of a conjugate direction is. -/
theorem homotopic_refl_of_hasNullLoop_conj {g X : Matrix n n ℂ} (hg : g ∈ G)
    (hnull : HasNullLoop G (g * X * g.adjugate)) (δ : Path (1 : G) 1)
    (hδ : ∀ t, (δ t : Matrix n n ℂ) = exp ((t : ℝ) • X)) : δ.Homotopic (Path.refl 1) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  obtain ⟨K, hKc, hK0, hK1, hKe⟩ := hnull
  obtain ⟨η⟩ := PathConnectedSpace.joined (1 : G) ⟨g.adjugate, hadj g hg⟩
  -- conjugate along a path from the identity to the inverse of `g`
  let Hc : I × I → G := fun p => η p.1 * K (0, p.2) *
    ⟨(η p.1 : Matrix n n ℂ).adjugate, hadj _ (η p.1).2⟩
  have hηinv : ∀ s, (η s : Matrix n n ℂ) * (η s : Matrix n n ℂ).adjugate = 1 := fun s => by
    rw [Matrix.mul_adjugate, hdet _ (η s).2, one_smul]
  have hHc : Continuous Hc := by
    refine ((η.continuous.comp continuous_fst).mul
      (hKc.comp (continuous_const.prodMk continuous_snd))).mul (Continuous.subtype_mk ?_ _)
    exact (continuous_subtype_val.comp (η.continuous.comp continuous_fst)).matrix_adjugate
  have hHe : ∀ s, Hc (s, 0) = 1 ∧ Hc (s, 1) = 1 := fun s => by
    constructor <;> refine Subtype.ext ?_ <;> simp [Hc, (hKe 0).1, (hKe 0).2, hηinv]
  have hH1 : ∀ t, Hc (1, t) = δ t := fun t => by
    refine Subtype.ext ?_
    show (η 1 : Matrix n n ℂ) * (K (0, t) : Matrix n n ℂ) * (η 1 : Matrix n n ℂ).adjugate = δ t
    rw [hK0, hδ, η.target]
    have hgg : g * g.adjugate = 1 := by rw [Matrix.mul_adjugate, hdet g hg, one_smul]
    have hgg' : g.adjugate * g = 1 := by rw [Matrix.adjugate_mul, hdet g hg, one_smul]
    let u : (Matrix n n ℂ)ˣ := ⟨g.adjugate, g, hgg', hgg⟩
    have h2 : g.adjugate.adjugate = g := left_inv_eq_right_inv
      (by rw [Matrix.adjugate_mul, hdet _ (hadj g hg), one_smul]) hgg'
    show g.adjugate * exp ((t : ℝ) • (g * X * g.adjugate)) * g.adjugate.adjugate = _
    rw [h2, show g.adjugate * exp ((t : ℝ) • (g * X * g.adjugate)) * g = (u : Matrix n n ℂ) *
      exp ((t : ℝ) • (g * X * g.adjugate)) * ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) from rfl,
      ← exp_units_conj]
    congr 1
    show g.adjugate * ((t : ℝ) • (g * X * g.adjugate)) * g = _
    simp only [mul_smul_comm, smul_mul_assoc, mul_assoc, hgg', mul_one]
    rw [← mul_assoc, hgg', one_mul]
  let δ' : Path (1 : G) 1 :=
    { toFun := fun t => Hc (0, t)
      continuous_toFun := hHc.comp (continuous_const.prodMk continuous_id)
      source' := (hHe 0).1
      target' := (hHe 0).2 }
  have h1 : δ'.Homotopic δ := by
    refine ⟨{ toFun := Hc, continuous_toFun := hHc, map_zero_left := fun _ => rfl,
              map_one_left := hH1, prop' := fun s t ht => ?_ }⟩
    rcases ht with rfl | rfl
    · exact (hHe s).1.trans δ'.source.symm
    · exact (hHe s).2.trans δ'.target.symm
  have h0 : ∀ t, δ' t = K (0, t) := fun t => Subtype.ext (by
    show (η 0 : Matrix n n ℂ) * (K (0, t) : Matrix n n ℂ) * (η 0 : Matrix n n ℂ).adjugate = _
    simp)
  refine h1.symm.trans ⟨{ toFun := K, continuous_toFun := hKc,
                          map_zero_left := fun t => (h0 t).symm, map_one_left := hK1,
                          prop' := fun s t ht => ?_ }⟩
  rcases ht with rfl | rfl
  · exact (hKe s).1.trans δ'.source.symm
  · exact (hKe s).2.trans δ'.target.symm

end Gauge
