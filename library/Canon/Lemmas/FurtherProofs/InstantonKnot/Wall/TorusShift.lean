/-
Translations of the flat torus and of the line bundle over it.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.Torus

/-!
# Translations of the line bundle over the torus

A translation of the flat torus carries the line bundle of constant curvature to its product with a
flat one.  In the plane it is a translation followed by the product with an exponential function.

## Main definition

* `FurtherProofs.InstantonKnot.shiftPhase`: the rotations of the fibres.

## Main results

* `FurtherProofs.InstantonKnot.eventually_shiftPhase`: the rotations in the gauges.
* `FurtherProofs.InstantonKnot.shiftPhase_mul`: sums of translations.
* `FurtherProofs.InstantonKnot.shiftPhase_add_single`: periods.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Real

noncomputable section

namespace FurtherProofs.InstantonKnot

open FlatTorus

/-- **The rotation of the fibres** over the translation by `τ`, from the point `q + τ` to `q`. -/
def shiftPhase (τ : EuclideanSpace ℝ (Fin 2)) (q : FlatTorus 2) : Circle :=
  Circle.exp (2 * π * (torusCoord 0 0 q *
    (torusCoord 0 1 (q + proj τ) - torusCoord 0 1 q - τ 1) + τ 0 * torusCoord 0 1 (q + proj τ)))

/-- The exponential of integral multiples of the period. -/
private theorem exp_eq_of_eq_add {a b : ℝ} (m : ℤ) (h : a = b + m * (2 * π)) :
    Circle.exp a = Circle.exp b := by
  rw [h, Circle.exp_add, mul_comm (m : ℝ), mul_comm, ← zsmul_eq_mul']
  simp

/-- **The rotations in the gauges** are exponential functions. -/
theorem eventually_shiftPhase {k l : squareTorus.Index} {τ x : EuclideanSpace ℝ (Fin 2)}
    (hl : proj x ∈ squareTorus.source l) (hk : proj x + proj τ ∈ squareTorus.source k) :
    ∃ m n : ℤ, torusCoord l 0 (proj x) = x 0 + m ∧
      torusCoord k 0 (proj x + proj τ) = x 0 + τ 0 + n ∧
      ∀ᶠ z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) in 𝓝 (τ, x),
        shiftPhase z.1 (proj z.2) * squareLine.phase l (proj z.2) /
          squareLine.phase k (proj z.2 + proj z.1) =
            Circle.exp (2 * π * (m * z.2 1 - n * (z.2 1 + z.1 1) - z.1 1 * z.2 0)) := by
  rw [← proj_add] at hk ⊢
  obtain ⟨m, hm⟩ := eventually_torusCoord_proj hl 0
  obtain ⟨n, hn⟩ := eventually_torusCoord_proj hk 0
  refine ⟨m, n, hm.self_of_nhds, hn.self_of_nhds, ?_⟩
  have h1 : Filter.Tendsto (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
      z.2 + z.1) (𝓝 (τ, x)) (𝓝 (x + τ)) :=
    (continuous_snd.add continuous_fst).continuousAt
  filter_upwards [continuousAt_snd.eventually hm, h1.eventually hn] with ⟨σ, y⟩ hy hσ
  obtain ⟨a, ha⟩ := exists_torusCoord_proj 0 1 y
  obtain ⟨b, hb⟩ := exists_torusCoord_proj 0 1 (y + σ)
  obtain ⟨c, hc⟩ := exists_torusCoord_proj 0 0 y
  have h2 : (y + σ) 1 = y 1 + σ 1 := rfl
  have h3 : (y + σ) 0 = y 0 + σ 0 := rfl
  have h4 (k : squareTorus.Index) (q : FlatTorus 2) : squareLine.phase k q =
      Circle.exp (2 * π * torusCoord k 0 q * torusCoord 0 1 q) := phase_squareLine k q
  simp only at hy hσ ⊢
  rw [h4, h4, shiftPhase, ← proj_add, ← Circle.exp_add, ← Circle.exp_sub, ha, hb, hc, hy, hσ, h2,
    h3]
  refine exp_eq_of_eq_add (c * (b - a) + m * a - n * b) ?_
  push_cast
  ring

/-- **Two translations** give their sum, up to a constant rotation. -/
theorem shiftPhase_mul (σ τ : EuclideanSpace ℝ (Fin 2)) (q : FlatTorus 2) :
    shiftPhase σ q * shiftPhase τ (q + proj σ) =
      Circle.exp (-(2 * π * (σ 0 * τ 1))) * shiftPhase (σ + τ) q := by
  obtain ⟨y, rfl⟩ := proj_surjective q
  obtain ⟨a, ha⟩ := exists_torusCoord_proj 0 1 y
  obtain ⟨b, hb⟩ := exists_torusCoord_proj 0 1 (y + σ)
  obtain ⟨c, hc⟩ := exists_torusCoord_proj 0 1 (y + σ + τ)
  obtain ⟨d, hd⟩ := exists_torusCoord_proj 0 0 y
  obtain ⟨e, he⟩ := exists_torusCoord_proj 0 0 (y + σ)
  rw [shiftPhase, shiftPhase, shiftPhase, ← Circle.exp_add, ← Circle.exp_add]
  simp only [← proj_add, ← add_assoc, ha, hb, hc, hd, he, PiLp.add_apply]
  refine exp_eq_of_eq_add ((c - b) * (e - d)) ?_
  push_cast
  ring

/-- The rotation over the trivial translation. -/
theorem shiftPhase_zero (q : FlatTorus 2) : shiftPhase 0 q = 1 := by
  simp [shiftPhase, proj_zero]

/-- The characters of the torus. -/
theorem toCircle_proj (i : Fin 2) (y : EuclideanSpace ℝ (Fin 2)) :
    AddCircle.toCircle (T := (1 : ℝ)) (proj y i) = Circle.exp (2 * π * y i) := by
  rw [proj, AddCircle.toCircle_apply_mk, div_one]

/-- **The rotations have periods** up to the squares of characters. -/
theorem shiftPhase_add_single (τ : EuclideanSpace ℝ (Fin 2)) (q : FlatTorus 2) :
    shiftPhase (τ + EuclideanSpace.single 0 2) q =
      AddCircle.toCircle (T := (1 : ℝ)) ((q + proj τ) 1) ^ 2 * shiftPhase τ q ∧
    shiftPhase (τ + EuclideanSpace.single 1 2) q =
      (AddCircle.toCircle (T := (1 : ℝ)) (q 0))⁻¹ ^ 2 * shiftPhase τ q := by
  obtain ⟨y, rfl⟩ := proj_surjective q
  have h2 (i : Fin 2) : proj (τ + EuclideanSpace.single i (2 : ℝ)) = proj τ :=
    proj_eq_proj_iff.2 fun j => ⟨if j = i then -2 else 0, by by_cases h : j = i <;> simp [h]⟩
  obtain ⟨a, ha⟩ := exists_torusCoord_proj 0 1 y
  obtain ⟨b, hb⟩ := exists_torusCoord_proj 0 1 (y + τ)
  obtain ⟨d, hd⟩ := exists_torusCoord_proj 0 0 y
  rw [shiftPhase, shiftPhase, shiftPhase, h2, h2, ← proj_add, toCircle_proj, toCircle_proj,
    ← Circle.exp_neg, pow_two, pow_two, ← Circle.exp_add, ← Circle.exp_add, ← Circle.exp_add,
    ← Circle.exp_add]
  simp only [ha, hb, hd]
  refine ⟨exp_eq_of_eq_add (2 * b) ?_, exp_eq_of_eq_add (-(2 * d)) ?_⟩
  · simp
    ring
  · simp
    ring

variable {k l : squareTorus.Index} {τ : EuclideanSpace ℝ (Fin 2)} {q : FlatTorus 2}

/-- The exponential function in the plane. -/
private def wave (m n : ℤ) (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Complex.exp ((2 * π * (m * z.2 1 - n * (z.2 1 + z.1 1) - z.1 1 * z.2 0) : ℝ) * Complex.I)

private theorem contDiff_wave (m n : ℤ) : ContDiff ℝ ∞ (wave m n) := by
  have h : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
      2 * π * (m * z.2 1 - n * (z.2 1 + z.1 1) - z.1 1 * z.2 0) := by fun_prop
  exact ((Complex.ofRealCLM.contDiff.comp h).mul contDiff_const).cexp

/-- **The rotations are smooth** in the gauges. -/
theorem contMDiffAt_shiftPhase (hl : q ∈ squareTorus.source l)
    (hk : q + proj τ ∈ squareTorus.source k) :
    ContMDiffAt (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
      (fun z : EuclideanSpace ℝ (Fin 2) × FlatTorus 2 =>
        ((shiftPhase z.1 z.2 * squareLine.phase l z.2 / squareLine.phase k (z.2 + proj z.1) :
          Circle) : ℂ)) (τ, q) := by
  set x := extChartAt (𝓡 2) q q
  have hx : proj x = q := proj_extChartAt q (mem_extChartAt_source q)
  obtain ⟨m, n, -, -, h⟩ := eventually_shiftPhase (k := k) (l := l) (τ := τ) (x := x)
    (by rw [hx]; exact hl) (by rw [hx]; exact hk)
  have h1 : ContMDiffAt (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ∞
      (fun z : EuclideanSpace ℝ (Fin 2) × FlatTorus 2 => (z.1, extChartAt (𝓡 2) q z.2)) (τ, q) :=
    contMDiffAt_fst.prodMk_space ((contMDiffAt_extChartAt (I := 𝓡 2) (x := q) (n := ∞)).comp (τ, q)
      contMDiffAt_snd)
  have h2 : ContMDiffAt (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
      (fun z : EuclideanSpace ℝ (Fin 2) × FlatTorus 2 => wave m n (z.1, extChartAt (𝓡 2) q z.2))
        (τ, q) := (contDiff_wave m n).contMDiff.contMDiffAt.comp (τ, q) h1
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [h1.continuousAt.eventually h,
    continuousAt_snd.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓡 2) q)] with z hz hz'
  rw [proj_extChartAt q hz'] at hz
  exact congrArg _ hz

/-- **The derivatives of the rotations.**  The connection of the line bundle is changed by a
constant form. -/
theorem frameDeriv_shiftPhase (hl : q ∈ squareTorus.source l)
    (hk : q + proj τ ∈ squareTorus.source k) (i : Fin 2) :
    frameDeriv squareTorus.frame i (fun p => ((shiftPhase τ p * squareLine.phase l p /
      squareLine.phase k (p + proj τ) : Circle) : ℂ)) q =
        ((squareLine.rate k i (q + proj τ) - squareLine.rate l i q -
          2 * (√π * ![τ 1, -τ 0] i) : ℝ) : ℂ) * Complex.I *
            ((shiftPhase τ q * squareLine.phase l q / squareLine.phase k (q + proj τ) :
              Circle) : ℂ) := by
  obtain ⟨x, rfl⟩ := proj_surjective q
  obtain ⟨m, n, hm, hn, h⟩ := eventually_shiftPhase hl hk
  have h1 := (Continuous.prodMk_right τ).continuousAt.eventually h
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (2 * π * (m - n)) • EuclideanSpace.proj 1 - (2 * π * τ 1) • EuclideanSpace.proj 0
  have h2 : HasFDerivAt (fun y => wave m n (τ, y)) (wave m n (τ, x) • L.smulRight Complex.I) x := by
    refine HasFDerivAt.cexp ?_
    refine ((L.smulRight Complex.I).hasFDerivAt.add_const
      ((-(2 * π * n * τ 1) : ℝ) * Complex.I)).congr_of_eventuallyEq (.of_forall fun y => ?_)
    simp [L]
    ring
  refine (frameDeriv_squareTorus i _ x).trans ?_
  have h3 : (fun p => ((shiftPhase τ p * squareLine.phase l p /
      squareLine.phase k (p + proj τ) : Circle) : ℂ)) ∘ proj =ᶠ[𝓝 x] fun y => wave m n (τ, y) :=
    h1.mono fun y hy => congrArg _ hy
  have h4 := h3.self_of_nhds
  rw [h3.fderiv_eq, h2.fderiv]
  rw [Function.comp_apply] at h4
  rw [h4]
  have h5 (k : squareTorus.Index) (i : Fin 2) (q : FlatTorus 2) : squareLine.rate k i q =
    if i = 1 then -(2 * √π) * torusCoord k 0 q else 0 := rate_squareLine k i q
  rw [h5, h5, hm, hn]
  have h6 : (√π)⁻¹ * π = √π := by rw [inv_mul_eq_div, div_sqrt]
  have h7 : (√π : ℂ)⁻¹ * π = √π := by exact_mod_cast congrArg Complex.ofReal h6
  fin_cases i
  · simp [L]
    linear_combination (2 * τ 1 * Complex.I * wave m n (τ, x)) * h7
  · simp [L]
    linear_combination (2 * (m - n) * Complex.I * wave m n (τ, x)) * h7

end FurtherProofs.InstantonKnot
