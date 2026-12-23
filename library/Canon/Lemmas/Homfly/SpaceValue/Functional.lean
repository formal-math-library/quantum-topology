/-
The value of bands as a linear form on the framed skein of three-space.
-/
import Canon.Lemmas.Homfly.SpaceValue.Triple

/-!
# The value on the framed skein of three-space

With `a = v⁻¹` and `z δ = v⁻¹ - v` the value of bands satisfies the three relations of the framed
skein of three-space, so it is a linear form on it.  The empty link has the value `1`.

## Main definitions

* `Homfly.spaceValue v hz hδ`: the linear form.

## Main results

* `Homfly.spaceValue_mk`, `Homfly.spaceValue_empty`: its values.
-/

noncomputable section

namespace Homfly

open Set Function Filter Skein
open Knot.BallCurve (vec)
open scoped ContDiff Manifold Topology Real

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {R : Type*} [CommRing R] (v : Rˣ) {z δ : R} (hz : IsUnit z)

namespace SpaceValue

/-- A split flat circle multiplies the value by `δ`. -/
theorem value_circle (hδ : z * δ = (↑v⁻¹ : R) - v) {n : ℕ} {b : Fin n → ℝ × ℝ → R3}
    {φ : R3 → R3} (hb : IsBandFamily 𝓘(ℝ, R3) b)
    (hb' : IsBandFamily 𝓘(ℝ, R3) (Fin.append b (circleBand φ)))
    (hφ : IsOrientedBall (Manifold.Orientation.euclidean 3) φ)
    (hd : Disjoint (φ '' standardBall) (bandSet b)) :
    value v hz _ hb' = δ * value v hz b hb := by
  obtain ⟨J, hJ, hJφ, -⟩ := exists_slide_chart hφ
  have hbJ := isBandFamily_slide hb hJ
  have hbJ' := isBandFamily_slide hb' hJ
  have hout : ∀ i t, core (fun i p => J (b i p)) i t ∉ standardBall := fun i t h => by
    refine hd.le_bot ⟨⟨J (b i (t, 0)), h, ?_⟩, i, t, 0, by simp, rfl⟩
    exact hJ.2.1 (hJφ _ h)
  have hflat : ∀ s : ℝ, ∀ a ∈ Icc (-1 : ℝ) 1,
      J (Fin.append b (circleBand φ) (Fin.last n) (s, a)) =
        (3 / 2 : ℝ) • Writhe.circleCurve s + a • ((1 / 2 : ℝ) • Writhe.circleCurve s) := by
    intro s a ha
    rw [show (Fin.last n : Fin (n + 1)) = Fin.natAdd n (0 : Fin 1) from rfl, Fin.append_right,
      circleBand, hJφ _ fun k => ?_]
    · ext k
      fin_cases k <;> simp [flatRing, Writhe.circleCurve_eq] <;> ring
    · have h0 : 0 ≤ 3 / 2 + a / 2 ∧ 3 / 2 + a / 2 ≤ 3 := ⟨by linarith [ha.1], by linarith [ha.2]⟩
      fin_cases k <;>
        simp only [flatRing, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          PiLp.toLp_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, abs_zero,
          abs_mul, abs_of_nonneg h0.1]
      · nlinarith [Real.abs_cos_le_one (2 * π * s), abs_nonneg (Real.cos (2 * π * s))]
      · nlinarith [Real.abs_sin_le_one (2 * π * s), abs_nonneg (Real.sin (2 * π * s))]
      · norm_num
  have hlast : ∀ t, core (fun i p => J (Fin.append b (circleBand φ) i p)) (Fin.last n) t =
        (3 / 2 : ℝ) • Writhe.circleCurve t ∧
      side (fun i p => J (Fin.append b (circleBand φ) i p)) (Fin.last n) t =
        (1 / 2 : ℝ) • Writhe.circleCurve t := fun t => by
    refine ⟨?_, side_eq_of_affine hbJ' (hflat t)⟩
    simpa [core] using hflat t 0 ⟨by norm_num, zero_le_one⟩
  have hkey := mul_value_snoc v hz hbJ hout hbJ'
    (fun i t => by
      have e : (fun p => J (Fin.append b (circleBand φ) i.castSucc p)) = fun p => J (b i p) := by
        funext p
        rw [show i.castSucc = Fin.castAdd 1 i from rfl, Fin.append_left]
      exact ⟨congrArg J (congrFun (Fin.append_left b (circleBand φ) i) (t, 0)),
        by rw [side, side, e]⟩)
    (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) hlast
  rw [value_slide v hz hb hJ, value_slide v hz hb' hJ, ← hδ, mul_assoc] at hkey
  exact hz.mul_left_cancel hkey

/-- The value on isotopy classes. -/
def classValue : OrientedLinkClass 𝓘(ℝ, R3) R3 → R :=
  Quotient.lift (fun L => value v hz L.2.1 L.2.2) fun _ _ h => value_eq_of_isotopic v hz h

end SpaceValue

open SpaceValue

/-- The value of bands as a linear form on the framed skein of three-space. -/
def spaceValue (hδ : z * δ = (↑v⁻¹ : R) - v) :
    FramedSkein (Manifold.Orientation.euclidean 3) (↑v⁻¹ : R) z δ →ₗ[R] R :=
  FramedSkein.lift (classValue v hz) (fun _ _ _ _ _ hp hm hz' h => value_skein v hz hp hm hz' h)
    (fun _ _ _ _ hb hc h => value_update v hz hb hc h)
    fun _ _ _ hb hb' hφ hd => value_circle v hz hδ hb hb' hφ hd

/-- The linear form takes the class of bands to their value. -/
theorem spaceValue_mk (hδ : z * δ = (↑v⁻¹ : R) - v) {n : ℕ} (b : Fin n → ℝ × ℝ → R3)
    (hb : IsBandFamily 𝓘(ℝ, R3) b) :
    spaceValue v hz hδ (FramedSkein.mk _ _ _ _ b hb) = value v hz b hb :=
  FramedSkein.lift_mk _ _ _ _ b hb

/-- The empty link has the value `1`. -/
theorem spaceValue_empty (hδ : z * δ = (↑v⁻¹ : R) - v) (b : Fin 0 → ℝ × ℝ → R3)
    (hb : IsBandFamily 𝓘(ℝ, R3) b) :
    spaceValue v hz hδ (FramedSkein.mk _ _ _ _ b hb) = 1 := by
  have hw : Writhe.writhe (core b) (side b) = 0 :=
    Writhe.writhe_eq (Filter.Eventually.of_forall fun ε => by simp [Writhe.bandLinking])
  rw [spaceValue_mk, value, hw, zpow_zero, Units.val_one, one_mul,
    ← linkValue_unlink_zero v hz]
  exact congrArg _ (Knot.Link.ext fun i => i.elim0)

end Homfly
