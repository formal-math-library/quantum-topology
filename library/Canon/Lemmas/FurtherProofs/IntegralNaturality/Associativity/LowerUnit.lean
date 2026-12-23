/-
The unit of the lower neck depends on the parity of the third corner alone.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.EndSigns.RotatedValue
import Canon.Lemmas.FurtherProofs.IntegralNaturality.Associativity.TurnUnits

/-!
# The unit of the lower neck

At a lower end of a class of rectangles two triangles meet, and the second is read rotated twice in
the turned frame.  Minus the sign of the turn times that of the rotations is one unit for each
parity of the third corner, whatever the other corners and the diagram are (Ozsváth and Szabó,
*Holomorphic disks and topological invariants for closed three-manifolds*, Theorem 8.16, with
signs).

## Main definitions

* `FurtherProofs.IntegralNaturality.IsLowerUnit`: the unit for each parity.

## Main results

* `FurtherProofs.IntegralNaturality.exists_isLowerUnit`: **the units exist**.
* `FurtherProofs.IntegralNaturality.IsLowerUnit.lowerNeckValue`: the value of two triangles at a
  lower end.
-/

open Set Metric HeegaardFloer FloerAnalysis.Orientation
open FloerAnalysis (EndomorphismFamily TriangleClass puncturedTriangle triangleModuli rotateClass
  rotateFamily turnedUpperTriangle)
open FarFloer.Signs
open FarFloer.ContactIndependence (triangleStrip IsOverTriangle triangleOperator frameStructure
  triangleSections triangleTargets triangleForms TriangleOrientation IsTriangleLinearization)
open FloerTheory.RectangleSigns
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.IntegralNaturality

variable {d : ℕ} {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {t : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {sgn : (Fin 4 → Fin d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hH → ℤ}

/-- `μ` gives for each parity of the third corner minus the sign of the turn times that of the
rotations of the second triangle, at all lower ends with an even first triangle. -/
def IsLowerUnit (t : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d)
    (sgn : (Fin 4 → Fin d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
      (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hH → ℤ)
    (μ : ZMod 2 → ℤˣ) : Prop :=
  ∀ a b c q e, IsGeneric a → IsGeneric b → IsGeneric c → IsGeneric q → IsGeneric e →
    endParity b + endParity c + endParity q + (d : ZMod 2) = 0 → ∀ n σ ρ,
      IsTurnModelSign n ![a, b, c, shiftEnd n e] (sgn ![a, b, c, shiftEnd n e])
        (sgn (turnedEnds (rotatedEnds n ![a, b, c, shiftEnd n e]))) σ →
      IsRotatedTriangleSign t a q e ρ → -σ * ρ = μ (endParity c)

/-- **The units of the lower neck exist.**  With the third corner they change by the sign of its
degree times the dimension. -/
theorem exists_isLowerUnit (hsys : ∀ φ, IsGenericEnds φ → IsRectangleSignSystem φ (sgn φ))
    (hneck : ∀ (a b m c e : Fin d → ℝ), IsGeneric a → IsGeneric b → IsGeneric m →
      IsGeneric c → IsGeneric e → IsNeckSign a b m c e (t a b m) (t m c e)
        (fun T => sgn ![a, b, c, e] (2 * (T : ℝ)) (neckHeight_le T)) fun _ => 1)
    (ht : IsTriangleSignSystem s t) (hs : IsSignSystem s) (hins : IsNormalised s)
    (hfirst : ∀ (a' a b c e : Fin d → ℝ), IsGeneric a' → IsGeneric a → IsGeneric b →
      IsGeneric c → IsGeneric e → ∀ H (hH : 1 / 5 ≤ H),
      IsVertexSign (-1) hH ![a, b, c, e] ![a', b, c, e] a' a
        (s a' a) (sgn ![a, b, c, e] H hH) (sgn ![a', b, c, e] H hH)
        ((-1) ^ ((endParity a + endParity b + endParity c + endParity e) *
          (endParity a' + endParity a)).val))
    (hlast : ∀ (a b c e e' : Fin d → ℝ), IsGeneric a → IsGeneric b → IsGeneric c → IsGeneric e →
      IsGeneric e' → ∀ H (hH : 1 / 5 ≤ H), IsVertexSign 1 hH ![a, b, c, e] ![a, b, c, e'] e e'
        (s e e') (sgn ![a, b, c, e] H hH) (sgn ![a, b, c, e'] H hH) 1) :
    ∃ μ, IsLowerUnit t sgn μ ∧ ∀ p, μ p = (-1) ^ ((d : ZMod 2) * p).val * μ 0 := by
  obtain ⟨e₀, r₀, k₀, k, -, -, -, hturn, hrot⟩ :=
    exists_turnModelExponents hsys hneck ht hs hins hfirst hlast
  refine ⟨fun p => -(-1) ^ (e₀ + r₀ + (d : ZMod 2) * p).val,
    fun a b c q e ha hb hc hq he hev n σ ρ hσ hρ => ?_, fun p => ?_⟩
  swap
  · have key : ∀ x y : ZMod 2, -((-1 : ℤˣ) ^ (x + y).val) = (-1) ^ y.val * -(-1) ^ (x + 0).val := by
      decide
    beta_reduce
    rw [mul_zero]
    exact key _ _
  rw [hturn a b c e ha hb hc he n σ hσ, hrot a q e ha hq he ρ hρ, neg_mul, neg_one_pow_val_add]
  push_cast
  congr 3
  unfold turnExponent
  linear_combination (norm := (ring_nf; reduce_mod_char)) endParity a * hev

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [Fact ((1 : ℝ≥0∞) ≤ 4)] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
  {Ta Tb Tc Td : Set X} {Pab Pbc Pcd Pbd Pbd' Pad : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {oab : CoherentOrientation Pab Ta Tb} {obc : CoherentOrientation Pbc Tb Tc}
  {ocd : CoherentOrientation Pcd Tc Td} {obd : CoherentOrientation Pbd Tb Td}
  {obd' : CoherentOrientation Pbd' Tb Td} {oad : CoherentOrientation Pad Ta Td}
  {Jab Jbc Jcd Jbd Jbd' Jad : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒦₃ 𝒦₄ : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G₃ : Set ↥(Tb ∩ Tc)} {G₄ : Set ↥(Ta ∩ Tb)}
  {K₃ K₄ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}

/-- **The value at the lower neck**: the sign of the first triangle times that of the second read
rotated twice in the turned frames is minus the sign of the turn times a unit of the parity of the
third corner times the signs of the two triangles. -/
theorem IsLowerUnit.lowerNeckValue {μ : ZMod 2 → ℤˣ} (hμ : IsLowerUnit t sgn μ)
    (ht : IsTriangleSignSystem s t) (hs : IsSignSystem s) (hins : IsNormalised s)
    {F : FramedQuadruple (d := d) Ta Tb Tc Td} (hF : F.ExtendsLocally)
    (hK₃ : IsTamedTriangleFamily Tb Tc Td K₃) (hK₄ : IsTamedTriangleFamily Ta Tb Td K₄)
    (hsq : ∀ z ∈ puncturedTriangle, ∀ q w, K₄ z q (K₄ z q w) = -w)
    (o₃ : TriangleOrientation obc ocd obd Jbc Jcd Jbd 𝒦₃ G₃)
    (o₄ : TriangleOrientation oab obd' oad Jab Jbd' Jad 𝒦₄ G₄) (hk₄ : K₄ ∈ 𝒦₄)
    {x : ↥(Ta ∩ Tb)} {y : ↥(Tb ∩ Tc)} {z : ↥(Tc ∩ Td)} {w : ↥(Tb ∩ Td)} {v : ↥(Ta ∩ Td)}
    {ψ₃ : TriangleClass Tb Tc Td (y : X) z w} {ψ₄ : TriangleClass Ta Tb Td (x : X) w v}
    (ho₄ : ∀ q g, o₄.sign ψ₄ K₄ q g = triangleOrientationSign t F.abd x.1 w.1 v.1 K₄ q g)
    (u₃ : C(closedBall (0 : ℂ) 1, X)) {U : C(closedBall (0 : ℂ) 1, X)}
    (hU : U ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K₄ ψ₄) {r : StripRep d X}
    (hSc : IsTriangleFredholmFamily
      (triangleScalingOperator r (rotateFamily (rotateFamily K₄))) (Icc 0 1))
    (hr : IsOverTriangle r (rotateFamily (rotateFamily K₄)) (rotateClass (rotateClass ψ₄)))
    (hA : HasStructureEnds (frameStructure r (rotateFamily (rotateFamily K₄))))
    (hmap : ∀ p ∈ triangleStrip, r.map p = diskExtension (turnedUpperTriangle U) (stripPoint p))
    (hlin : IsTriangleLinearization r (rotateFamily (rotateFamily K₄)))
    (hb : (noBorder d).IsFraming (triangleOperator r (rotateFamily (rotateFamily K₄)))
      (triangleSections d) (triangleTargets d) (triangleForms d))
    {n σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hturn : IsTurnModelSign n (F.angles x y z v n) (sgn (F.angles x y z v n))
      (sgn (F.turned.angles y z v x n)) σ) :
    o₃.triangleSign K₃ ψ₃ u₃ * triangleOrientationSign t F.turned.acd w.1 v.1 x.1
        (rotateFamily (rotateFamily K₄)) r (noBorder d) =
      -σ * (μ (endParity (F.acd.bc.angle z)) *
        (o₃.triangleSign K₃ ψ₃ u₃ * o₄.triangleSign K₄ ψ₄ U)) := by
  have gx := F.abd.ab.isGeneric _ x.2
  have gw := F.abd.bc.isGeneric _ w.2
  have gv := F.abd.ac.isGeneric _ v.2
  have gy := F.abc.bc.isGeneric _ y.2
  have gz := F.acd.bc.isGeneric _ z.2
  obtain ⟨ρ, hρu, hρ⟩ := exists_isRotatedTriangleSign ht.isModelSign gx gw gv
  rw [turnedUpper_sign_eq F hF o₄ hk₄ ho₄ hs hins ht hK₄ hsq hU hρ hρu hSc hr hA hmap hlin hb]
  by_cases h₃ : o₃.triangleSign K₃ ψ₃ u₃ = 0
  · simp [h₃]
  obtain ⟨r₃, b₃, hr₃, hb₃, he₃⟩ := exists_evenFraming_of_triangleSign o₃ h₃
  have hev : endParity (F.abc.bc.angle y) + endParity (F.acd.bc.angle z) +
      endParity (F.abd.bc.angle w) + (d : ZMod 2) = 0 :=
    (triangleParity_eq_of_framing ht (fun a b c ha hb hc S f hS hf =>
      triangleParity_eq ha hb hc hS hf) hF.bcd hK₃ hr₃ hb₃).trans
      (ZMod.natCast_eq_zero_iff_even.2 he₃)
  rw [← turnedEnds_rotatedEnds_angles] at hturn
  rw [← hμ _ _ _ _ _ gx gy gz gw gv hev n σ ρ hturn hρ]
  rcases hσ with rfl | rfl <;> ring

end FurtherProofs.IntegralNaturality
