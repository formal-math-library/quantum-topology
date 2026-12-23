/-
Constant potentials of the product of the torus with the nonzero quaternions.
-/
import Canon.Lemmas.FurtherTheorems.ChernSimonsMomentMap.UnitsSections
import Canon.Lemmas.FurtherTheorems.ClassicalChernSimons.CurvaturePairing
import Mathlib.Analysis.Quaternion

/-!
# Constant quaternion potentials on the torus

On the product of the torus with `ℍˣ` and for the trace form `Re (x y)` the curvature of the
connection `i dx + j dy` against the section `g⁻¹ k g` has the integral `-2`. This section is the
velocity of the multiplications by `cos t + k sin t`, and the multiplication by `i` takes it to its
negative.

## Main definitions and results

* `FurtherTheorems.ChernSimonsMomentMap.traceForm`: the form `Re (x y)`.
* `FurtherTheorems.ChernSimonsMomentMap.chainIntegral_curvaturePairing`: the integral.
* `FurtherTheorems.ChernSimonsMomentMap.hasVelocity_turnPath`: multiplications by `cos t + k sin t`.
* `FurtherTheorems.ChernSimonsMomentMap.atiyahBottForm_commutator`: values of `-2 ∫ ⟨a ∧ b⟩`.
* `FurtherTheorems.ChernSimonsMomentMap.pointValue`: a function that is not invariant.
-/

open Bundle MulOpposite Set
open Manifold (FlatTorus)
open ChernSimons ChernSimons.UnitsTorus ChernSimons.UnitsGauge
open FurtherTheorems.ClassicalChernSimons
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherTheorems.ChernSimonsMomentMap

attribute [local instance] PrincipalBundle.rightMulAction

/-- The real part of the product, a multilinear map. -/
def traceMap : MultilinearMap ℝ (fun _ : Fin 2 => GroupLieAlgebra 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ) ℝ :=
  (⟨⟨fun x : ℍ[ℝ] => x.re, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : ℍ[ℝ] →ₗ[ℝ] ℝ).compMultilinearMap
    ((MultilinearMap.mkPiAlgebraFin ℝ 2 ℍ[ℝ]).compLinearMap
      fun _ => (LinearMap.id : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]))

/-- The value of the map. -/
theorem traceMap_apply (v : Fin 2 → ℍ[ℝ]) : traceMap v = (v 0 * v 1).re :=
  congrArg (fun q => q.re)
    ((MultilinearMap.mkPiAlgebraFin_apply (R := ℝ) v).trans (by simp [List.ofFn_succ]))

/-- The trace form `Re (x y)` on the Lie algebra of the nonzero quaternions. -/
def traceForm : LieGroup.InvariantQuadraticForm 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ :=
  ⟨traceMap, by
    have hcomm : ∀ a b : ℍ[ℝ], (a * b).re = (b * a).re := fun a b => by
      simp [Quaternion.re_mul]; ring
    refine ⟨fun σ v => ?_, fun g v => ?_⟩
    · refine (traceMap_apply _).trans (Eq.trans ?_ (traceMap_apply v).symm)
      rcases (by decide : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1) σ with rfl | rfl
      · rfl
      · exact hcomm _ _
    · refine (traceMap_apply _).trans (Eq.trans ?_ (traceMap_apply v).symm)
      refine (congrArg (fun q : ℍ[ℝ] => q.re) (congrArg₂ (fun a b : ℍ[ℝ] => a * b)
        (LieGroup.adjoint_units_apply g (v 0)) (LieGroup.adjoint_units_apply g (v 1)))).trans ?_
      have e : ∀ a b : ℍ[ℝ], (g : ℍ[ℝ]) * a * ((g⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) *
          ((g : ℍ[ℝ]) * b * ((g⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])) =
            (g : ℍ[ℝ]) * (a * b) * ((g⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) := fun a b => by simp [mul_assoc]
      exact (congrArg (fun q : ℍ[ℝ] => q.re) (e (v 0) (v 1))).trans
        (by rw [hcomm, ← mul_assoc, Units.inv_mul, one_mul])⟩

/-- The value of the trace form. -/
theorem traceForm_apply (x y : ℍ[ℝ]) : traceForm.1 ![x, y] = (x * y).re :=
  traceMap_apply ![x, y]

/-- The first imaginary unit. -/
abbrev unitI : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

/-- The second imaginary unit. -/
abbrev unitJ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

/-- The third imaginary unit. -/
abbrev unitK : ℍ[ℝ] := ⟨0, 0, 0, 1⟩

/-- The potential `i dx + j dy`. -/
def frame : Plane →L[ℝ] ℍ[ℝ] :=
  (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).smulRight unitI +
    (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).smulRight unitJ

/-- The values of the potential. -/
theorem frame_single : frame (EuclideanSpace.single 0 1) = unitI ∧
    frame (EuclideanSpace.single 1 1) = unitJ := by
  constructor <;> simp [frame]

/-- The curvature of `i dx + j dy` against a section with the value `k` along the section at one has
the integral `-2`. -/
theorem chainIntegral_curvaturePairing
    {ζ : (torusUnits ℍ[ℝ]).bundle.E → GroupLieAlgebra 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ}
    (hζ : ∀ z, @id ℍ[ℝ] (ζ (oneSection z)) = unitK)
    {β : (x : FlatTorus 2) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hβ : IsCurvaturePairing traceForm (constant frame) ζ β)
    (y : Manifold.SmoothFundamentalCycle (FlatTorus.orientation 2) 2) :
    Manifold.chainIntegral (𝓡 2) β y.chain = -2 := by
  refine chainIntegral_eq_of_const (fun x => ?_) y
  obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective x
  have hp := mfderiv_proj_oneSection (R := ℍ[ℝ]) z
  refine (congrArg (β (FlatTorus.proj z)) (congrArg₂ (fun a b : Plane => ![a, b])
    (hp (EuclideanSpace.single 0 1)).symm (hp (EuclideanSpace.single 1 1)).symm)).trans
      ((hβ (oneSection z) ((EuclideanSpace.single 0 1, 0) : Plane × ℍ[ℝ])
        ((EuclideanSpace.single 1 1, 0) : Plane × ℍ[ℝ])).trans ?_)
  refine (traceForm_apply _ _).trans ((congrArg₂ (fun a b : ℍ[ℝ] => (a * b).re)
    (curvatureForm_constant frame z _ _) (hζ z)).trans ?_)
  rw [frame_single.1, frame_single.2]
  simp [Quaternion.re_mul]
  norm_num

/-- The unit quaternion `cos t + k sin t`. -/
def turn (t : ℝ) : ℍ[ℝ]ˣ where
  val := Real.cos t • 1 + Real.sin t • unitK
  inv := Real.cos t • 1 - Real.sin t • unitK
  val_inv := by
    ext <;> simp [← sq]
    ring_nf
  inv_val := by
    ext <;> simp [← sq]
    ring_nf

/-- The turn is a smooth path from one with the derivative `k`. -/
theorem turn_spec : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℍ[ℝ]) ∞ turn ∧ turn 0 = 1 ∧
    HasDerivAt (fun t => (turn t : ℍ[ℝ])) unitK 0 := by
  refine ⟨ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val ?_, Units.ext ?_, ?_⟩
  · exact ((Real.contDiff_cos.smul contDiff_const).add
      (Real.contDiff_sin.smul contDiff_const)).contMDiff
  · simp [turn]
  · have h := ((Real.hasDerivAt_cos 0).smul_const (1 : ℍ[ℝ])).add
      ((Real.hasDerivAt_sin 0).smul_const unitK)
    exact h.congr_deriv (by simp)

/-- The multiplications by `cos t + k sin t`. -/
def turnPath (t : ℝ) : (torusUnits ℍ[ℝ]).Gauge :=
  leftMul (fun _ => turn t) contMDiff_const

/-- The multiplications have the velocity `g⁻¹ k g`. -/
theorem hasVelocity_turnPath :
    HasVelocity (P := torusUnits ℍ[ℝ]) turnPath (conjSection fun _ => unitK) :=
  hasVelocity_leftMul turn_spec.1 turn_spec.2.1 turn_spec.2.2

/-- The form `-2 ∫ ⟨a ∧ b⟩` at variations with constant values along the section at one. -/
theorem atiyahBottForm_apply_of_const
    {w : (torusUnits ℍ[ℝ]).Variation →ₗ[ℝ] (torusUnits ℍ[ℝ]).Variation →ₗ[ℝ] ℝ}
    (hw : IsAtiyahBottForm (torusUnits ℍ[ℝ]) traceForm w) {a b : (torusUnits ℍ[ℝ]).Variation}
    {a' b' : Plane → ℍ[ℝ]}
    (ha : ∀ z v : Plane, @id ℍ[ℝ] (a.1 (oneSection z) ((v, 0) : Plane × ℍ[ℝ])) = a' v)
    (hb : ∀ z v : Plane, @id ℍ[ℝ] (b.1 (oneSection z) ((v, 0) : Plane × ℍ[ℝ])) = b' v) :
    w a b = -2 * ((a' (EuclideanSpace.single 0 1) * b' (EuclideanSpace.single 1 1)).re -
      (a' (EuclideanSpace.single 1 1) * b' (EuclideanSpace.single 0 1)).re) := by
  obtain ⟨β, -, hβ, hy⟩ := hw a b
  rw [hy CircleTorus.squareCycle, chainIntegral_eq_of_const (fun x => ?_), neg_mul]
  obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective x
  refine (congrArg (β (FlatTorus.proj z)) (congrArg₂ (fun a b : Plane => ![a, b])
    (mfderiv_proj_oneSection (R := ℍ[ℝ]) z (EuclideanSpace.single 0 1)).symm
    (mfderiv_proj_oneSection (R := ℍ[ℝ]) z (EuclideanSpace.single 1 1)).symm)).trans
      ((hβ (oneSection z) ((EuclideanSpace.single 0 1, 0) : Plane × ℍ[ℝ])
        ((EuclideanSpace.single 1 1, 0) : Plane × ℍ[ℝ])).trans ?_)
  exact congrArg₂ (fun a b : ℝ => a - b)
    ((traceForm_apply _ _).trans (congrArg₂ (fun a b : ℍ[ℝ] => (a * b).re) (ha z _) (hb z _)))
    ((traceForm_apply _ _).trans (congrArg₂ (fun a b : ℍ[ℝ] => (a * b).re) (ha z _) (hb z _)))

/-- The potential `i dx`. -/
def firstFrame : Plane →L[ℝ] ℍ[ℝ] :=
  (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).smulRight unitI

/-- The form `-2 ∫ ⟨a ∧ b⟩` on the commutator of `i dx + j dy` with `k` and on `i dx`. -/
theorem atiyahBottForm_commutator
    {w : (torusUnits ℍ[ℝ]).Variation →ₗ[ℝ] (torusUnits ℍ[ℝ]).Variation →ₗ[ℝ] ℝ}
    (hw : IsAtiyahBottForm (torusUnits ℍ[ℝ]) traceForm w) {c : (torusUnits ℍ[ℝ]).Variation}
    (hc : ∀ z v : Plane, @id ℍ[ℝ] (c.1 (oneSection z) ((v, 0) : Plane × ℍ[ℝ])) =
      frame v * unitK - unitK * frame v) :
    w c (constVariation firstFrame) = -4 ∧ w (constVariation firstFrame) c = 4 := by
  have h0 : firstFrame (EuclideanSpace.single 0 1) = unitI := by simp [firstFrame]
  have h1 : firstFrame (EuclideanSpace.single 1 1) = 0 := by simp [firstFrame]
  rw [atiyahBottForm_apply_of_const hw hc (constVariation_apply firstFrame),
    atiyahBottForm_apply_of_const hw (constVariation_apply firstFrame) hc, h0, h1,
    frame_single.1, frame_single.2]
  constructor
  · simp [Quaternion.re_mul]
    norm_num
  · simp [Quaternion.re_mul]
    norm_num

/-- The turns move the connection `i dx + j dy` with a derivative on which, together with the
derivative `i dx` of another path through it, the form `-2 ∫ ⟨a ∧ b⟩` is `-4`. -/
theorem exists_turned
    {w : (torusUnits ℍ[ℝ]).Variation →ₗ[ℝ] (torusUnits ℍ[ℝ]).Variation →ₗ[ℝ] ℝ}
    (hw : IsAtiyahBottForm (torusUnits ℍ[ℝ]) traceForm w) :
    ∃ (γ δ : ℝ → (torusUnits ℍ[ℝ]).Connection) (c d : (torusUnits ℍ[ℝ]).Variation),
      (∀ t, (torusUnits ℍ[ℝ]).IsPullback (turnPath t) (γ t) (γ 0)) ∧
      (torusUnits ℍ[ℝ]).HasVariation γ 0 1 c ∧ (torusUnits ℍ[ℝ]).IsSmoothFamily δ ∧
      (torusUnits ℍ[ℝ]).HasVariation δ 0 1 d ∧ δ 0 = γ 0 ∧ w c d = -4 := by
  have h1 := exists_pullbackPath hasVelocity_turnPath.zero_apply (constant frame)
  obtain ⟨γ, h0, hγ⟩ := h1
  have h2 := SurfaceBundle.exists_hasVariation
    (isSmoothFamily_gaugePath hasVelocity_turnPath.contMDiff hγ)
  obtain ⟨c, hc, -⟩ := h2
  have h3 := exists_translatePath (constant frame) (constVariation firstFrame)
  obtain ⟨δ, hδ, hδ0, hd⟩ := h3
  have hv := variation_constant (R := ℍ[ℝ]) (c := unitK) (L := frame) (a := c 0 1)
    hasVelocity_turnPath hγ h0 (hc 0 1)
  exact ⟨γ, δ, c 0 1, constVariation firstFrame, hγ, hc 0 1, hδ, hd, hδ0.trans h0.symm,
    (atiyahBottForm_commutator hw (c := c 0 1) hv).1⟩

/-- The first imaginary unit as a unit. -/
def turnI : ℍ[ℝ]ˣ where
  val := unitI
  inv := -unitI
  val_inv := by ext <;> simp
  inv_val := by ext <;> simp

/-- The multiplication by `i`. -/
def turnGauge : (torusUnits ℍ[ℝ]).Gauge :=
  leftMul (fun _ => turnI) contMDiff_const

/-- The multiplication by `i` takes the section `g⁻¹ k g` to its negative. -/
theorem conjSection_turnGauge (q : (torusUnits ℍ[ℝ]).bundle.E) :
    conjSection (fun _ => -unitK) q = conjSection (fun _ => unitK) (turnGauge.toDiffeomorph q) := by
  have e : ((turnI⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * unitK * (turnI : ℍ[ℝ]) = -unitK := by
    show -unitI * unitK * unitI = -unitK
    ext <;> simp
  show ((q.2⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * -unitK * (q.2 : ℍ[ℝ]) =
    (((turnI * q.2)⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * unitK * ((turnI * q.2 : ℍ[ℝ]ˣ) : ℍ[ℝ])
  rw [← e]
  simp only [mul_inv_rev, Units.val_mul, mul_assoc]

/-- The function `Re (ζ(0, 1) k)` of the sections of the adjoint bundle. -/
def pointValue
    (S : Submodule ℝ ((torusUnits ℍ[ℝ]).bundle.E → GroupLieAlgebra 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ)) :
    S →ₗ[ℝ] ℝ where
  toFun ζ := (@id ℍ[ℝ] (ζ.1 (oneSection 0)) * unitK).re
  map_add' ζ ξ := by
    show ((@id ℍ[ℝ] (ζ.1 (oneSection 0)) + @id ℍ[ℝ] (ξ.1 (oneSection 0))) * unitK).re = _
    rw [add_mul, Quaternion.re_add]
  map_smul' r ζ := by
    show ((r • @id ℍ[ℝ] (ζ.1 (oneSection 0))) * unitK).re = r * _
    rw [smul_mul_assoc, Quaternion.re_smul, smul_eq_mul]

/-- The values at the sections `g⁻¹ c g`. -/
theorem pointValue_eq
    {S : Submodule ℝ ((torusUnits ℍ[ℝ]).bundle.E → GroupLieAlgebra 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ)} {ζ : S}
    {c : ℍ[ℝ]} (h : ζ.1 = conjSection fun _ => c) : pointValue S ζ = (c * unitK).re := by
  show (@id ℍ[ℝ] (ζ.1 (oneSection 0)) * unitK).re = _
  rw [h, conjSection_oneSection]

end FurtherTheorems.ChernSimonsMomentMap
