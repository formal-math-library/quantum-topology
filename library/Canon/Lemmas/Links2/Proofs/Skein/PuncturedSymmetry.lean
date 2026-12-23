import Canon.Lemmas.Links2.Proofs.Skein.AlgebraMap
import Canon.Lemmas.Links2.Proofs.Skein.PuncturedThreaded
import Canon.Other.Proofs.Lemmas.Skein.Torus.PuncturedSymmetry
import Canon.Published2.SkeinAlgebraMap

/-!
# Symmetries of the once-punctured torus

An affine automorphism of the torus that fixes the puncture acts on the skein algebra of the
once-punctured torus.  The half turn that carries the puncture `(-1, -1)` of the proofs to the
puncture `(1, 1)` of the official once-punctured torus makes this automorphism linear.  The action
of the proofs is the official isomorphism of skein algebras induced by the linear automorphism.

## Main results

* `Published2.Links.TorusCurves.puncturedSkeinEquiv_puncturedSymmetry`: for all affine automorphisms
  that fix the puncture.
* `Published2.Links.TorusCurves.puncturedSkeinEquiv_quarterTurnSymmetry`: for the quarter turn.
-/

open Function
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.TorusCurves

open Canon.Skein.Torus

variable {a b c d : ℤ}

/-- A linear map of the torus is a homomorphism. -/
theorem linearMap_mul (u v : Circle × Circle) :
    linearMap a b c d (u * v) = linearMap a b c d u * linearMap a b c d v :=
  Prod.ext (by simp only [linearMap, Prod.fst_mul, Prod.snd_mul, mul_zpow, mul_mul_mul_comm])
    (by simp only [linearMap, Prod.fst_mul, Prod.snd_mul, mul_zpow, mul_mul_mul_comm])

/-- A linear map of the torus fixes the neutral element. -/
theorem linearMap_one : linearMap a b c d 1 = 1 := by
  simp [linearMap, Prod.ext_iff]

/-- The linear map of the inverse matrix is the inverse. -/
theorem linearMap_linearMap (h : a * d - b * c = 1) (z : Circle × Circle) :
    linearMap d (-b) (-c) a (linearMap a b c d z) = z := by
  obtain ⟨v, rfl⟩ : ∃ v, angleMap 1 v = z := ⟨(Complex.arg z.1, Complex.arg z.2),
    Prod.ext (by simp [angleMap, Circle.exp_arg]) (by simp [angleMap, Circle.exp_arg])⟩
  have h' : (a * d - b * c : ℝ) = 1 := by exact_mod_cast h
  rw [linearMap_angleMap, linearMap_angleMap]
  refine congrArg (angleMap 1) (Prod.ext ?_ ?_)
  · show (d : ℝ) * (a * v.1 + b * v.2) + (-b : ℤ) * (c * v.1 + d * v.2) = v.1
    push_cast
    linear_combination v.1 * h'
  · show ((-c : ℤ) : ℝ) * (a * v.1 + b * v.2) + a * (c * v.1 + d * v.2) = v.2
    push_cast
    linear_combination v.2 * h'

/-- The linear automorphism of the official once-punctured torus given by a matrix of determinant
one. -/
def linearDiffeomorph (h : a * d - b * c = 1) :
    Surface.puncturedTorus ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ Surface.puncturedTorus where
  toFun z := ⟨linearMap a b c d z, fun e => z.2
    (linearMap_injective h (e.trans linearMap_one.symm))⟩
  invFun z := ⟨linearMap d (-b) (-c) a z, fun e => z.2
    (linearMap_injective (by linarith) (e.trans linearMap_one.symm))⟩
  left_inv z := Subtype.ext (linearMap_linearMap h z)
  right_inv z := Subtype.ext (by
    have := linearMap_linearMap (a := d) (b := -b) (c := -c) (d := a) (by linarith) z
    rwa [neg_neg, neg_neg] at this)
  contMDiff_toFun := by
    rw [Manifold.contMDiff_opens_iff]
    exact contMDiff_linearMap.comp contMDiff_subtype_val
  contMDiff_invFun := by
    rw [Manifold.contMDiff_opens_iff]
    exact contMDiff_linearMap.comp contMDiff_subtype_val

/-- It preserves the orientation. -/
theorem preserves_linearDiffeomorph (h : a * d - b * c = 1) :
    (Surface.torusOrientation.restrictOpens Surface.puncturedTorus).Preserves
      (Surface.torusOrientation.restrictOpens Surface.puncturedTorus) (linearDiffeomorph h) :=
  Manifold.Orientation.preserves_restrictOpens_of_eq (contMDiff_linearMap.of_le (by simp))
    (fun x => (Manifold.Orientation.preserves_toOther_iff Surface.torusOrientation
      Surface.torusOrientation _).1 (TorusOrientation.toOther_torusOrientation ▸
        isOrientationPreserving_linearMap h) x) fun _ => rfl

section Comparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  [SecondCountableTopology F] [BoundarylessManifold I F]

/-- For surfaces without boundary the two comparisons of the skein algebras agree. -/
theorem skeinAlgebraEquiv_eq_algebraEquiv (o : Manifold.Orientation I F)
    (hF : Module.finrank ℝ E = 2) {R : Type*} [CommRing R] (A : Rˣ)
    (x : Canon.SkeinAlgebra o.toOther R A) :
    Skein.OtherBridge.skeinAlgebraEquiv R A o hF x = SkeinBoundary.algebraEquiv o hF R A x := by
  induction x using Canon.SkeinAlgebra.induction_on with
  | h0 => simp only [map_zero]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hmk r K =>
    obtain ⟨U, hU⟩ := Quotient.exists_rep (Skein.OtherBridge.thickeningClass K)
    simp only [map_smul]
    rw [Skein.OtherBridge.skeinAlgebraEquiv_mk R A o hF K U hU.symm,
      SkeinBoundary.algebraEquiv_mk o hF R A (fun _ _ => BoundarylessManifold.isInteriorPoint)
        hU.symm]

end Comparison

variable {R : Type*} [CommRing R] (A : Rˣ) {z₀ : Canon.Torus}

/-- The half turn carries an affine automorphism that fixes the puncture to the linear one. -/
theorem halfTurn_puncturedAffine (h : a * d - b * c = 1)
    (hfix : affineMap z₀ a b c d puncture = puncture) (z : punctured) :
    halfTurnDiffeomorph (puncturedAffine h hfix z) =
      linearDiffeomorph h (halfTurnDiffeomorph z) := by
  refine Subtype.ext ?_
  show puncture * (z₀ * linearMap a b c d z) = linearMap a b c d (puncture * z)
  have h2 : puncture * puncture = 1 := by
    have h1 : Circle.exp Real.pi * Circle.exp Real.pi = 1 := by
      rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
    exact Prod.ext h1 h1
  have h3 : linearMap a b c d puncture * linearMap a b c d puncture = 1 := by
    rw [← linearMap_mul, h2, linearMap_one]
  have h4 : puncture * z₀ = linearMap a b c d puncture := by
    have e : z₀ * linearMap a b c d puncture = puncture := hfix
    rw [← mul_one (puncture * z₀), ← h3, mul_assoc, ← mul_assoc z₀, e, ← mul_assoc, h2, one_mul]
  rw [← mul_assoc, h4, linearMap_mul]

/-- **Symmetries of the punctured torus.** The endomorphism of the skein algebra of the punctured
torus induced by an affine automorphism that fixes the puncture is the official isomorphism induced
by the linear automorphism with the same matrix. -/
theorem puncturedSkeinEquiv_puncturedSymmetry (h : a * d - b * c = 1)
    (hfix : affineMap z₀ a b c d puncture = puncture)
    (x : Canon.SkeinAlgebra puncturedOrientation R A) :
    puncturedSkeinEquiv A (puncturedSymmetry h hfix A x) =
      SkeinAlgebra.mapEquiv (linearDiffeomorph h) (preserves_linearDiffeomorph h) R A
        (puncturedSkeinEquiv A x) := by
  let o := Manifold.Orientation.ofOther puncturedOrientation
  let o' := Surface.torusOrientation.restrictOpens Surface.puncturedTorus
  have ho : o.Preserves o (puncturedAffine h hfix) :=
    (Manifold.Orientation.preserves_toOther_iff o o _).1
      (isOrientationPreserving_puncturedAffine h hfix)
  have h₁ : Skein.OtherBridge.skeinAlgebraEquiv R A o (by simp) (puncturedSymmetry h hfix A x) =
      SkeinAlgebra.map (contMDiff_puncturedAffine h hfix) (puncturedAffine_injective h hfix) ho R A
        (Skein.OtherBridge.skeinAlgebraEquiv R A o (by simp) x) := by
    exact (skeinAlgebraEquiv_eq_algebraEquiv o _ A _).trans
      ((SkeinBoundary.algebraEquiv_inducedMap (by simp) (by simp) _ _ ho x).trans
        (congrArg _ (skeinAlgebraEquiv_eq_algebraEquiv o _ A x).symm))
  have h₂ := Skein.SkeinModule.map_prodMap_id_comp (R := R) (A := A)
    halfTurnDiffeomorph.contMDiff halfTurnDiffeomorph.injective preserves_halfTurn
    (contMDiff_puncturedAffine h hfix) (puncturedAffine_injective h hfix) ho
  have h₃ := Skein.SkeinModule.map_prodMap_id_comp (R := R) (A := A)
    (linearDiffeomorph h).contMDiff (linearDiffeomorph h).injective (preserves_linearDiffeomorph h)
    halfTurnDiffeomorph.contMDiff halfTurnDiffeomorph.injective preserves_halfTurn
  have h₄ : halfTurnDiffeomorph ∘ puncturedAffine h hfix =
      linearDiffeomorph h ∘ halfTurnDiffeomorph := funext (halfTurn_puncturedAffine h hfix)
  rw [h₄, h₃] at h₂
  exact (congrArg (Skein.SkeinAlgebra.mapAlgEquiv halfTurnDiffeomorph preserves_halfTurn) h₁).trans
    (LinearMap.congr_fun h₂ _).symm

/-- The quarter turn of the official once-punctured torus. -/
def quarterTurn :
    Surface.puncturedTorus ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ Surface.puncturedTorus :=
  linearDiffeomorph (a := 0) (b := -1) (c := 1) (d := 0) (by norm_num)

/-- The quarter turn is `(x, y) ↦ (y⁻¹, x)`. -/
theorem coe_quarterTurn (z : Surface.puncturedTorus) :
    (quarterTurn z : Circle × Circle) = ((z : Circle × Circle).2⁻¹, (z : Circle × Circle).1) := by
  show linearMap 0 (-1) 1 0 z = _
  simp [linearMap]

/-- **The quarter turn** acts on the skein algebra of the punctured torus in the proofs by the
official isomorphism that it induces. -/
theorem puncturedSkeinEquiv_quarterTurnSymmetry (x : Canon.SkeinAlgebra puncturedOrientation R A) :
    puncturedSkeinEquiv A (quarterTurnSymmetry A x) =
      SkeinAlgebra.mapEquiv quarterTurn (preserves_linearDiffeomorph _) R A
        (puncturedSkeinEquiv A x) :=
  puncturedSkeinEquiv_puncturedSymmetry A _ quarterTurn_fixes_puncture x

end Published2.Links.TorusCurves
