/-
The corner minors of the moment matrices of an arrow.
-/
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.CornerMinors
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.DisjointVariables
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.OrderIndependence

/-!
# The chart of an arrow

The classical moment matrices of an arrow have invertible corner blocks where the product of their
corner minors does not vanish.  The products for two different arrows are coprime.
-/

noncomputable section

universe u v

namespace FurtherTheory.QuiverAzumaya

open Matrix QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver ShortProofs.QuiverFinite

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [Fintype Q.I₁] {d : Q.I₀ → ℕ}

/-- The classical moment matrix of an arrow at a vertex. -/
abbrev classicalMoment (v : Q.I₀) (e : Q.I₁) :
    Matrix (Fin (d v)) (Fin (d v)) (FramedCoordinateRing ℂ Q d) :=
  arrowMoment (1 : ℂ) (FramedCoordinateRing.gen ℂ Q d)
    (fun e => (sourceFactor (1 : ℂ) (FramedCoordinateRing.gen ℂ Q d) e)⁻¹)
    (fun e => (targetFactor (1 : ℂ) (FramedCoordinateRing.gen ℂ Q d) e)⁻¹) v e

/-- The product of the corner minors of the moment matrices of an arrow at its ends. -/
def arrowMinors (e : Q.I₁) : FramedCoordinateRing ℂ Q d :=
  cornerMinors (classicalMoment (d := d) (Q.s e) e) *
    cornerMinors (classicalMoment (d := d) (Q.t e) e)

/-- Where the product of the corner minors does not vanish, all moment matrices of the arrow have
invertible corner blocks. -/
theorem hasCorners_of_arrowMinors_ne_zero {e : Q.I₁} {x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ}
    (h : x (arrowMinors e) ≠ 0) (v : Q.I₀) :
    HasCorners ((classicalMoment (d := d) v e).map x) := by
  have h' : ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) (FramedCoordinateRing ℂ Q d)},
      x (cornerMinors A) ≠ 0 → HasCorners (A.map x) := fun hA =>
    isUnit_cornerMinors.1 (isUnit_iff_ne_zero.2 ((map_cornerMinors x.toRingHom _).symm ▸ hA))
  rw [arrowMinors, map_mul, mul_ne_zero_iff] at h
  by_cases hs : Q.s e = v
  · exact hs ▸ h' h.1
  · by_cases ht : Q.t e = v
    · exact ht ▸ h' h.2
    · rw [classicalMoment, arrowMoment, dif_neg hs, dif_neg ht]
      exact hasCorners_one.map x.toRingHom

/-- The product of the corner minors is not zero. -/
theorem arrowMinors_ne_zero (e : Q.I₁) : arrowMinors (d := d) e ≠ 0 := by
  obtain ⟨M, hM⟩ := exists_factors_eq_one (Q := Q) (d := d)
  have hs : ∀ e, IsUnit (sourceFactor (1 : ℂ) M e) := fun e => (hM e).1 ▸ isUnit_one
  have ht : ∀ e, IsUnit (targetFactor (1 : ℂ) M e) := fun e => (hM e).2 ▸ isUnit_one
  let x := framedHom M hs ht
  have hG : (fun y => (FramedCoordinateRing.gen ℂ Q d y).map x) = M := funext fun y =>
    Matrix.ext fun i j => framedHom_gen M hs ht y i j
  have hinv : ∀ {n : ℕ} {F : Matrix (Fin n) (Fin n) (FramedCoordinateRing ℂ Q d)}, IsUnit F →
      F.map x = 1 → F⁻¹.map x = 1 := fun {n F} hF h => by
    have e := congrArg x.mapMatrix (nonsing_inv_mul F ((isUnit_iff_isUnit_det F).1 hF))
    rw [map_mul, map_one] at e
    exact (Matrix.mul_one _).symm.trans ((congrArg (F⁻¹.map x * ·) h.symm).trans e)
  have h1 : ∀ {v w : Q.I₀} (h : v = w), atVertexMatrix (d := d) h (1 : Matrix _ _ ℂ) = 1 := by
    rintro v _ rfl
    rfl
  have hm : ∀ v, (classicalMoment (d := d) v e).map x = 1 := fun v => by
    have hs' : ∀ e, (sourceFactor (1 : ℂ) (FramedCoordinateRing.gen ℂ Q d) e)⁻¹.map x = 1 :=
      fun e => hinv (isUnit_framedFactors e).1 (by rw [map_sourceFactor, hG, (hM e).1])
    have ht' : ∀ e, (targetFactor (1 : ℂ) (FramedCoordinateRing.gen ℂ Q d) e)⁻¹.map x = 1 :=
      fun e => hinv (isUnit_framedFactors e).2 (by rw [map_targetFactor, hG, (hM e).2])
    rw [map_arrowMoment, hG]
    unfold arrowMoment
    simp only [(hM e).1, (hM e).2, hs', ht', h1, Matrix.mul_one, dite_eq_ite, ite_self]
  have hx : ∀ v, x (cornerMinors (classicalMoment (d := d) v e)) ≠ 0 := fun v => by
    refine IsUnit.ne_zero (M₀ := ℂ) ?_
    have e' := map_cornerMinors x.toRingHom (classicalMoment (d := d) v e)
    refine (congrArg IsUnit e').mpr (isUnit_cornerMinors.2 ?_)
    exact (congrArg HasCorners (hm v)).mpr hasCorners_one
  intro h
  have h' := congrArg x h
  rw [arrowMinors, map_mul, map_zero] at h'
  exact mul_ne_zero (hx _) (hx _) h'

section Functions

variable (p : Q.I₁ → Prop) [Fintype {e // p e}]

/-- The corner minors of an arrow are functions of this arrow. -/
theorem arrowFunctions_arrowMinors (e : {e // p e}) :
    arrowFunctions p (arrowMinors (Q := subquiver Q p) (d := d) e) = arrowMinors e.1 := by
  have hinv : ∀ {n : ℕ} {F : Matrix (Fin n) (Fin n) (FramedCoordinateRing ℂ (subquiver Q p) d)},
      IsUnit F → F⁻¹.map (arrowFunctions p) = (F.map (arrowFunctions p))⁻¹ := fun {n F} hF => by
    have e := congrArg (arrowFunctions p).mapMatrix
      (mul_nonsing_inv F ((isUnit_iff_isUnit_det F).1 hF))
    rw [map_mul, map_one] at e
    exact (inv_eq_right_inv e).symm
  have hG : (fun x => (FramedCoordinateRing.gen ℂ (subquiver Q p) d x).map (arrowFunctions p)) =
      restrictFamily p (FramedCoordinateRing.gen ℂ Q d) := funext fun x =>
    Matrix.ext fun i j => arrowFunctions_gen p x i j
  have hm : ∀ v, (classicalMoment (Q := subquiver Q p) (d := d) v e).map (arrowFunctions p) =
      classicalMoment (Q := Q) v e.1 := fun v => by
    rw [map_arrowMoment, hG]
    simp only [hinv (isUnit_framedFactors _).1, hinv (isUnit_framedFactors _).2, map_sourceFactor,
      map_targetFactor, hG]
    rfl
  have hc : ∀ v, arrowFunctions p (cornerMinors (classicalMoment (Q := subquiver Q p) v e)) =
      cornerMinors (classicalMoment (Q := Q) (d := d) v e.1) := fun v =>
    (map_cornerMinors (arrowFunctions p).toRingHom _).trans (congrArg cornerMinors (hm v))
  rw [arrowMinors, map_mul, hc, hc]
  rfl

end Functions

/-- **The corner minors of two arrows are coprime.** -/
theorem arrowMinors_dvd_of_dvd_mul {e f : Q.I₁} (hef : e ≠ f) {c : FramedCoordinateRing ℂ Q d}
    (h : arrowMinors e ∣ arrowMinors f * c) : arrowMinors e ∣ c := by
  classical
  have he := arrowFunctions_arrowMinors (d := d) (· = e) ⟨e, rfl⟩
  have hf := arrowFunctions_arrowMinors (d := d) (fun g => ¬ g = e) ⟨f, hef.symm⟩
  rw [← he] at h ⊢
  rw [← hf] at h
  exact dvd_of_dvd_mul_arrowFunctions (fun _ => Iff.rfl) _ (hf ▸ arrowMinors_ne_zero f) h

end FurtherTheory.QuiverAzumaya

end
