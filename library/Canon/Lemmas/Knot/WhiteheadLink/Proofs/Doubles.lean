/-
Every pattern that forms the Whitehead link with the unknot gives the Whitehead doubles.
-/
import Canon.Knot.WhiteheadDouble
import Canon.Lemmas.Knot.ClaspCurve
import Canon.Lemmas.Knot.Proofs.SatelliteOfLink
import Canon.Lemmas.Knot.WhiteheadLink.Exterior
import Canon.Lemmas.Knot.WhiteheadLink.Symmetry

/-!
# Whitehead doubles and the Whitehead link

A Whitehead double is made from a knot in the exterior of the unknot that forms a Whitehead link
with the unknot.  Whichever such knot is taken, the doubles are the same.

## Main results

* `Knot.isWhiteheadDouble_iff_of_isDiagramOfSphere`
-/

open Metric (sphere)
open scoped Manifold ContDiff

namespace Knot

open SphereTube Published3 WhiteheadLink

/-- The unknot and the Whitehead clasp in its exterior form a link. -/
theorem exists_link_whiteheadClasp (b : Bool) :
    ∃ L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
      (∀ s, L 0 s = greatCircle 0 s) ∧ ∀ s, L 1 s = complementaryTube 0 (whiteheadClasp b s) := by
  have hπ := Real.pi_pos
  let J := complementaryTube.claspKnot 0 (3 * Real.pi / 2) (1 / 2) (1 / 4)
    (if b then 1 / 4 else -(1 / 4)) (by positivity) (by linarith) (by linarith) (by norm_num)
    (by split_ifs <;> norm_num)
  have hJ : ∀ s, J 0 s = complementaryTube 0 (whiteheadClasp b s) := fun s =>
    congrArg (complementaryTube 0) (Prod.ext rfl (Complex.ext
      (by simp only [whiteheadClasp]; ring)
      (by simp only [whiteheadClasp]; split_ifs <;> ring)))
  have hne : ∀ s t, greatCircle 0 s ≠ J 0 t := fun s t h => by
    refine lastCoords_complementaryTube_ne (whiteheadClasp b t) ?_
    rw [← hJ, ← h, coe_greatCircle, lastCoords_apply]
    exact Complex.ext (by simp) (by simp)
  exact ⟨{
    isManifold := J.isManifold
    t2Space := J.t2Space
    toFun := fun i s => if i = 0 then greatCircle 0 s else J 0 s
    contMDiff' := fun i => by
      split_ifs
      exacts [greatCircle.contMDiff 0, J.contMDiff 0]
    periodic' := fun i s => by
      split_ifs
      exacts [greatCircle.periodic 0 s, J.periodic 0 s]
    mfderiv_ne_zero' := fun i s => by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      exacts [greatCircle.mfderiv_ne_zero 0 s, J.mfderiv_ne_zero 0 s]
    injective' := fun i j s t h => by
      split_ifs at h with hi hj hj
      · exact ⟨hi.trans hj.symm, (greatCircle.injective h).2⟩
      · exact absurd h (hne s t)
      · exact absurd h.symm (hne t s)
      · exact ⟨by omega, (J.injective h).2⟩ }, fun s => rfl, hJ⟩

/-- **Whitehead doubles from the Whitehead link.**  Let `P` be a closed curve in the exterior of the
unknot, a solid torus, that forms a Whitehead link with the unknot.  The `t`-twisted Whitehead
doubles of a knot `K` are the images of `P`, twisted `t` times, under the zero-framed tubes of `K`
that preserve orientation. -/
theorem isWhiteheadDouble_iff_of_isDiagramOfSphere {b : Bool} {P : ℝ → ℝ × ℂ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (h0 : ∀ s, L 0 s = greatCircle 0 s) (h1 : ∀ s, L 1 s = complementaryTube 0 (P s))
    (hL : ∃ o, (standard b).IsDiagramOfSphere o L)
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (t : ℤ)
    (D : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsWhiteheadDouble o K t b D ↔
      ∃ T : Tube K, T.IsZeroFramed ∧ T.PreservesOrientation o ∧
        ∃ D' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
          (∀ s, D' 0 s = T 0 ((P s).1, Complex.exp (t * (P s).1 * Complex.I) * (P s).2)) ∧
            D.IsotopicB D' := by
  obtain ⟨M, hM0, hM1⟩ := exists_link_whiteheadClasp b
  have h := isotopicB_of_isDiagramOfSphere (exists_isDiagramOfSphere_greatCircle b hM0 hM1) hL
  have key : ∀ {T : Tube K} {P Q : ℝ → ℝ × ℂ}
      {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}, L.IsotopicB L' →
      (∀ s, L 0 s = greatCircle 0 s) → (∀ s, L' 0 s = greatCircle 0 s) →
      (∀ s, L 1 s = complementaryTube 0 (P s)) → (∀ s, L' 1 s = complementaryTube 0 (Q s)) →
      (∃ D' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        (∀ s, D' 0 s = T 0 ((P s).1, Complex.exp (t * (P s).1 * Complex.I) * (P s).2)) ∧
          D.IsotopicB D') →
      ∃ D' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        (∀ s, D' 0 s = T 0 ((Q s).1, Complex.exp (t * (Q s).1 * Complex.I) * (Q s).2)) ∧
          D.IsotopicB D' := by
    rintro T P Q L L' h h0 h0' hP hQ ⟨D', hD', hD⟩
    have hT : ∀ p : ℝ × ℂ, T.twist (fun _ => t) 0 p =
        T 0 (p.1, Complex.exp (t * p.1 * Complex.I) * p.2) := fun p =>
      T.twist_apply (fun _ => t) 0 p.1 p.2
    obtain ⟨D'', h2, h3⟩ := exists_isotopicB_of_complementaryTube (T.twist fun _ => t)
      (P := fun _ => P) (Q := fun _ => Q) h h0 h0'
      (fun i s => by obtain rfl := Subsingleton.elim i 0; exact hP s)
      (fun i s => by obtain rfl := Subsingleton.elim i 0; exact hQ s) (D := D') fun i s => by
        obtain rfl := Subsingleton.elim i 0
        rw [hD', hT]
    exact ⟨D'', fun s => by rw [h2, hT], hD.trans h3⟩
  exact exists_congr fun T => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨key h hM0 h0 hM1 h1, key h.symm h0 hM0 h1 hM1⟩

end Knot
