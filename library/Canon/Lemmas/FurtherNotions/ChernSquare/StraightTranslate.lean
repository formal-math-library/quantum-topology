/-
Translates of straight triangles on the torus of two angles.
-/
import Canon.Lemmas.FurtherTheory.LensDegree.StraightDiagram
import Canon.Lemmas.FurtherTheory.LensDegree.StraightTriangle
import Canon.Lemmas.FurtherTheory.PositiveFraming.UnknotShift

/-!
# Translates of straight triangles

A straight triangle with its sides on three straight circles of the torus of two angles has affine
angles on its sides.  So two such triangles with the same corners differ by the periodic domain
whose boundary counts the turns between their sides.

## Main results

* `FurtherNotions.ChernSquare.isBoundaryLift_sides`: the angles on the sides.
* `FurtherNotions.ChernSquare.exists_isTranslatedBy`: the domain between two triangles.
-/

open scoped Real
open Set HeegaardFloer HeegaardFloer.AngleTorus HeegaardFloer.CurveFamily HeegaardFloer.ModelDisk
  HeegaardFloer.PlaneModel

noncomputable section

namespace FurtherNotions.ChernSquare

open FloerAnalysis FloerAnalysis.LensDiagram TriangleModel PlaneTriangle StraightTriangle

variable {α β γ : Circle → AngleTorus} {ua ub uc : ℂ} {p v w : ℂ}

/-- The triangle as a disk of the first symmetric product. -/
def symDisk (p v w : ℂ) : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1) :=
  (torusSym.toHomeomorph : C(Fin 1 → AngleTorus, SymmetricProductSpace AngleTorus 1)).comp
    (disk p v w)

/-- A side of a triangle on a straight circle has affine angles. -/
theorem isBoundaryLift_side {u : ℂ} (hγ : IsStraight γ u) {q : ℂ} {θ l : ℝ}
    (hq : γ (Circle.exp θ) = proj q) {t₀ t₁ : ℝ} {σ : ℝ → ℝ} (hσ : Continuous σ)
    (h : ∀ r ∈ Icc t₀ t₁, framePoint p v w (triangleDisk (circlePt r)) = q + (σ r * l) • u) :
    IsBoundaryLift (fun _ : Fin 1 => γ) (symDisk p v w) t₀ t₁ fun _ r => θ + σ r * l := by
  refine ⟨fun _ => (continuous_const.add (hσ.mul continuous_const)).continuousOn, fun r hr => ?_⟩
  have e : diskExtension (symDisk p v w) (Complex.exp (r * Complex.I)) =
      SymmetricProductSpace.mk fun _ => disk p v w (circlePt r) 0 :=
    VietaModel.diskExtension_exp_eq _ r
  rw [e]
  refine congrArg _ (funext fun _ => ?_)
  show γ (Circle.exp (θ + σ r * l)) = proj (framePoint p v w (triangleDisk (circlePt r)))
  rw [Circle.exp_add, hγ.apply_mul_exp hq, h r hr]

/-- The angles on the three sides of a straight triangle with its sides on straight circles. -/
theorem isBoundaryLift_sides (ha : IsStraight α ua) (hb : IsStraight β ub) (hc : IsStraight γ uc)
    {la lb lc θa θb θc : ℝ} (hv : v = la • ua) (hw : w = lb • ub) (hwv : w - v = lc • uc)
    (ea : α (Circle.exp θa) = proj p) (eb : β (Circle.exp θb) = proj (p + w))
    (ec : γ (Circle.exp θc) = proj (p + v)) :
    IsBoundaryLift (fun _ : Fin 1 => α) (symDisk p v w) (-(π / 2)) (π / 2)
      (fun _ r => θa + (triangleDisk (circlePt r)).re * la) ∧
    IsBoundaryLift (fun _ : Fin 1 => γ) (symDisk p v w) (π / 2) π
      (fun _ r => θc + (triangleDisk (circlePt r)).im * lc) ∧
    IsBoundaryLift (fun _ : Fin 1 => β) (symDisk p v w) π (3 * π / 2)
      (fun _ r => θb + ((triangleDisk (circlePt r)).im - 1) * lb) := by
  have hπ := Real.pi_pos
  have hd : Continuous fun r : ℝ => triangleDisk (circlePt r) :=
    triangleDisk.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
  have edge := fun r => triangleDisk_mem (circlePt r) (norm_circlePt r)
  refine ⟨isBoundaryLift_side ha ea (Complex.continuous_re.comp hd) fun r hr => ?_,
    isBoundaryLift_side hc ec (Complex.continuous_im.comp hd) fun r hr => ?_,
    isBoundaryLift_side hb eb ((Complex.continuous_im.comp hd).sub continuous_const)
      fun r hr => ?_⟩
  · have e : (triangleDisk (circlePt r)).im = 0 :=
      (edge r).1 (by rw [re_circlePt]; exact cos_nonneg_of_mem hr)
    rw [framePoint, e, hv]
    simp [mul_assoc]
  · have e : (triangleDisk (circlePt r)).re + (triangleDisk (circlePt r)).im = 1 :=
      (edge r).2.1 (by rw [re_circlePt]; exact cos_nonpos_of_mem ⟨hr.1, by linarith [hr.2]⟩)
        (by rw [im_circlePt]; exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hr.1]) hr.2)
    rw [framePoint, mul_smul, ← hwv, eq_sub_of_add_eq e]
    simp
    ring
  · have e : (triangleDisk (circlePt r)).re = 0 :=
      (edge r).2.2 (by rw [re_circlePt]; exact cos_nonpos_of_mem ⟨by linarith [hr.1], hr.2⟩)
        (by rw [im_circlePt, show Real.sin r = -Real.sin (r - π) by simp [Real.sin_sub_pi]]
            exact neg_nonpos.2 (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hr.1])
              (by linarith [hr.2])))
    rw [framePoint, mul_smul, ← hw, e]
    simp
    ring

variable {z x y t : AngleTorus} {p' v' w' : ℂ}

/-- **Straight triangles with the same corners are translates** by the domain whose boundary counts
the turns of their sides. -/
theorem exists_isTranslatedBy
    (hT : IsPointedTriple (fun _ : Fin 1 => α) (fun _ => β) (fun _ => γ) z)
    (hα : IsStraight α ua) (hβ : IsStraight β ub) (hγ : IsStraight γ uc)
    (T : IsStraightTriangle (range α) (range β) (range γ) x y t p v w)
    (T' : IsStraightTriangle (range α) (range β) (range γ) x y t p' v' w') {la lb lc : ℝ}
    {ma mb mc : ℤ} (hv : v = la • ua) (hw : w = lb • ub) (hwv : w - v = lc • uc)
    (hv' : v' = (la + ma * (2 * π)) • ua) (hw' : w' = (lb - mb * (2 * π)) • ub)
    (hwv' : w' - v' = (lc + mc * (2 * π)) • uc) :
    ∃ R, HasPeriodicBoundary (fun _ : Fin 1 => α) (fun _ => β) (fun _ => γ) z R (fun _ => ma)
      (fun _ => mb) (fun _ => mc) ∧ IsTranslatedBy (a := fun _ : Fin 1 => α) (b := fun _ => β)
        (c := fun _ => γ) T.triangleClass T'.triangleClass R := by
  obtain ⟨θa, ea⟩ : ∃ θ, α (Circle.exp θ) = x := by
    obtain ⟨s, hs⟩ := T.first 0
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
    exact ⟨θ, by rw [hs, ← T.proj_left]; simp⟩
  obtain ⟨θb, eb⟩ : ∃ θ, β (Circle.exp θ) = y := by
    obtain ⟨s, hs⟩ := T.second 1
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
    exact ⟨θ, by rw [hs, ← T.proj_top]; simp⟩
  obtain ⟨θc, ec⟩ : ∃ θ, γ (Circle.exp θ) = t := by
    obtain ⟨s, hs⟩ := T.third 0
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
    exact ⟨θ, by rw [hs, ← T.proj_right]; simp⟩
  obtain ⟨a1, c1, b1⟩ := isBoundaryLift_sides hα hβ hγ hv hw hwv (ea.trans T.proj_left.symm)
    (eb.trans T.proj_top.symm) (ec.trans T.proj_right.symm)
  obtain ⟨a2, c2, b2⟩ := isBoundaryLift_sides hα hβ hγ hv' hw' hwv' (ea.trans T'.proj_left.symm)
    (eb.trans T'.proj_top.symm) (ec.trans T'.proj_right.symm)
  obtain ⟨h0, h1, hI⟩ := triangleMap_corners
  have e0 : triangleDisk (circlePt (-(π / 2))) = 0 := by
    rw [triangleDisk_apply, coe_circlePt, exp_neg_pi_div_two_mul_I, h0]
  have e0' : triangleDisk (circlePt (3 * π / 2)) = 0 := by
    rw [triangleDisk_apply, coe_circlePt, exp_three_pi_div_two_mul_I, h0]
  have e1 : triangleDisk (circlePt (π / 2)) = 1 := by
    rw [triangleDisk_apply, coe_circlePt_pi_div_two, h1]
  have eI : triangleDisk (circlePt π) = Complex.I := by
    rw [triangleDisk_apply, coe_circlePt, Complex.exp_pi_mul_I, hI]
  have H : HasTurnedLifts (fun _ : Fin 1 => α) (fun _ => β) (fun _ => γ) (symDisk p v w)
      (symDisk p' v' w') _ _ _ _ _ _ (fun _ => ma) (fun _ => mb) (fun _ => mc) :=
    ⟨a1, c1, b1, a2, c2, b2, fun _ => by simp [e0], fun _ => by simp [e1], fun _ => by simp [eI],
      fun _ => by simp [e1]; ring, fun _ => by simp [eI]; ring, fun _ => by simp [e0']; ring⟩
  exact H.exists_isTranslatedBy hT T.isWhitneyTriangle T'.isWhitneyTriangle

end FurtherNotions.ChernSquare
