import Canon.Lemmas.Surface.AnnulusExtension
import Mathlib.AlgebraicTopology.SimplicialObject.Basic

/-!
# Turns of discs with prescribed angles

Finitely many disjoint discs in an oriented surface can be turned about their centres by
prescribed angles which depend smoothly on the time, by diffeomorphisms which fix the complement
of the discs.  The angle of a nowhere zero smooth curve in the plane is a smooth function of the
time.
-/

open scoped Manifold ContDiff Real

open Set Function

noncomputable section

namespace FurtherProofs.DInvariant.Surface

open _root_.Surface

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- The map which turns the circle of square radius `u` about the origin by the angle `A u`. -/
def radialTurn (A : ℝ → ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((A (‖z‖ ^ 2) : ℝ) * Complex.I) * z

/-- A radial turn is undone by the turn of the opposite angles. -/
theorem radialTurn_neg (A : ℝ → ℝ) (z : ℂ) : radialTurn (-A) (radialTurn A z) = z := by
  have hn : ‖radialTurn A z‖ = ‖z‖ := by
    rw [radialTurn, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [radialTurn, hn, radialTurn, ← mul_assoc, ← Complex.exp_add, Pi.neg_apply,
    Complex.ofReal_neg, neg_mul, neg_add_cancel, Complex.exp_zero, one_mul]

/-- A radial turn keeps the centre. -/
theorem radialTurn_zero (A : ℝ → ℝ) : radialTurn A 0 = 0 := by rw [radialTurn, mul_zero]

/-- Radial turns by angles which depend smoothly on the time and the square radius are smooth in
the time and the point together. -/
theorem contDiff_radialTurn {A : ℝ → ℝ → ℝ} (hA : ContDiff ℝ ∞ fun q : ℝ × ℝ => A q.1 q.2) :
    ContDiff ℝ ∞ fun q : ℝ × ℂ => radialTurn (A q.1) q.2 :=
  (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
    (hA.comp (contDiff_fst.prodMk ((contDiff_norm_sq ℝ).comp contDiff_snd)))).mul
      contDiff_const)).mul contDiff_snd

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- One disc turned about its centre by angles which depend smoothly on the time and the radius
and vanish outside a smaller disc. -/
theorem exists_disc_turn_family (o : Manifold.Orientation (𝓡 2) S) {P : Set S} {e : ℂ → S}
    (he : Injective e) (hsm : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ e)
    (hbij : ∀ z, Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e z)) (hP : ∀ x ∈ P, x ∈ range e → x = e 0)
    {b : ℝ} (hb : 0 < b) {A : ℝ → ℝ → ℝ} (hA : ContDiff ℝ ∞ fun q : ℝ × ℝ => A q.1 q.2)
    (hAb : ∀ t u, b ≤ u → A t u = 0) :
    ∃ R : ℝ → S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S, (∀ t, (R t).toHomeomorph ∈ diffeoGroup o P) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun q : ℝ × S => R q.1 q.2) ∧
      (∀ t z, R t (e z) = e (radialTurn (A t) z)) ∧
      ∀ t x, x ∉ range e → R t x = x := by
  have hA' : ContDiff ℝ ∞ fun q : ℝ × ℝ => -A q.1 q.2 := hA.neg
  have hj := contDiff_radialTurn hA
  have hj' := contDiff_radialTurn (A := fun t => -A t) hA'
  let Φ : ℝ → ℂ ≃ₜ ℂ := fun t =>
    { toFun := radialTurn (A t)
      invFun := radialTurn (-A t)
      left_inv := radialTurn_neg _
      right_inv := fun z => by simpa using radialTurn_neg (-A t) z
      continuous_toFun := hj.continuous.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := hj'.continuous.comp (continuous_const.prodMk continuous_id) }
  have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun q : ℝ × ℂ => Φ q.1 q.2 :=
    hj.comp_contMDiff (contMDiff_fst.prodMk_space contMDiff_snd)
  have hΦ' : ∀ t, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Φ t).symm := fun t =>
    (hj'.comp (contDiff_const.prodMk contDiff_id)).contMDiff
  have hid : ∀ t z, z ∉ Metric.closedBall (0 : ℂ) (Real.sqrt b) → Φ t z = z := by
    intro t z hz
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
    have h1 : b ≤ ‖z‖ ^ 2 := by
      rw [← Real.sq_sqrt hb.le]
      gcongr
    change radialTurn (A t) z = z
    rw [radialTurn, hAb t _ h1, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
  have hK : Metric.closedBall (0 : ℂ) (Real.sqrt b) ≠ univ := fun h =>
    noncompact_univ ℂ (h ▸ isCompact_closedBall _ _)
  obtain ⟨F, hF, hFs, hFe, hFo⟩ := AnnulusExtension.exists_extend_family o (P := ∅) he hsm
    (isCompact_closedBall _ _) hK (fun _ _ => BoundarylessManifold.isInteriorPoint)
    (fun z _ => hbij z) (disjoint_empty _) hΦ hΦ' hid
  have hpres : ∀ t, F t ∈ diffeoGroup o P := by
    refine fun t => ⟨(hF t).1, ?_⟩
    change F t '' P = P
    have h : ∀ x ∈ P, F t x = x := by
      intro x hx
      by_cases hr : x ∈ range e
      · rw [hP x hx hr, hFe]
        exact congrArg e (radialTurn_zero _)
      · exact hFo t x hr
    rw [image_congr h, image_id']
  exact ⟨fun t => { toEquiv := (F t).toEquiv
                    contMDiff_toFun := (hF t).1.1.1
                    contMDiff_invFun := (hF t).1.1.2.1 },
    fun t => hpres t, hFs, hFe, hFo⟩

end FurtherProofs.DInvariant.Surface
