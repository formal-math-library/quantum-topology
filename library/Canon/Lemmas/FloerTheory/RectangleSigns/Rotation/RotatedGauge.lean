/-
Gauges of rotated triangles.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.GaugeGlue.Turn
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.Change
import Canon.Lemmas.FloerTheory.RectangleSigns.Rotation.RotatedRep

/-!
# Gauges of rotated triangles

A gauge of a triangle read at the rotated points is a gauge of the rotated representative for the
rotated framed tori: each edge and each end goes to the next one, and the speeds of a pair read in
the other order are negated.  The shift at the end `t → +∞` becomes the opposite shift of the
first angle, and the potential in the gauge is the rotated potential.

## Main results

* `FarFloer.Signs.IsTriangleGauge.rotate`: the rotated gauge.
* `FarFloer.Signs.IsTriangleGauge.gaugePotential_rotate`: its potential.
* `FloerTheory.RectangleSigns.turnFirst_neg_turnFirst`: opposite shifts cancel.
-/

open Set Complex HeegaardFloer FloerAnalysis.Orientation
open FloerAnalysis (cornerCoord cornerDeriv EndomorphismFamily planeMul planeMul_apply)
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Complex (equivRealProdCLM)
open FarFloer.Signs
open FarFloer.ContactIndependence (triangleStrip cornerPoint scaleBy IsOverTriangle)

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}

/-- **Opposite shifts of the first angle cancel.** -/
theorem turnFirst_neg_turnFirst (F : FramedTriple (d := d) Tα Tβ Tγ) (k : ℤ) :
    (F.turnFirst (-k)).turnFirst k = F := by
  obtain ⟨⟨fα, fβ, a⟩, bc, ac⟩ := F
  simp [FramedTriple.turnFirst, shiftAngle, shiftEnd_add, shiftEnd_zero]

/-- Two frames that differ by a rotation read one rotation from the two sides. -/
theorem mul_endRotation_one_sub {A B : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} {a b : Fin d → ℝ}
    (h : ∀ w, A w = B (FloerAnalysis.TR.endRotation a 1 w))
    (hb : FloerAnalysis.TR.endRotation b 1 = FloerAnalysis.TR.endRotation a 1) (s : ℝ) :
    B.restrictScalars ℝ * FloerAnalysis.TR.endRotation b (1 - s) =
      A.restrictScalars ℝ * FloerAnalysis.TR.endRotation (-b) s := by
  ext w : 1
  show B _ = A _
  rw [h, ← hb]
  refine congrArg B (funext fun i => ?_)
  show Complex.exp _ * w i = Complex.exp _ * (Complex.exp _ * w i)
  rw [← mul_assoc, ← Complex.exp_add]
  simp only [Pi.neg_apply, Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_one]
  ring_nf

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {x y v : X} {r : StripRep d X}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {ψ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v} {F : FramedTriple (d := d) Tα Tβ Tγ} {k : ℤ}
  {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- **A gauge read at the rotated points** is one of the rotated representative. -/
theorem _root_.FarFloer.Signs.IsTriangleGauge.rotate (hG : IsTriangleGauge F r x y v k G) (hr : IsOverTriangle r K ψ)
    (hK : IsComplexFamily K) :
    IsTriangleGauge ((rotatedTriple F).turnFirst (-k)) (rotatedRep r K) v x y 0
      (fun p => G (cornerCoord p)) := by
  obtain ⟨hl, hc, hrr⟩ := hG.endLimit_frameInChart hr hK
  obtain ⟨-, hyI, hvI⟩ := mem_inter_of_isOverTriangle hr
  have hneg : shiftEnd (-k) (-F.ac.angle v) = -shiftEnd k (F.ac.angle v) := by
    funext i
    simp only [shiftEnd, Pi.neg_apply]
    split_ifs <;> push_cast <;> ring
  have left : EndLimit (fun p => r.frameInChart v (cornerCoord p) * G (cornerCoord p))
      (fun s => (F.ac.frameα v).restrictScalars ℝ * FloerAnalysis.TR.endRotation
        (shiftEnd (-k) (-F.ac.angle v)) s) (-1) := by
    obtain ⟨e, T, he, hΦ⟩ := exists_cornerCoord_left
    have h := hrr.comp_near (η := -1) (σ := -1) he (v := (1, 0))
      (fun s hs => by constructor <;> simp <;> linarith [hs.1, hs.2]) (T₀ := T)
      (Φ := cornerCoord) fun p hp ht => by
        obtain ⟨hpt, e⟩ := hΦ p hp (by simpa using ht)
        exact ⟨by simpa using e, (mapsTo_cornerCoord hpt).1⟩
    refine h.congr_limit fun s _ => ?_
    rw [hneg, ← mul_endRotation_one_sub (F.ac.rotation v hvI) (endRotation_shiftEnd_one k _) s]
    simp [neg_add_eq_sub]
  have mid : EndLimit (fun q => r.frameInChart x (cornerCoord (cornerPoint q)) *
      G (cornerCoord (cornerPoint q))) (fun s => (F.ab.frameβ x).restrictScalars ℝ *
        FloerAnalysis.TR.endRotation (F.ab.angle x) s) (-1) := by
    obtain ⟨e, T, he, hΦ⟩ := exists_cornerCoord_corner
    have h := hl.comp_near (η := 1) (σ := -1) he (v := (0, Real.log 2 / π))
      (fun s hs => by simpa using hs) (T₀ := T) (Φ := cornerCoord ∘ cornerPoint) fun q hq ht => by
        obtain ⟨hpt, e⟩ := hΦ q hq (by simpa using ht)
        exact ⟨by simpa using e, (mapsTo_cornerCoord hpt).1⟩
    exact h.congr_limit fun s _ => by simp
  have right : EndLimit (fun p => r.frameInChart y (cornerCoord p) * G (cornerCoord p))
      (fun s => (F.bc.frameα y).restrictScalars ℝ *
        FloerAnalysis.TR.endRotation (shiftEnd 0 (-F.bc.angle y)) s) 1 := by
    obtain ⟨e, T, he, hΦ⟩ := exists_cornerCoord_right
    have h := hc.comp_near (η := -1) (σ := 1) he (v := (1, -(Real.log 2 / π)))
      (fun s hs => by constructor <;> simp <;> linarith [hs.1, hs.2]) (T₀ := T)
      (Φ := fun p => -p + ((1 : ℝ), -(Real.log 2 / π)) + e p) fun p hp ht => by
        obtain ⟨-, hs, -, -⟩ := hΦ p hp (by simpa using ht)
        exact ⟨by simp, hs⟩
    refine (h.congr_limit fun s _ => ?_).congr (T₀ := T) fun p hp ht => ?_
    · rw [shiftEnd_zero, ← mul_endRotation_one_sub (F.bc.rotation y hyI) rfl s]
      simp [neg_add_eq_sub]
    · rw [(hΦ p hp (by simpa using ht)).2.2.2]
      rfl
  refine ⟨hG.contDiffOn.comp FloerAnalysis.contDiffOn_cornerCoord mapsTo_cornerCoord,
    fun p hp => hG.bijective _ (mapsTo_cornerCoord hp),
    fun p hp w => hG.map_smul_I _ (mapsTo_cornerCoord hp) w, fun t w => ?_, fun t ht w => ?_,
    fun t ht w => ?_, left.convergesAtEnd, mid.convergesAtEnd, right.convergesAtEnd⟩
  · show r.frame (cornerCoord (1, t)) (G (cornerCoord (1, t)) w) =
      F.ac.frameβ (r.map (cornerCoord (1, t))) w
    obtain ⟨e, ht⟩ := FloerAnalysis.cornerCoord_right t
    rw [show cornerCoord (1, t) = (0, (cornerCoord (1, t)).2) from Prod.ext e rfl]
    exact hG.edge_upper _ ht w
  · show r.frame (cornerCoord (0, t)) (G (cornerCoord (0, t)) w) =
      F.ac.frameα (r.map (cornerCoord (0, t))) w
    rw [show cornerCoord (0, t) = (1, (cornerCoord (0, t)).2) from
      Prod.ext (FloerAnalysis.cornerCoord_fst_lower ht) rfl, hG.edge_one,
      F.frame_α _ (map_mem_of_image_eq (hr.2.2.2.2.1 _).1)]
  · show r.frame (cornerCoord (0, t)) (G (cornerCoord (0, t)) w) =
      F.bc.frameα (r.map (cornerCoord (0, t))) w
    obtain ⟨e, ht'⟩ := FloerAnalysis.cornerCoord_upper ht
    rw [show cornerCoord (0, t) = (0, (cornerCoord (0, t)).2) from Prod.ext e rfl,
      hG.edge_lower _ ht' w, F.frame_β _ (map_mem_of_image_eq ((hr.2.2.2.2.1 _).2.1 ht'))]

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- **The potential in a rotated gauge** is the rotated potential. -/
theorem _root_.FarFloer.Signs.IsTriangleGauge.gaugePotential_rotate
    (hG : IsTriangleGauge F r x y v k G) (hr : IsOverTriangle r K ψ)
    (hK : IsComplexFamily K) :
    EqOn (gaugePotential (rotatedRep r K) fun p => G (cornerCoord p))
      (rotatePotential (gaugePotential r G)) triangleStrip := by
  intro p hp
  have hq := mapsTo_cornerCoord hp
  set q := cornerCoord p
  set c := cornerDeriv 0 (equivRealProdCLM.symm p)
  have hin : ({0}ᶜ : Set (ℝ × ℝ)) ∈ 𝓝[strip] p :=
    nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hp.2)
  have hdG : DifferentiableWithinAt ℝ G strip q :=
    (differentiableWithinAt_inter (isOpen_compl_singleton.mem_nhds hq.2)).1
      ((hG.contDiffOn q hq).differentiableWithinAt (by simp))
  set D := fderivWithin ℝ G strip q
  have hd : fderivWithin ℝ (fun p => G (cornerCoord p)) strip p = D.comp (planeMul c) :=
    ((hasFDerivWithinAt_inter' hin).1 (hdG.hasFDerivWithinAt.comp p
      ((hasFDerivWithinAt_cornerCoord hp).mono inter_subset_left)
      fun x hx => (mapsTo_cornerCoord ⟨hx.1, hx.2⟩).1)).fderivWithin (uniqueDiffOn_strip p hp.1)
  have hlin : ∀ x y : ℝ, D (x, y) = x • D (1, 0) + y • D (0, 1) := fun x y => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp
  have hsb : ∀ A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      scaleBy (conj c) A = c.re • (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) - c.im • A := fun A => by
    ext v : 1
    simp [scaleBy, sub_eq_add_neg]
  set A := frameStructure r q
  have hA : A * A = -1 := triangleStructure_mul_self hr hq
  have hAA : ∀ v, A (A v) = -v := fun v => DFunLike.congr_fun hA v
  rw [gaugePotential_eq, hd]
  show Ring.inverse (G q) * (D (planeMul c (1, 0)) + A * D (planeMul c (0, 1)) +
      (scaleBy (conj c) (FarFloer.ContactIndependence.frameStructure r K q)).comp (r.potential q) *
        G q) = (scaleBy (conj c) (FloerAnalysis.Gauge.mulI d)).comp (gaugePotential r G q)
  rw [IsComplexFamily.frameStructure_eq hK hq, gaugePotential_eq, ← ContinuousLinearMap.mul_def,
    ← ContinuousLinearMap.mul_def, hsb, hsb, planeMul_apply, planeMul_apply]
  simp only [one_mul, zero_mul, sub_zero, add_zero, zero_sub, zero_add]
  rw [hlin c.re, hlin (-c.im), ← mul_assoc (c.re • (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) - _)]
  rw [show (c.re • (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) - c.im • FloerAnalysis.Gauge.mulI d) *
      Ring.inverse (G q) = Ring.inverse (G q) * (c.re • 1 - c.im • A) by
    ext v : 1
    have hj : Ring.inverse (G q) (A v) = FloerAnalysis.Gauge.mulI d (Ring.inverse (G q) v) :=
      DFunLike.congr_fun (hG.inverse_mul_frameStructure hr hq) v
    simp only [sub_apply, smul_apply, one_apply_eq_self, map_sub,
      map_smul, mul_apply_eq_comp, hj], mul_assoc (Ring.inverse (G q))]
  refine congrArg (Ring.inverse (G q) * ·) ?_
  ext v : 1
  simp only [A, D] at hAA ⊢
  simp only [mul_apply_eq_comp, sub_apply, add_apply, smul_apply, one_apply_eq_self, map_add,
    map_smul, hAA]
  module

end FloerTheory.RectangleSigns

end
