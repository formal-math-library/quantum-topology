/-
The two exceptional tubes of a weighted circle action on the 3-sphere.
-/
import Canon.Lemmas.Manifold3.SeifertInvariants.SphereOneTwo
import Canon.Lemmas.Manifold3.SeifertIsotopy.ExceptionalTube
import Canon.Lemmas.Manifold3.TorusKnotSurgery.SphereTubes
import Canon.Lemmas.Surface.PuncturedPlaneSphere

/-!
# The tubes of a weighted action

The orbits of `θ • (u, v) = (θ ^ a u, θ ^ b v)` on the 3-sphere, `a` and `b` coprime, form a
Seifert fibration over the 2-sphere.  The circle `u = 0` lies in a tube of type `(a, b)` and the
circle `v = 0` in one of type `(b, a)`; both are positive, and the complement of each is the core of
the other.

## Main results

* `Manifold3.WeightedAction.isTube_fst`, `Manifold3.WeightedAction.isTube_snd`: the tubes.
* `Manifold3.WeightedAction.isPositiveAt_rayPoint`,
  `Manifold3.WeightedAction.isPositiveAt_swap_rayPoint`: they are positive.
* `Manifold3.WeightedAction.isOfType_fibreSpace`: the space of fibres.
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace Manifold3.WeightedAction

open SphereOneTwo (E4 S3 point point_eq planePoint frameAt_point contDiff_planePoint
  contDiff_conj_planePoint contDiff_exp det_pack)

variable {S : SeifertFibration S3} {p : ℤ} {q : ℕ}

/-- A tube given near its core by a `C¹` map with a positive frame is positive. -/
theorem isPositiveAt_of_frame {φ : ℂ × Circle → S3} (h : S.IsTube p q φ) {F : (Fin 3 → ℝ) → E4}
    (hFd : ContDiff ℝ 1 F) (hF : ∀ y, (φ (planePoint y / 2, Circle.exp (y 2)) : E4) = F y)
    (hdet : 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det (SphereTube.frameAt F)) :
    IsPositiveAt (Manifold.sphereOrientation 3) φ (0, 1) :=
  (h.isPositive_toFibredTube_iff one_half_pos).1 (SphereTube.exists_chart_sphereOrientation _ hFd
    (fun y => hF y ▸ Subtype.property _) (fun y _ => (congrArg (fun z => (φ (z, _) : E4)) (by
      simp [planePoint]; ring)).trans (hF y)) hdet)

/-- The tube around the circle `u = 0` is positive. -/
theorem isPositiveAt_rayPoint (h : S.IsTube p q fun c => rayPoint c.1 c.2) :
    IsPositiveAt (Manifold.sphereOrientation 3) (fun c => rayPoint c.1 c.2) (0, 1) := by
  have h0 : ∀ y : Fin 3 → ℝ, 0 < Complex.normSq (planePoint y / 2) +
      Complex.normSq (conj (Complex.exp (y 2 * Complex.I))) := fun y => by
    rw [Complex.normSq_conj, ← Circle.coe_exp, Circle.normSq_coe]
    positivity [Complex.normSq_nonneg (planePoint y / 2)]
  obtain ⟨hd, hf⟩ := frameAt_point (A := ![1 / 2, Complex.I / 2, 0]) (B := ![0, 0, -Complex.I]) h0
    (fun y => by
      rw [Complex.normSq_conj, ← Circle.coe_exp, Circle.normSq_coe, Complex.normSq_apply]
      simp [planePoint]; ring)
    (contDiff_planePoint.div_const 2) (Complex.conjCLE.contDiff.comp contDiff_exp)
    (fun i => by
      fin_cases i
      · simpa [planePoint] using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.div_const (2 : ℂ))
      · simpa [planePoint] using
          (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).div_const (2 : ℂ))
      · simpa [planePoint] using hasDerivAt_const (0 : ℝ) (0 : ℂ))
    (fun i => by
      fin_cases i
      · simpa using hasDerivAt_const (0 : ℝ) (1 : ℂ)
      · simpa using hasDerivAt_const (0 : ℝ) (1 : ℂ)
      · simpa [Function.comp_def] using Complex.conjCLE.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp)
  refine isPositiveAt_of_frame h hd (fun y => ?_) ?_
  · refine congrArg Subtype.val (point_eq (h0 y) (c := (√(1 + ‖planePoint y / 2‖ ^ 2))⁻¹)
      (by positivity) ?_ ?_)
    · show planePoint y / 2 / _ = _
      push_cast
      ring
    · show conj ((Circle.exp (y 2) : ℂ) / _) = _
      rw [Circle.coe_exp, map_div₀, Complex.conj_ofReal]
      push_cast
      ring
  · rw [hf, det_pack]
    simp [planePoint, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

/-- The tube around the circle `v = 0` is positive. -/
theorem isPositiveAt_swap_rayPoint (h : S.IsTube p q fun c => swapCoord (rayPoint c.1 c.2)) :
    IsPositiveAt (Manifold.sphereOrientation 3) (fun c => swapCoord (rayPoint c.1 c.2)) (0, 1) := by
  have h0 : ∀ y : Fin 3 → ℝ, 0 < Complex.normSq (Complex.exp (y 2 * Complex.I)) +
      Complex.normSq (conj (planePoint y) / 2) := fun y => by
    rw [← Circle.coe_exp, Circle.normSq_coe]
    positivity [Complex.normSq_nonneg (conj (planePoint y) / 2)]
  obtain ⟨hd, hf⟩ := frameAt_point (A := ![0, 0, Complex.I]) (B := ![1 / 2, -Complex.I / 2, 0]) h0
    (fun y => by
      rw [← Circle.coe_exp, Circle.normSq_coe, Complex.normSq_apply]
      simp [planePoint]; ring)
    contDiff_exp (contDiff_conj_planePoint.div_const 2)
    (fun i => by
      fin_cases i
      · simpa using hasDerivAt_const (0 : ℝ) (1 : ℂ)
      · simpa using hasDerivAt_const (0 : ℝ) (1 : ℂ)
      · simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp)
    (fun i => by
      fin_cases i
      · simpa [planePoint] using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.div_const (2 : ℂ))
      · simpa [planePoint] using
          (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (-Complex.I)).div_const (2 : ℂ))
      · simpa [planePoint] using hasDerivAt_const (0 : ℝ) (0 : ℂ))
  refine isPositiveAt_of_frame h hd (fun y => ?_) ?_
  · refine congrArg Subtype.val (point_eq (h0 y) (c := (√(1 + ‖planePoint y / 2‖ ^ 2))⁻¹)
      (by positivity) ?_ ?_)
    · show (Circle.exp (y 2) : ℂ) / _ = _
      rw [Circle.coe_exp]
      push_cast
      ring
    · show conj (planePoint y / 2 / _) = _
      rw [map_div₀, map_div₀, Complex.conj_ofReal, map_ofNat]
      push_cast
      ring
  · rw [hf, det_pack]
    simp [planePoint, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    norm_num

section

variable {a b : ℕ} (hS : ∀ x y, S.fibres.r x y ↔ IsOrbit a b x y) (hab : a.Coprime b)

include hS hab in
/-- The tube of type `(a, b)` around the circle `u = 0`. -/
theorem isTube_fst (hb : b ≠ 0) : S.IsTube a b fun c => rayPoint c.1 c.2 :=
  ⟨isOpenEmbedding_rayPoint, Nat.isCoprime_iff_coprime.2 hab, hb, fun c x => by
    simp only [hS, isOrbit_rayPoint_iff, tubeAct, zpow_natCast]⟩

include hS hab in
/-- The tube of type `(b, a)` around the circle `v = 0`. -/
theorem isTube_snd (ha : a ≠ 0) : S.IsTube b a fun c => swapCoord (rayPoint c.1 c.2) := by
  refine ⟨swapCoord.isOpenEmbedding.comp isOpenEmbedding_rayPoint,
    Nat.isCoprime_iff_coprime.2 hab.symm, ha, fun c x => ?_⟩
  have hsw : ∀ y y', IsOrbit a b (swapCoord y) (swapCoord y') ↔ IsOrbit b a y y' := fun y y' =>
    exists_congr fun θ => ⟨fun ⟨h₁, h₂⟩ => ⟨h₂, h₁⟩, fun ⟨h₁, h₂⟩ => ⟨h₂, h₁⟩⟩
  obtain ⟨x', rfl⟩ := swapCoord.surjective x
  simp only [hS, hsw, isOrbit_rayPoint_iff, tubeAct, zpow_natCast, swapCoord.injective.eq_iff]

/-- The circle `v = 0` is what the tube around `u = 0` leaves out. -/
theorem mem_range_rayPoint_iff {x : S3} :
    x ∈ range (fun c : ℂ × Circle => rayPoint c.1 c.2) ↔ sndCoord x ≠ 0 := by
  constructor
  · rintro ⟨c, rfl⟩
    exact (rayHomeomorph.symm c).2
  · exact fun hx => ⟨rayHomeomorph ⟨x, hx⟩, congrArg Subtype.val (rayHomeomorph.symm_apply_apply _)⟩

/-- The curve of degrees `(x, -y)` around `v = 0` is the curve of degrees `(y, -x)` around
`u = 0`, over the inverse direction. -/
theorem swap_tubeSectionPoint (hb : b ≠ 0) (x y : ℤ) {v : ℂ} (hv : v ≠ 0) :
    ∃ v' : ℂ, v' ≠ 0 ∧
      swapCoord (rayPoint (tubeSectionPoint a x (-y) v).1 (tubeSectionPoint a x (-y) v).2) =
        rayPoint (tubeSectionPoint b y (-x) v').1 (tubeSectionPoint b y (-x) v').2 := by
  set t : ℝ := ‖v‖ ^ (a : ℝ)⁻¹ with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos (norm_pos_iff.2 hv) _
  set d : Circle := Jordan.dir v
  have h0 : (0 : ℝ) < t⁻¹ ^ b := by positivity
  refine ⟨((t⁻¹ ^ b : ℝ) : ℂ) * (d⁻¹ : Circle),
    mul_ne_zero (Complex.ofReal_ne_zero.2 h0.ne') (Circle.coe_ne_zero _), ?_⟩
  have hn : ‖((t⁻¹ ^ b : ℝ) : ℂ) * (d⁻¹ : Circle)‖ ^ (b : ℝ)⁻¹ = t⁻¹ := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg h0.le,
      Real.pow_rpow_inv_natCast (inv_pos.2 ht0).le hb]
  have hd : Jordan.dir (((t⁻¹ ^ b : ℝ) : ℂ) * (d⁻¹ : Circle)) = d⁻¹ := Jordan.dir_ofReal_mul h0 _
  have hs : √(1 + t⁻¹ ^ 2) = t⁻¹ * √(1 + t ^ 2) := by
    rw [← Real.sqrt_sq (inv_pos.2 ht0).le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq
      (inv_pos.2 ht0).le]
    congr 1
    field_simp
    ring
  have hR : ((√(1 + t ^ 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht0.ne'
  have hz : ∀ (r : ℝ) (w : Circle), 0 < r → ‖(r : ℂ) * w‖ = r := fun r w hr => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have e1 : tubeSectionPoint a x (-y) v = ((t : ℂ) * (d ^ x : Circle), d ^ (-y)) := rfl
  have e2 : tubeSectionPoint b y (-x) (((t⁻¹ ^ b : ℝ) : ℂ) * (d⁻¹ : Circle)) =
      (((t⁻¹ : ℝ) : ℂ) * (d ^ (-y) : Circle), d ^ x) := by
    rw [tubeSectionPoint, hn, hd]
    simp
  rw [e1, e2]
  refine ext_coord ?_ ?_
  · show ((d ^ (-y) : Circle) : ℂ) / (√(1 + ‖(t : ℂ) * (d ^ x : Circle)‖ ^ 2) : ℝ) =
      ((t⁻¹ : ℝ) : ℂ) * (d ^ (-y) : Circle) /
        (√(1 + ‖((t⁻¹ : ℝ) : ℂ) * (d ^ (-y) : Circle)‖ ^ 2) : ℝ)
    rw [hz _ _ ht0, hz _ _ (inv_pos.2 ht0), hs]
    push_cast
    field_simp
  · show (t : ℂ) * (d ^ x : Circle) / (√(1 + ‖(t : ℂ) * (d ^ x : Circle)‖ ^ 2) : ℝ) =
      ((d ^ x : Circle) : ℂ) / (√(1 + ‖((t⁻¹ : ℝ) : ℂ) * (d ^ (-y) : Circle)‖ ^ 2) : ℝ)
    rw [hz _ _ ht0, hz _ _ (inv_pos.2 ht0), hs]
    push_cast
    field_simp

include hS hab in
/-- **The space of fibres of a weighted action** is a 2-sphere. -/
theorem isOfType_fibreSpace (ha : a ≠ 0) (hb : b ≠ 0) :
    Surface.IsOfType (Quotient S.fibres) 0 0 0 := by
  have hab' : IsCoprime (a : ℤ) b := Nat.isCoprime_iff_coprime.2 hab
  have h : ∀ x y, S.fibres x y ↔ orbitMap a b x = orbitMap a b y := fun x y =>
    (hS x y).trans (orbitMap_eq_iff hab' (by exact_mod_cast ha) (by exact_mod_cast hb)).symm
  let f : Quotient S.fibres → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    Quotient.lift (orbitMap a b) fun _ _ hxy => (h _ _).1 hxy
  have hf : Function.Bijective f :=
    ⟨fun q q' => Quotient.inductionOn₂ q q' fun _ _ hxy => Quotient.sound ((h _ _).2 hxy),
      fun P => let ⟨x, hx⟩ := orbitMap_surjective hab' P; ⟨Quotient.mk _ x, hx⟩⟩
  exact Surface.isOfType_of_homeomorph_standard ((Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective f hf) ((continuous_orbitMap a b).quotient_lift _)).trans
      (Homeomorph.setCongr Surface.standard_zero_eq_sphere.symm))

end

end Manifold3.WeightedAction
