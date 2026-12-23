/-
The exteriors of cables are made of a pair of pants times the circle and simpler pieces.
-/
import Canon.Lemmas.Knot.Cable.GroupPieces
import Canon.Lemmas.Knot.GreatCircleFix
import Canon.Lemmas.Knot.TubeScaleLinking
import Canon.Lemmas.FurtherProofs.GraphManifold.CableTube
import Canon.Lemmas.FurtherProofs.GraphManifold.KnotExterior
import Canon.Lemmas.FurtherProofs.GraphManifold.PantsMaps
import Canon.Lemmas.FurtherProofs.GraphManifold.PantsSymmetry
import Canon.Lemmas.FurtherProofs.GraphManifold.SolidCoordinates

/-!
# The exterior of a cable

Let `C` be the curve of type `(p, q)` on the boundary torus of a tube `T` of the knot `K`, and let
`q v - p u = 1`.  The points of the tube off `K` are fibred by curves parallel to `C`, over the
orbit plane without `0`.  So the exterior of `C` consists of the pair of pants
`1/3 ≤ |z| ≤ 8/3`, `1/3 ≤ |z - 1|` of this plane times the circle, a solid torus about `K` and the
exterior of `K`.

## Main results

* `GraphManifold.Code.IsKnotExterior.cable`: the exterior of a cable, with the coordinates of its
  boundary torus.
* `GraphManifold.isKnotExterior_torusKnot`: the exterior of a torus knot.
-/

open Topology Manifold3 Metric Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.GraphManifold

/-! ### Orbit coordinates -/

/-- The point of `S¹ × ℂ` over the point `x.1` of the orbit plane: the gluing is applied to the
direction of `x.1` and to the place `x.2` on the fibre. -/
def orbitPoint (A : Gluing) (x : ℂ × Circle) : Circle × ℂ :=
  let y := A.homeo (Circle.exp (Complex.arg x.1), x.2)
  (y.1, ‖x.1‖ * y.2)

variable (A : Gluing)

/-- The distance from the core is that from the centre of the orbit plane. -/
theorem norm_orbitPoint_snd (x : ℂ × Circle) : ‖(orbitPoint A x).2‖ = ‖x.1‖ := by
  rw [orbitPoint, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_norm]

/-- The points over a circle about the centre of the orbit plane. -/
theorem orbitPoint_mul {r : ℝ} (hr : 0 < r) (x : Circle × Circle) :
    orbitPoint A (r * x.1, x.2) = ((A.homeo x).1, (r : ℂ) * (A.homeo x).2) := by
  rw [orbitPoint]
  dsimp only
  rw [Complex.arg_real_mul _ hr, Circle.exp_arg, norm_mul, Circle.norm_coe, mul_one,
    Complex.norm_real, Real.norm_of_nonneg hr.le]

/-- A complex number is the product of its norm and its direction. -/
theorem norm_mul_exp_arg (z : ℂ) : (‖z‖ : ℂ) * Circle.exp (Complex.arg z) = z := by
  rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]

/-- Different points over the orbit plane without its centre are different. -/
theorem injOn_orbitPoint : InjOn (orbitPoint A) {x | x.1 ≠ 0} := by
  rintro ⟨z, w⟩ hz ⟨z', w'⟩ hz' h
  have h1 : ‖z‖ = ‖z'‖ := by
    rw [← norm_orbitPoint_snd A (z, w), h, norm_orbitPoint_snd]
  have h2 : A.homeo (Circle.exp (Complex.arg z), w) =
      A.homeo (Circle.exp (Complex.arg z'), w') := by
    have h3 := congrArg Prod.snd h
    refine Prod.ext (congrArg Prod.fst h :) (Circle.ext ?_)
    simp only [orbitPoint] at h3
    rw [h1] at h3
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz')) h3
  obtain ⟨h3, h4⟩ := Prod.ext_iff.1 (A.homeo.injective h2)
  refine Prod.ext ?_ h4
  have h5 : Circle.exp (Complex.arg z) = Circle.exp (Complex.arg z') := h3
  change z = z'
  rw [← norm_mul_exp_arg z, ← norm_mul_exp_arg z', h1, h5]

/-- All points off the core lie over the orbit plane without its centre. -/
theorem exists_orbitPoint_eq {y : Circle × ℂ} (hy : y.2 ≠ 0) :
    ∃ x : ℂ × Circle, orbitPoint A x = y := by
  set x := A.homeo.symm (y.1, Circle.exp (Complex.arg y.2))
  refine ⟨(‖y.2‖ * x.1, x.2), ?_⟩
  rw [orbitPoint_mul A (norm_pos_iff.2 hy), A.homeo.apply_symm_apply, norm_mul_exp_arg]

/-- The point over a point of the orbit plane without its centre depends continuously on it. -/
theorem continuousOn_orbitPoint : ContinuousOn (orbitPoint A) {x | x.1 ≠ 0} := by
  have h1 : ContinuousOn (fun x : ℂ × Circle => Circle.exp (Complex.arg x.1)) {x | x.1 ≠ 0} := by
    refine Circle.isEmbedding_coe.isInducing.continuousOn_iff.2 ?_
    refine (continuousOn_fst.div (Complex.continuous_ofReal.comp_continuousOn continuousOn_fst.norm)
      fun x hx => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx)).congr fun x hx => ?_
    exact eq_div_of_mul_eq (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx))
      ((mul_comm _ _).trans (norm_mul_exp_arg x.1))
  have h2 := A.homeo.continuous.comp_continuousOn (h1.prodMk continuousOn_snd)
  exact h2.fst.prodMk ((Complex.continuous_ofReal.comp_continuousOn continuousOn_fst.norm).mul
    (continuous_subtype_val.comp_continuousOn h2.snd))

/-! ### The zero-framed tube -/

variable {p q u v : ℤ} {K C : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {T : Knot.Tube K}

/-- The gluing between the orbit coordinates of the torus and the directions along and around the
knot. -/
def cableGluing (h : q * v - p * u = 1) : Gluing :=
  ⟨!![u, q; v, p], by rw [Matrix.det_fin_two_of]; linarith⟩

/-- The tube of the cable in orbit coordinates. -/
theorem cableTube_apply {κ : ℝ} (hC : T.IsTorusCurve p q C) (h : q * v - p * u = 1) (h0 : 0 < κ)
    (h1 : κ < 1) (t : ℝ) (y : ℂ) : cableTube hC h h0 h1 0 (t, y) =
      T.solidMap (orbitPoint (cableGluing h) (1 + κ * Knot.radialShrink 1 y, Circle.exp t)) := by
  change T 0 (cableCoord p q u v κ (t, y)) = _
  rw [cableCoord_apply h0 h1, ← T.solidMap_exp]
  congr 1
  set z := 1 + κ * Knot.radialShrink 1 y
  have h2 (m n : ℤ) : Circle.exp (m * Complex.arg z + n * t) =
      Circle.exp (Complex.arg z) ^ m * Circle.exp t ^ n := by
    rw [← Circle.exp_zsmul, ← Circle.exp_zsmul, ← Circle.exp_add, zsmul_eq_mul, zsmul_eq_mul]
  refine Prod.ext (h2 u q) ?_
  change _ = (‖z‖ : ℂ) * (Circle.exp (Complex.arg z) ^ v * Circle.exp t ^ p : Circle)
  rw [← h2, Circle.coe_exp]

/-- The radius of the disc of the tube is positive. -/
theorem sqrt_two_div_three_pos : 0 < √2 / 3 := by positivity

/-- The radius of the disc of the tube is less than `1`. -/
theorem sqrt_two_div_three_lt_one : √2 / 3 < 1 := by
  rw [div_lt_one (by norm_num), Real.sqrt_lt' (by norm_num)]
  norm_num

/-- The zero-framed tube of the curve of type `(p, q)` whose solid torus lies over the disc of
radius `1 / 3` about `1`. -/
def zeroTube (hC : T.IsTorusCurve p q C) (h : q * v - p * u = 1) : Knot.Tube C :=
  (cableTube hC h sqrt_two_div_three_pos sqrt_two_div_three_lt_one).twist fun _ => -(p * q)

/-- The zero-framed tube in orbit coordinates. -/
theorem zeroTube_apply (hC : T.IsTorusCurve p q C) (h : q * v - p * u = 1) (t : ℝ) (y : ℂ) :
    zeroTube hC h 0 (t, (Circle.exp t ^ (p * q) : Circle) * y) =
      T.solidMap (orbitPoint (cableGluing h)
        (1 + (√2 / 3 : ℝ) * Knot.radialShrink 1 y, Circle.exp t)) := by
  rw [zeroTube, Knot.Tube.twist_apply,
    ← cableTube_apply hC h sqrt_two_div_three_pos sqrt_two_div_three_lt_one]
  congr 2
  rw [← mul_assoc, ← Circle.exp_zsmul, Circle.coe_exp, ← Complex.exp_add]
  convert one_mul y
  rw [← Complex.exp_zero]
  congr 1
  rw [zsmul_eq_mul]
  push_cast
  ring

/-- The points of the boundary of the zero-framed tube. -/
theorem exteriorTorus_zeroTube (hC : T.IsTorusCurve p q C) (h : q * v - p * u = 1)
    (x : Circle × Circle) :
    (exteriorTorus (zeroTube hC h) (Torus.monomialMap !![0, 1; -1, p * q] x) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        T.solidMap (orbitPoint (cableGluing h) (1 + 1 / 3 * (x.1⁻¹ : Circle), x.2)) := by
  have h1 : Torus.monomialMap !![0, 1; -1, p * q] x = (x.2, x.2 ^ (p * q) * x.1⁻¹) := by
    rw [Torus.monomialMap_apply]
    simp [mul_comm]
  have h2 := zeroTube_apply hC h (Complex.arg x.2) (x.1⁻¹ : Circle)
  rw [Circle.exp_arg] at h2
  rw [h1]
  refine Eq.trans ?_ (h2.trans ?_)
  · change zeroTube hC h 0 (Complex.arg x.2, ((x.2 ^ (p * q) * x.1⁻¹ : Circle) : ℂ)) = _
    rw [Circle.coe_mul]
  · congr 4
    rw [Knot.radialShrink, Complex.normSq_eq_norm_sq, Circle.norm_coe, Complex.real_smul,
      ← mul_assoc, ← Complex.ofReal_mul]
    have h3 : √2 / 3 * (√(1 + 1 * 1 ^ 2))⁻¹ = 1 / 3 := by
      norm_num
      field_simp
    rw [h3]
    push_cast
    rfl

/-- The disc of radius `1 / √2` is shrunk from the unit disc. -/
theorem exists_radialShrink_eq {s : ℂ} (hs : ‖s‖ ^ 2 < 1 / 2) :
    ∃ y : ℂ, ‖y‖ < 1 ∧ Knot.radialShrink 1 y = s := by
  have h1 : 0 < 1 - ‖s‖ ^ 2 := by linarith
  have h2 : ‖(√(1 - ‖s‖ ^ 2))⁻¹ • s‖ ^ 2 = ‖s‖ ^ 2 / (1 - ‖s‖ ^ 2) := by
    rw [norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt h1.le, div_eq_inv_mul]
  refine ⟨(√(1 - ‖s‖ ^ 2))⁻¹ • s, ?_, ?_⟩
  · rw [← sq_lt_one_iff₀ (norm_nonneg _), h2, div_lt_one h1]
    linarith
  · have h3 : 1 + 1 * (‖s‖ ^ 2 / (1 - ‖s‖ ^ 2)) = (1 - ‖s‖ ^ 2)⁻¹ := by
      field_simp
      ring
    rw [Knot.radialShrink, Complex.normSq_eq_norm_sq, h2, h3, Real.sqrt_inv, inv_inv, smul_smul,
      mul_inv_cancel₀ (Real.sqrt_pos.2 h1).ne', one_smul]

/-- The points of the open solid torus of the zero-framed tube lie over the open disc of radius
`1 / 3` about `1`. -/
theorem mem_openTube_zeroTube_iff (hC : T.IsTorusCurve p q C) (h : q * v - p * u = 1)
    {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} : y ∈ (zeroTube hC h).openTube ↔
      ∃ x : ℂ × Circle, ‖x.1 - 1‖ < 1 / 3 ∧ T.solidMap (orbitPoint (cableGluing h) x) = y := by
  have h2 : (0 : ℝ) ≤ √2 / 3 := sqrt_two_div_three_pos.le
  have h3 : (√2 / 3) ^ 2 = 2 / 9 := by
    rw [div_pow, Real.sq_sqrt zero_le_two]
    norm_num
  constructor
  · intro hy
    obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hy
    rw [Subsingleton.elim i 0]
    set y := ((Circle.exp t ^ (p * q))⁻¹ : Circle) * w
    have h4 : ((Circle.exp t ^ (p * q) : Circle) : ℂ) * y = w := by
      rw [← mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul]
    have h5 : ‖y‖ < 1 := by
      rw [norm_mul, Circle.norm_coe, one_mul]
      exact mem_ball_zero_iff.1 hw
    refine ⟨(1 + (√2 / 3 : ℝ) * Knot.radialShrink 1 y, Circle.exp t), ?_, ?_⟩
    · rw [add_sub_cancel_left]
      refine (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).1 ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h2, mul_pow, h3,
        ← Complex.normSq_eq_norm_sq, Knot.normSq_radialShrink zero_le_one,
        Complex.normSq_eq_norm_sq]
      have h6 : ‖y‖ ^ 2 < 1 := by nlinarith [norm_nonneg y]
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      linarith
    · rw [← zeroTube_apply hC h, h4]
  · rintro ⟨⟨z, w⟩, hz, rfl⟩
    have h4 : ((√2 / 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 sqrt_two_div_three_pos.ne'
    have h5 : ‖(z - 1) / (√2 / 3 : ℝ)‖ ^ 2 < 1 / 2 := by
      have h6 : ‖z - 1‖ ^ 2 < (1 / 3) ^ 2 := (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).2 hz
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h2, div_pow, h3,
        div_lt_iff₀ (by norm_num)]
      linarith
    obtain ⟨y, hy, hyz⟩ := exists_radialShrink_eq h5
    refine mem_iUnion.2 ⟨0, (Complex.arg w, ((w ^ (p * q) : Circle) : ℂ) * y), ⟨mem_univ _, ?_⟩, ?_⟩
    · rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, one_mul]
      exact hy
    · have h6 := zeroTube_apply hC h (Complex.arg w) y
      rw [Circle.exp_arg] at h6
      rw [h6, hyz, mul_div_cancel₀ _ h4, add_sub_cancel]

/-- The tube is zero-framed. -/
theorem isZeroFramed_zeroTube (hT : T.IsZeroFramed)
    (hT' : T.PreservesOrientation (Manifold.sphereOrientation 3)) (hC : T.IsTorusCurve p q C)
    (h : q * v - p * u = 1) : (zeroTube hC h).IsZeroFramed := by
  refine fun i => ((zeroTube hC h).abelianization_parallel_eq_one_iff i
    ((zeroTube hC h).parallelLoop i) fun _ => rfl).2 ?_
  rw [zeroTube, Knot.Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation
    (preservesOrientation_cableTube hT' hC h _ _), sphereLinkingNumber_cableTube hT hT',
    add_neg_cancel]

/-- The tube preserves orientation. -/
theorem preservesOrientation_zeroTube (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hC : T.IsTorusCurve p q C) (h : q * v - p * u = 1) :
    (zeroTube hC h).PreservesOrientation (Manifold.sphereOrientation 3) := fun i =>
  Knot.Tube.twist_preserves _ (preservesOrientation_cableTube hT hC h _ _ i)

/-! ### The pieces of the exterior -/

/-- The points of the pair of pants. -/
theorem mem_pants_iff {z : ℂ} :
    z ∈ holedAnnulus 1 ↔ ‖z‖ ≤ 2 ∧ 1 / 4 ≤ ‖z‖ ∧ 1 / 4 ≤ ‖z - 3 / 4‖ := by
  have h : ((3 / 4 : ℝ) : ℂ) = 3 / 4 := by norm_num
  simp [holedAnnulus, holeCentre_one, dist_eq_norm, and_assoc, h]

/-- The pair of pants in the orbit plane: its circle `0` is that about `1`, its circle `1` the inner
one and its circle `2` the outer one. -/
theorem exists_pantsEmbedding : ∃ e : holedAnnulus 1 → ℂ, IsEmbedding e ∧
    range e = {z | 1 / 3 ≤ ‖z‖ ∧ ‖z‖ ≤ 8 / 3 ∧ 1 / 3 ≤ ‖z - 1‖} ∧
      (∀ u : Circle, e (boundaryCircle 1 0 u) = 1 + 1 / 3 * (u⁻¹ : Circle)) ∧
        (∀ u : Circle, e (boundaryCircle 1 1 u) = (1 / 3 : ℝ) * (u⁻¹ : Circle)) ∧
          ∀ u : Circle, e (boundaryCircle 1 2 u) = (8 / 3 : ℝ) * u := by
  obtain ⟨h, hh⟩ := exists_pants_perm (.swap 0 2)
  have h0 : (4 / 3 : ℂ) ≠ 0 := by norm_num
  refine ⟨fun z => 4 / 3 * h z, (Homeomorph.mulLeft₀ _ h0).isEmbedding.comp
    (IsEmbedding.subtypeVal.comp h.isEmbedding), ?_, fun u => ?_, fun u => ?_, fun u => ?_⟩
  · ext z
    have h1 : ‖3 / 4 * z‖ = 3 / 4 * ‖z‖ := by simp
    have h2 : ‖3 / 4 * z - 3 / 4‖ = 3 / 4 * ‖z - 1‖ := by
      rw [show 3 / 4 * z - 3 / 4 = 3 / 4 * (z - 1) by ring]
      simp
    have h3 : z ∈ range (fun z => 4 / 3 * (h z : ℂ)) ↔ 3 / 4 * z ∈ holedAnnulus 1 := by
      constructor
      · rintro ⟨x, rfl⟩
        convert (h x).2 using 1
        ring
      · intro hz
        refine ⟨h.symm ⟨_, hz⟩, ?_⟩
        dsimp only
        rw [h.apply_symm_apply]
        ring
    rw [h3, mem_pants_iff, h1, h2]
    exact ⟨fun h => ⟨by linarith, by linarith, by linarith⟩,
      fun h => ⟨by linarith [h.2.1], by linarith [h.1], by linarith [h.2.2]⟩⟩
  · dsimp only
    rw [hh]
    change 4 / 3 * (holeCentre 1 0 + ((1 / (4 * (1 : ℕ)) : ℝ) : ℂ) * (u⁻¹ : Circle)) = _
    rw [holeCentre_one]
    push_cast
    ring
  · dsimp only
    rw [hh]
    change 4 / 3 * (((1 / 4 : ℝ) : ℂ) * (u⁻¹ : Circle)) = _
    push_cast
    ring
  · dsimp only
    rw [hh]
    change 4 / 3 * (((2 : ℝ) : ℂ) * u) = _
    push_cast
    ring

/-- The open solid torus of a scaled tube. -/
theorem mem_openTube_scale_iff {r : ℝ} (hr : 0 < r)
    {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} : y ∈ (T.scale r hr.ne').openTube ↔
      ∃ m : Circle × ℂ, ‖m.2‖ < r ∧ T.solidMap m = y := by
  constructor
  · intro hy
    obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hy
    rw [Subsingleton.elim i 0]
    refine ⟨(Circle.exp t, r * w), ?_, T.solidMap_exp t _⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 hw)
  · rintro ⟨⟨z, w⟩, hw, rfl⟩
    refine mem_iUnion.2 ⟨0, (Complex.arg z, w / r), ⟨mem_univ _, ?_⟩, ?_⟩
    · rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact (div_lt_one hr).2 hw
    · rw [Knot.Tube.scale_apply, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hr.ne')]
      rfl

/-- The outer radius of the pair of pants is positive. -/
theorem eight_div_three_pos : (0 : ℝ) < 8 / 3 := by norm_num

/-- The exterior of a cable is the exterior of the knot with a pair of pants times the circle and a
solid torus. -/
theorem Code.Realises.exterior_cable {c : Code} {D : Matrix (Fin 2) (Fin 2) ℤ} {S G : Gluing}
    (hC : T.IsTorusCurve p q C) (h : q * v - p * u = 1)
    (hc : c.Realises (T.scale (8 / 3) eight_div_three_pos.ne').exterior
      (exteriorTorus (T.scale (8 / 3) eight_div_three_pos.ne') ∘ Torus.monomialMap D))
    (hS0 : S.1 0 0 = -q) (hS1 : S.1 1 0 = -u) (hG : !![u, q; v, p] * G.1 = D) :
    (Code.node S .solid G c).Realises (zeroTube hC h).exterior
      (exteriorTorus (zeroTube hC h) ∘ Torus.monomialMap !![0, 1; -1, p * q]) := by
  obtain ⟨e, he, her, he0, he1, he2⟩ := exists_pantsEmbedding
  set A := cableGluing h
  set U := zeroTube hC h
  have hΦ {x y : ℂ × Circle} (hx : x.1 ≠ 0) (hy : y.1 ≠ 0)
      (hxy : T.solidMap (orbitPoint A x) = T.solidMap (orbitPoint A y)) : x = y :=
    injOn_orbitPoint A hx hy (T.solidMap_injective hxy)
  have hne {z : ℂ} (hz : ‖z - 1‖ < 1 / 3) : z ≠ 0 := by
    rintro rfl
    norm_num at hz
  have hout {x : ℂ × Circle} (hx : x.1 ≠ 0) (hx' : 1 / 3 ≤ ‖x.1 - 1‖) :
      T.solidMap (orbitPoint A x) ∈ U.exterior := by
    intro h1
    obtain ⟨y, hy, hyx⟩ := (mem_openTube_zeroTube_iff hC h).1 h1
    rw [hΦ (hne hy) hx hyx] at hy
    exact hx'.not_gt hy
  have hE (x : holedAnnulus 1) : e x ≠ 0 ∧ 1 / 3 ≤ ‖e x‖ ∧ ‖e x‖ ≤ 8 / 3 ∧ 1 / 3 ≤ ‖e x - 1‖ := by
    have h1 : e x ∈ range e := mem_range_self x
    rw [her] at h1
    exact ⟨norm_pos_iff.1 (by linarith [h1.1]), h1⟩
  set j : holedAnnulus 1 × Circle → U.exterior := fun x =>
    ⟨T.solidMap (orbitPoint A (e x.1, x.2)), hout (hE x.1).1 (hE x.1).2.2.2⟩
  have hj : IsClosedEmbedding j := by
    refine Continuous.isClosedEmbedding ?_ ?_
    · refine Continuous.subtype_mk (T.isOpenEmbedding_solidMap.continuous.comp ?_) _
      exact (continuousOn_orbitPoint A).comp_continuous
        ((he.continuous.comp continuous_fst).prodMk continuous_snd) fun x => (hE x.1).1
    · intro x y hxy
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hΦ (hE x.1).1 (hE y.1).1 (congrArg Subtype.val hxy))
      exact Prod.ext (he.injective h1) h2
  have hfar {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
      (hy : ∀ m, T.solidMap m = y → ‖m.2‖ ≤ 1 / 3 ∨ 8 / 3 ≤ ‖m.2‖) : y ∈ U.exterior := by
    intro h1
    obtain ⟨x, hx, rfl⟩ := (mem_openTube_zeroTube_iff hC h).1 h1
    have h2 := hy _ rfl
    rw [norm_orbitPoint_snd] at h2
    have h3 := norm_sub_norm_le x.1 1
    have h4 := norm_sub_norm_le 1 x.1
    rw [norm_one] at h3 h4
    rw [norm_sub_rev] at h4
    obtain h2 | h2 := h2 <;> linarith
  -- the solid torus about the knot
  set g : closedBall (0 : ℂ) 1 × Circle → U.exterior := fun x =>
    ⟨T.solidMap (x.2, (1 / 3 : ℝ) * x.1), hfar fun m hm => Or.inl (by
      rw [T.solidMap_injective hm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      linarith [mem_closedBall_zero_iff.1 x.1.2])⟩
  have hg : IsClosedEmbedding g := by
    refine Continuous.isClosedEmbedding ?_ ?_
    · exact Continuous.subtype_mk (T.isOpenEmbedding_solidMap.continuous.comp (by fun_prop)) _
    · intro x y hxy
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (T.solidMap_injective (congrArg Subtype.val hxy))
      exact Prod.ext (Subtype.ext (mul_left_cancel₀ (by norm_num) h2)) h1
  set θ := ((S.homeo.trans ((Homeomorph.inv Circle).prodCongr (Homeomorph.refl _))).trans
    A.homeo).trans (Homeomorph.prodComm _ _)
  have hj1 (x : Circle × Circle) : j (pantsTorus 1 (S.homeo x)) = g (torusToSolidTorus (θ x)) := by
    refine Subtype.ext ?_
    change T.solidMap (orbitPoint A (e (boundaryCircle 1 1 _), _)) = _
    rw [he1]
    exact congrArg _ (orbitPoint_mul A (by norm_num) ((S.homeo x).1⁻¹, (S.homeo x).2))
  have hθ (z : Circle) : θ (z, 1) = (z, 1) := by
    change ((A.homeo ((S.homeo (z, 1)).1⁻¹, (S.homeo (z, 1)).2)).swap) = _
    rw [Gluing.homeo_apply, Gluing.homeo_apply, Torus.monomialMap_apply, Torus.monomialMap_apply,
      hS0, hS1]
    have h1 : A.1 = !![u, q; v, p] := rfl
    have h2 : z ^ (q * v + -(u * p)) = z := by
      rw [show q * v + -(u * p) = 1 by linarith, zpow_one]
    simp [h1, ← zpow_mul, ← zpow_neg, ← zpow_add, h2, mul_comm u q]
  obtain ⟨g', hg', hgr, hgj⟩ := exists_solidTorus_coordinates hg (f := j ∘ pantsTorus 1 ∘ S.homeo)
    (hj.comp ((isClosedEmbedding_pantsTorus 1).comp S.homeo.isClosedEmbedding)).isEmbedding
    (by
      rw [← range_torusToSolidTorus, ← range_comp,
        ← θ.surjective.range_comp (g ∘ torusToSolidTorus)]
      exact congrArg range (funext hj1))
    fun z => (hj1 (z, 1)).trans (by rw [hθ]; rfl)
  -- the pieces
  have hout' {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
      (hy : y ∈ (T.scale (8 / 3) eight_div_three_pos.ne').exterior) : y ∈ U.exterior :=
    hfar fun m hm => Or.inr (not_lt.1 fun h1 =>
      hy ((mem_openTube_scale_iff eight_div_three_pos).2 ⟨m, h1, hm⟩))
  have hcX := hc.compact.2.1
  set i := Sum.elim g' (inclusion fun y => hout' (y := y))
  have hleft {y : U.exterior} (hy : y ∈ range g') : ∃ m : Circle × ℂ, ‖m.2‖ ≤ 1 / 3 ∧
      T.solidMap m = y := by
    rw [hgr] at hy
    obtain ⟨x, rfl⟩ := hy
    refine ⟨_, ?_, rfl⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    linarith [mem_closedBall_zero_iff.1 x.1.2]
  have hright {m : Circle × ℂ} (hm : T.solidMap m ∈
      (T.scale (8 / 3) eight_div_three_pos.ne').exterior) : 8 / 3 ≤ ‖m.2‖ :=
    not_lt.1 fun h1 => hm ((mem_openTube_scale_iff eight_div_three_pos).2 ⟨m, h1, rfl⟩)
  have hi : IsClosedEmbedding i := by
    refine hg'.sumElim ((continuous_inclusion fun y => hout').isClosedEmbedding
      (inclusion_injective _)) (hg'.injective.sumElim (inclusion_injective _) fun x y hxy => ?_)
    obtain ⟨m, hm, hmx⟩ := hleft (mem_range_self x)
    rw [hxy] at hmx
    have h1 := hright (m := m) (hmx ▸ y.2)
    linarith
  have h1 := IsGluedAlong.realises_node (t := c) (A := S) (B := G) (j := j) (i := i)
    (f := torusToSolidTorus) (s := .solid) ⟨Homeomorph.refl _, fun z w => rfl⟩ hc
    (.of_subset hj hi ?_ ?_ ?_)
  · convert h1 using 1
    refine funext fun x => Subtype.ext ((exteriorTorus_zeroTube hC h x).trans ?_)
    rw [← he0]
    rfl
  · refine eq_univ_of_forall fun y => ?_
    by_cases h2 : (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
        (T.scale (8 / 3) eight_div_three_pos.ne').exterior
    · exact Or.inr ⟨.inr ⟨y, h2⟩, rfl⟩
    obtain ⟨m, hm, hmy⟩ := (mem_openTube_scale_iff eight_div_three_pos).1 (not_not.1 h2)
    obtain h3 | h3 := le_or_gt ‖m.2‖ (1 / 3)
    · have h4 : y ∈ range g := by
        refine ⟨(⟨(3 : ℝ) * m.2, ?_⟩, m.1), Subtype.ext (Eq.trans ?_ hmy)⟩
        · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg zero_le_three]
          linarith
        · refine congrArg T.solidMap (Prod.ext rfl ?_)
          change ((1 / 3 : ℝ) : ℂ) * ((3 : ℝ) * m.2) = m.2
          push_cast
          ring
      rw [← hgr] at h4
      obtain ⟨x, hx⟩ := h4
      exact Or.inr ⟨.inl x, hx⟩
    · obtain ⟨x, rfl⟩ := exists_orbitPoint_eq A (norm_pos_iff.1 (by linarith : 0 < ‖m.2‖))
      rw [norm_orbitPoint_snd] at hm h3
      have h4 : x.1 ∈ range e := by
        rw [her]
        exact ⟨h3.le, hm.le, not_lt.1 fun h4 =>
          y.2 ((mem_openTube_zeroTube_iff hC h).2 ⟨x, h4, hmy⟩)⟩
      obtain ⟨z, hz⟩ := h4
      refine Or.inl ⟨(z, x.2), Subtype.ext (Eq.trans ?_ hmy)⟩
      rw [← Prod.mk.eta (p := x), ← hz]
  · rintro (x | x)
    · exact (hgj x).symm
    · refine Subtype.ext ?_
      have h2 : A.homeo (G.homeo x) = Torus.monomialMap D x := by
        rw [← hG, Torus.monomialMap_mul]
        rfl
      change T.solidMap (orbitPoint A (e (boundaryCircle 1 2 _), _)) = _
      rw [he2]
      refine (congrArg T.solidMap (orbitPoint_mul A eight_div_three_pos (G.homeo x))).trans ?_
      rw [h2]
      rfl
  · rintro x (y | y) hxy
    · obtain ⟨m, hm, hmx⟩ := hleft (mem_range_self y)
      have h2 : ‖e x.1‖ ≤ 1 / 3 := by
        rw [← norm_orbitPoint_snd A (e x.1, x.2),
          ← T.solidMap_injective (hmx.trans (congrArg Subtype.val hxy).symm)]
        exact hm
      have h3 : e (boundaryCircle 1 1 (Circle.exp (Complex.arg (e x.1)))⁻¹) = e x.1 := by
        rw [he1, inv_inv, ← h2.antisymm (hE x.1).2.1, norm_mul_exp_arg]
      refine ⟨.inl (S.homeo.symm ((Circle.exp (Complex.arg (e x.1)))⁻¹, x.2)), ?_⟩
      change pantsTorus 1 (S.homeo _) = _
      rw [S.homeo.apply_symm_apply]
      exact Prod.ext (he.injective h3) rfl
    · have h1 : T.solidMap (orbitPoint A (e x.1, x.2)) = y := congrArg Subtype.val hxy
      have h2 := hright (h1 ▸ y.2)
      rw [norm_orbitPoint_snd] at h2
      have h3 : e (boundaryCircle 1 2 (Circle.exp (Complex.arg (e x.1)))) = e x.1 := by
        rw [he2, h2.antisymm (hE x.1).2.2.1, norm_mul_exp_arg]
      refine ⟨.inr (G.homeo.symm (Circle.exp (Complex.arg (e x.1)), x.2)), ?_⟩
      change pantsTorus 2 (G.homeo _) = _
      rw [G.homeo.apply_symm_apply]
      exact Prod.ext (he.injective h3) rfl

/-! ### Cables -/

/-- **The exterior of a cable** of a knot whose exterior is made of the pieces of a tree. -/
theorem Code.IsKnotExterior.cable {c : Code} {D : Matrix (Fin 2) (Fin 2) ℤ} {S G : Gluing}
    (hc : c.IsKnotExterior D K) (hC : Knot.IsCable p q K C) (h : q * v - p * u = 1)
    (hS0 : S.1 0 0 = -q) (hS1 : S.1 1 0 = -u) (hG : !![u, q; v, p] * G.1 = D) :
    (Code.node S .solid G c).IsKnotExterior !![0, 1; -1, p * q] C := by
  obtain ⟨T, hT, hT', C', hC', hCC'⟩ := hC
  have h1 : (T.scale (8 / 3) eight_div_three_pos.ne').IsZeroFramed := fun i =>
    (Knot.Tube.abelianization_parallel_eq_one_iff _ i (Knot.Tube.parallelLoop _ i)
      fun _ => rfl).2 ((Knot.Tube.sphereLinkingNumber_corePair_scale T i eight_div_three_pos).trans
        (sphereLinkingNumber_eq_zero hT i))
  have h2 := hc.realises_exterior h1 (Knot.Tube.scale_preservesOrientation hT' eight_div_three_pos)
  refine Code.IsKnotExterior.congr ⟨by simp, zeroTube hC' h, isZeroFramed_zeroTube hT hT' hC' h,
    preservesOrientation_zeroTube hT' hC' h, h2.exterior_cable hC' h hS0 hS1 hG⟩ hCC'.symm

/-- The coordinates of the exterior of the unknot may be changed by matrices that keep its meridian,
which runs along the unknot. -/
theorem Code.IsKnotExterior.solid_mul {D P : Matrix (Fin 2) (Fin 2) ℤ}
    (hK : Code.solid.IsKnotExterior D K) (hP : P 1 0 = 0) (hd : P.det = 1) :
    Code.solid.IsKnotExterior (D * P) K := by
  obtain ⟨hD, T, hT, hT', h⟩ := hK
  refine ⟨by rw [Matrix.det_mul, hD, hd, one_mul], T, hT, hT', ?_⟩
  rw [Torus.monomialMap_mul]
  exact h.solid_comp hP (hd ▸ isUnit_one)

/-- **The exterior of the torus knot** `T(m, n)`: a pair of pants times the circle with two solid
tori. -/
theorem isKnotExterior_torusKnot {m n : ℤ} (hmn : Int.gcd m n = 1) (h : n * v - m * u = 1)
    {S G : Gluing} (hS : S.1.col 0 = ![-n, -u]) (hG : G.1.col 0 = ![-m, v]) :
    (Code.node S .solid G .solid).IsKnotExterior !![0, 1; -1, m * n] (Knot.torusKnot m n hmn) := by
  have h1 : Knot.IsCable m n Knot.SphereTube.greatCircle (Knot.torusKnot m n hmn) :=
    ⟨Knot.SphereTube.tube 0, (Knot.SphereTube.isZeroFramed_iff_sphereLinkingNumber_eq_zero _).2
      (Knot.SphereTube.sphereLinkingNumber_corePair_tube 0),
      Knot.SphereTube.preservesOrientation_tube 0, _,
      fun t => Knot.SphereTube.torusKnot_apply_eq_tube m n hmn t, .refl _⟩
  have h2 := isKnotExterior_solid (K := Knot.SphereTube.greatCircle)
    (Knot.SphereTube.greatCircle_eq_unknot_toSphere ▸ .refl _)
  have hG0 : G.1 0 0 = -m := congrFun hG 0
  have hG1 : G.1 1 0 = v := congrFun hG 1
  have h3 := h2.solid_mul (P := !![u, n; v, m] * G.1) (by
    rw [Matrix.mul_apply, Fin.sum_univ_two, hG0, hG1]
    simp
    ring) (by
    rw [Matrix.det_mul, G.2, Matrix.det_fin_two_of]
    linarith)
  exact h3.cable h1 h (congrFun hS 0) (congrFun hS 1) (one_mul _).symm

end FurtherProofs.GraphManifold
