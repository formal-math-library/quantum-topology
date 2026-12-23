/-
The exterior of the great circle closed up to the flat three-torus.
-/
import Canon.InstantonFloer.Admissible.Sutured
import Canon.Lemmas.GaugeAnalysis.TwistedTorusStabiliser
import Canon.Lemmas.InstantonFloer.Admissible.StandardCurve
import Canon.Sutured.KnotClosure.Sanity
import Canon.Sutured.Models.FlatTorusClosure

/-!
# The great circle and the flat three-torus

A diffeomorphism that preserves the orientation carries the closure of a knot exterior, with its
capped Seifert surface, to another one. So the exterior of the great circle has a closure on the
flat three-torus. Its surface is dual to the third coordinate, the capped hemisphere is dual to the
second one, and the circle on which the first two coordinates vanish is a standard curve. With the
coordinates turned the surface of the closure contains this circle, which then is no odd curve. With
the coordinates sheared it is an odd curve that runs through the exterior.

## Main definitions

* `FurtherNotions.KnotTorus.carriedClosure`: a closure carried along a diffeomorphism.
* `FurtherNotions.KnotTorus.flatClosure`: the closure on the flat three-torus.
* `FurtherNotions.KnotTorus.turnedClosure`: the closure with the coordinates turned.
* `FurtherNotions.KnotTorus.shearedClosure`: the closure with the coordinates sheared.

## Main results

* `FurtherNotions.KnotTorus.dual_flatClosure`, `FurtherNotions.KnotTorus.cappedDual_flatClosure`: the duals
  of its surfaces are coordinates.
* `FurtherNotions.KnotTorus.genus_flatClosure`: its surface has genus one.
* `FurtherNotions.KnotTorus.isStandardCurve_dualCircle`: the coordinate circle is a standard curve.
* `FurtherNotions.KnotTorus.not_isOddCurve_dualCircle`: for the turned closure it is no odd curve.
* `FurtherNotions.KnotTorus.not_disjoint_dualCircle_shearedClosure`: in the sheared closure it runs
  through the exterior.
-/

open scoped Manifold ContDiff
open Set Sutured Manifold.FlatTorus
open Manifold (FlatTorus)
open GaugeAnalysis.TwistedTorus (dualCircle)
open Sutured.EuclideanTorus (Torus toTorus)
open Sutured.SolidTorus (mk3 coord3 mk3_coord3 coord3_mk3 contMDiff_coord3 contMDiff_mk3
  torusPhase_single_eq_piCircle)

noncomputable section

namespace FurtherNotions.KnotTorus

/-! ### Closures and diffeomorphisms -/

section Transport

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
  {oY : Manifold.Orientation I Y}
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H'}
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace H' Z] [IsManifold J ∞ Z]
  {oZ : Manifold.Orientation J Z}
  {C : γ.Closure oY} {Φ : Y ≃ₘ^∞⟮I, J⟯ Z} (hΦ : oY.Preserves oZ Φ)

/-- The carried closure has a non-separating curve if the closure has one. -/
theorem hasNonseparatingCurve_transport (h : C.HasNonseparatingCurve) :
    (C.transport Φ hΦ).HasNonseparatingCurve := by
  obtain ⟨c, hc, hd, h1, h2⟩ := h
  have hi : Function.Injective Φ := Φ.injective
  have key (s : Set (Icc (-1 : ℝ) 1 × C.T)) (h : IsConnected (C.surface \ C.inclT '' s)) :
      IsConnected ((C.transport Φ hΦ).surface \ (C.transport Φ hΦ).inclT '' s) := by
    have e : (C.transport Φ hΦ).surface \ (C.transport Φ hΦ).inclT '' s =
        Φ '' (C.surface \ C.inclT '' s) := by
      rw [C.surface_transport, image_sdiff hi, ← image_comp]
      rfl
    exact e ▸ h.image _ Φ.continuous.continuousOn
  exact ⟨c, hc, hd, key _ h1, key _ h2⟩

/-- The capped Seifert surface is carried along. -/
theorem isSeifertCapping_transport
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {j : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {F : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {θ : Y → ℂ}
    (h : C.IsSeifertCapping K j F θ) :
    (C.transport Φ hΦ).IsSeifertCapping K j F (θ ∘ Φ.symm) := by
  obtain ⟨T, a, h1, h2, h3, ⟨hθ, hn, hfib, hreg⟩, ht⟩ := h
  have hi : Function.Injective Φ := Φ.injective
  refine ⟨T, a, h1, h2, h3, ⟨hθ.comp Φ.symm.contMDiff, fun y => hn _, fun y => ?_, fun y hy => ?_⟩,
    ?_⟩
  · obtain ⟨z, rfl⟩ := Φ.surjective y
    show θ (Φ.symm (Φ z)) = 1 ↔ Φ z ∈ (Φ ∘ C.inclM) '' _ ∪ (Φ ∘ C.inclT) '' _
    rw [Φ.symm_apply_apply, image_comp, image_comp, ← image_union, hi.mem_set_image]
    exact hfib z
  · obtain ⟨z, rfl⟩ := Φ.surjective y
    exact SuturedManifold.Closure.angularForm_ne_zero Φ hθ (hreg z (by simpa using hy))
  · show SuturedManifold.TurnsPositively T j fun x => θ (Φ.symm (Φ (C.inclM x)))
    simpa using ht

end Transport

/-- **The closure of a knot exterior carried along a diffeomorphism** that preserves the
orientation. -/
def carriedClosure {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (G : KnotClosure K) {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
    [IsManifold (𝓡 3) ∞ Z] [T2Space Z] [CompactSpace Z] {oZ : Manifold.Orientation (𝓡 3) Z}
    (Φ : G.Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Z) (hΦ : G.orientation.Preserves oZ Φ) : KnotClosure K where
  M := G.M
  orientationM := G.orientationM
  sutures := G.sutures
  inclusion := G.inclusion
  Y := Z
  orientation := oZ
  closure := G.closure.transport Φ hΦ
  seifertSurface := G.seifertSurface
  cappedDual := G.cappedDual ∘ Φ.symm
  isKnotExterior := G.isKnotExterior
  genus_pos := (G.closure.genus_transport Φ hΦ).symm ▸ G.genus_pos
  hasNonseparatingCurve := hasNonseparatingCurve_transport hΦ G.hasNonseparatingCurve
  isSeifertCapping := isSeifertCapping_transport hΦ G.isSeifertCapping

/-! ### The flat three-torus -/

/-- The three angles in another order, two of them moved by a half turn. -/
private def angles : Circle × Circle × Circle ≃ (Fin 3 → Circle) where
  toFun q := ![Circle.exp Real.pi * q.2.1, q.2.2, Circle.exp Real.pi * q.1]
  invFun z := ((Circle.exp Real.pi)⁻¹ * z 2, (Circle.exp Real.pi)⁻¹ * z 0, z 1)
  left_inv q := by simp
  right_inv z := by
    funext i
    fin_cases i <;> simp

/-- The three-torus of the closure as the flat torus. -/
private def flat : Torus ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ FlatTorus 3 :=
  toTorus.symm.trans
    { toEquiv := ((Equiv.mk coord3 mk3 mk3_coord3 coord3_mk3).trans angles).trans
        piCircle.symm.toEquiv
      contMDiff_toFun := by
        refine piCircle.symm.contMDiff.comp (Manifold.contMDiff_pi _ fun i => ?_)
        fin_cases i
        · exact contMDiff_const.mul (contMDiff_fst.comp (contMDiff_snd.comp contMDiff_coord3))
        · exact contMDiff_snd.comp (contMDiff_snd.comp contMDiff_coord3)
        · exact contMDiff_const.mul (contMDiff_fst.comp contMDiff_coord3)
      contMDiff_invFun := by
        have h := fun i : Fin 3 => (Manifold.contMDiff_pi_apply (M := fun _ : Fin 3 => Circle)
          (n := ∞) (fun _ : Fin 3 => 𝓡 1) i).comp piCircle.contMDiff
        exact contMDiff_mk3.comp ((contMDiff_const.mul (h 2)).prodMk
          ((contMDiff_const.mul (h 0)).prodMk (h 1))) }

private theorem piCircle_flat (y : Torus) :
    piCircle (flat y) = angles (coord3 (toTorus.symm y)) :=
  piCircle.apply_symm_apply _

/-- The matrix of the reflection in the first coordinate. -/
private def reflectionMatrix : Matrix (Fin 3) (Fin 3) ℤ := !![-1, 0, 0; 0, 1, 0; 0, 0, 1]

/-- The reflection of the flat torus in the first coordinate. -/
private def reflection : FlatTorus 3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ FlatTorus 3 :=
  involutionDiffeo reflectionMatrix (by decide)

private theorem piCircle_reflection (q : FlatTorus 3) :
    piCircle (reflection q) = ![(piCircle q 0)⁻¹, piCircle q 1, piCircle q 2] := by
  obtain ⟨x, rfl⟩ := proj_surjective q
  funext i
  rw [reflection, involutionDiffeo_proj, piCircle_proj]
  fin_cases i <;> simp [latticeMap_apply, reflectionMatrix, Fin.sum_univ_three, piCircle_proj,
    Circle.exp_neg]

/-- With either orientation the three-torus of the closure is the flat torus with the standard
orientation. -/
theorem exists_diffeo (o : Manifold.Orientation (𝓡 3) Torus) :
    ∃ Φ : Torus ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ FlatTorus 3, o.Preserves (FlatTorus.orientation 3) Φ ∧
      ∀ y, piCircle (Φ y) 2 = Circle.exp Real.pi * (coord3 (toTorus.symm y)).1 ∧
        piCircle (Φ y) 1 = (coord3 (toTorus.symm y)).2.2 ∧
          (piCircle (Φ y) 0 = 1 ↔ (coord3 (toTorus.symm y)).2.1 = Circle.exp Real.pi) ∧
            (piCircle (Φ y) 0 = Circle.exp Real.pi ↔ (coord3 (toTorus.symm y)).2.1 = 1) := by
  have hexp : Circle.exp Real.pi * Circle.exp Real.pi = 1 := by
    rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
  have hpi (a : Circle) : Circle.exp Real.pi * a = 1 ↔ a = Circle.exp Real.pi :=
    ⟨fun e => mul_left_cancel (e.trans hexp.symm), fun e => e ▸ hexp⟩
  have hb : ∀ x, Function.Bijective (mfderiv (𝓡 3) (𝓡 3) flat x) := fun x =>
    (flat.isLocalDiffeomorph x).bijective_mfderiv (by simp)
  have hf : ContMDiff (𝓡 3) (𝓡 3) 1 flat := flat.contMDiff.of_le (by simp)
  have : PreconnectedSpace (FlatTorus 3) :=
    proj_surjective.denseRange.preconnectedSpace continuous_proj
  have : PreconnectedSpace Torus :=
    (flat.symm.surjective.denseRange).preconnectedSpace flat.symm.continuous
  have hflat := Manifold.Orientation.preserves_comap (FlatTorus.orientation 3) flat hf hb
  rcases Manifold.Orientation.eq_or_eq_neg o ((FlatTorus.orientation 3).comap flat hf hb) with h | h
  · refine ⟨flat, h ▸ hflat, fun y => ?_⟩
    rw [piCircle_flat]
    exact ⟨rfl, rfl, hpi _, mul_eq_left⟩
  · refine ⟨flat.trans reflection, ?_, fun y => ?_⟩
    · have h1 : o.Preserves (-FlatTorus.orientation 3) flat := by
        rw [h]
        exact Manifold.Orientation.preserves_neg_neg_iff.2 hflat
      have h2 : (FlatTorus.orientation 3).Preserves (-FlatTorus.orientation 3) reflection :=
        fun q => Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg (orientation_toFun q 0)
          (orientation_toFun (reflection q) 0) (mfderiv_involutionDiffeo _ _ q) (by
            rw [det_latticeMap]
            simp [reflectionMatrix, Matrix.det_fin_three])
      have h3 := Manifold.Orientation.preserves_neg_neg_iff.2 h2
      rw [Manifold.Orientation.neg_neg] at h3
      exact h1.diffeomorph_trans h3
    · rw [show flat.trans reflection y = reflection (flat y) from rfl, piCircle_reflection,
        piCircle_flat]
      exact ⟨rfl, rfl, inv_eq_one.trans (hpi _),
        inv_eq_iff_eq_inv.trans ((inv_eq_of_mul_eq_one_left hexp).symm ▸ mul_eq_left)⟩

/-- A diffeomorphism of the three-torus of the closure to the flat torus. -/
def toFlatTorus : Torus ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ FlatTorus 3 :=
  (exists_diffeo KnotClosureSanity.greatCircle.orientation).choose

/-- It preserves the orientation. -/
theorem preserves_toFlatTorus :
    KnotClosureSanity.greatCircle.orientation.Preserves (FlatTorus.orientation 3) toFlatTorus :=
  (exists_diffeo KnotClosureSanity.greatCircle.orientation).choose_spec.1

/-- Its coordinates. -/
theorem piCircle_toFlatTorus (y : Torus) :
    piCircle (toFlatTorus y) 2 = Circle.exp Real.pi * (coord3 (toTorus.symm y)).1 ∧
      piCircle (toFlatTorus y) 1 = (coord3 (toTorus.symm y)).2.2 ∧
        (piCircle (toFlatTorus y) 0 = 1 ↔ (coord3 (toTorus.symm y)).2.1 = Circle.exp Real.pi) ∧
          (piCircle (toFlatTorus y) 0 = Circle.exp Real.pi ↔ (coord3 (toTorus.symm y)).2.1 = 1) :=
  (exists_diffeo KnotClosureSanity.greatCircle.orientation).choose_spec.2 y

/-- **The great circle with a closure of its exterior on the flat three-torus**. -/
def flatClosure : KnotClosure Knot.SphereTube.greatCircle :=
  carriedClosure KnotClosureSanity.greatCircle toFlatTorus preserves_toFlatTorus

/-- The surface of the closure is dual to the third coordinate. -/
theorem dual_flatClosure : flatClosure.closure.dual = torusPhase (Pi.single 2 1) := by
  funext q
  obtain ⟨y, rfl⟩ := toFlatTorus.surjective q
  rw [torusPhase_single_eq_piCircle]
  refine Eq.trans ?_ (congrArg _ (piCircle_toFlatTorus y).1).symm
  show Test.ballDual (toTorus.symm (toFlatTorus.symm (toFlatTorus y))) = _
  rw [toFlatTorus.symm_apply_apply, Circle.coe_mul, Circle.coe_exp, Complex.exp_pi_mul_I,
    neg_one_mul]
  rfl

/-- The capped hemisphere is dual to the second coordinate. -/
theorem cappedDual_flatClosure : flatClosure.cappedDual = torusPhase (Pi.single 1 1) := by
  funext q
  obtain ⟨y, rfl⟩ := toFlatTorus.surjective q
  rw [torusPhase_single_eq_piCircle]
  refine Eq.trans ?_ (congrArg _ (piCircle_toFlatTorus y).2.1).symm
  show SolidTorus.discDual (toTorus.symm (toFlatTorus.symm (toFlatTorus y))) = _
  rw [toFlatTorus.symm_apply_apply]
  rfl

/-- The surface of the closure has genus one. -/
theorem genus_flatClosure : flatClosure.closure.genus = 1 :=
  (EuclideanTorus.torusClosure.genus_transport toFlatTorus preserves_toFlatTorus).trans
    EuclideanTorus.genus_torusClosure

/-- The coordinate circle is where the first two coordinates vanish. -/
theorem mem_dualCircle_iff (q : FlatTorus 3) :
    q ∈ dualCircle ↔ piCircle q 0 = 1 ∧ piCircle q 1 = 1 := by
  obtain ⟨x, rfl⟩ := proj_surjective q
  have h (r : ℝ) : Circle.exp (2 * Real.pi * r) = 1 ↔ ∃ n : ℤ, r = n := by
    rw [← Circle.exp_zero, Circle.exp_eq_exp]
    refine exists_congr fun n => ?_
    rw [zero_add, mul_comm, mul_left_inj' Real.two_pi_pos.ne']
  rw [GaugeAnalysis.TwistedTorus.mem_dualCircle_proj, piCircle_proj, piCircle_proj, h, h]

/-- **The coordinate circle is a standard curve** of the closure. -/
theorem isStandardCurve_dualCircle :
    InstantonFloer.Admissible.IsStandardCurve flatClosure.closure dualCircle := by
  refine ⟨?_, ((1 : Circle), (⟨1 / 2, by norm_num⟩ : unitInterval)), ?_, ?_, ?_⟩
  · rw [dual_flatClosure]
    exact GaugeAnalysis.TwistedTorus.isTransverseCurve_dualCircle
  · show ((1 : Circle), (⟨1 / 2, _⟩ : unitInterval)) ∉
      TopManifold.boundary 2 (Circle × unitInterval)
    rw [TopManifold.boundary_circle_prod_unitInterval]
    rintro (h | h) <;> simpa using congrArg Subtype.val h
  · refine congrArg (fun y => toFlatTorus (toTorus (mk3 y))) (Prod.ext ?_ rfl)
    exact Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩
  · have h1 (r : Icc (-1 : ℝ) 1) : flatClosure.closure.inclT (r, (1, ⟨1 / 2, by norm_num⟩)) =
        toFlatTorus (toTorus (mk3 (Circle.exp (Real.pi * r), Circle.exp Real.pi, 1))) := by
      refine congrArg (fun y => toFlatTorus (toTorus (mk3 y))) (Prod.ext rfl (Prod.ext ?_ rfl))
      show Circle.exp (Real.pi / 2 * (1 + 2 * (1 / 2))) = _
      norm_num
    ext q
    obtain ⟨y, rfl⟩ := toFlatTorus.surjective q
    obtain ⟨z, rfl⟩ := toTorus.surjective y
    obtain ⟨⟨a, b, c⟩, rfl⟩ : ∃ p, mk3 p = z := ⟨_, mk3_coord3 z⟩
    obtain ⟨-, h2, h3, -⟩ := piCircle_toFlatTorus (toTorus (mk3 (a, b, c)))
    rw [toTorus.symm_apply_apply, coord3_mk3] at h2 h3
    constructor
    · intro h
      obtain ⟨h4, h5⟩ := (mem_dualCircle_iff _).1 h
      refine ⟨(⟨Complex.arg a / Real.pi, ?_, ?_⟩, _), rfl, (h1 _).trans ?_⟩
      · rw [le_div_iff₀ Real.pi_pos]
        linarith [Complex.neg_pi_lt_arg a]
      · rw [div_le_one Real.pi_pos]
        exact Complex.arg_le_pi a
      · rw [mul_div_cancel₀ _ Real.pi_ne_zero, Circle.exp_arg, ← h3.1 h4, ← h2.symm.trans h5]
        rfl
    · rintro ⟨⟨r, p⟩, rfl, h⟩
      have h4 := SolidTorus.mk3_injective (toTorus.injective (toFlatTorus.injective
        ((h1 r).symm.trans h)))
      simp only [Prod.mk.injEq] at h4
      exact (mem_dualCircle_iff _).2 ⟨h3.2 h4.2.1.symm, h2.trans h4.2.2.symm⟩

/-- The top and the bottom of the thickened annulus go to the same points. -/
theorem inclT_top (p : Circle × unitInterval) :
    flatClosure.closure.inclT (⟨1, by norm_num⟩, p) =
      flatClosure.closure.inclT (⟨-1, by norm_num⟩, p) :=
  congrArg (fun y => toFlatTorus (EuclideanTorus.toTorus (SolidTorus.mk3 y)))
    (Prod.ext (Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩) rfl)

/-- The points over the middle of the annulus are off the exterior. -/
theorem notMem_range_inclM {q : FlatTorus 3} (hq : piCircle q 0 = 1) :
    q ∉ range flatClosure.closure.inclM := by
  obtain ⟨y, rfl⟩ := toFlatTorus.surjective q
  obtain ⟨z, rfl⟩ := toTorus.surjective y
  obtain ⟨⟨a, b, c⟩, rfl⟩ : ∃ p, mk3 p = z := ⟨_, mk3_coord3 z⟩
  obtain ⟨-, -, h, -⟩ := piCircle_toFlatTorus (toTorus (mk3 (a, b, c)))
  rw [toTorus.symm_apply_apply, coord3_mk3] at h
  obtain rfl : b = _ := h.1 hq
  have hr : Complex.arg a / Real.pi ∈ Icc (-1 : ℝ) 1 :=
    ⟨by rw [le_div_iff₀ Real.pi_pos]; linarith [Complex.neg_pi_lt_arg a],
      by rw [div_le_one Real.pi_pos]; exact Complex.arg_le_pi a⟩
  have h1 : flatClosure.closure.inclT (⟨_, hr⟩, (c, ⟨1 / 2, by norm_num⟩)) =
      toFlatTorus (toTorus (mk3 (a, Circle.exp Real.pi, c))) := by
    refine congrArg (fun y => toFlatTorus (toTorus (mk3 y))) (Prod.ext ?_ (Prod.ext ?_ rfl))
    · show Circle.exp (Real.pi * (Complex.arg a / Real.pi)) = a
      rw [mul_div_cancel₀ _ Real.pi_ne_zero, Circle.exp_arg]
    · show Circle.exp (Real.pi / 2 * (1 + 2 * (1 / 2))) = _
      norm_num
  refine h1 ▸ InstantonFloer.Admissible.inclT_notMem_range_inclM ?_ (inclT_top _) _
  show (c, (⟨1 / 2, _⟩ : unitInterval)) ∉ TopManifold.boundary 2 (Circle × unitInterval)
  rw [TopManifold.boundary_circle_prod_unitInterval]
  rintro (h | h) <;> simpa using congrArg Subtype.val h

/-- The points opposite the middle of the annulus are in the exterior. -/
theorem mem_range_inclM {q : FlatTorus 3} (hq : piCircle q 0 = Circle.exp Real.pi) :
    q ∈ range flatClosure.closure.inclM := by
  refine (flatClosure.closure.cover.superset (mem_univ q)).resolve_right ?_
  rintro ⟨⟨r, p, s⟩, rfl⟩
  have h := (piCircle_toFlatTorus (toTorus (mk3 (Circle.exp (Real.pi * r),
    Circle.exp (Real.pi / 2 * (1 + 2 * s)), p)))).2.2.2.1 hq
  rw [toTorus.symm_apply_apply, coord3_mk3] at h
  have h1 := congrArg (fun z : Circle => (z : ℂ).re) h
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    show Real.pi / 2 * (1 + 2 * (s : ℝ)) = Real.pi * s + Real.pi / 2 by ring,
    Real.cos_add_pi_div_two, Circle.coe_one, Complex.one_re] at h1
  linarith [Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le s.2.1)
    (mul_le_of_le_one_right Real.pi_pos.le s.2.2)]

/-! ### The turned closure -/

/-- The cyclic permutation of the coordinates. -/
private def turn : Matrix.SpecialLinearGroup (Fin 3) ℤ :=
  ⟨!![0, 0, 1; 1, 0, 0; 0, 1, 0], by simp [Matrix.det_fin_three]⟩

/-- The closure of the great circle on the flat three-torus whose surface is dual to the first
coordinate. -/
def turnedClosure : KnotClosure Knot.SphereTube.greatCircle :=
  carriedClosure flatClosure (matrixDiffeo turn) (preserves_matrixDiffeo turn)

/-- The surface of the turned closure is dual to the first coordinate. -/
theorem dual_turnedClosure : turnedClosure.closure.dual = torusPhase (Pi.single 0 1) := by
  funext q
  obtain ⟨q, rfl⟩ := (matrixDiffeo turn).surjective q
  show flatClosure.closure.dual ((matrixDiffeo turn).symm (matrixDiffeo turn q)) = _
  rw [(matrixDiffeo turn).symm_apply_apply, dual_flatClosure]
  obtain ⟨x, rfl⟩ := proj_surjective q
  refine Eq.trans ?_ (congrArg _ (matrixDiffeo_proj turn x)).symm
  rw [torusPhase_proj, torusPhase_proj]
  simp [latticeMap_apply, turn, Fin.sum_univ_three]

/-- A surface that contains the coordinate circle does not meet it in an odd number of points. -/
theorem not_odd_ncard {S : Set (FlatTorus 3)} (h : dualCircle ⊆ S) :
    ¬ Odd (dualCircle ∩ S).ncard := by
  have : Nontrivial Circle := ⟨⟨Circle.exp Real.pi, 1, fun e => by
    have h := congrArg (fun z : Circle => (z : ℂ)) e
    simp at h
    norm_num at h⟩⟩
  have : PreconnectedSpace Circle := Function.Surjective.denseRange
    (fun z => ⟨_, Circle.exp_arg z⟩) |>.preconnectedSpace Circle.exp.continuous
  have : Infinite Circle := PreconnectedSpace.infinite
  have h2 : dualCircle.Infinite := by
    refine infinite_of_injective_forall_mem (f := fun z : Circle => piCircle.symm ![1, 1, z])
      (fun z w e => congrFun (piCircle.symm.injective e) 2) fun z => (mem_dualCircle_iff _).2 ?_
    rw [piCircle.apply_symm_apply]
    exact ⟨rfl, rfl⟩
  rw [inter_eq_left.2 h, h2.ncard]
  exact Nat.not_odd_zero

/-- **The coordinate circle is no odd curve** of the turned closure: it lies on its surface. -/
theorem not_isOddCurve_dualCircle :
    ¬ InstantonFloer.Admissible.IsOddCurve turnedClosure.closure dualCircle := fun h =>
  not_odd_ncard (fun q hq => (turnedClosure.closure.dual_eq_one q).1 (by
    rw [dual_turnedClosure, torusPhase_single_eq_piCircle, ((mem_dualCircle_iff q).1 hq).1]
    rfl)) h.2

/-- **In the turned closure the coordinate circle misses the exterior.** -/
theorem disjoint_dualCircle_turnedClosure :
    Disjoint dualCircle (range turnedClosure.closure.inclM) := by
  rw [disjoint_left]
  rintro _ hq ⟨x, rfl⟩
  refine notMem_range_inclM ?_ (mem_range_self x)
  have h := ((mem_dualCircle_iff _).1 hq).2
  obtain ⟨y, hy⟩ := proj_surjective (flatClosure.closure.inclM x)
  rw [show turnedClosure.closure.inclM x = matrixDiffeo turn (flatClosure.closure.inclM x) from rfl,
    ← hy, matrixDiffeo_proj, piCircle_proj] at h
  rw [← hy, piCircle_proj]
  simpa [latticeMap_apply, turn, Fin.sum_univ_three] using h

/-! ### The sheared closure -/

/-- The shear that takes the third coordinate from the first. -/
private def shear : Matrix.SpecialLinearGroup (Fin 3) ℤ :=
  ⟨!![1, 0, -1; 0, 1, 0; 0, 0, 1], by simp [Matrix.det_fin_three]⟩

/-- A closure of the great circle on the flat three-torus in which the coordinate circle runs
through the exterior. -/
def shearedClosure : KnotClosure Knot.SphereTube.greatCircle :=
  carriedClosure flatClosure (matrixDiffeo shear) (preserves_matrixDiffeo shear)

/-- The surface of the sheared closure is dual to the third coordinate. -/
theorem dual_shearedClosure : shearedClosure.closure.dual = torusPhase (Pi.single 2 1) := by
  funext q
  obtain ⟨q, rfl⟩ := (matrixDiffeo shear).surjective q
  show flatClosure.closure.dual ((matrixDiffeo shear).symm (matrixDiffeo shear q)) = _
  rw [(matrixDiffeo shear).symm_apply_apply, dual_flatClosure]
  obtain ⟨x, rfl⟩ := proj_surjective q
  refine Eq.trans ?_ (congrArg _ (matrixDiffeo_proj shear x)).symm
  rw [torusPhase_proj, torusPhase_proj]
  simp [latticeMap_apply, shear, Fin.sum_univ_three]

/-- The coordinate circle is an odd curve of the sheared closure. -/
theorem isOddCurve_shearedClosure :
    InstantonFloer.Admissible.IsOddCurve shearedClosure.closure dualCircle := by
  have h := isStandardCurve_dualCircle.isOddCurve
  have e : shearedClosure.closure.dual = flatClosure.closure.dual :=
    dual_shearedClosure.trans dual_flatClosure.symm
  have e' : shearedClosure.closure.surface = flatClosure.closure.surface := by
    ext q
    refine (shearedClosure.closure.dual_eq_one q).symm.trans (Iff.trans ?_
      (flatClosure.closure.dual_eq_one q))
    rw [e]
  exact ⟨e ▸ h.1, e' ▸ h.2⟩

/-- **In the sheared closure the coordinate circle runs through the exterior.** -/
theorem not_disjoint_dualCircle_shearedClosure :
    ¬ Disjoint dualCircle (range shearedClosure.closure.inclM) := by
  let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 2, 0, 1 / 2]
  obtain ⟨x, hx⟩ := mem_range_inclM (q := proj y) ((piCircle_proj y 0).trans
    (congrArg Circle.exp (show 2 * Real.pi * (1 / 2) = Real.pi by ring)))
  refine not_disjoint_iff.2 ⟨_, ?_, mem_range_self x⟩
  rw [show shearedClosure.closure.inclM x = matrixDiffeo shear (flatClosure.closure.inclM x) from
    rfl, hx, mem_dualCircle_iff, matrixDiffeo_proj, piCircle_proj, piCircle_proj]
  simp [latticeMap_apply, shear, Fin.sum_univ_three, y]

/-- The capped hemisphere contains the coordinate circle. -/
theorem cappedDual_eq_one {q : FlatTorus 3} (hq : q ∈ dualCircle) :
    flatClosure.cappedDual q = 1 := by
  rw [cappedDual_flatClosure, torusPhase_single_eq_piCircle, ((mem_dualCircle_iff q).1 hq).2]
  rfl

end FurtherNotions.KnotTorus
