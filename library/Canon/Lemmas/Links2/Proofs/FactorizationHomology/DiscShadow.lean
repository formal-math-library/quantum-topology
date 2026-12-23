/-
The framed points of embedded discs: derivatives at the centres and chords.
-/
import Canon.Lemmas.Links2.Proofs.FactorizationHomology.DiscCentres
import Canon.Lemmas.Links2.Proofs.FactorizationHomology.PointFamily
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PointShadow
import Canon.Published2.FramedConfiguration.Discs
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The framed points of embedded discs

A family of discs embedded in a surface gives a configuration of framed points: the centres of the
discs with a tangent vector. Officially this vector is the image of a tangent vector of the disc
under the derivative, `Published2.FramedConfiguration.ofEmbedding`. The proofs take a short chord of
the disc instead, `Canon.GluingPattern.shadow`, so that the discs need not be differentiable. The
two have the same points, and their framings are joined by the slopes of shorter and shorter chords.

## Main definitions and results

* `Published2.Links.DiscShadow.orientation`: the orientation of the surface of a gluing pattern.
* `Published2.Links.DiscShadow.framedPoints`: the configurations of the proofs are the official
  ones.
* `Published2.Links.DiscShadow.exists_path_shadow`: the two framings of embedded discs are joined.
-/

open Filter Metric Set Topology
open TopologicalSpace (Opens)
open scoped Manifold
open Manifold (Orientation)
open Published2.Links.DiscSpace

noncomputable section

namespace Published2.Links.DiscShadow

/-- The plane `ℂ` as a model space for surfaces with tangent spaces `ℝ²`. -/
abbrev planeModel : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) ℂ :=
  𝓘(ℝ, ℂ).transContinuousLinearEquiv coords.toContinuousLinearEquiv

variable {n : ℕ} (P : Canon.GluingPattern n)

/-- The charts of the surface of a gluing pattern: the restrictions of the developing map. -/
local instance surfaceCharts : ChartedSpace ℂ P.Surface :=
  P.isLocalHomeomorph_develop.etaleChartedSpace

/-- With these charts the surface is a manifold. -/
local instance isManifold_surface : IsManifold planeModel 1 P.Surface :=
  Manifold.isManifold_of_atlas_eq (π := P.develop) (fun _ h => h) _ 1

/-- The charts of the surface are the developing map. -/
theorem extChartAt_apply (x y : P.Surface) :
    extChartAt planeModel x y = coords (P.develop y) :=
  congrArg (fun f : P.Surface → ℂ => coords (f y)) (chart_mem_atlas ℂ x)

/-- The orientation of the surface of a gluing pattern that the developing map carries to the
standard orientation of the plane. -/
def orientation : Orientation planeModel P.Surface :=
  Manifold.orientationOfAtlasEq (π := P.develop) (fun _ h => h) ((Orientation.euclidean 2).toFun 0)

/-- The orientation of the surface by charts agrees with that of its tangent planes. -/
theorem agree : Agree P.orientation (orientation P) := by
  intro e he z hz
  refine ⟨.refl ℝ _, Or.inl ⟨rfl, DFunLike.congr_fun (_root_.Orientation.map_refl _) _⟩, ?_⟩
  have he' : IsOpen (coords.symm ⁻¹' e.target) := e.open_target.preimage coords.symm.continuous
  have h : ContinuousOn (coords ∘ (P.develop ∘ e.symm) ∘ coords.symm) (coords.symm ⁻¹' e.target) :=
    coords.continuous.comp_continuousOn (P.develop.continuous.comp_continuousOn
      (e.symm.continuousOn.comp coords.symm.continuous.continuousOn fun w hw => hw))
  have hz' : coords.symm ⁻¹' e.target ∈ 𝓝 (coords z) := he'.mem_nhds (by simpa using hz)
  have key := (LocalDegree.isOrientationPreservingAt_iff_of_continuousAt
    (mem_of_superset hz' fun y hy => h.continuousAt (he'.mem_nhds hy))).1
      (by
        have := P.isPlaneOrientationPreservingAt_develop e he (e.symm z) (e.map_target hz)
        rwa [e.right_inv hz] at this)
  exact (funext fun w => (extChartAt_apply P _ (e.symm (coords.symm w))).symm :
    coords ∘ (P.develop ∘ e.symm) ∘ coords.symm = _) ▸ key

variable {P} in
/-- The derivative of a map from the disc to the surface, read in the developed coordinate. -/
theorem hasFDerivAt_develop {f : disc → P.Surface} {x : disc}
    (hf : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) planeModel f x)
    {g : EuclideanSpace ℝ (Fin 2) → ℂ} (hg : ∀ p : disc, g p = P.develop (f p)) :
    HasFDerivAt (coords ∘ g) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) planeModel f x :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) x := by
  have h : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) planeModel x f)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) planeModel f x :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) univ x := by
    rw [← range_id]
    exact hf.hasMFDerivAt.2
  refine (hasFDerivWithinAt_univ.1 h).congr_of_eventuallyEq ?_
  have := Manifold.extChartAt_opens_symm_eventuallyEq (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) disc x
  filter_upwards [this] with q hq
  have hq' : (((extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x).symm q : disc) :
    EuclideanSpace ℝ (Fin 2)) = q := hq
  show coords (g q) = extChartAt planeModel (f x) (f ((extChartAt _ x).symm q))
  rw [extChartAt_apply, ← hg, hq']

/-- The families of framed points of the proofs, which are framed by complex numbers, as official
configurations of framed points. -/
def framedPoints (r : ℕ) :
    P.PointFamily r ≃ₜ FramedConfiguration.space planeModel P.Surface (Fin r) :=
  (Homeomorph.piCongrRight fun _ =>
    ((Homeomorph.refl P.Surface).prodCongr coords.toHomeomorph).trans
      (FactorizationHomology.tangentHomeomorph (I := planeModel) (M := P.Surface) (D := P.develop)
        fun _ h => h).symm).subtype fun _ => and_congr_right fun _ => forall_congr' fun _ =>
          (map_ne_zero_iff coords coords.injective).symm

/-- The tangent vector `1` at the centre of the unit disc. -/
def centreVector : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) disc :=
  ⟨⟨0, mem_ball_self one_pos⟩, coords 1⟩

/-- The tangent vector `1` is not zero. -/
theorem centreVector_ne_zero : centreVector.snd ≠ 0 :=
  (map_ne_zero_iff coords coords.injective).2 one_ne_zero

variable {P} {r : ℕ} (e : Canon.DiscEmbeddings P.orientation r) (i : Fin r)

/-- The length of the chord of a disc of the family. -/
abbrev chord : ℝ := P.chordLength fun w => e.1 (i, w)

/-- A disc of the family is a continuous map. -/
theorem continuous_disc : Continuous fun w => e.1 (i, w) :=
  e.1.continuous.comp (Continuous.prodMk_right i)

/-- The chord has a positive length. -/
theorem chord_pos : 0 < chord e i :=
  P.chordLength_pos (continuous_disc e i)

/-- The curve from the centre of a disc along its chord, in the developed coordinate. -/
def curve (t : ℝ) : ℂ :=
  P.develop (Canon.discToPlane (fun w => e.1 (i, w)) (t * chord e i))

/-- The derivative of the curve is that of the disc, times the length of the chord. -/
theorem hasDerivAt_curve (he : Function.Injective
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) planeModel
      (fun p => (homeomorph (agree P) r e).1 (i, p)) centreVector.proj)) :
    HasDerivAt (curve e i) (chord e i • coords.symm
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) planeModel
        (fun p => (homeomorph (agree P) r e).1 (i, p)) centreVector.proj (coords 1))) 0 := by
  have hd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) planeModel
      (fun p => (homeomorph (agree P) r e).1 (i, p)) centreVector.proj := by
    by_contra hn
    rw [mfderiv_zero_of_not_mdifferentiableAt hn] at he
    exact centreVector_ne_zero (he rfl)
  have h := hasFDerivAt_develop hd
    (g := fun y => P.develop (Canon.discToPlane (fun w => e.1 (i, w)) (coords.symm y)))
    fun p => congrArg P.develop (Canon.discToPlane_coe _ (discHomeomorph p))
  have hc : HasDerivAt (fun t : ℝ => t • (chord e i • coords 1)) (chord e i • coords 1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (chord e i • coords 1)
  have h' := coords.symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt 0
    (h.comp_hasDerivAt_of_eq 0 hc (zero_smul ℝ _).symm)
  have hf : curve e i = coords.symm ∘ (coords ∘ fun y => P.develop
      (Canon.discToPlane (fun w => e.1 (i, w)) (coords.symm y))) ∘
        fun t : ℝ => t • (chord e i • coords 1) := by
    funext t
    simp [curve]
  rw [hf]
  have hL : ∀ (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (c : ℝ),
      coords.symm (L (c • coords 1)) = c • coords.symm (L (coords 1)) := fun L c => by
    rw [map_smul, map_smul]
  exact h'.congr_deriv (hL _ _)

/-- The points of the chord are no further from the centre than its end. -/
theorem norm_mul_chord_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖(t * chord e i : ℂ)‖ ≤ chord e i := by
  rw [← Complex.ofReal_mul, Complex.norm_of_nonneg (mul_nonneg ht.1 (chord_pos e i).le)]
  exact mul_le_of_le_one_left (chord_pos e i).le ht.2

/-- The chord lies in the unit disc. -/
theorem mem_ball_of_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (t * chord e i : ℂ) ∈ ball 0 1 := by
  rw [mem_ball_zero_iff]
  exact (norm_mul_chord_le e i ht).trans_lt ((P.chordLength_le _).trans_lt (by norm_num))

/-- The curve is continuous. -/
theorem continuousAt_curve {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ContinuousAt (curve e i) t := by
  have h : ContinuousOn (Canon.discToPlane fun w => e.1 (i, w)) (ball 0 1) :=
    continuousOn_iff_continuous_domRestrict.2 ((continuous_disc e i).congr fun w =>
      (Canon.discToPlane_coe (fun w => e.1 (i, w)) w).symm)
  refine P.develop.continuous.continuousAt.comp ?_
  exact ContinuousAt.comp (f := fun t : ℝ => (t * chord e i : ℂ))
    (h.continuousAt (isOpen_ball.mem_nhds (mem_ball_of_mem_Icc e i ht))) (by fun_prop)

/-- The curve does not return to the centre. -/
theorem curve_ne {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h0 : t ≠ 0) : curve e i t ≠ curve e i 0 := by
  intro h
  obtain ⟨U, hU⟩ := P.exists_sheet (continuous_disc e i)
  have hz : ((0 : ℝ) * chord e i : ℂ) ∈ ball 0 1 := mem_ball_of_mem_Icc e i ⟨le_rfl, zero_le_one⟩
  have ht' := mem_ball_of_mem_Icc e i ht
  have h1 : curve e i t = P.develop (e.1 (i, ⟨_, ht'⟩)) :=
    congrArg P.develop (Canon.discToPlane_coe (fun w => e.1 (i, w)) ⟨_, ht'⟩)
  have h2 : curve e i 0 = P.develop (e.1 (i, ⟨_, hz⟩)) :=
    congrArg P.develop (Canon.discToPlane_coe (fun w => e.1 (i, w)) ⟨_, hz⟩)
  have := e.2.1.injective (P.injective_develop_of_sheetWeight_pos
    (hU ⟨_, ht'⟩ (norm_mul_chord_le e i ht))
    (hU ⟨_, hz⟩ (norm_mul_chord_le e i ⟨le_rfl, zero_le_one⟩)) (h1.symm.trans (h.trans h2)))
  have := congrArg (fun w : Fin r × Canon.PlaneDisc => (w.2 : ℂ)) this
  simp [h0, (chord_pos e i).ne'] at this

/-- The framing of the proofs is the difference of the ends of the curve. -/
theorem curve_one_sub : curve e i 1 - curve e i 0 = (P.shadow r e).framing i := by
  have h1 : ((1 : ℝ) * chord e i : ℂ) = P.familyChordEnd e i := by
    rw [Complex.ofReal_one, one_mul]
    rfl
  have h0 : ((0 : ℝ) * chord e i : ℂ) = Canon.planeDiscCentre := by
    rw [Complex.ofReal_zero, zero_mul]
    rfl
  rw [curve, curve, h1, h0, Canon.discToPlane_coe, Canon.discToPlane_coe]
  rfl

/-- The derivative of a disc at its centre, in the direction of the tangent vector `1`. -/
abbrev derivative : EuclideanSpace ℝ (Fin 2) :=
  mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) planeModel
    (fun p => (homeomorph (agree P) r e).1 (i, p)) centreVector.proj (coords 1)

/-- The vectors on the way from the derivative of a disc at its centre to the chord. -/
def vector (t : ℝ) : ℂ :=
  ((1 - t) * (chord e i)⁻¹ + t) • dslope (curve e i) 0 t

variable {e i}

/-- The vectors start at the derivative. -/
theorem vector_zero (he : HasDerivAt (curve e i) (chord e i • coords.symm (derivative e i)) 0) :
    vector e i 0 = coords.symm (derivative e i) := by
  rw [vector, dslope_same, he.deriv, smul_smul]
  simp [(chord_pos e i).ne']

/-- The vectors end at the chord. -/
theorem vector_one : vector e i 1 = curve e i 1 - curve e i 0 := by
  rw [vector, dslope_of_ne _ one_ne_zero, slope_def_module]
  simp

/-- The vectors vary continuously. -/
theorem continuousOn_vector (he : DifferentiableAt ℝ (curve e i) 0) :
    ContinuousOn (vector e i) (Icc 0 1) := by
  refine ContinuousOn.smul (f := fun t : ℝ => (1 - t) * (chord e i)⁻¹ + t) (by fun_prop)
    fun t ht => ContinuousAt.continuousWithinAt ?_
  rcases eq_or_ne t 0 with rfl | h0
  · exact continuousAt_dslope_same.2 he
  · exact (continuousAt_dslope_of_ne h0).2 (continuousAt_curve e i ht)

/-- The vectors are not zero. -/
theorem vector_ne_zero (he : HasDerivAt (curve e i) (chord e i • coords.symm (derivative e i)) 0)
    (hd : derivative e i ≠ 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : vector e i t ≠ 0 := by
  rcases eq_or_ne t 0 with rfl | h0
  · rw [vector_zero he]
    exact (map_ne_zero_iff coords.symm coords.symm.injective).2 hd
  · have hl := inv_pos.2 (chord_pos e i)
    have ht0 : 0 < t := ht.1.lt_of_ne' h0
    refine smul_ne_zero (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) hl.le) ht0).ne' ?_
    rw [dslope_of_ne _ h0, slope_def_module]
    exact smul_ne_zero (inv_ne_zero (sub_ne_zero.2 h0)) (sub_ne_zero.2 (curve_ne e i ht h0))

/-- After the start the vectors are positive multiples of the chords of the curve. -/
theorem vector_eq_smul {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h0 : t ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ vector e i t = c • (curve e i t - curve e i 0) := by
  have hl := inv_pos.2 (chord_pos e i)
  have ht0 : 0 < t := ht.1.lt_of_ne' h0
  refine ⟨((1 - t) * (chord e i)⁻¹ + t) * t⁻¹, mul_pos (add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.2 ht.2) hl.le) ht0) (inv_pos.2 ht0), ?_⟩
  rw [vector, dslope_of_ne _ h0, slope_def_module, sub_zero, mul_smul]

variable (e)

/-- **The framed points of embedded discs.** Let `e` be a family of disjoint discs in the surface of
a gluing pattern whose derivatives at the centres are injective. The official framed points of `e`,
the centres with the images of the tangent vector `1`, are joined to the framed points which the
proofs take for `e` by a path of configurations with the same points. At each time `t > 0` of the
path the framings are positive multiples of chords of the discs, namely of those from the centres to
the points `t` times as far away as the ends of the chords of the proofs. -/
theorem exists_path_shadow (he : ∀ i, Function.Injective
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) planeModel
      (fun p => (homeomorph (agree P) r e).1 (i, p)) centreVector.proj)) :
    ∃ γ : Path (FramedConfiguration.ofEmbedding centreVector centreVector_ne_zero
        (homeomorph (agree P) r e) he) (framedPoints P r (P.shadow r e)),
      ∀ t i, ((γ t).1 i).proj = e.centres i ∧ (t ≠ 0 → ∃ c : ℝ, 0 < c ∧
        ((framedPoints P r).symm (γ t)).framing i = c • (curve e i t - curve e i 0)) := by
  have hd := fun i => hasDerivAt_curve e i (he i)
  have hne : ∀ i, derivative e i ≠ 0 := fun i h => centreVector_ne_zero
    (he i (h.trans (map_zero _).symm))
  let o := FramedConfiguration.ofEmbedding centreVector centreVector_ne_zero
    (homeomorph (agree P) r e) he
  let γ : Path ((framedPoints P r).symm o) (P.shadow r e) :=
    { toFun := fun t => ⟨fun i => (e.centres i, vector e i t), e.injective_centres,
        fun i => vector_ne_zero (hd i) (hne i) t.2⟩
      continuous_toFun := Continuous.subtype_mk (continuous_pi fun i => continuous_const.prodMk
        (continuousOn_iff_continuous_domRestrict.1
          (continuousOn_vector (hd i).differentiableAt))) _
      source' := Subtype.ext (funext fun i => Prod.ext
        (congrArg (fun z => e.1 (i, z)) (Subtype.ext (map_zero coords.symm).symm))
        (vector_zero (hd i)))
      target' := Subtype.ext (funext fun i => Prod.ext rfl (vector_one.trans (curve_one_sub e i))) }
  refine ⟨(γ.map (framedPoints P r).continuous).cast
    ((framedPoints P r).apply_symm_apply o).symm rfl, fun t i => ⟨rfl, fun h0 => ?_⟩⟩
  obtain ⟨c, hc, h⟩ := vector_eq_smul (e := e) (i := i) t.2 fun h => h0 (Subtype.ext h)
  refine ⟨c, hc, Eq.trans ?_ h⟩
  exact congrArg (fun x : P.PointFamily r => x.framing i)
    ((framedPoints P r).symm_apply_apply (γ t))

end Published2.Links.DiscShadow
