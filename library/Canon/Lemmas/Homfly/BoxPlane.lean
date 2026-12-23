/-
The thickened square as a copy of three-space, and a Hopf link in it.
-/
import Canon.Lemmas.Homfly.Annulus.LoopTangle
import Canon.Lemmas.Homfly.BoxUnknot
import Canon.Lemmas.Homfly.PlaneValue.ClosedBraid
import Canon.Lemmas.Homfly.PlaneValue.Functional
import Canon.Lemmas.Homfly.PlaneValue.Span
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# The thickened square as a copy of three-space

The sigmoid in the two horizontal coordinates is a slide of three-space onto the thickened
interior of the unit square.  So the skein of the square is spanned by the empty link, and a
closed braid moved into the square keeps the value of its link.

## Main definitions

* `Homfly.BoxPlane.squash`: the slide.
* `Homfly.BoxPlane.hopfCurves`: the closure of `σ²` on two strands, moved into the square.

## Main results

* `Homfly.BoxPlane.exists_mk_eq_smul_empty`: the skein of the square is spanned by the empty link.
* `Homfly.BoxPlane.planeInvariant_hopfCurves`: the value of the Hopf link with two positive
  crossings.
-/

noncomputable section

namespace Homfly.BoxPlane

open Set Function Real Knot.BallCurve PlanarAlgebra Skein
open scoped ContDiff

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The sigmoid in the two horizontal coordinates. -/
def squash (p : R3) : R3 :=
  vec (sigmoid (p 0)) (sigmoid (p 1)) (p 2)

/-- The logit in the two horizontal coordinates. -/
def spread (p : R3) : R3 :=
  vec (log (p 0 / (1 - p 0))) (log (p 1 / (1 - p 1))) (p 2)

/-- The segment from the identity to the sigmoid. -/
def squashFamily (q : ℝ × R3) : R3 :=
  vec ((1 - q.1) * q.2 0 + q.1 * sigmoid (q.2 0)) ((1 - q.1) * q.2 1 + q.1 * sigmoid (q.2 1))
    (q.2 2)

lemma squashFamily_one : (fun y => squashFamily (1, y)) = squash := by
  funext y
  simp [squashFamily, squash]

lemma hasDerivAt_coord (u s : ℝ) :
    HasDerivAt (fun x => (1 - u) * x + u * sigmoid x)
      (1 - u + u * (sigmoid s * (1 - sigmoid s))) s := by
  simpa using ((hasDerivAt_id s).const_mul (1 - u)).fun_add ((hasDerivAt_sigmoid s).const_mul u)

lemma coord_deriv_pos {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    0 < 1 - u + u * (sigmoid s * (1 - sigmoid s)) := by
  have h := mul_pos (sigmoid_pos s) (sub_pos.2 (sigmoid_lt_one s))
  rcases eq_or_lt_of_le hu.2 with rfl | hlt
  · simpa using h
  · nlinarith [hu.1]

lemma contDiff_squashFamily : ContDiff ℝ ∞ squashFamily := by
  have hσ : ContDiff ℝ ∞ sigmoid := contDiff_sigmoid.of_le le_top
  have hp : ∀ k, ContDiff ℝ ∞ fun q : ℝ × R3 => q.2 k := fun k =>
    (contDiff_piLp_apply (p := 2) (i := k)).comp contDiff_snd
  exact contDiff_vec
    (((contDiff_const.sub contDiff_fst).mul (hp 0)).add (contDiff_fst.mul (hσ.comp (hp 0))))
    (((contDiff_const.sub contDiff_fst).mul (hp 1)).add (contDiff_fst.mul (hσ.comp (hp 1))))
    (hp 2)

/-- **Squashing is a slide.** -/
theorem isSlide_squash : BallStandard.IsSlide squash := by
  rw [← squashFamily_one]
  refine BallStandard.isSlide_of_family contDiff_squashFamily (fun x => ?_)
    (fun u hu x y h => ?_) fun u hu x => ?_
  · ext k; fin_cases k <;> simp [squashFamily, vec]
  · have hm : StrictMono fun s => (1 - u) * s + u * sigmoid s :=
      strictMono_of_deriv_pos fun s => by
        rw [(hasDerivAt_coord u s).deriv]; exact coord_deriv_pos hu s
    obtain ⟨h0, h1, h2⟩ := vec_eq_iff.1 h
    ext k
    fin_cases k
    exacts [hm.injective h0, hm.injective h1, h2]
  · intro a b hab
    have hdiff : DifferentiableAt ℝ (fun y => squashFamily (u, y)) x :=
      ((contDiff_squashFamily.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) x
    have hproj : ∀ k : Fin 3, HasFDerivAt (fun y : R3 => y k)
        (PiLp.proj 2 (fun _ : Fin 3 => ℝ) k : R3 →L[ℝ] ℝ) x := fun k =>
      (PiLp.proj 2 (fun _ : Fin 3 => ℝ) k : R3 →L[ℝ] ℝ).hasFDerivAt
    have key : ∀ (k : Fin 3) (c : R3),
        fderiv ℝ (fun y => squashFamily (u, y)) x c k =
          ![1 - u + u * (sigmoid (x 0) * (1 - sigmoid (x 0))),
            1 - u + u * (sigmoid (x 1) * (1 - sigmoid (x 1))), 1] k * c k := by
      intro k c
      have h1 := ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) k : R3 →L[ℝ] ℝ)).hasFDerivAt.comp x
        hdiff.hasFDerivAt
      fin_cases k
      · have h2 := (hasDerivAt_coord u (x 0)).comp_hasFDerivAt x (hproj 0)
        have h3 := h1.unique (by simpa [squashFamily, vec, Function.comp_def] using h2)
        simpa using congrArg (fun A : R3 →L[ℝ] ℝ => A c) h3
      · have h2 := (hasDerivAt_coord u (x 1)).comp_hasFDerivAt x (hproj 1)
        have h3 := h1.unique (by simpa [squashFamily, vec, Function.comp_def] using h2)
        simpa using congrArg (fun A : R3 →L[ℝ] ℝ => A c) h3
      · have h3 := h1.unique (by simpa [squashFamily, vec, Function.comp_def] using hproj 2)
        simpa using congrArg (fun A : R3 →L[ℝ] ℝ => A c) h3
    ext k
    have hk := congrArg (fun c : R3 => c k) hab
    simp only [key] at hk
    refine mul_left_cancel₀ ?_ hk
    fin_cases k <;> simp [(coord_deriv_pos hu _).ne']

/-- The thickened interior of the square. -/
theorem mem_thickening_square {p : R3} :
    p ∈ thickening (standardBox 0) ↔ p 0 ∈ Ioo (0 : ℝ) 1 ∧ p 1 ∈ Ioo (0 : ℝ) 1 := by
  rw [thickening, mem_preimage, standardBox_eq, Complex.interior_reProdIm, interior_Icc,
    interior_Icc]
  simp [shadow, Complex.mem_reProdIm]

/-- Squashed points lie over the square. -/
theorem squash_mem (p : R3) : squash p ∈ thickening (standardBox 0) :=
  mem_thickening_square.2 ⟨by simp [squash, vec, sigmoid_pos, sigmoid_lt_one],
    by simp [squash, vec, sigmoid_pos, sigmoid_lt_one]⟩

lemma sigmoid_log {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : sigmoid (log (y / (1 - y))) = y := by
  have h : 0 < 1 - y := sub_pos.2 hy.2
  rw [sigmoid_def, exp_neg, exp_log (div_pos hy.1 h)]
  have := hy.1.ne'
  field_simp
  ring

/-- Spreading undoes squashing over the square. -/
theorem squash_spread {p : R3} (hp : p ∈ thickening (standardBox 0)) : squash (spread p) = p := by
  obtain ⟨h0, h1⟩ := mem_thickening_square.1 hp
  ext k
  fin_cases k <;> simp [squash, spread, vec, sigmoid_log h0, sigmoid_log h1]

/-- Spreading is smooth over the square. -/
theorem contDiffOn_spread : ContDiffOn ℝ ∞ spread (thickening (standardBox 0)) := by
  intro p hp
  obtain ⟨h0, h1⟩ := mem_thickening_square.1 hp
  have hk : ∀ k : Fin 3, p k ∈ Ioo (0 : ℝ) 1 →
      ContDiffAt ℝ ∞ (fun q : R3 => log (q k / (1 - q k))) p := fun k hk => by
    have hc : ContDiffAt ℝ ∞ (fun q : R3 => q k) p :=
      (contDiff_piLp_apply (p := 2) (i := k)).contDiffAt
    have h1 : ContDiffAt ℝ ∞ (fun q : R3 => q k / (1 - q k)) p :=
      hc.div (contDiffAt_const.sub hc) (sub_pos.2 hk.2).ne'
    exact h1.log (div_pos hk.1 (sub_pos.2 hk.2)).ne'
  have : ContDiffAt ℝ ∞ spread p := by
    rw [contDiffAt_piLp]
    intro k
    fin_cases k
    · simpa [spread, vec] using hk 0 h0
    · simpa [spread, vec] using hk 1 h1
    · simpa [spread, vec] using (contDiff_piLp_apply (p := 2) (i := (2 : Fin 3))).contDiffAt
  exact this.contDiffWithinAt

/-- The squashing of the plane into the square. -/
theorem isEmbeddingFamily_squash :
    IsEmbeddingFamily (fun _ => univ) (standardBox 0) fun _ : Fin 1 => squash :=
  ⟨fun _ => isSlide_squash.1.contDiffOn,
    fun _ p _ => preservesAt_euclidean_of_det_pos (isSlide_squash.2.2.1 p),
    fun i j _ _ _ _ e => ⟨Subsingleton.elim i j, isSlide_squash.2.1 e⟩,
    fun _ p _ => squash_mem p⟩

/-- The differentials of squashing and spreading compose to the identity over the square. -/
theorem fderiv_squash_comp_spread {p : R3} (hp : p ∈ thickening (standardBox 0)) :
    (fderiv ℝ squash (spread p)).comp (fderiv ℝ spread p) = ContinuousLinearMap.id ℝ R3 := by
  have ho := isOpen_thickening (standardBox 0)
  have hs : DifferentiableAt ℝ spread p :=
    ((contDiffOn_spread.contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp))
  have he : squash ∘ spread =ᶠ[nhds p] id :=
    Filter.eventuallyEq_of_mem (ho.mem_nhds hp) fun q hq => squash_spread hq
  rw [← fderiv_comp p ((isSlide_squash.1.differentiable (by simp)) _) hs, he.fderiv_eq, fderiv_id]

/-- The spreading of the square over the plane. -/
theorem isEmbeddingFamily_spread :
    IsEmbeddingFamily (fun _ => standardBox 0) univ fun _ : Fin 1 => spread := by
  refine ⟨fun _ => contDiffOn_spread, fun _ p hp => preservesAt_euclidean_of_det_pos ?_,
    fun i j p hp q hq e => ⟨Subsingleton.elim i j, ?_⟩, fun _ _ _ => by simp [thickening]⟩
  · have h := congrArg (fun A : R3 →L[ℝ] R3 => LinearMap.det (A : R3 →ₗ[ℝ] R3))
      (fderiv_squash_comp_spread hp)
    simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp] at h
    have h' : (fderiv ℝ squash (spread p)).det * (fderiv ℝ spread p).det = 1 :=
      h.trans LinearMap.det_id
    exact pos_of_mul_pos_right (h'.ge.trans_lt' one_pos) (isSlide_squash.2.2.1 _).le
  · rw [← squash_spread hp, e, squash_spread hq]

variable {R : Type*} [CommRing R] (x v : Rˣ) (z : R)

/-- **The skein of the square is spanned by the empty link.** -/
theorem exists_mk_eq_smul_empty {z' : R} (hz : z' * z = 1) (L : ClosedLink (standardBox 0)) :
    ∃ c : R, ClosedSkein.mk x v z L =
      c • ClosedSkein.mk x v z (ClosedLink.empty (standardBox 0)) := by
  have hI := isEmbeddingFamily_squash
  have hJ := isEmbeddingFamily_spread
  obtain ⟨c, hc⟩ := Homfly.exists_mk_eq_smul_empty x v z hz (hJ.push fun _ => L)
  refine ⟨c, ?_⟩
  let P := (MultilinearMap.ofSubsingleton R (ClosedSkein univ x v z)
    (ClosedSkein (standardBox 0) x v z) (0 : Fin 1)).symm (ClosedSkein.pushMap hI x v z)
  have hP : ∀ D : ClosedLink (univ : Set ℂ),
      P (ClosedSkein.mk x v z D) = ClosedSkein.mk x v z (hI.push fun _ => D) := fun D => by
    show ClosedSkein.pushMap hI x v z _ = _
    rw [← ClosedSkein.pushMap_mk]
  have hback : ∀ D : ClosedLink (standardBox 0), ∀ q ∈ D.1.points,
      pushPoints squash (pushPoints spread q) = q := fun D q hq => by
    have hm := IsEmbeddingFamily.fst_mem_thickening D.2 hq
    have hd := fderiv_squash_comp_spread hm
    simp only [pushPoints, squash_spread hm]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · exact congrArg (fun A : R3 →L[ℝ] R3 => A q.2.1) hd
    · exact congrArg (fun A : R3 →L[ℝ] R3 => A q.2.2) hd
  have h1 : (hI.push fun _ => hJ.push fun _ => L).1.points = L.1.points := by
    show (pushUnion _ _).points = _
    rw [hI.points_pushUnion fun _ => (hJ.push fun _ => L).2]
    show ⋃ _ : Fin 1, pushPoints squash '' (pushUnion _ _).points = _
    rw [hJ.points_pushUnion fun _ => L.2, iUnion_const, iUnion_const, image_image]
    exact (image_congr (hback L)).trans (image_id' _)
  have h2 : (hI.push fun _ => ClosedLink.empty (univ : Set ℂ)).1.points =
      (ClosedLink.empty (standardBox 0)).1.points := by
    show (pushUnion _ _).points = _
    rw [hI.points_pushUnion fun _ => (ClosedLink.empty (univ : Set ℂ)).2]
    simp [ClosedLink.empty, FramedCurves.points]
  have := congrArg P hc
  rw [map_smul, hP, hP] at this
  simpa only [ClosedSkein.mk, AnnulusLoop.mk_eq_of_points_eq h1,
    AnnulusLoop.mk_eq_of_points_eq h2] using this

/-- The word `σσ` on two strands. -/
def hopfWord : List (Fin (2 - 1) × Bool) :=
  [(0, true), (0, true)]

/-- The closure of `σσ` in the annulus of the plane. -/
def hopfPlane : FramedCurves :=
  AnnulusLoop.curves (Braid.strandPerm hopfWord)
    (fun k θ => (Braid.ClosedBraid.strandPos hopfWord k θ).1)
    (fun k θ => (Braid.ClosedBraid.strandPos hopfWord k θ).2)
    (Braid.ClosedBraid.cycleMin (Braid.strandPerm hopfWord))

theorem isSurfaceTangle_hopfPlane : IsSurfaceTangle univ ∅ ∅ hopfPlane :=
  AnnulusLoop.isSurfaceTangle_curves mem_interior_univ
    (Braid.ClosedBraid.isConfLoop_strandPos _)
    (Braid.ClosedBraid.existsUnique_sameCycle_cycleMin _)

/-- The Hopf link with two positive crossings, in the thickened square. -/
def hopfCurves : FramedCurves :=
  mapCurves squash hopfPlane

theorem isSurfaceTangle_hopfCurves : IsSurfaceTangle (standardBox 0) ∅ ∅ hopfCurves := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h8, h9, h10⟩ :=
    isSurfaceTangle_mapCurves isSurfaceTangle_hopfPlane isSlide_squash
  exact ⟨h1, h2, h3, h4, h5, fun i => i.elim0, fun j t => squash_mem _, h8, h9, h10⟩

/-- **The value of the Hopf link with two positive crossings**: for `z = s - s⁻¹` and
`δ = (v⁻¹ - v) / z` it is `δ² v² + δ v z`. -/
theorem planeInvariant_hopfCurves {K : Type*} [Field K] (v s : Kˣ)
    (hz : IsUnit ((s : K) - (s : K)⁻¹)) (hv : (v : K) ^ 2 ≠ 1) :
    planeInvariant v v hz (⟨hopfCurves, isSurfaceTangle_hopfCurves⟩ : ClosedLink (standardBox 0)) =
      circleValue v s ^ 2 * (v : K) ^ 2 + circleValue v s * v * ((s : K) - (s : K)⁻¹) := by
  let _ : Invertible (1 : K) := invertibleOne
  have h0 := planeInvariant_curves_strandPos v v s hz hv hopfWord
    (F := univ) isSurfaceTangle_hopfPlane
  obtain ⟨tr, htr⟩ := HeckeAlgebraB.exists_isOcneanuTrace ((s : K) - (s : K)⁻¹) 1
    (((s : K) - (s : K)⁻¹) / (1 - (v : K) ^ 2))
  rw [skeinTrace_ofBraid v v s htr] at h0
  have hσ : Braid.BraidGroup.mk 2 (FreeGroup.mk hopfWord) =
      Braid.BraidGroup.σ (0 : Fin (2 - 1)) * Braid.BraidGroup.σ (0 : Fin (2 - 1)) := rfl
  have hT : tr 2 (HeckeAlgebraB.T ((s : K) - (s : K)⁻¹) 1 (n := 2) (0 : Fin (2 - 1))) =
      ((s : K) - (s : K)⁻¹) / (1 - (v : K) ^ 2) := by
    have := htr.markov 0 1 1
    simpa [htr.map_one] using this
  have he : Multiplicative.toAdd (Braid.BraidGroup.exponentSum 2
      (Braid.BraidGroup.mk 2 (FreeGroup.mk hopfWord))) = 2 := by
    rw [hσ]; simp [Braid.BraidGroup.exponentSum]
  have hb : HeckeAlgebraB.braidHom ((s : K) - (s : K)⁻¹) 1 2
      (Braid.BraidGroup.mk 2 (FreeGroup.mk hopfWord)) =
      ((s : K) - (s : K)⁻¹) • HeckeAlgebraB.T _ 1 (n := 2) (0 : Fin (2 - 1)) + 1 := by
    rw [hσ, map_mul]
    simp [HeckeAlgebraB.braidHom, HeckeAlgebraB.braidUnitHom, HeckeAlgebraB.unitT,
      HeckeAlgebraB.T_mul_self]
  rw [he, hb, map_add, map_smul, hT, htr.map_one, smul_eq_mul] at h0
  have e : planeInvariant v v hz
      (⟨hopfCurves, isSurfaceTangle_hopfCurves⟩ : ClosedLink (standardBox 0)) =
        planeInvariant v v hz (⟨hopfPlane, isSurfaceTangle_hopfPlane⟩ : ClosedLink univ) := by
    simp only [planeInvariant, mul_inv_cancel, one_zpow, Units.val_one, one_mul]
    exact (linkValue_eq_of_equivalent v hz rfl
      (equivalent_link_mapCurves isSurfaceTangle_hopfPlane isSlide_squash)).symm
  rw [e]
  refine h0.trans ?_
  have h1 : (1 : K) - (v : K) ^ 2 ≠ 0 := sub_ne_zero.2 hv.symm
  have h2 := v.ne_zero
  have h3 := hz.ne_zero
  simp only [circleValue, zpow_ofNat]
  generalize (s : K) - (s : K)⁻¹ = z at h3 ⊢
  field_simp
  ring

end Homfly.BoxPlane
