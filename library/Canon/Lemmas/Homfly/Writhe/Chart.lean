/-
Reduction of pictures in an oriented coordinate cube to pictures in the standard cube.
-/
import Canon.Lemmas.Homfly.Writhe.Points
import Canon.Lemmas.Homfly.Writhe.Slide
import Canon.Lemmas.Skein.SqrtSign

/-!
# Pictures in coordinate cubes are pictures in the standard cube after a slide

For an oriented coordinate cube `φ` of three-space some slide `J` inverts `φ` on the standard
cube, also to first order. Carrying framed links by `J` and its differential turns pictures in
`φ` into pictures in the standard cube and keeps the writhe and the link up to equivalence.

## Main definitions

* `Homfly.mapCurves J L`: the closed curves of `L` carried by `J` and its differential.

## Main results

* `Homfly.exists_slide_chart`: the slide.
* `Homfly.writhe_mapCurves`, `Homfly.equivalent_link_mapCurves`: the invariants are kept.
* `Homfly.showsPicture_mapCurves`, `Homfly.agreeOff_mapCurves`: the pictures are carried.
-/

noncomputable section

namespace Homfly

open Set Function Filter Skein
open scoped ContDiff Manifold Topology

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The closed curves of a system of framed curves carried by a map and its differential. -/
def mapCurves (J : R3 → R3) (L : FramedCurves) : FramedCurves :=
  ⟨0, L.2.1, Fin.elim0, fun j => (fun t => J ((L.2.2.2 j).1 t),
    fun t => fderiv ℝ J ((L.2.2.2 j).1 t) ((L.2.2.2 j).2 t))⟩

/-- The thickened plane is the whole space. -/
@[simp]
theorem thickening_univ : thickening (univ : Set ℂ) = univ := by
  simp [thickening]

/-- Framed closed curves without arcs form a framed link over the plane. -/
theorem isSurfaceTangle_univ {n : ℕ} (C : Fin n → (ℝ → R3) × (ℝ → R3))
    (h : Writhe.IsFramed (fun j => (C j).1) fun j => (C j).2) :
    IsSurfaceTangle univ ∅ ∅ ⟨0, n, Fin.elim0, C⟩ := by
  refine ⟨fun i => i.elim0, fun j => ⟨h.contDiff j, h.contDiff_field j, h.periodic j,
    h.periodic_field j, fun t => ⟨h.deriv_ne j t, fun a e =>
      (LinearIndependent.pair_iff' (h.deriv_ne j t)).1 (h.indep j t) a e.symm⟩⟩,
    fun i => i.elim0, fun j j' t ht t' ht' e => ?_, fun i => i.elim0, fun i => i.elim0,
    fun j t => by simp, by simp, by simp, fun i => i.elim0⟩
  obtain ⟨hj, k, hk⟩ := h.inj j j' t t' e
  refine ⟨hj, ?_⟩
  have h1 : (-1 : ℝ) < k := by rw [← hk]; linarith [ht.1, ht'.2]
  have h2 : (k : ℝ) < 1 := by rw [← hk]; linarith [ht.2, ht'.1]
  have h3 : k = 0 := by
    have : -1 < k := by exact_mod_cast h1
    have : k < 1 := by exact_mod_cast h2
    omega
  rw [h3] at hk
  linarith [show ((0 : ℤ) : ℝ) = 0 from Int.cast_zero]

variable {F : Set ℂ} {L L' : FramedCurves} {J : R3 → R3}

/-- The differential of a slide is injective. -/
theorem fderiv_injective_of_isSlide (hJ : BallStandard.IsSlide J) (p : R3) :
    Injective (fderiv ℝ J p) :=
  LinearMap.ker_eq_bot.1 (by
    by_contra hne
    exact (hJ.2.2.1 p).ne' (LinearMap.det_eq_zero_iff_ker_ne_bot.2 hne))

/-- A slide carries framed links to framed links over the plane. -/
theorem isSurfaceTangle_mapCurves (hL : IsSurfaceTangle F ∅ ∅ L) (hJ : BallStandard.IsSlide J) :
    IsSurfaceTangle univ ∅ ∅ (mapCurves J L) :=
  isSurfaceTangle_univ _ (hL.isFramed.map hJ.1 hJ.2.1 (fderiv_injective_of_isSlide hJ))

/-- A slide keeps the writhe of a framed link. -/
theorem writhe_mapCurves (hL : IsSurfaceTangle F ∅ ∅ L) (hJ : BallStandard.IsSlide J) :
    (mapCurves J L).writhe = L.writhe :=
  Writhe.writhe_slide hL.isFramed hJ

/-- A slide keeps the link of a framed link up to equivalence. -/
theorem equivalent_link_mapCurves (hL : IsSurfaceTangle F ∅ ∅ L) (hJ : BallStandard.IsSlide J) :
    hL.link.Equivalent (isSurfaceTangle_mapCurves hL hJ).link :=
  (hJ.2.2.2.2 _ hL.link _ fun _ _ => rfl).equivalent

/-- The framed points of carried curves are the carried framed points. -/
theorem points_mapCurves (hL : IsSurfaceTangle F ∅ ∅ L) (hJ : BallStandard.IsSlide J) :
    (mapCurves J L).points = pushPoints J '' L.points := by
  have h0 : IsEmpty (Fin L.1) := by
    rw [IsEmbeddingFamily.arcs_eq_zero hL]
    infer_instance
  simp only [FramedCurves.points, mapCurves, iUnion_of_empty, empty_union, image_iUnion]
  refine iUnion_congr fun j => ?_
  have hd : ∀ t, deriv (fun t => J ((L.2.2.2 j).1 t)) t =
      fderiv ℝ J ((L.2.2.2 j).1 t) (deriv (L.2.2.2 j).1 t) := fun t =>
    ((hJ.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((hL.isFramed.contDiff j).differentiable (by simp) t).hasDerivAt).deriv
  ext q
  constructor
  · rintro ⟨t, ht, a, e, b, ha, he, rfl⟩
    exact ⟨_, ⟨t, ht, a, e, b, ha, he, rfl⟩, by simp [pushPoints, hd t]⟩
  · rintro ⟨_, ⟨t, ht, a, e, b, ha, he, rfl⟩, rfl⟩
    exact ⟨t, ht, a, e, b, ha, he, by simp [pushPoints, hd t]⟩

/-- The differential of a left inverse on the standard cube inverts the differential. -/
theorem fderiv_comp_eq_of_eqOn {φ : R3 → R3} (hφ : ContDiff ℝ ∞ φ) (hJ : ContDiff ℝ ∞ J)
    (h : ∀ x ∈ standardBall, J (φ x) = x) {x : R3} (hx : x ∈ standardBall) :
    (fderiv ℝ J (φ x)).comp (fderiv ℝ φ x) = ContinuousLinearMap.id ℝ R3 := by
  set g : ℝ → R3 →L[ℝ] R3 := fun s =>
    (fderiv ℝ J (φ (s • x))).comp (fderiv ℝ φ (s • x)) with hg
  have hgc : Continuous g :=
    (((hJ.continuous_fderiv (by simp)).comp (hφ.continuous.comp (by fun_prop)))).clm_comp
      ((hφ.continuous_fderiv (by simp)).comp (by fun_prop))
  have hin : ∀ s ∈ Ico (0 : ℝ) 1, g s = ContinuousLinearMap.id ℝ R3 := by
    intro s hs
    have hnear : (fun y => J (φ y)) =ᶠ[𝓝 (s • x)] id := by
      have ho : IsOpen {p : R3 | ∀ k, |p k| < 3} := by
        simp only [ofPred_forall]
        exact isOpen_iInter_of_finite fun k =>
          isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k).abs continuous_const
      refine eventuallyEq_of_mem (ho.mem_nhds fun k => ?_) fun y hy => h y fun k => (hy k).le
      rw [show (s • x) k = s * x k from rfl, abs_mul, abs_of_nonneg hs.1]
      nlinarith [hx k, abs_nonneg (x k), hs.1, hs.2]
    have e := hnear.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_id] at e
    show (fderiv ℝ J (φ (s • x))).comp (fderiv ℝ φ (s • x)) = _
    rw [← fderiv_comp _ (hJ.differentiable (by simp) _) (hφ.differentiable (by simp) _)]
    exact e
  have hcl : IsClosed {s | g s = ContinuousLinearMap.id ℝ R3} :=
    isClosed_eq hgc continuous_const
  have h1 : (1 : ℝ) ∈ closure (Ico (0 : ℝ) 1) := by
    rw [closure_Ico zero_ne_one]; exact ⟨zero_le_one, le_rfl⟩
  simpa [hg] using hcl.closure_subset_iff.2 hin h1

/-- Every oriented coordinate cube is inverted on the standard cube by a slide, also to first
order. -/
theorem exists_slide_chart {φ : R3 → R3}
    (hφ : IsOrientedBall (Manifold.Orientation.euclidean 3) φ) :
    ∃ J, BallStandard.IsSlide J ∧ (∀ x ∈ standardBall, J (φ x) = x) ∧
      ∀ x ∈ standardBall, ∀ w, fderiv ℝ J (φ x) (fderiv ℝ φ x w) = w := by
  obtain ⟨J, hJ, he⟩ := BallStandard.exists_isSlide_comp_eq hφ
  exact ⟨J, hJ, he, fun x hx w =>
    congrArg (fun A : R3 →L[ℝ] R3 => A w)
      (fderiv_comp_eq_of_eqOn (contMDiff_iff_contDiff.1 hφ.1) hJ.1 he hx)⟩

variable {φ : R3 → R3} (hJ : BallStandard.IsSlide J) (he : ∀ x ∈ standardBall, J (φ x) = x)
include hJ he

/-- A point is carried into the standard cube exactly from the coordinate cube. -/
theorem mem_standardBall_iff (p : R3) : J p ∈ standardBall ↔ p ∈ φ '' standardBall := by
  constructor
  · intro hp
    exact ⟨J p, hp, hJ.2.1 (he _ hp)⟩
  · rintro ⟨x, hx, rfl⟩
    rwa [he x hx]

/-- A picture in the coordinate cube becomes the same picture in the standard cube. -/
theorem showsPicture_mapCurves (hL : IsSurfaceTangle F ∅ ∅ L)
    (hd : ∀ x ∈ standardBall, ∀ w, fderiv ℝ J (φ x) (fderiv ℝ φ x w) = w)
    {P : Set (R3 × R3 × R3)} (h : ShowsPicture φ P L) : ShowsPicture id P (mapCurves J L) := by
  rw [ShowsPicture, points_mapCurves hL hJ]
  have e : (fun q : R3 × R3 × R3 => (id q.1, fderiv ℝ id q.1 q.2.1, fderiv ℝ id q.1 q.2.2)) =
      id := by
    funext q; simp
  rw [e, image_id, image_id]
  ext q
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hq⟩
    have : p ∈ L.points ∩ Prod.fst ⁻¹' (φ '' standardBall) :=
      ⟨hp, (mem_standardBall_iff hJ he p.1).1 hq⟩
    rw [h] at this
    obtain ⟨r, hr, rfl⟩ := this
    simp only [pushPoints, he r.1 hr.2, hd r.1 hr.2]
    exact hr
  · intro hq
    have : (φ q.1, fderiv ℝ φ q.1 q.2.1, fderiv ℝ φ q.1 q.2.2) ∈
        L.points ∩ Prod.fst ⁻¹' (φ '' standardBall) := h ▸ mem_image_of_mem _ hq
    refine ⟨⟨_, this.1, ?_⟩, hq.2⟩
    simp [pushPoints, he q.1 hq.2, hd q.1 hq.2]

/-- Agreement off the coordinate cube becomes agreement off the standard cube. -/
theorem agreeOff_mapCurves (hL : IsSurfaceTangle F ∅ ∅ L) (hL' : IsSurfaceTangle F ∅ ∅ L')
    (h : AgreeOff φ L L') : AgreeOff id (mapCurves J L) (mapCurves J L') := by
  have key : ∀ {K : FramedCurves}, IsSurfaceTangle F ∅ ∅ K →
      (mapCurves J K).points \ Prod.fst ⁻¹' (id '' standardBall) =
        pushPoints J '' (K.points \ Prod.fst ⁻¹' (φ '' standardBall)) := by
    intro K hK
    rw [points_mapCurves hK hJ, image_id]
    ext q
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hq⟩
      exact ⟨p, ⟨hp, fun hm => hq ((mem_standardBall_iff hJ he p.1).2 hm)⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hq⟩, rfl⟩
      exact ⟨⟨p, hp, rfl⟩, fun hm => hq ((mem_standardBall_iff hJ he p.1).1 hm)⟩
  rw [AgreeOff, key hL, key hL', h]

end Homfly
