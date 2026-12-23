/-
Disjoint smooth discs on the standard closed surface, and what they leave.
-/
import Canon.Lemmas.GaugeAnalysis.Closure.Maps
import Canon.Lemmas.Manifold.InteriorChart
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Surface.Homogeneous
import Canon.Lemmas.Surface.BoundaryCount

/-!
# Discs on the standard surface

The auxiliary surface of a closure is the standard closed surface less open discs.  The discs are
parametrised by the plane, so that their rims are circles with a band on either side.

## Main definitions

* `GaugeAnalysis.Closure.Discs g n`: `n` disjoint smoothly embedded planes in the surface of genus
  `g`.
* `GaugeAnalysis.Closure.Discs.band`: the inside of a disc as a band along its rim.
* `GaugeAnalysis.Closure.Discs.body`, `GaugeAnalysis.Closure.Discs.rim`: the surface less the open discs
  and its boundary circles.

## Main results

* `GaugeAnalysis.Closure.exists_discs`: such planes exist for all `g` and `n`.
* `GaugeAnalysis.Closure.Discs.isOfType_body`, `GaugeAnalysis.Closure.Discs.boundary_body`: the body has
  type `(g, n, 0)` and the rims make up its boundary.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace GaugeAnalysis.Closure

/-- Disjoint smoothly embedded planes in the standard surface. -/
structure Discs (g n : ℕ) where
  /-- The planes. -/
  disc : Fin n → ℂ → Surface.standard g
  /-- Each is an open embedding. -/
  isOpenEmbedding : ∀ i, IsOpenEmbedding (disc i)
  /-- Each is a local diffeomorphism. -/
  isLocalDiffeomorph : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (disc i)
  /-- They are disjoint. -/
  disjoint : Pairwise fun i j => Disjoint (range (disc i)) (range (disc j))

/-- The standard surface is closed of its genus. -/
theorem isOfType_standard (g : ℕ) : Surface.IsOfType (Surface.standard g) g 0 0 :=
  ⟨fun j => j.elim0, ∅, fun j => j.elim0, fun i => i.elim0, fun j => j.elim0, rfl,
    ⟨(Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr (by simp))⟩⟩

/-- Disjoint planes exist in any number. -/
theorem exists_discs (g n : ℕ) : Nonempty (Discs g n) := by
  have hS : Surface.IsOfType (Surface.standard g) g 0 0 :=
    isOfType_standard g
  have : ConnectedSpace (Surface.standard g) := hS.connectedSpace
  obtain ⟨x⟩ : Nonempty (Surface.standard g) := inferInstance
  obtain ⟨e, -, -, -, htar, hsm, hsymm, -⟩ :=
    Manifold.exists_openPartialHomeomorph_of_isInteriorPoint
      (Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv)
      (BoundarylessManifold.isInteriorPoint (I := 𝓡 2) (x := x)) univ_mem
  let u : ℂ → ℂ := OpenPartialHomeomorph.univUnitBall
  let T : Fin n → ℂ → ℂ := fun i w => (3 * (i : ℕ) : ℝ) + u w
  have hu : IsOpenEmbedding u :=
    OpenPartialHomeomorph.univUnitBall.isOpenEmbedding rfl
  have hT : ∀ i, IsOpenEmbedding (T i) := fun i =>
    (Homeomorph.addLeft _).isOpenEmbedding.comp hu
  have hTs : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (T i) := fun i w => by
    let B := OpenPartialHomeomorph.univUnitBall.transHomeomorph
      (Homeomorph.addLeft ((3 * (i : ℕ) : ℝ) : ℂ))
    refine ⟨⟨B.toPartialEquiv, B.open_source, B.open_target, ?_, ?_⟩, mem_univ _, fun y _ => rfl⟩
    · exact (contDiff_const.add
        OpenPartialHomeomorph.contDiff_univUnitBall).contMDiff.contMDiffOn
    · exact (OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.comp
        (contDiff_const.add contDiff_id).contDiffOn fun y hy => hy).contMDiffOn
  have hnorm : ∀ i w, ‖T i w - ((3 * (i : ℕ) : ℝ) : ℂ)‖ < 1 := fun i w => by
    have h : u w ∈ ball (0 : ℂ) 1 := OpenPartialHomeomorph.univUnitBall.map_source (mem_univ w)
    simpa [T] using h
  have hes : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ e.symm := fun w =>
    ⟨⟨e.symm.toPartialEquiv, e.symm.open_source, e.symm.open_target,
      hsymm.contMDiffOn, hsm⟩, show w ∈ e.target by rw [htar]; exact mem_univ w, fun y _ => rfl⟩
  have hei : IsOpenEmbedding e.symm := e.symm.isOpenEmbedding htar
  refine ⟨⟨fun i => e.symm ∘ T i, fun i => hei.comp (hT i),
    fun i w => (hTs i w).comp _ _ (hes _), fun i j hij => disjoint_left.2 ?_⟩⟩
  rintro _ ⟨w, rfl⟩ ⟨w', hw'⟩
  have h := hei.injective hw'
  have h1 := hnorm i w
  have h2 := hnorm j w'
  rw [h] at h2
  have h3 : ‖((3 * (i : ℕ) : ℝ) : ℂ) - ((3 * (j : ℕ) : ℝ) : ℂ)‖ < 2 := by
    have := norm_sub_le (T i w - ((3 * (j : ℕ) : ℝ) : ℂ)) (T i w - ((3 * (i : ℕ) : ℝ) : ℂ))
    simp only [sub_sub_sub_cancel_left] at this
    linarith
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h3
  have h4 : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := by
    have : (1 : ℤ) ≤ |((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)| :=
      Int.one_le_abs (sub_ne_zero.2 fun h => hij (Fin.ext (by exact_mod_cast h)))
    exact_mod_cast this
  rw [show (3 * (i : ℕ) : ℝ) - (3 * (j : ℕ) : ℝ) = 3 * (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) by ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h3
  linarith

namespace Discs

variable {g n : ℕ} (d : Discs g n)

/-- The planes have no point in common, and each is injective. -/
theorem eq_of_disc_eq {i j : Fin n} {u v : ℂ} (h : d.disc i u = d.disc j v) : i = j ∧ u = v := by
  obtain rfl : i = j := by_contra fun hne =>
    (d.disjoint hne).ne_of_mem (mem_range_self u) (mem_range_self v) h
  exact ⟨rfl, (d.isOpenEmbedding i).injective h⟩

/-- The planes turned over by complex conjugation where `f` says so. -/
def flip (f : Fin n → Bool) : Discs g n where
  disc i := d.disc i ∘ (if f i then Complex.conjCLE else ContinuousLinearEquiv.refl ℝ ℂ)
  isOpenEmbedding i := by
    cases f i
    · exact (d.isOpenEmbedding i).comp (ContinuousLinearEquiv.refl ℝ ℂ).toHomeomorph.isOpenEmbedding
    · exact (d.isOpenEmbedding i).comp Complex.conjCLE.toHomeomorph.isOpenEmbedding
  isLocalDiffeomorph i w := by
    cases f i
    · exact ((ContinuousLinearEquiv.refl ℝ ℂ).toDiffeomorph.isLocalDiffeomorph w).comp _ _
        (d.isLocalDiffeomorph i _)
    · exact (Complex.conjCLE.toDiffeomorph.isLocalDiffeomorph w).comp _ _
        (d.isLocalDiffeomorph i _)
  disjoint i j h := (d.disjoint h).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)

/-- The surface less the centres of the discs. -/
def punctured : TopologicalSpace.Opens (Surface.standard g) :=
  ⟨(range fun i => d.disc i 0)ᶜ, (finite_range _).isClosed.isOpen_compl⟩

/-- The punctured surface misses exactly the centres. -/
theorem mem_punctured {q : Surface.standard g} : q ∈ d.punctured ↔ ∀ i, d.disc i 0 ≠ q := by
  change q ∈ (range fun i => d.disc i 0)ᶜ ↔ _
  simp

/-- The surface less the centres is connected. -/
theorem isConnected_punctured : IsConnected (d.punctured : Set (Surface.standard g)) := by
  have : ConnectedSpace (Surface.standard g) :=
    (isOfType_standard g).connectedSpace
  have hp : ∀ q : Surface.standard g, Surface.IsPlanarAt q := fun q =>
    Surface.isPlanarAt_of_isInteriorPoint (I := 𝓡 2) (by simp)
      BoundarylessManifold.isInteriorPoint
  refine ⟨?_, Surface.isPreconnected_compl_of_finite hp (finite_range _)⟩
  obtain ⟨q⟩ : Nonempty (Surface.standard g) := inferInstance
  rcases isEmpty_or_nonempty (Fin n) with h | h
  · exact ⟨q, fun ⟨i, _⟩ => isEmptyElim i⟩
  · obtain ⟨j⟩ := h
    refine ⟨d.disc j 1, ?_⟩
    rintro ⟨i, h⟩
    exact one_ne_zero (d.eq_of_disc_eq h).2.symm

/-- The inside of a disc as a band along its rim: the radius is `1 - 2 r`. -/
def band (i : Fin n) (p : Circle × ℝ) : Surface.standard g :=
  d.disc i (bandPolar p)

/-- The bands are injective and disjoint below their middles. -/
theorem band_eq {i j : Fin n} {p q : Circle × ℝ} (hp : p.2 < 1 / 2) (hq : q.2 < 1 / 2)
    (h : d.band i p = d.band j q) : i = j ∧ p = q := by
  obtain ⟨rfl, h'⟩ := d.eq_of_disc_eq h
  exact ⟨rfl, injOn_bandPolar hp hq h'⟩

/-- A band is continuous. -/
theorem continuous_band (i : Fin n) : Continuous (d.band i) :=
  (d.isOpenEmbedding i).continuous.comp contMDiff_bandPolar.continuous

/-- A band is a local diffeomorphism below its middle. -/
theorem isLocalDiffeomorphAt_band (i : Fin n) {p : Circle × ℝ} (hp : p.2 < 1 / 2) :
    IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ (d.band i) p :=
  (isLocalDiffeomorphAt_bandPolar hp).comp _ _ (d.isLocalDiffeomorph i _)

/-- A band misses the centres below its middle. -/
theorem band_mem_punctured (i : Fin n) {p : Circle × ℝ} (hp : p.2 < 1 / 2) :
    d.band i p ∈ d.punctured := by
  refine d.mem_punctured.2 fun j h => ?_
  obtain ⟨-, h'⟩ := d.eq_of_disc_eq h
  have := congrArg norm h'
  rw [norm_zero, norm_bandPolar, abs_of_pos (by linarith)] at this
  linarith

/-- The surface less the open discs. -/
def body : Set (Surface.standard g) :=
  (⋃ i, d.disc i '' ball 0 1)ᶜ

/-- The body is closed. -/
theorem isClosed_body : IsClosed d.body :=
  (isOpen_iUnion fun i => (d.isOpenEmbedding i).isOpenMap _ isOpen_ball).isClosed_compl

/-- The body is compact. -/
theorem isCompact_body : IsCompact d.body :=
  have : CompactSpace (Surface.standard g) :=
    (isOfType_standard g).compactSpace
  d.isClosed_body.isCompact

/-- The body is the complement of the open unit discs. -/
theorem mem_body {q : Surface.standard g} :
    q ∈ d.body ↔ ∀ i u, d.disc i u = q → 1 ≤ ‖u‖ := by
  simp only [body, mem_compl_iff, mem_iUnion, mem_image, mem_ball_zero_iff, not_exists, not_and]
  exact forall₂_congr fun i u => ⟨fun h e => not_lt.1 fun hl => h hl e,
    fun h hl e => not_le.2 hl (h e)⟩

/-- The body misses the centres. -/
theorem body_subset_punctured : d.body ⊆ d.punctured := fun _ hq =>
  d.mem_punctured.2 fun i h => (zero_lt_one' ℝ).not_ge
    (norm_zero (E := ℂ) ▸ d.mem_body.1 hq i 0 h)

/-- The rims lie in the body. -/
theorem band_zero_mem_body (i : Fin n) (z : Circle) : d.band i (z, 0) ∈ d.body :=
  d.mem_body.2 fun j u h => by
    obtain ⟨-, rfl⟩ := d.eq_of_disc_eq h
    simp [norm_bandPolar]

/-- A point of the punctured surface is in the body or in the inside of a band. -/
theorem mem_body_or_band {q : Surface.standard g} (hq : q ∈ d.punctured) :
    q ∈ d.body ∨ ∃ i p, p.2 ∈ Ioo (0 : ℝ) (1 / 2) ∧ d.band i p = q := by
  by_cases h : q ∈ d.body
  · exact Or.inl h
  obtain ⟨i, u, hu, rfl⟩ : ∃ i u, ‖u‖ < 1 ∧ d.disc i u = q := by
    simpa [body] using h
  have h0 : u ≠ 0 := fun e => d.mem_punctured.1 hq i (by rw [e])
  have hpos : 0 < ‖u‖ := norm_pos_iff.2 h0
  refine Or.inr ⟨i, (⟨u / (‖u‖ : ℂ), by simp [Submonoid.unitSphere, h0]⟩, (1 - ‖u‖) / 2),
    ⟨by linarith, by linarith⟩, ?_⟩
  show d.disc i _ = _
  congr 1
  rw [bandPolar]
  push_cast
  field_simp [Complex.ofReal_ne_zero.2 hpos.ne']
  ring

/-- A point of the body is no point of the inside of a band. -/
theorem band_notMem_body (i : Fin n) {p : Circle × ℝ} (hp : p.2 ∈ Ioo (0 : ℝ) (1 / 2)) :
    d.band i p ∉ d.body := fun h => by
  have := d.mem_body.1 h i _ rfl
  rw [norm_bandPolar, abs_of_pos (by linarith [hp.2])] at this
  linarith [hp.1]

/-- The closed discs of radius `1 - 2 δ`. -/
def inner (δ : ℝ) : Set (Surface.standard g) :=
  ⋃ i, d.disc i '' closedBall 0 (1 - 2 * δ)

/-- The smaller closed discs are closed. -/
theorem isClosed_inner (δ : ℝ) : IsClosed (d.inner δ) :=
  isClosed_iUnion_of_finite fun i =>
    ((isCompact_closedBall _ _).image (d.isOpenEmbedding i).continuous).isClosed

/-- The smaller closed discs miss the body. -/
theorem notMem_inner {q : Surface.standard g} (hq : q ∈ d.body) {δ : ℝ} (hδ : 0 < δ) :
    q ∉ d.inner δ := by
  simp only [inner, mem_iUnion, mem_image, mem_closedBall_zero_iff, not_exists, not_and]
  intro i u hu h
  linarith [d.mem_body.1 hq i u h]

/-- A band point outside the smaller discs is near the rim. -/
theorem lt_of_notMem_inner {i : Fin n} {p : Circle × ℝ} {δ : ℝ} (hp : p.2 < 1 / 2)
    (h : d.band i p ∉ d.inner δ) : p.2 < δ := by
  by_contra hle
  refine h (mem_iUnion.2 ⟨i, _, ?_, rfl⟩)
  rw [mem_closedBall_zero_iff, norm_bandPolar, abs_of_pos (by linarith)]
  linarith [not_lt.1 hle]

/-- The rim of the `i`-th disc in the body. -/
def rim (i : Fin n) : C(Circle, d.body) where
  toFun z := ⟨d.band i (z, 0), d.band_zero_mem_body i z⟩
  continuous_toFun := ((d.continuous_band i).comp (continuous_id.prodMk continuous_const)).subtype_mk _

@[simp] theorem coe_rim (i : Fin n) (z : Circle) :
    (d.rim i z : Surface.standard g) = d.band i (z, 0) := rfl

/-- A rim is an embedded circle. -/
theorem isEmbedding_rim (i : Fin n) : IsEmbedding (d.rim i) :=
  ((d.rim i).continuous.isClosedEmbedding fun _ _ h =>
    (Prod.ext_iff.1 (d.band_eq (by norm_num) (by norm_num) (congrArg Subtype.val h)).2).1).isEmbedding

/-- Different rims are disjoint. -/
theorem pairwise_disjoint_rim : Pairwise fun i j => Disjoint (range (d.rim i)) (range (d.rim j)) :=
  fun i j hij => disjoint_left.2 fun x ⟨z, hz⟩ ⟨w, hw⟩ =>
    hij (d.band_eq (p := (z, 0)) (q := (w, 0)) (by norm_num) (by norm_num)
      (congrArg Subtype.val (hz.trans hw.symm))).1

/-- The body has type `(g, n, 0)`. -/
theorem isOfType_body : Surface.IsOfType d.body g n 0 := by
  let L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  have himg : ∀ i, (d.disc i ∘ L) '' ball 0 1 = d.disc i '' ball 0 1 := fun i => by
    rw [image_comp, L.image_ball, map_zero]
  refine ⟨fun i => d.disc i ∘ L, ∅, fun i => (d.isOpenEmbedding i).comp L.toHomeomorph.isOpenEmbedding,
    fun i j hij => (d.disjoint hij).mono
      ((image_subset_range _ _).trans (range_comp_subset_range _ _))
      ((image_subset_range _ _).trans (range_comp_subset_range _ _)),
    fun i => by simp, rfl, ⟨Homeomorph.setCongr ?_⟩⟩
  simp only [himg, Finset.coe_empty, union_empty, body]

/-- The rims make up the boundary of the body. -/
theorem boundary_body : TopManifold.boundary 2 d.body = ⋃ i, range (d.rim i) := by
  let L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  have hset : ((⋃ i, (d.disc i ∘ L) '' ball 0 1) ∪ (∅ : Set (Surface.standard g)))ᶜ = d.body := by
    simp only [image_comp, L.image_ball, map_zero, union_empty, body]
  ext x
  rw [← TopManifold.preimage_boundary (Homeomorph.setCongr hset.symm), mem_preimage,
    Surface.mem_boundary_compl_discs_iff (fun i => d.disc i ∘ L) ∅
      (fun q => Surface.isPlanarAt_of_isInteriorPoint (I := 𝓡 2) (by simp)
        BoundarylessManifold.isInteriorPoint)
      (fun i => (d.isOpenEmbedding i).comp L.toHomeomorph.isOpenEmbedding)
      (fun i j hij => (d.disjoint hij).mono
        ((image_subset_range _ _).trans (range_comp_subset_range _ _))
        ((image_subset_range _ _).trans (range_comp_subset_range _ _)))
      finite_empty (fun _ => disjoint_empty _)]
  simp only [mem_iUnion, mem_image, mem_sphere_zero_iff_norm, comp_apply, mem_range]
  refine exists_congr fun i => ⟨?_, ?_⟩
  · rintro ⟨v, hv, h⟩
    refine ⟨⟨L v, by simpa [Submonoid.unitSphere] using hv⟩, Subtype.ext ?_⟩
    show d.disc i _ = (x : Surface.standard g)
    refine Eq.trans ?_ h
    simp [bandPolar]
  · rintro ⟨z, rfl⟩
    refine ⟨L.symm z, (L.symm.norm_map _).trans (Circle.norm_coe z), ?_⟩
    show d.disc i (L (L.symm z)) = d.disc i _
    simp [bandPolar]

end Discs

end GaugeAnalysis.Closure
