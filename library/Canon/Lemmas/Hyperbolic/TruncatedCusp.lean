/-
The model of a rank two cusp cut off along a horospherical torus, as a 3-manifold with boundary.
-/
import Canon.Lemmas.Hyperbolic.BoundarylessModel

/-!
# The truncated model of a rank two cusp

The orbit space `X` of `H³` by the translations by two complex numbers `w₁`, `w₂` that are
linearly independent over `ℝ` is the model of a rank two cusp. Cutting it off along the torus of
height one gives a 3-manifold with boundary, with charts in the half-space `EuclideanHalfSpace 3`,
whose boundary is this torus and whose interior is a copy of `X`.

* `Hyperbolic.restrictSubtype`: the restriction of an open partial homeomorphism to two subtypes
  that correspond under it.
* `Hyperbolic.UpperHalfSpace.compress τ`: the vertical compression `(z, t) ↦ (z, t / (1 + τ t))`.
* `Hyperbolic.TruncatedCusp w₁ w₂ h`: the image of `{(z, t) | t ≤ 1}` in `X`, with the charts
  `Hyperbolic.TruncatedCusp.chart`: local inverses of the projection `H³ → X` followed by
  `(z, t) ↦ (1 - t, re z, im z)`.
* `Hyperbolic.TruncatedCusp.interior_eq`, `Hyperbolic.TruncatedCusp.mk_notMem_interior`: the
  interior points are the images of the points of height less than one; the torus of height one
  is the boundary.
* `Hyperbolic.TruncatedCusp.incl`: the embedding of `X` onto the interior, induced by
  `(z, t) ↦ (z, t / (1 + t))` (`Hyperbolic.TruncatedCusp.isEmbedding_incl`,
  `Hyperbolic.TruncatedCusp.range_incl`), so that the cusp of `X` ends at the boundary torus.
* `Hyperbolic.TruncatedCusp.deformation`, `Hyperbolic.TruncatedCusp.collapse`: homotopies from
  the composites of `incl` and the inclusion of the truncated model into `X` to the identity of
  `X` and of the truncated model.
-/

open scoped Manifold
open Topology

noncomputable section

namespace Hyperbolic


section Restrict

variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]

open scoped Classical in
/-- The restriction of an open partial homeomorphism `e` to the subtypes of two predicates `A`
and `B` that correspond under `e`: on the source of `e`, a point satisfies `A` exactly when its
image satisfies `B`. Off the source and the target the two maps take the values `a₀` and `b₀`. -/
def restrictSubtype (e : OpenPartialHomeomorph α β) {A : α → Prop} {B : β → Prop}
    (hAB : ∀ x ∈ e.source, A x ↔ B (e x)) (a₀ : Subtype A) (b₀ : Subtype B) :
    OpenPartialHomeomorph (Subtype A) (Subtype B) where
  toFun x := if hx : x.1 ∈ e.source then ⟨e x.1, (hAB x.1 hx).1 x.2⟩ else b₀
  invFun y := if hy : y.1 ∈ e.target then
    ⟨e.symm y.1, (hAB _ (e.map_target hy)).2 (by rw [e.right_inv hy]; exact y.2)⟩ else a₀
  source := {x | x.1 ∈ e.source}
  target := {y | y.1 ∈ e.target}
  map_source' x hx := by
    have hx' : x.1 ∈ e.source := hx
    rw [dif_pos hx']
    exact e.map_source hx'
  map_target' y hy := by
    have hy' : y.1 ∈ e.target := hy
    rw [dif_pos hy']
    exact e.map_target hy'
  left_inv' x hx := by
    have h1 : e x.1 ∈ e.target := e.map_source hx
    simp only [dif_pos (show x.1 ∈ e.source from hx), dif_pos h1]
    exact Subtype.ext (e.left_inv hx)
  right_inv' y hy := by
    have h1 : e.symm y.1 ∈ e.source := e.map_target hy
    simp only [dif_pos (show y.1 ∈ e.target from hy), dif_pos h1]
    exact Subtype.ext (e.right_inv hy)
  open_source := e.open_source.preimage continuous_subtype_val
  open_target := e.open_target.preimage continuous_subtype_val
  continuousOn_toFun := by
    rw [(IsEmbedding.subtypeVal (p := B)).isInducing.continuousOn_iff]
    refine (e.continuousOn.comp continuous_subtype_val.continuousOn fun x hx => hx).congr
      fun x hx => ?_
    simp only [Function.comp_apply, dif_pos (show x.1 ∈ e.source from hx)]
  continuousOn_invFun := by
    rw [(IsEmbedding.subtypeVal (p := A)).isInducing.continuousOn_iff]
    refine (e.symm.continuousOn.comp continuous_subtype_val.continuousOn fun y hy => hy).congr
      fun y hy => ?_
    simp only [Function.comp_apply, dif_pos (show y.1 ∈ e.target from hy)]

/-- On the source, the restriction is the original map. -/
theorem restrictSubtype_apply (e : OpenPartialHomeomorph α β) {A : α → Prop} {B : β → Prop}
    (hAB : ∀ x ∈ e.source, A x ↔ B (e x)) (a₀ : Subtype A) (b₀ : Subtype B) {x : Subtype A}
    (hx : x.1 ∈ e.source) : (restrictSubtype e hAB a₀ b₀ x).1 = e x.1 := by
  classical
  change (if hx : x.1 ∈ e.source then (⟨e x.1, (hAB x.1 hx).1 x.2⟩ : Subtype B) else b₀).1 = _
  rw [dif_pos hx]

end Restrict

namespace UpperHalfSpace

/-- The point `(z, t)` of `H³` as the point `(1 - t, re z, im z)` of `ℝ³`. -/
def toFlippedSpace (p : UpperHalfSpace) : EuclideanSpace ℝ (Fin 3) :=
  !₂[1 - p.t, p.z.re, p.z.im]

/-- The first coordinate of `toFlippedSpace p` is one minus the height of `p`. -/
theorem toFlippedSpace_zero (p : UpperHalfSpace) : toFlippedSpace p 0 = 1 - p.t := by
  simp [toFlippedSpace]

/-- The map `(z, t) ↦ (1 - t, re z, im z)` is an open embedding of `H³` into `ℝ³`. -/
theorem isOpenEmbedding_toFlippedSpace : IsOpenEmbedding toFlippedSpace := by
  have hcont : Continuous toFlippedSpace := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    have hc := continuous_coords
    fin_cases i
    · exact continuous_const.sub (continuous_snd.comp hc)
    · exact Complex.continuous_re.comp (continuous_fst.comp hc)
    · exact Complex.continuous_im.comp (continuous_fst.comp hc)
  have hback : Continuous fun x : EuclideanSpace ℝ (Fin 3) =>
      ((⟨x 1, x 2⟩ : ℂ), 1 - x 0) := by
    have h : ∀ i : Fin 3, Continuous fun x : EuclideanSpace ℝ (Fin 3) => x i := fun i =>
      (EuclideanSpace.proj i).continuous
    exact (Complex.equivRealProdCLM.symm.continuous.comp ((h 1).prodMk (h 2))).prodMk
      (continuous_const.sub (h 0))
  have hcomp : (fun x : EuclideanSpace ℝ (Fin 3) => ((⟨x 1, x 2⟩ : ℂ), 1 - x 0)) ∘
      toFlippedSpace = coords := by
    funext p
    simp [toFlippedSpace, coords, UpperHalfSpace.z, UpperHalfSpace.t]
  have hemb : IsEmbedding toFlippedSpace :=
    IsEmbedding.of_comp hcont hback (hcomp ▸ isOpenEmbedding_coords.isEmbedding)
  refine ⟨hemb, ?_⟩
  have hrange : Set.range toFlippedSpace = {x : EuclideanSpace ℝ (Fin 3) | x 0 < 1} := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      change toFlippedSpace p 0 < 1
      rw [toFlippedSpace_zero]
      linarith [p.t_pos]
    · intro hx
      have hx' : 0 < 1 - x 0 := sub_pos.2 hx
      refine ⟨UpperHalfSpace.mk ⟨x 1, x 2⟩ (1 - x 0) hx', ?_⟩
      ext i
      fin_cases i <;> simp [toFlippedSpace, mk_z, mk_t]
  rw [hrange]
  exact isOpen_lt (EuclideanSpace.proj (0 : Fin 3)).continuous continuous_const

/-- The vertical compression `(z, t) ↦ (z, t / (1 + τ t))` of `H³`, for `τ` in the unit interval:
the identity for `τ = 0`, and for `τ = 1` a map onto the set of the points of height less than
one. -/
def compress (τ : unitInterval) (p : UpperHalfSpace) : UpperHalfSpace :=
  mk p.z (p.t / (1 + τ * p.t)) (div_pos p.t_pos (by
    have h1 := τ.2.1
    have h2 := p.t_pos
    positivity))

/-- The compression does not move the coordinate `z`. -/
theorem compress_z (τ : unitInterval) (p : UpperHalfSpace) : (compress τ p).z = p.z := rfl

/-- The height of a compressed point. -/
theorem compress_t (τ : unitInterval) (p : UpperHalfSpace) :
    (compress τ p).t = p.t / (1 + τ * p.t) := rfl

/-- The compression with `τ = 0` is the identity. -/
theorem compress_zero (p : UpperHalfSpace) : compress 0 p = p :=
  UpperHalfSpace.ext rfl (by rw [compress_t]; simp)

/-- The compression with `τ = 1` lowers all heights below one. -/
theorem compress_one_t_lt (p : UpperHalfSpace) : (compress 1 p).t < 1 := by
  have h := p.t_pos
  rw [compress_t, div_lt_one (by simp; linarith)]
  simp

/-- The compressions do not raise heights. -/
theorem compress_t_le (τ : unitInterval) (p : UpperHalfSpace) : (compress τ p).t ≤ p.t := by
  have h1 : 0 ≤ (τ : ℝ) * p.t := mul_nonneg τ.2.1 p.t_pos.le
  rw [compress_t]
  exact div_le_self p.t_pos.le (by linarith)

/-- The compression is continuous in both variables. -/
theorem continuous_compress :
    Continuous fun x : unitInterval × UpperHalfSpace => compress x.1 x.2 := by
  have hc : Continuous fun x : unitInterval × UpperHalfSpace => coords x.2 :=
    continuous_coords.comp continuous_snd
  have ht : Continuous fun x : unitInterval × UpperHalfSpace => x.2.t := continuous_snd.comp hc
  have hτ : Continuous fun x : unitInterval × UpperHalfSpace => (x.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  refine Continuous.subtype_mk ((continuous_fst.comp hc).prodMk
    (ht.div (continuous_const.add (hτ.mul ht)) fun x => ?_)) _
  have h1 : 0 ≤ (x.1 : ℝ) * x.2.t := mul_nonneg x.1.2.1 x.2.t_pos.le
  exact (by linarith : (0 : ℝ) < 1 + x.1 * x.2.t).ne'

/-- The compressions are injective. -/
theorem compress_injective (τ : unitInterval) : Function.Injective (compress τ) := by
  intro p q hpq
  have hz : (compress τ p).z = (compress τ q).z := congrArg UpperHalfSpace.z hpq
  have ht : (compress τ p).t = (compress τ q).t := congrArg UpperHalfSpace.t hpq
  rw [compress_z, compress_z] at hz
  rw [compress_t, compress_t] at ht
  have h1 := τ.2.1
  have hp := p.t_pos
  have hq := q.t_pos
  rw [div_eq_div_iff (by positivity) (by positivity)] at ht
  exact UpperHalfSpace.ext hz (by linarith)

/-- The compression with `τ = 1` is an open map. -/
theorem isOpenMap_compress_one : IsOpenMap (compress 1) := by
  intro V hV
  have hW : IsOpen {q : ℂ × ℝ | 0 < q.2 ∧ q.2 < 1 ∧ (q.1, q.2 / (1 - q.2)) ∈ coords '' V} := by
    refine (isOpen_lt continuous_const continuous_snd).inter ?_
    refine ContinuousOn.isOpen_inter_preimage (f := fun q : ℂ × ℝ => (q.1, q.2 / (1 - q.2)))
      (s := {q : ℂ × ℝ | q.2 < 1}) ?_ (isOpen_lt continuous_snd continuous_const)
      (isOpenEmbedding_coords.isOpenMap V hV)
    refine continuousOn_fst.prodMk (continuousOn_snd.div (continuousOn_const.sub continuousOn_snd)
      fun q hq => ?_)
    have hq' : q.2 < 1 := hq
    linarith
  convert hW.preimage continuous_coords using 1
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    have h := p.t_pos
    refine ⟨(compress 1 p).t_pos, compress_one_t_lt p, p, hp, Prod.ext rfl ?_⟩
    change p.t = (compress 1 p).t / (1 - (compress 1 p).t)
    rw [compress_t]
    simp only [Set.Icc.coe_one, one_mul]
    field_simp
    ring
  · rintro ⟨h0, h1, p, hp, hpq⟩
    have hz : p.z = q.z := (Prod.ext_iff.1 hpq).1
    have ht : p.t = q.t / (1 - q.t) := (Prod.ext_iff.1 hpq).2
    have h1' : q.t < 1 := h1
    refine ⟨p, hp, UpperHalfSpace.ext hz ?_⟩
    rw [compress_t, ht]
    simp only [Set.Icc.coe_one, one_mul]
    have h2 : (1 : ℝ) - q.t ≠ 0 := by linarith
    field_simp
    ring

/-- The compressions commute with the horizontal translations. -/
theorem compress_translation (τ : unitInterval) (b : ℂ) (p : UpperHalfSpace) :
    compress τ (translation b p) = translation b (compress τ p) := by
  apply UpperHalfSpace.ext
  · rw [compress_z, translation_apply_z, translation_apply_z, compress_z]
  · rw [compress_t, translation_apply_t, translation_apply_t, compress_t]

end UpperHalfSpace

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X]

/-- A chart of `X` at the point `x` with values in `ℝ³`: a local inverse of the projection
`H³ → X`, followed by the map `(z, t) ↦ (1 - t, re z, im z)`. -/
def flippedChart (S : CompleteStructure X) (x : X) :
    OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)) :=
  (S.localSection x).symm.trans
    (UpperHalfSpace.isOpenEmbedding_toFlippedSpace.toOpenPartialHomeomorph _)

/-- The chart at `x` is defined at `x`. -/
theorem mem_flippedChart_source (S : CompleteStructure X) (x : X) :
    x ∈ (S.flippedChart x).source := by
  have h : x ∈ (S.localSection x).target := by
    have h1 := (S.localSection x).map_source (S.liftPoint_mem_source x)
    rwa [S.coe_localSection, S.proj_liftPoint] at h1
  simpa [flippedChart] using h

/-- The chart sends a point `y` of its source to `(1 - t, re z, im z)` for a point `(z, t)` of
`H³` over `y`. -/
theorem exists_proj_eq_and_flippedChart_apply (S : CompleteStructure X) {x y : X}
    (hy : y ∈ (S.flippedChart x).source) :
    ∃ q : UpperHalfSpace, S.proj q = y ∧ S.flippedChart x y = q.toFlippedSpace := by
  have h : y ∈ (S.localSection x).target := by simpa [flippedChart] using hy
  refine ⟨(S.localSection x).symm y, ?_, rfl⟩
  have h1 := (S.localSection x).right_inv h
  rwa [S.coe_localSection] at h1

end CompleteStructure

section Model

open UpperHalfSpace CompleteStructure

variable {w₁ w₂ : ℂ} {h : LinearIndependent ℝ ![w₁, w₂]}

/-- The elements of the group of the model of a rank two cusp preserve heights. -/
theorem cuspModel_apply_t {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hγ : γ ∈ (cuspModel w₁ w₂ h).Γ) (p : UpperHalfSpace) : (γ p).t = p.t :=
  apply_t_of_mem_closure_pair_translation hγ p

/-- The vertical compressions descend to the model of a rank two cusp: the compressions of two
points with the same projection have the same projection. -/
theorem cuspModel_proj_compress_eq (τ : unitInterval) {p q : UpperHalfSpace}
    (hpq : (cuspModel w₁ w₂ h).proj p = (cuspModel w₁ w₂ h).proj q) :
    (cuspModel w₁ w₂ h).proj (compress τ p) = (cuspModel w₁ w₂ h).proj (compress τ q) := by
  obtain ⟨γ, hγ, rfl⟩ := (cuspModel w₁ w₂ h).proj_eq_iff_exists_mem.1 hpq
  obtain ⟨m, n, rfl⟩ := mem_closure_pair_translation.1 hγ
  rw [compress_translation]
  exact ((cuspModel w₁ w₂ h).proj_apply_of_mem hγ _).symm

/-- The model of a rank two cusp, cut off along the horospherical torus of height one: the image
in the orbit space of `H³` by the translations by `w₁` and `w₂` of the set `{(z, t) | t ≤ 1}`,
with the subspace topology. It is a 3-manifold with boundary the torus of height one. -/
def TruncatedCusp (w₁ w₂ : ℂ) (h : LinearIndependent ℝ ![w₁, w₂]) : Type :=
  Subtype fun x => x ∈ (cuspModel w₁ w₂ h).proj '' {p : UpperHalfSpace | p.t ≤ 1}

namespace TruncatedCusp

/-- The topology of the truncated model of the cusp, that of a subspace of the orbit space. -/
instance : TopologicalSpace (TruncatedCusp w₁ w₂ h) :=
  inferInstanceAs (TopologicalSpace
    (Subtype fun x => x ∈ (cuspModel w₁ w₂ h).proj '' {p : UpperHalfSpace | p.t ≤ 1}))

/-- The point of the model of the cusp that a point of the truncated model is. -/
def val (x : TruncatedCusp w₁ w₂ h) :
    MulAction.orbitRel.Quotient (Subgroup.closure {translation w₁, translation w₂})
      UpperHalfSpace :=
  Subtype.val x

/-- The inclusion of the truncated model into the model of the cusp is an embedding. -/
theorem isEmbedding_val : IsEmbedding (val : TruncatedCusp w₁ w₂ h → _) :=
  IsEmbedding.subtypeVal

/-- The inclusion of the truncated model into the model of the cusp is continuous. -/
theorem continuous_val : Continuous (val : TruncatedCusp w₁ w₂ h → _) :=
  continuous_subtype_val

/-- A map into the truncated model is continuous exactly when it is continuous as a map into
the model of the cusp. -/
theorem continuous_iff {T : Type*} [TopologicalSpace T] {f : T → TruncatedCusp w₁ w₂ h} :
    Continuous f ↔ Continuous fun a => (f a).val :=
  isEmbedding_val.continuous_iff

/-- Two points of the truncated model that are the same point of the model of the cusp are
equal. -/
theorem ext {x y : TruncatedCusp w₁ w₂ h} (hxy : x.val = y.val) : x = y :=
  Subtype.ext hxy

/-- The image in the truncated model of a point of `H³` of height at most one. -/
def mk (p : UpperHalfSpace) (hp : p.t ≤ 1) : TruncatedCusp w₁ w₂ h :=
  ⟨(cuspModel w₁ w₂ h).proj p, p, hp, rfl⟩

/-- The image of a point of `H³` in the truncated model is its projection to the model of the
cusp. -/
theorem val_mk (p : UpperHalfSpace) (hp : p.t ≤ 1) :
    (mk p hp : TruncatedCusp w₁ w₂ h).val = (cuspModel w₁ w₂ h).proj p := rfl

/-- A point of the model of the cusp lies in the image of the set `{(z, t) | t ∈ s}` exactly when
the points of `H³` over it have their height in `s`. -/
theorem proj_mem_image_iff (s : Set ℝ) (p : UpperHalfSpace) :
    (cuspModel w₁ w₂ h).proj p ∈ (cuspModel w₁ w₂ h).proj '' {q | q.t ∈ s} ↔ p.t ∈ s :=
  (cuspModel w₁ w₂ h).proj_mem_image_setOf_t_mem_iff (fun _ hγ q => cuspModel_apply_t hγ q) s p

/-- The charts of the model of the cusp with values in `ℝ³` send the truncated model to the
half-space `x₀ ≥ 0`. -/
theorem mem_image_iff_flippedChart_nonneg (x : TruncatedCusp w₁ w₂ h) :
    ∀ y ∈ ((cuspModel w₁ w₂ h).flippedChart x.val).source,
      y ∈ (cuspModel w₁ w₂ h).proj '' {p : UpperHalfSpace | p.t ≤ 1} ↔
        0 ≤ (cuspModel w₁ w₂ h).flippedChart x.val y 0 := by
  intro y hy
  obtain ⟨q, rfl, hqe⟩ := (cuspModel w₁ w₂ h).exists_proj_eq_and_flippedChart_apply hy
  rw [hqe, toFlippedSpace_zero, sub_nonneg]
  exact proj_mem_image_iff (Set.Iic 1) q

/-- The chart of the truncated model at the point `x`: a local inverse of the projection from
`H³`, followed by the map `(z, t) ↦ (1 - t, re z, im z)` into the half-space `x₀ ≥ 0`. -/
def chart (x : TruncatedCusp w₁ w₂ h) :
    OpenPartialHomeomorph (TruncatedCusp w₁ w₂ h) (EuclideanHalfSpace 3) :=
  restrictSubtype ((cuspModel w₁ w₂ h).flippedChart x.val)
    (B := fun v : EuclideanSpace ℝ (Fin 3) => 0 ≤ v 0) (mem_image_iff_flippedChart_nonneg x) x
    ⟨0, le_refl _⟩

/-- The truncated model of the cusp is a charted space modelled on the half-space of dimension `3`,
with the charts `chart x`. -/
instance : ChartedSpace (EuclideanHalfSpace 3) (TruncatedCusp w₁ w₂ h) where
  atlas := Set.range chart
  chartAt := chart
  mem_chart_source x := (cuspModel w₁ w₂ h).mem_flippedChart_source x.val
  chart_mem_atlas x := Set.mem_range_self x

/-- The interior points of the truncated model are the images of the points of `H³` of height
less than one. -/
theorem interior_eq : (𝓡∂ 3).interior (TruncatedCusp w₁ w₂ h) =
    {x | x.val ∈ (cuspModel w₁ w₂ h).proj '' {p : UpperHalfSpace | p.t < 1}} := by
  ext x
  change extChartAt (𝓡∂ 3) x x ∈ interior (Set.range (𝓡∂ 3)) ↔ _
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  change 0 < (chart x x).1 0 ↔ _
  have hx := (cuspModel w₁ w₂ h).mem_flippedChart_source x.val
  obtain ⟨q, hq, hqe⟩ := (cuspModel w₁ w₂ h).exists_proj_eq_and_flippedChart_apply hx
  have h1 : (chart x x).1 = (cuspModel w₁ w₂ h).flippedChart x.val x.val :=
    restrictSubtype_apply _ _ _ _ hx
  rw [h1, hqe, toFlippedSpace_zero, sub_pos]
  change q.t < 1 ↔ x.val ∈ (cuspModel w₁ w₂ h).proj '' {p : UpperHalfSpace | p.t < 1}
  rw [← hq]
  exact (proj_mem_image_iff (Set.Iio 1) q).symm

/-- The points of the boundary torus: the images of the points of `H³` of height one are not
interior points of the truncated model. -/
theorem mk_notMem_interior {p : UpperHalfSpace} (hp : p.t = 1) :
    (mk p hp.le : TruncatedCusp w₁ w₂ h) ∉ (𝓡∂ 3).interior (TruncatedCusp w₁ w₂ h) := by
  rw [interior_eq]
  intro hmem
  have h1 : p.t < 1 := (proj_mem_image_iff (Set.Iio 1) p).1 hmem
  exact h1.ne hp

/-- The embedding of the model of the cusp onto the interior of the truncated model: the image
of the point `(z, t)` of `H³` is sent to the image of `(z, t / (1 + t))`. -/
def incl (x : MulAction.orbitRel.Quotient (Subgroup.closure {translation w₁, translation w₂})
    UpperHalfSpace) : TruncatedCusp w₁ w₂ h :=
  mk (compress 1 ((cuspModel w₁ w₂ h).liftPoint x)) (compress_one_t_lt _).le

/-- The embedding sends the image of `(z, t)` to the image of `(z, t / (1 + t))`. -/
theorem incl_proj (p : UpperHalfSpace) :
    (incl ((cuspModel w₁ w₂ h).proj p) : TruncatedCusp w₁ w₂ h) =
      mk (compress 1 p) (compress_one_t_lt p).le :=
  ext (cuspModel_proj_compress_eq 1 ((cuspModel w₁ w₂ h).proj_liftPoint _))

/-- The embedding of the model of the cusp into the truncated model is continuous. -/
theorem continuous_incl : Continuous (incl : _ → TruncatedCusp w₁ w₂ h) := by
  rw [continuous_iff]
  have hq : IsQuotientMap (cuspModel w₁ w₂ h).proj :=
    (cuspModel w₁ w₂ h).proj_isOpenMap.isQuotientMap (cuspModel w₁ w₂ h).proj_continuous
      (cuspModel w₁ w₂ h).proj_surj
  rw [hq.continuous_iff]
  have h1 : (fun a => (incl a : TruncatedCusp w₁ w₂ h).val) ∘ (cuspModel w₁ w₂ h).proj =
      fun p => (cuspModel w₁ w₂ h).proj (compress 1 p) := by
    funext p
    rw [Function.comp_apply, incl_proj, val_mk]
  rw [h1]
  exact (cuspModel w₁ w₂ h).proj_continuous.comp
    (continuous_compress.comp (continuous_const.prodMk continuous_id))

/-- The embedding of the model of the cusp into the truncated model is injective. -/
theorem incl_injective : Function.Injective (incl : _ → TruncatedCusp w₁ w₂ h) := by
  intro x y hxy
  obtain ⟨p, rfl⟩ := (cuspModel w₁ w₂ h).proj_surj x
  obtain ⟨q, rfl⟩ := (cuspModel w₁ w₂ h).proj_surj y
  rw [incl_proj, incl_proj] at hxy
  have h1 : (cuspModel w₁ w₂ h).proj (compress 1 p) = (cuspModel w₁ w₂ h).proj (compress 1 q) :=
    congrArg val hxy
  obtain ⟨γ, hγ, hγp⟩ := (cuspModel w₁ w₂ h).proj_eq_iff_exists_mem.1 h1
  obtain ⟨m, n, rfl⟩ := mem_closure_pair_translation.1 hγ
  rw [← compress_translation] at hγp
  rw [← compress_injective 1 hγp]
  exact ((cuspModel w₁ w₂ h).proj_apply_of_mem hγ p).symm

/-- The embedding of the model of the cusp into the truncated model is an open map. -/
theorem isOpenMap_incl : IsOpenMap (incl : _ → TruncatedCusp w₁ w₂ h) := by
  intro U hU
  have hW : IsOpen ((cuspModel w₁ w₂ h).proj '' (compress 1 '' ((cuspModel w₁ w₂ h).proj ⁻¹' U))) :=
    (cuspModel w₁ w₂ h).proj_isOpenMap _
      (isOpenMap_compress_one _ (hU.preimage (cuspModel w₁ w₂ h).proj_continuous))
  convert hW.preimage continuous_val using 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨p, rfl⟩ := (cuspModel w₁ w₂ h).proj_surj y
    rw [incl_proj]
    exact ⟨compress 1 p, ⟨p, hy, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, hpx⟩
    exact ⟨(cuspModel w₁ w₂ h).proj p, hp, by rw [incl_proj]; exact ext hpx⟩

/-- The model of the cusp is embedded in the truncated model. -/
theorem isEmbedding_incl : IsEmbedding (incl : _ → TruncatedCusp w₁ w₂ h) :=
  (IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_incl incl_injective
    isOpenMap_incl).isEmbedding

/-- The image of the model of the cusp in the truncated model is its interior. -/
theorem range_incl :
    Set.range (incl : _ → TruncatedCusp w₁ w₂ h) = (𝓡∂ 3).interior (TruncatedCusp w₁ w₂ h) := by
  rw [interior_eq]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨p, rfl⟩ := (cuspModel w₁ w₂ h).proj_surj y
    rw [incl_proj]
    exact ⟨compress 1 p, compress_one_t_lt p, rfl⟩
  · rintro ⟨q, hq, hqx⟩
    have hq' : q.t < 1 := hq
    have h1 : 0 < q.t / (1 - q.t) := div_pos q.t_pos (by linarith)
    refine ⟨(cuspModel w₁ w₂ h).proj (UpperHalfSpace.mk q.z (q.t / (1 - q.t)) h1), ?_⟩
    rw [incl_proj]
    refine ext ?_
    rw [val_mk, ← hqx]
    congr 1
    refine UpperHalfSpace.ext rfl ?_
    rw [compress_t, mk_t]
    simp only [Set.Icc.coe_one, one_mul]
    have h2 : (1 : ℝ) - q.t ≠ 0 := by linarith
    field_simp
    ring

/-- The inclusion of the truncated model into the model of the cusp is a homotopy left inverse
of the embedding of the model onto the interior: the homotopy through the maps induced by
`(z, t) ↦ (z, t / (1 + (1 - τ) t))`, from the composite of the two maps to the identity. -/
def deformation : C(MulAction.orbitRel.Quotient (Subgroup.closure {translation w₁, translation w₂})
    UpperHalfSpace × unitInterval, MulAction.orbitRel.Quotient
      (Subgroup.closure {translation w₁, translation w₂}) UpperHalfSpace) where
  toFun x := (cuspModel w₁ w₂ h).proj
    (compress (unitInterval.symm x.2) ((cuspModel w₁ w₂ h).liftPoint x.1))
  continuous_toFun := by
    have hq : IsQuotientMap
        (Prod.map (cuspModel w₁ w₂ h).proj (id : unitInterval → unitInterval)) :=
      ((cuspModel w₁ w₂ h).proj_isOpenMap.prodMap IsOpenMap.id).isQuotientMap
        ((cuspModel w₁ w₂ h).proj_continuous.prodMap continuous_id)
        ((cuspModel w₁ w₂ h).proj_surj.prodMap Function.surjective_id)
    rw [hq.continuous_iff]
    have h1 : (fun x : MulAction.orbitRel.Quotient _ UpperHalfSpace × unitInterval =>
        (cuspModel w₁ w₂ h).proj (compress (unitInterval.symm x.2)
          ((cuspModel w₁ w₂ h).liftPoint x.1))) ∘
        Prod.map (cuspModel w₁ w₂ h).proj (id : unitInterval → unitInterval) =
        fun x => (cuspModel w₁ w₂ h).proj (compress (unitInterval.symm x.2) x.1) := by
      funext x
      exact cuspModel_proj_compress_eq _ ((cuspModel w₁ w₂ h).proj_liftPoint _)
    rw [h1]
    exact (cuspModel w₁ w₂ h).proj_continuous.comp (continuous_compress.comp
      ((unitInterval.continuous_symm.comp continuous_snd).prodMk continuous_fst))

/-- The deformation at the image of a point of `H³`. -/
theorem deformation_proj (p : UpperHalfSpace) (τ : unitInterval) :
    deformation (h := h) ((cuspModel w₁ w₂ h).proj p, τ) =
      (cuspModel w₁ w₂ h).proj (compress (unitInterval.symm τ) p) :=
  cuspModel_proj_compress_eq _ ((cuspModel w₁ w₂ h).proj_liftPoint _)

/-- The deformation starts at the embedding onto the interior, followed by the inclusion. -/
theorem deformation_zero (x : MulAction.orbitRel.Quotient
    (Subgroup.closure {translation w₁, translation w₂}) UpperHalfSpace) :
    deformation (h := h) (x, 0) = (incl x : TruncatedCusp w₁ w₂ h).val := by
  obtain ⟨p, rfl⟩ := (cuspModel w₁ w₂ h).proj_surj x
  rw [deformation_proj, incl_proj, val_mk, unitInterval.symm_zero]

/-- The deformation ends at the identity. -/
theorem deformation_one (x : MulAction.orbitRel.Quotient
    (Subgroup.closure {translation w₁, translation w₂}) UpperHalfSpace) :
    deformation (h := h) (x, 1) = x := by
  obtain ⟨p, rfl⟩ := (cuspModel w₁ w₂ h).proj_surj x
  rw [deformation_proj, unitInterval.symm_one, compress_zero]

/-- The truncated model deforms into its interior: the homotopy through the maps induced by
`(z, t) ↦ (z, t / (1 + (1 - τ) t))`, from the composite of the inclusion into the model of the
cusp and the embedding onto the interior to the identity of the truncated model. -/
def collapse : C(TruncatedCusp w₁ w₂ h × unitInterval, TruncatedCusp w₁ w₂ h) where
  toFun x := mk (compress (unitInterval.symm x.2) ((cuspModel w₁ w₂ h).liftPoint x.1.val))
    ((compress_t_le _ _).trans ((proj_mem_image_iff (Set.Iic 1) _).1 (by
      rw [(cuspModel w₁ w₂ h).proj_liftPoint]
      exact x.1.2)))
  continuous_toFun := by
    rw [continuous_iff]
    exact (deformation (h := h)).continuous.comp
      ((continuous_val.comp continuous_fst).prodMk continuous_snd)

/-- The deformation of the truncated model starts at the inclusion into the model of the cusp,
followed by the embedding onto the interior. -/
theorem collapse_zero (x : TruncatedCusp w₁ w₂ h) : collapse (x, 0) = incl x.val :=
  ext (deformation_zero x.val)

/-- The deformation of the truncated model ends at the identity. -/
theorem collapse_one (x : TruncatedCusp w₁ w₂ h) : collapse (x, 1) = x :=
  ext (deformation_one x.val)

end TruncatedCusp

end Model

end Hyperbolic
