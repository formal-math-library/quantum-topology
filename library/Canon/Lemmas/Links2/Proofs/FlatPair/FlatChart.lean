import Canon.Lemmas.BranchedCover.FlatChart
import Canon.Published2.FlatPair.Meridian
import Canon.TopManifold.Submanifold
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Flat charts onto `ℂ × ℝ` and their meridians

A flat chart of the proofs (`BranchedCover.FlatChart X B`) is a homeomorphism of an open subset of a
space `X` onto the whole of `ℂ × ℝ` that carries the subset `B` onto the axis.  These are exactly
the official flat charts of the pair `(X, B)` with normal space `ℂ`, modelled on `ℝ`, whose image is
everything (`Published2.FlatPair.IsFlatChart`).  The meridians correspond too; the official one is a
map of the circle about any point of the axis and of any radius, and that of the proofs is a path,
with the point `0` and the radius `1`.

## Main definitions

* `toChart`, `ofChart`: the passages between the two kinds of flat charts.

## Main results

* `ofChart_toChart`, `toChart_ofChart`: they are inverse to each other.
* `meridian_eq`: the meridians.
* `hasFlatChartAt_iff`: the points of `B` in a flat chart of the proofs are those with a flat chart
  of a one-dimensional submanifold of a 3-manifold (`TopManifold.HasFlatChartAt`), so it makes no
  difference that the image is everything.
-/

open Set BranchedCover Published2.FlatPair

noncomputable section

namespace Published2.Links.FlatPair

variable {X : Type*} [TopologicalSpace X] {B : Set X}

/-- A flat chart of the proofs as a chart of `X` with image `ℂ × ℝ`. -/
def toChart (c : FlatChart X B) : OpenPartialHomeomorph X (ℂ × ℝ) :=
  ((c.isOpen_source.isOpenEmbedding_subtypeVal.comp
    c.toHomeomorph.symm.isOpenEmbedding).toOpenPartialHomeomorph _).symm

/-- The chart is defined on the domain of the flat chart. -/
theorem toChart_source (c : FlatChart X B) : (toChart c).source = c.source := by
  show (Subtype.val ∘ c.toHomeomorph.symm) '' univ = _
  rw [image_univ, c.toHomeomorph.symm.surjective.range_comp, Subtype.range_val]

/-- The image of the chart is all of `ℂ × ℝ`. -/
theorem toChart_target (c : FlatChart X B) : (toChart c).target = univ := rfl

/-- The inverse of the chart. -/
theorem toChart_symm_apply (c : FlatChart X B) (p : ℂ × ℝ) :
    (toChart c).symm p = c.toHomeomorph.symm p := rfl

/-- The chart has the values of the flat chart. -/
theorem toChart_apply (c : FlatChart X B) (x : c.source) : toChart c x = c.toHomeomorph x := by
  have h := (toChart c).right_inv (mem_univ (c.toHomeomorph x))
  rwa [toChart_symm_apply, Homeomorph.symm_apply_apply] at h

/-- The chart is an official flat chart of the pair `(X, B)`. -/
theorem isFlatChart_toChart (c : FlatChart X B) : IsFlatChart B (toChart c) := fun x hx => by
  rw [toChart_source] at hx
  rw [toChart_apply c ⟨x, hx⟩, c.mem_iff ⟨x, hx⟩]
  simp

/-- An official flat chart with image `ℂ × ℝ` as a flat chart of the proofs. -/
def ofChart {e : OpenPartialHomeomorph X (ℂ × ℝ)} (he : IsFlatChart B e) (h : e.target = univ) :
    FlatChart X B where
  source := e.source
  isOpen_source := e.open_source
  toHomeomorph := e.toHomeomorphSourceTarget.trans
    ((Homeomorph.setCongr h).trans (Homeomorph.Set.univ _))
  mem_iff x := (he x.2).symm.trans (by simp; rfl)

/-- The two passages are inverse to each other on flat charts of the proofs. -/
theorem ofChart_toChart (c : FlatChart X B) :
    ofChart (isFlatChart_toChart c) (toChart_target c) = c := by
  have key : ∀ c' : FlatChart X B, c'.source = c.source → (∀ (x : c'.source) (hx : ↑x ∈ c.source),
      c'.toHomeomorph x = c.toHomeomorph ⟨x, hx⟩) → c' = c := by
    rintro ⟨s, _, f, _⟩ rfl h
    obtain rfl : f = c.toHomeomorph := Homeomorph.ext fun x => h x x.2
    rfl
  exact key _ (toChart_source c) fun x hx => toChart_apply c ⟨x, hx⟩

/-- They are inverse to each other on official flat charts, up to the values of the chart outside
its domain, which have no meaning. -/
theorem toChart_ofChart {e : OpenPartialHomeomorph X (ℂ × ℝ)} (he : IsFlatChart B e)
    (h : e.target = univ) : toChart (ofChart he h) ≈ e :=
  ⟨toChart_source _, fun x hx => by
    rw [toChart_source] at hx
    exact toChart_apply (ofChart he h) ⟨x, hx⟩⟩

/-- **Meridians.**  The meridian of a flat chart of the proofs runs along the official meridian of
radius `1` about the point `0` of the axis, once and counterclockwise. -/
theorem meridian_eq (c : FlatChart X B) (t : unitInterval) :
    c.meridian t = meridian (isFlatChart_toChart c) 0 one_pos (fun _ _ => mem_univ _)
      (Circle.exp (2 * Real.pi * t)) := by
  refine Subtype.ext (congrArg (fun z : ℂ => (c.toHomeomorph.symm (z, 0) : X)) ?_)
  simp

/-- A point of `B` in an official flat chart with values in `ℂ × ℝ` lies in a flat chart of the
proofs: it makes no difference that the image is everything. -/
theorem exists_flatChart {e : OpenPartialHomeomorph X (ℂ × ℝ)} (he : IsFlatChart B e) {x : X}
    (hxe : x ∈ e.source) (hx : x ∈ B) : ∃ c : FlatChart X B, x ∈ c.source := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source hxe)
  have hx0 : (e x).1 = 0 := ((he hxe).2 hx).1
  let φ := OpenPartialHomeomorph.univBall (0 : ℂ) r
  let ψ := OpenPartialHomeomorph.univBall (E := ℝ) (e x).2 r
  have hsub : φ.target ×ˢ ψ.target ⊆ e.target := by
    rw [OpenPartialHomeomorph.univBall_target _ hr, OpenPartialHomeomorph.univBall_target _ hr,
      ball_prod_same, ← hx0]
    exact hball
  have hφ : ∀ z, z ∈ φ.source := fun z => by simp [φ]
  have hψ : ∀ z, z ∈ ψ.source := fun z => by simp [ψ]
  have htarget : (e.trans (φ.symm.prod ψ.symm)).target = univ := eq_univ_of_forall fun p =>
    ⟨⟨hφ p.1, hψ p.2⟩, hsub ⟨φ.map_source (hφ p.1), ψ.map_source (hψ p.2)⟩⟩
  have hflat : IsFlatChart B (e.trans (φ.symm.prod ψ.symm)) := fun y hy => by
    have h0 : (0 : ℂ) ∈ φ.symm.source := by
      simp [φ, OpenPartialHomeomorph.univBall_target _ hr, hr]
    have hy0 : φ.symm (e y).1 = φ.symm 0 ↔ (e y).1 = 0 := φ.symm.injOn.eq_iff hy.2.1 h0
    rw [OpenPartialHomeomorph.univBall_symm_apply_center] at hy0
    rw [← he hy.1]
    simpa using hy0
  refine ⟨ofChart hflat htarget, hxe, ?_, ?_⟩
  · simp [φ, hx0, OpenPartialHomeomorph.univBall_target _ hr, hr]
  · simp [ψ, OpenPartialHomeomorph.univBall_target _ hr, hr]

/-- The coordinates of `ℝ³` as a point of `ℂ × ℝ`, the first one last. -/
def spaceEquiv : EuclideanSpace ℝ (Fin 3) ≃ₜ ℂ × ℝ where
  toFun y := (⟨y 1, y 2⟩, y 0)
  invFun p := !₂[p.2, p.1.re, p.1.im]
  left_inv y := by
    ext i
    fin_cases i <;> rfl
  right_inv _ := rfl
  continuous_toFun := (Complex.equivRealProdCLM.symm.continuous.comp
    (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin 3) => (y 1, y 2))).prodMk (by fun_prop)
  continuous_invFun := by fun_prop

/-- The first coordinate axis of `ℝ³` is the axis of `ℂ × ℝ`. -/
theorem spaceEquiv_fst_eq_zero_iff (y : EuclideanSpace ℝ (Fin 3)) :
    (spaceEquiv y).1 = 0 ↔ y ∈ TopManifold.coordPlane 3 1 := by
  constructor
  · intro h i hi
    fin_cases i
    · exact absurd hi (by decide)
    · exact congrArg Complex.re h
    · exact congrArg Complex.im h
  · exact fun h => Complex.ext (h 1 le_rfl) (h 2 (by decide))

/-- **Locally flat curves.**  A point of `B` lies in a flat chart of the proofs exactly when it has
a chart of a one-dimensional submanifold of a 3-manifold that is not a boundary chart. -/
theorem hasFlatChartAt_iff {x : X} (hx : x ∈ B) :
    TopManifold.HasFlatChartAt 3 1 B x ↔ ∃ c : FlatChart X B, x ∈ c.source := by
  constructor
  · rintro ⟨Φ, hxΦ, hΦ⟩
    refine exists_flatChart (e := Φ.transHomeomorph spaceEquiv) (fun y hy => ?_) hxΦ hx
    rw [← OpenPartialHomeomorph.IsImage.of_image_eq hΦ hy, ← spaceEquiv_fst_eq_zero_iff]
    simp
  · rintro ⟨c, hc⟩
    refine ⟨(toChart c).transHomeomorph spaceEquiv.symm, (toChart_source c).symm ▸ hc,
      OpenPartialHomeomorph.IsImage.image_eq fun y hy => ?_⟩
    rw [← isFlatChart_toChart c hy, ← spaceEquiv_fst_eq_zero_iff]
    simp

end Published2.Links.FlatPair
