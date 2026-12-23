/-
The charts of the universal covering of an ideally triangulated space by tetrahedra.
-/
import Canon.KnotResurgence.ShapeHolonomy
import Canon.Lemmas.Triangulation.UniversalChains.Fine

/-!
# Lifted charts

With a class `γ t` of paths to the centre of every tetrahedron, a class of paths to a point of a
tetrahedron gives an element of the fundamental group: follow it, run straight to the centre and
come back along `γ t`.  Across a glued side this element is multiplied by the loop through the
face, so a point of the universal covering has a chart in every tetrahedron containing its image,
and anything that respects the gluings of the lifted tetrahedra depends on the point alone.

* `TuraevViro.GluedTetrahedra.chartLabel`: the element of a chart.
* `TuraevViro.GluedTetrahedra.chartLabel_glue`: its change across a side.
* `TuraevViro.GluedTetrahedra.eq_of_tetMap_eq`: what respects the gluings depends on the point.
-/

noncomputable section

open scoped unitInterval

namespace TuraevViro

/-- A truncated tetrahedron is convex. -/
theorem convex_truncatedTetrahedron (J : Fin 4 → Prop) : Convex ℝ (truncatedTetrahedron J) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_stdSimplex ℝ _ hx.1 hy.1 ha hb hab, fun i hi => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (hx.2 i hi) ha
  have h2 := mul_le_mul_of_nonneg_left (hy.2 i hi) hb
  calc (a • x + b • y) i = a * x i + b * y i := rfl
    _ ≤ a * (2 / 3) + b * (2 / 3) := add_le_add h1 h2
    _ = 2 / 3 := by rw [← add_mul, hab, one_mul]

namespace GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The map of a truncated tetrahedron into the space. -/
def tetMap (t : T.Tet) : C(truncatedTetrahedron (T.ideal t), M) :=
  ⟨fun p => T.homeo (Quot.mk _ ⟨t, p⟩),
    T.homeo.continuous.comp (continuous_quot_mk.comp continuous_sigmaMk)⟩

/-- Glued points have one image. -/
theorem tetMap_eq_of_glueStep {p q : Σ t : T.Tet, truncatedTetrahedron (T.ideal t)}
    (h : GlueStep T.side T.perm T.ideal p q) : T.tetMap p.1 p.2 = T.tetMap q.1 q.2 :=
  congrArg T.homeo (Quot.sound h)

/-- The centre of a tetrahedron as a point of it. -/
def centrePoint (t : T.Tet) : truncatedTetrahedron (T.ideal t) :=
  ⟨towardsSide 0 0, towardsSide_mem 0 0 _⟩

/-- The centre of a side as a point of its tetrahedron. -/
def sidePoint (t : T.Tet) (a : Fin 4) : truncatedTetrahedron (T.ideal t) :=
  ⟨towardsSide a 1, towardsSide_mem a 1 _⟩

/-- The segment from the centre of a tetrahedron to that of a side, in the tetrahedron. -/
def centreSegment (t : T.Tet) (a : Fin 4) : Path (T.centrePoint t) (T.sidePoint t a) where
  toFun s := ⟨towardsSide a s, towardsSide_mem a s _⟩
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun b => by
    simp only [towardsSide]
    split_ifs <;> fun_prop) _
  source' := Subtype.ext (by funext b; simp [centrePoint, towardsSide])
  target' := rfl

/-- The segment from a point of a tetrahedron to its centre, as a class of paths in the space. -/
def centreClass (t : T.Tet) (p : truncatedTetrahedron (T.ideal t)) :
    Path.Homotopic.Quotient (T.tetMap t p) (T.centre t) :=
  .mk ((TriangulationB.segmentPath (convex_truncatedTetrahedron _) p (T.centrePoint t)).map
    (T.tetMap t).continuous)

/-- Paths in one tetrahedron with the same ends have homotopic images. -/
theorem homotopic_map_tetMap (t : T.Tet) {p q : truncatedTetrahedron (T.ideal t)}
    (a b : Path p q) : (a.map (T.tetMap t).continuous).Homotopic (b.map (T.tetMap t).continuous) :=
  have := TriangulationB.simplyConnectedSpace_of_convex (convex_truncatedTetrahedron _) p
  (SimplyConnectedSpace.paths_homotopic a b).map (T.tetMap t)

/-- The segment of the centre of a tetrahedron is the constant class. -/
theorem centreClass_centrePoint (t : T.Tet) :
    T.centreClass t (T.centrePoint t) = Path.Homotopic.Quotient.refl (T.centre t) :=
  Path.Homotopic.Quotient.eq.2 (T.homotopic_map_tetMap t _ (Path.refl _))

/-- The path through two centres of sides with one image. -/
theorem centreClass_trans_of_glued {t t' : T.Tet} {a a' : Fin 4}
    (p : truncatedTetrahedron (T.ideal t)) (q : truncatedTetrahedron (T.ideal t'))
    (hmid : T.tetMap t (T.sidePoint t a) = T.tetMap t' (T.sidePoint t' a'))
    (h : T.tetMap t p = T.tetMap t' q)
    (hside : ∀ s : I, T.tetMap t
        (TriangulationB.segmentPath (convex_truncatedTetrahedron _) p (T.sidePoint t a) s) =
      T.tetMap t'
        (TriangulationB.segmentPath (convex_truncatedTetrahedron _) q (T.sidePoint t' a') s)) :
    (T.centreClass t p).trans (Path.Homotopic.Quotient.mk
      (((T.centreSegment t a).map (T.tetMap t).continuous).trans
        (((T.centreSegment t' a').symm.map (T.tetMap t').continuous).cast hmid rfl))) =
      (T.centreClass t' q).cast h rfl := by
  set B := ((T.centreSegment t' a').symm.map (T.tetMap t').continuous).cast hmid rfl
  set P := TriangulationB.segmentPath (convex_truncatedTetrahedron _) p (T.centrePoint t) with hP
  set Q := TriangulationB.segmentPath (convex_truncatedTetrahedron _) q (T.centrePoint t') with hQ
  let P₁ := TriangulationB.segmentPath (convex_truncatedTetrahedron _) p (T.sidePoint t a)
  let Q₁ := TriangulationB.segmentPath (convex_truncatedTetrahedron _) q (T.sidePoint t' a')
  refine Path.Homotopic.Quotient.eq.2 (?_ : Path.Homotopic
    ((P.map (T.tetMap t).continuous).trans (((T.centreSegment t a).map
      (T.tetMap t).continuous).trans B)) ((Q.map (T.tetMap t').continuous).cast h rfl))
  refine (Path.Homotopic.trans_assoc _ _ _).symm.trans ?_
  rw [← Path.map_trans]
  refine ((T.homotopic_map_tetMap t (P.trans (T.centreSegment t a)) P₁).hcomp
    (Path.Homotopic.refl B)).trans ?_
  have e₁ : P₁.map (T.tetMap t).continuous = (Q₁.map (T.tetMap t').continuous).cast h hmid :=
    Path.ext (funext hside)
  have e₂ : ((Q₁.map (T.tetMap t').continuous).cast h hmid).trans B =
      ((Q₁.trans (T.centreSegment t' a').symm).map (T.tetMap t').continuous).cast h rfl := by
    rw [Path.map_trans]
    exact Path.ext rfl
  rw [e₁, e₂]
  exact (T.homotopic_map_tetMap t' _ Q).pathCast h rfl

/-- **Segments to the centres on the two sides of a face differ by the path through the face.** -/
theorem centreClass_trans_crossingPath (f : T.Face)
    (p : truncatedTetrahedron (T.ideal (T.side (f, false)).1))
    (q : truncatedTetrahedron (T.ideal (T.side (f, true)).1))
    (hp : (p : Fin 4 → ℝ) (T.side (f, false)).2 = 0)
    (hq : (q : Fin 4 → ℝ) = (p : Fin 4 → ℝ) ∘ (T.perm f).symm)
    (h : T.tetMap _ p = T.tetMap _ q) :
    (T.centreClass _ p).trans (Path.Homotopic.Quotient.mk (T.crossingPath f)) =
      (T.centreClass _ q).cast h rfl := by
  refine Eq.trans (congrArg _ (congrArg Path.Homotopic.Quotient.mk
    (congrArg₂ Path.trans (Path.ext rfl) (Path.ext rfl) : T.crossingPath f = _)))
    (T.centreClass_trans_of_glued p q (T.towardsSideMap_one f) h fun s => ?_)
  refine T.tetMap_eq_of_glueStep (p := ⟨_, _⟩) (q := ⟨_, _⟩) ⟨f, rfl, ?_, rfl, funext fun b => ?_⟩
  · show AffineMap.lineMap (p : Fin 4 → ℝ) (towardsSide _ 1) (s : ℝ) _ = 0
    simp [AffineMap.lineMap_apply_module, hp, towardsSide]
  · have hb : b = (T.side (f, true)).2 ↔ (T.perm f).symm b = (T.side (f, false)).2 := by
      rw [Equiv.symm_apply_eq, T.perm_apex f]
    show AffineMap.lineMap (q : Fin 4 → ℝ) (towardsSide _ 1) (s : ℝ) b =
      AffineMap.lineMap (p : Fin 4 → ℝ) (towardsSide (T.side (f, false)).2 1) (s : ℝ)
        ((T.perm f).symm b)
    simp [AffineMap.lineMap_apply_module, hq, towardsSide, hb]

variable {x₀ : M} (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t))

/-- The element of the fundamental group of a chart: along the class `c` to a point of a
tetrahedron, straight to its centre and back along `γ`. -/
def chartLabel {y : M} (c : Path.Homotopic.Quotient x₀ y) (t : T.Tet)
    (p : truncatedTetrahedron (T.ideal t)) (h : T.tetMap t p = y) : FundamentalGroup M x₀ :=
  FundamentalGroup.fromPath ((c.cast rfl h).trans ((T.centreClass t p).trans (γ t).symm))

/-- **Across a glued side the element of a chart is multiplied by the loop through the face.** -/
theorem chartLabel_glue {y : M} (c : Path.Homotopic.Quotient x₀ y) (f : T.Face)
    (p : truncatedTetrahedron (T.ideal (T.side (f, false)).1))
    (q : truncatedTetrahedron (T.ideal (T.side (f, true)).1))
    (hp : (p : Fin 4 → ℝ) (T.side (f, false)).2 = 0)
    (hq : (q : Fin 4 → ℝ) = (p : Fin 4 → ℝ) ∘ (T.perm f).symm)
    (h : T.tetMap _ p = y) (h' : T.tetMap _ q = y) :
    T.chartLabel γ c _ q h' = T.crossingLoop γ f * T.chartLabel γ c _ p h := by
  subst h
  have hcast : ∀ {x y y' w : M} (e : y = y') (a : Path.Homotopic.Quotient x y)
      (b : Path.Homotopic.Quotient y' w),
      (a.cast rfl e.symm).trans b = a.trans (b.cast e rfl) := by
    intro x y y' w e a b
    subst e
    simp
  rw [crossingLoop, chartLabel, chartLabel, FundamentalGroup.mul_def, hcast h'.symm]
  have hglue := T.centreClass_trans_crossingPath f p q hp hq h'.symm
  simp only [FundamentalGroup.fromPath, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.cast_rfl_rfl]
  rw [← Path.Homotopic.Quotient.trans_assoc (γ _).symm, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans, ← Path.Homotopic.Quotient.trans_assoc (T.centreClass _ p),
    hglue]
  generalize T.centreClass _ q = Q
  generalize (γ _).symm = r
  induction Q using Path.Homotopic.Quotient.ind
  induction r using Path.Homotopic.Quotient.ind
  rfl

/-- A loop put before the class multiplies the element of a chart on the right. -/
theorem chartLabel_trans {y : M} (g : FundamentalGroup M x₀) (c : Path.Homotopic.Quotient x₀ y)
    (t : T.Tet) (p : truncatedTetrahedron (T.ideal t)) (h : T.tetMap t p = y) :
    T.chartLabel γ ((FundamentalGroup.toPath g).trans c) t p h = T.chartLabel γ c t p h * g := by
  subst h
  simp only [chartLabel, FundamentalGroup.mul_def, Path.Homotopic.Quotient.cast_rfl_rfl,
    FundamentalGroup.fromPath, Path.Homotopic.Quotient.trans_assoc]

/-- The chart at the centre of a tetrahedron of the class `γ` is the unit. -/
theorem chartLabel_centre (t : T.Tet) :
    T.chartLabel γ (γ t) t (T.centrePoint t) rfl = 1 := by
  show FundamentalGroup.fromPath (((γ t).cast rfl rfl).trans
    ((T.centreClass t (T.centrePoint t)).trans (γ t).symm)) = 1
  rw [T.centreClass_centrePoint]
  exact (congrArg₂ Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.cast_rfl_rfl _)
    (Path.Homotopic.Quotient.refl_trans _)).trans (Path.Homotopic.Quotient.trans_symm _)

/-- **What respects the gluings of the lifted tetrahedra depends on the point alone.** -/
theorem eq_of_tetMap_eq {α : Sort*}
    (F : ∀ t, truncatedTetrahedron (T.ideal t) → FundamentalGroup M x₀ → α)
    (hF : ∀ (f : T.Face) (p : truncatedTetrahedron (T.ideal (T.side (f, false)).1))
      (q : truncatedTetrahedron (T.ideal (T.side (f, true)).1)),
      (p : Fin 4 → ℝ) (T.side (f, false)).2 = 0 →
      (q : Fin 4 → ℝ) = (p : Fin 4 → ℝ) ∘ (T.perm f).symm →
      ∀ g, F _ q (T.crossingLoop γ f * g) = F _ p g)
    {y : M} (c : Path.Homotopic.Quotient x₀ y) {t t' : T.Tet}
    (p : truncatedTetrahedron (T.ideal t)) (p' : truncatedTetrahedron (T.ideal t'))
    (h : T.tetMap t p = y) (h' : T.tetMap t' p' = y) :
    F t p (T.chartLabel γ c t p h) = F t' p' (T.chartLabel γ c t' p' h') := by
  have key : ∀ a b : Σ t : T.Tet, truncatedTetrahedron (T.ideal t),
      Relation.EqvGen (GlueStep T.side T.perm T.ideal) a b →
      ∀ (ha : T.tetMap a.1 a.2 = y) (hb : T.tetMap b.1 b.2 = y),
        F a.1 a.2 (T.chartLabel γ c a.1 a.2 ha) = F b.1 b.2 (T.chartLabel γ c b.1 b.2 hb) := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      intro ha hb
      obtain ⟨t, p⟩ := a
      obtain ⟨t', q⟩ := b
      obtain ⟨f, rfl, h2, rfl, h4⟩ := hab
      rw [T.chartLabel_glue γ c f p q h2 h4 ha hb, hF f p q h2 h4]
    | refl a => exact fun _ _ => rfl
    | symm a b _ ih => exact fun ha hb => (ih hb ha).symm
    | trans a b d hab _ ih ih' =>
      intro ha hd
      have hb : T.tetMap b.1 b.2 = y :=
        (congrArg T.homeo (Quot.eqvGen_sound hab)).symm.trans ha
      exact (ih ha hb).trans (ih' hb hd)
  exact key ⟨t, p⟩ ⟨t', p'⟩ (Quot.eq.1 (T.homeo.injective (h.trans h'.symm))) h h'

/-- Every point lies in a tetrahedron. -/
theorem exists_tetMap (y : M) :
    ∃ (t : T.Tet) (p : truncatedTetrahedron (T.ideal t)), T.tetMap t p = y := by
  obtain ⟨⟨t, p⟩, hp⟩ := Quot.mk_surjective (T.homeo.symm y)
  exact ⟨t, p, (congrArg T.homeo hp).trans (T.homeo.apply_symm_apply y)⟩

end GluedTetrahedra

end TuraevViro

end
