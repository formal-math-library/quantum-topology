/-
The intersection forms of relative 2-handlebodies are glued along walls.
-/
import Canon.Lemmas.Knot.Solvable.WallForm
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.CollaredHandlebody
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.LayerHomology
import Canon.Lemmas.MixedLemmas.SmoothManifold.BoundaryNumber

/-!
# The intersection forms of relative 2-handlebodies

The total space of a composite of two relative 2-handlebodies consists of two disjoint open parts
and of a wall, a 3-dimensional handlebody.  A class of degree two passes the wall in a class of
degree one.  The classes that pass it in zero are the sums of classes of the parts, on which the
intersection form is the sum of those of the parts.  A class of the lower part that meets no class
of this part meets the other classes in numbers that depend on how they pass the wall alone.

## Main definitions

* `FurtherNotions.RelativeHandlebody.CollaredHandlebody.form`: the intersection form.
* `FurtherNotions.RelativeHandlebody.CollaredHandlebody.Gluing`: a composite with its two parts.

## Main results

* `FurtherNotions.RelativeHandlebody.CollaredHandlebody.nonempty_gluing`: every composite is of this
  kind.
* `FurtherNotions.RelativeHandlebody.CollaredHandlebody.Gluing.form_lower_eq`: intersection numbers
  across the wall.
-/

open CategoryTheory FarTopology.Rho Function Set SingularHomology MixedLemmas Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.CollaredHandlebody

variable {s t u : ℕ} (V : CollaredHandlebody s t)

/-- The orientation of the total space as a topological manifold. -/
def homologyOrientation : TopManifold.Orientation (2 + 2) V.space :=
  have := V.isTopologicalManifold.t2Space
  (Published3.exists_isTopologicalOrientation (n := 4) V.orientation).choose

/-- The two orientations agree. -/
theorem isTopologicalOrientation :
    Published3.IsTopologicalOrientation V.orientation V.homologyOrientation :=
  have := V.isTopologicalManifold.t2Space
  (Published3.exists_isTopologicalOrientation (n := 4) V.orientation).choose_spec

/-- The intersection form of the total space. -/
def form : integralH2 V.space →ₗ[ℤ] integralH2 V.space →ₗ[ℤ] ℤ :=
  (Supplements.exists_intersectionForm V.isTopologicalManifold V.homologyOrientation).choose

/-- The intersection form is symmetric. -/
theorem form_comm (x y : integralH2 V.space) : V.form x y = V.form y x :=
  (Supplements.exists_intersectionForm V.isTopologicalManifold
    V.homologyOrientation).choose_spec.1 x y

/-- The values of the intersection form are the intersection numbers. -/
theorem isIntersectionNumber_iff {x y : integralH2 V.space} {m : ℤ} :
    IsIntersectionNumber V.homologyOrientation x y m ↔ m = V.form x y :=
  (Supplements.exists_intersectionForm V.isTopologicalManifold
    V.homologyOrientation).choose_spec.2 x y m

/-! ### The wall -/

/-- The 4-manifold of a layer has no second homology. -/
theorem subsingleton_integralH2_layer {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) (ha' : a ≤ 0)
    (hb' : 0 ≤ b) (hab : a < b) : Subsingleton (integralH2 (layer t a b).Body) :=
  Layer.subsingleton_homology _ ha ha' hb' hb hab 0

/-- The first homology of all layers embeds in the functions on the set of handles. -/
theorem exists_coordinates (t : ℕ) :
    ∃ θ : integralH1 (layer t (-1) 1).Body →ₗ[ℤ] (Fin t → ℤ), ∀ {a b : ℝ} (ha : -1 ≤ a)
      (hb : b ≤ 1), a ≤ 0 → 0 ≤ b → a < b → Injective (θ ∘ₗ integralH1.map (layerMap t ha hb)) := by
  obtain ⟨f, hf⟩ := Layer.exists_injective_homology (t := t) (ModuleCat.of ℤ (ULift.{0} ℤ)) le_rfl
    (neg_nonpos.2 zero_le_one) zero_le_one le_rfl (by norm_num)
  exact ⟨ULift.moduleEquiv.toLinearMap.compLeft (Fin t) ∘ₗ f, fun ha hb ha' hb' hab =>
    ((ULift.down_injective.comp_left).comp hf).comp
      (Layer.injective_homology_layerMap _ ha ha' hb' hb hab)⟩

/-- The coordinates of a class of a layer. -/
def coordinates {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) :
    integralH1 (layer t a b).Body →ₗ[ℤ] (Fin t → ℤ) :=
  (exists_coordinates t).choose ∘ₗ integralH1.map (layerMap t ha hb)

/-- The coordinates determine a class. -/
theorem injective_coordinates {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) (ha' : a ≤ 0) (hb' : 0 ≤ b)
    (hab : a < b) : Injective (coordinates (t := t) ha hb) :=
  (exists_coordinates t).choose_spec ha hb ha' hb' hab

/-- A class of a thinner layer has the same coordinates. -/
theorem coordinates_map {a b a' b' : ℝ} {ha : -1 ≤ a} {hb : b ≤ 1} {ha' : a ≤ a'} {hb' : b' ≤ b}
    (z : integralH1 (layer t a' b').Body) :
    coordinates ha hb (integralH1.map (layerMap t ha' hb') z) =
      coordinates (ha.trans ha') (hb'.trans hb) z := by
  refine congrArg (exists_coordinates t).choose ((integralH1.map_comp_apply _ _ z).symm.trans ?_)
  exact congrArg (integralH1.map · z) (ContinuousMap.ext fun x =>
    layerMap_layerMap (ha' := ha) (hb' := hb) x)

/-- The first homology of a thinner layer is mapped injectively. -/
theorem injective_map_layerMap {a b a' b' : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) (ha' : a ≤ a')
    (hb' : b' ≤ b) (h₁ : a' ≤ 0) (h₂ : 0 ≤ b') (h : a' < b') :
    Injective (integralH1.map (layerMap t ha' hb')) := fun z z' e =>
  have h0 := coordinates_map (t := t) (ha := ha) (hb := hb) (ha' := ha') (hb' := hb')
  injective_coordinates (ha.trans ha') (hb'.trans hb) h₁ h₂ h
    ((h0 z).symm.trans ((congrArg _ e).trans (h0 z')))

/-- The classes of the ceiling that die in the total space. -/
def top : Submodule ℤ (Fin t → ℤ) :=
  (LinearMap.ker (integralH1.map V.ceilingMap)).map
    (coordinates (neg_le_neg V.width_le) zero_le_one)

/-- The classes of the floor that die in the total space. -/
def bottom : Submodule ℤ (Fin s → ℤ) :=
  (LinearMap.ker (integralH1.map V.floorMap)).map
    (coordinates (neg_nonpos.2 zero_le_one) V.width_le)

/-- The handlebody `Z` is composed of `V` and `V'`: its total space consists of those of the two
parts and of a wall.  The second homology is that of the two parts, apart from the classes that pass
the wall, and the wall is passed in the classes that die on both sides. -/
structure Gluing (V : CollaredHandlebody s t) (V' : CollaredHandlebody t u)
    (Z : CollaredHandlebody s u) where
  /-- The lower part. -/
  lower : C(V.space, Z.space)
  /-- The upper part. -/
  upper : C(V'.space, Z.space)
  /-- The coordinates of the class in which the wall is passed. -/
  wall : integralH2 Z.space →ₗ[ℤ] (Fin t → ℤ)
  lower_isLocalDiffeomorph : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ lower
  lower_preserves : V.orientation.Preserves Z.orientation lower
  upper_isLocalDiffeomorph : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ upper
  upper_preserves : V'.orientation.Preserves Z.orientation upper
  eq_zero : ∀ x x', integralH2Map lower x + integralH2Map upper x' = 0 → x = 0 ∧ x' = 0
  wall_eq_zero_iff : ∀ y, wall y = 0 ↔ ∃ x x', integralH2Map lower x + integralH2Map upper x' = y
  exists_wall_eq_iff : ∀ v, (∃ y, wall y = v) ↔ v ∈ V.top ∧ v ∈ V'.bottom
  exists_isWallGluing : ∀ (a : ℝ) (ha : a < 0) (ha' : -V.width ≤ a), ∃ κ,
    ∃ G : IsWallGluing lower upper κ (V.ceilingMap.comp (layerMap t ha' le_rfl)) V'.floorMap
      (layerMap t le_rfl V'.width_pos.le) (layerMap t ha.le le_rfl),
      ∀ y, wall y = coordinates ((neg_le_neg V.width_le).trans ha') zero_le_one (G.boundary y)

variable {V} {V' : CollaredHandlebody t u} {Z : CollaredHandlebody s u}

/-- **The total space of a composite.** -/
theorem nonempty_gluing (e : (V.handlebody.stack V'.handlebody).TwoEquivalent Z.handlebody) :
    Nonempty (Gluing V V' Z) := by
  obtain ⟨g, g', h1, h2, h3, h4, H⟩ := exists_isWallGluing V V' Z e
  obtain ⟨κ, G⟩ := H _ (neg_neg_iff_pos.2 V.width_pos) le_rfl
  rw [layerMap_refl, ContinuousMap.comp_id] at G
  refine ⟨⟨g, g', coordinates (neg_le_neg V.width_le) V'.width_le ∘ₗ G.wallMap, h1, h2, h3, h4,
    ?_, ?_, ?_, fun a ha ha' => ?_⟩⟩
  · have := subsingleton_integralH2_layer (t := t) (neg_le_neg V.width_le) zero_le_one
      (neg_nonpos.2 V.width_pos.le) le_rfl (neg_neg_iff_pos.2 V.width_pos)
    have := subsingleton_integralH2_layer (t := t) (neg_nonpos.2 zero_le_one) V'.width_le
      le_rfl V'.width_pos.le V'.width_pos
    intro x x' h
    have h0 := G.injective_coprod (a₁ := (x, x')) (a₂ := 0) (h.trans (map_zero _).symm)
    exact Prod.ext_iff.1 h0
  · have hab : -V.width < V'.width := (neg_neg_iff_pos.2 V.width_pos).trans V'.width_pos
    have := subsingleton_integralH2_layer (t := t) (neg_le_neg V.width_le) V'.width_le
      (neg_nonpos.2 V.width_pos.le) V'.width_pos.le hab
    intro y
    have hi := injective_coordinates (t := t) (neg_le_neg V.width_le) V'.width_le
      (neg_nonpos.2 V.width_pos.le) V'.width_pos.le hab
    exact (map_eq_zero_iff _ hi).trans (G.wallMap_eq_zero_iff
      (injective_map_layerMap (neg_le_neg V.width_le) V'.width_le _ _
        (neg_nonpos.2 V.width_pos.le) le_rfl (neg_neg_iff_pos.2 V.width_pos))
      (injective_map_layerMap (neg_le_neg V.width_le) V'.width_le _ _ le_rfl V'.width_pos.le
        V'.width_pos))
  · intro v
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨⟨z₁, h₁, e₁⟩, z₂, h₂, e₂⟩ := G.exists_wallMap_eq_iff.1 ⟨y, rfl⟩
      refine ⟨⟨z₁, h₁, ?_⟩, z₂, h₂, ?_⟩
      · rw [LinearMap.comp_apply, ← e₁, coordinates_map]
      · rw [LinearMap.comp_apply, ← e₂, coordinates_map]
    · rintro ⟨⟨z₁, h₁, rfl⟩, z₂, h₂, e⟩
      have e' : integralH1.map (layerMap t (neg_nonpos.2 V.width_pos.le) le_rfl) z₂ =
          integralH1.map (layerMap t le_rfl V'.width_pos.le) z₁ := by
        refine injective_coordinates (neg_le_neg V.width_le) V'.width_le
          (neg_nonpos.2 V.width_pos.le) V'.width_pos.le
          ((neg_neg_iff_pos.2 V.width_pos).trans V'.width_pos) ?_
        rw [coordinates_map, coordinates_map, e]
      obtain ⟨y, hy⟩ := G.exists_wallMap_eq_iff.2 ⟨⟨z₁, h₁, rfl⟩, z₂, h₂, e'⟩
      exact ⟨y, by rw [LinearMap.comp_apply, hy, coordinates_map]⟩
  · obtain ⟨κ', G'⟩ := H a ha ha'
    refine ⟨κ', G', fun y => ?_⟩
    rw [LinearMap.comp_apply, IsWallGluing.wallMap, LinearMap.comp_apply, coordinates_map,
      ← G.map_boundary G', coordinates_map]

/-! ### Intersection numbers -/

/-- **The classes of a part keep their intersection numbers.** -/
theorem form_map {s' t' : ℕ} {Z : CollaredHandlebody s' t'} {g : C(V.space, Z.space)}
    (hg : IsOpenEmbedding g) (hgd : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ g)
    (ho : V.orientation.Preserves Z.orientation g) (x y : integralH2 V.space) :
    Z.form (integralH2Map g x) (integralH2Map g y) = V.form x y :=
  (Z.isIntersectionNumber_iff.1 (isIntersectionNumber_push Z.isTopologicalOrientation
    V.isTopologicalOrientation Z.isTopologicalManifold V.isTopologicalManifold hg.injective
    (hg.comp (isOpenEmbedding_interiorInclusion V.isTopologicalManifold))
    (fun p _ => (hgd p).mdifferentiableAt (by simp)) (fun p _ => ho p)
    (V.isIntersectionNumber_iff.2 rfl))).symm

/-- **The classes of disjoint parts do not meet.** -/
theorem form_map_map {s' t' : ℕ} {Z : CollaredHandlebody s' t'} {g : C(V.space, Z.space)}
    (hg : IsOpenEmbedding g) (hgd : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ g)
    (ho : V.orientation.Preserves Z.orientation g) {X' : Type} [TopologicalSpace X']
    {g' : C(X', Z.space)} (h : ∀ x x', g x ≠ g' x') (x : integralH2 V.space) (y : integralH2 X') :
    Z.form (integralH2Map g x) (integralH2Map g' y) = 0 :=
  (Z.isIntersectionNumber_iff.1 (isIntersectionNumber_push_of_disjoint Z.isTopologicalOrientation
    V.isTopologicalOrientation Z.isTopologicalManifold V.isTopologicalManifold hg.injective
    (hg.comp (isOpenEmbedding_interiorInclusion V.isTopologicalManifold))
    (fun p _ => (hgd p).mdifferentiableAt (by simp)) (fun p _ => ho p) x
    (fun u p _ => (h p u).symm) y)).symm

namespace Gluing

variable (G : Gluing V V' Z)

include G

/-- The lower part is open. -/
theorem isOpenEmbedding_lower : IsOpenEmbedding G.lower :=
  let ⟨_, h, _⟩ := G.exists_isWallGluing _ (neg_neg_iff_pos.2 V.width_pos) le_rfl
  h.left

/-- The upper part is open. -/
theorem isOpenEmbedding_upper : IsOpenEmbedding G.upper :=
  let ⟨_, h, _⟩ := G.exists_isWallGluing _ (neg_neg_iff_pos.2 V.width_pos) le_rfl
  h.right

/-- The two parts are disjoint. -/
theorem lower_ne_upper (x : V.space) (x' : V'.space) : G.lower x ≠ G.upper x' :=
  let ⟨_, h, _⟩ := G.exists_isWallGluing _ (neg_neg_iff_pos.2 V.width_pos) le_rfl
  h.ne x x'

/-- The form of the lower part. -/
theorem form_lower (x y : integralH2 V.space) :
    Z.form (integralH2Map G.lower x) (integralH2Map G.lower y) = V.form x y :=
  form_map G.isOpenEmbedding_lower G.lower_isLocalDiffeomorph G.lower_preserves x y

/-- The form of the upper part. -/
theorem form_upper (x y : integralH2 V'.space) :
    Z.form (integralH2Map G.upper x) (integralH2Map G.upper y) = V'.form x y :=
  form_map G.isOpenEmbedding_upper G.upper_isLocalDiffeomorph G.upper_preserves x y

/-- The classes of the two parts do not meet. -/
theorem form_lower_upper (x : integralH2 V.space) (y : integralH2 V'.space) :
    Z.form (integralH2Map G.lower x) (integralH2Map G.upper y) = 0 :=
  form_map_map G.isOpenEmbedding_lower G.lower_isLocalDiffeomorph G.lower_preserves
    G.lower_ne_upper x y

omit G in
/-- **Intersection numbers across the wall.**  A class of the lower part that meets no class of the
lower part meets the classes of a composite in numbers that depend on how they pass the wall
alone. -/
theorem form_lower_eq {u' : ℕ} {V'' : CollaredHandlebody t u'} {Z' : CollaredHandlebody s u'}
    (G : Gluing V V' Z) (G' : Gluing V V'' Z') {x : integralH2 V.space} (hx : ∀ z, V.form x z = 0)
    {y : integralH2 Z.space} {y' : integralH2 Z'.space} (h : G.wall y = G'.wall y') :
    Z.form (integralH2Map G.lower x) y = Z'.form (integralH2Map G'.lower x) y' := by
  obtain ⟨K, α, hα⟩ := exists_isDualCocycle V.isTopologicalManifold V.homologyOrientation x
  obtain ⟨a, ha, ha', hK⟩ := V.exists_ceilingMap_notMem hα.isCompact
  obtain ⟨κ, H, hH⟩ := G.exists_isWallGluing a ha ha'
  obtain ⟨κ', H', hH'⟩ := G'.exists_isWallGluing a ha ha'
  have e : H.boundary y = H'.boundary y' :=
    injective_coordinates ((neg_le_neg V.width_le).trans ha') zero_le_one ha.le le_rfl ha
      ((hH y).symm.trans (h.trans (hH' y')))
  refine hα.eq_of_δ_eq V.isTopologicalOrientation V.isTopologicalManifold
    (fun z => V.isIntersectionNumber_iff.2 (hx z).symm) Z.isTopologicalOrientation
    Z'.isTopologicalOrientation Z.isTopologicalManifold Z'.isTopologicalManifold
    G.isOpenEmbedding_lower G'.isOpenEmbedding_lower
    (fun p => (G.lower_isLocalDiffeomorph p).mdifferentiableAt (by simp))
    (fun p => (G'.lower_isLocalDiffeomorph p).mdifferentiableAt (by simp))
    G.lower_preserves G'.lower_preserves H.isMayerVietorisSquare H'.isMayerVietorisSquare
    (H.notMem_image hK) (H'.notMem_image hK) e (Z.isIntersectionNumber_iff.2 rfl)
    (Z'.isIntersectionNumber_iff.2 rfl)

end Gluing

end FurtherNotions.RelativeHandlebody.CollaredHandlebody

end
