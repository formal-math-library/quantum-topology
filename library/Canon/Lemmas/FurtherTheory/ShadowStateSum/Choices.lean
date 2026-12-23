/-
State sums of shadowed polyhedra do not depend on the choices made for them.
-/
import Canon.Lemmas.FurtherTheory.ShadowFrames.LegChange
import Canon.Lemmas.FurtherTheory.ShadowStateSum.SimpleComplex.Branches
import Canon.Lemmas.FurtherTheory.ShadowStateSum.SimpleComplex.Regions

/-!
# Independence of the choices

A colouring of the regions of a triangulated simple polyhedron colours the triangles.  Its
vertex-and-edge factor is the same for all frames, for all orientations of the regions, if the
colours of the regions that are turned round are replaced by their duals, and for all families of
objects that represent the colours.

## Main definitions

* `FurtherTheory.SimpleComplex.Colours`: the colour of a triangle is that of its region.
* `FurtherTheory.SimpleComplex.regionAgree`: whether two orientations agree on a region.

## Main results

* `FurtherTheory.SimpleComplex.vertexEdgeFactor_eq_of_colours`: independence of the choices.
* `FurtherTheory.SimpleComplex.finsum_vertexEdgeFactor_eq`: the same for the state sums.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat Set Geometry Geometry.SimplicialComplex
  FurtherTheory.ShadowFrames

namespace FurtherTheory.SimpleComplex

universe w v u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : SimplicialComplex ℝ E}

/-- The colour of a triangle in `col` is the colour in `φ` of the region round its barycentre. -/
def Colours {ι : Type*} (φ : Regions T.space → ι) (col : Finset E → ι) : Prop :=
  ∀ t ∈ T.faces, t.card = 3 → ∀ Y : Regions T.space,
    Y.1 = regionAt T.space (t.centroid ℝ id) → col t = φ Y

variable [DecidableEq E] (hT : T.faces.Finite) (hX : IsClosedPLSimplePolyhedron T.space)
  {ε ε' : T.RegionOrientation}

include hT hX

/-- The triangles of a corner have one colour. -/
theorem Colours.eq_of_sameCorner {ι : Type*} {φ : Regions T.space → ι} {col : Finset E → ι}
    (h : Colours φ col) {u : E} {s t : Finset E} (hst : T.SameCorner u s t) : col s = col t := by
  induction hst with
  | refl => rfl
  | @tail s t _ hst ih =>
    have hs := centroid_mem_discPoints hT hX hst.1 hst.2.2.1
    rw [ih, h s hst.1 hst.2.2.1 ⟨_, _, hs, rfl⟩ rfl,
      h t hst.2.1 hst.2.2.2.1 ⟨_, _, hs, rfl⟩ (regionAt_centroid_eq hT hX (.single hst))]

omit [DecidableEq E] hT hX in
open Classical in
variable (ε ε') in
/-- Whether two orientations agree on a region. -/
def regionAgree (Y : Regions T.space) : Bool :=
  if h : ∃ t ∈ T.faces, t.card = 3 ∧ regionAt T.space (t.centroid ℝ id) = Y.1 then
    agree ε ε' h.choose
  else true

/-- Orientations agree on a region when they agree on one of its triangles. -/
theorem regionAgree_eq {t : Finset E} (ht : t ∈ T.faces) (h3 : t.card = 3) {Y : Regions T.space}
    (hY : Y.1 = regionAt T.space (t.centroid ℝ id)) : regionAgree ε ε' Y = agree ε ε' t := by
  have h : ∃ t ∈ T.faces, t.card = 3 ∧ regionAt T.space (t.centroid ℝ id) = Y.1 :=
    ⟨t, ht, h3, hY.symm⟩
  rw [regionAgree, dif_pos h]
  have hr : ∀ {a b : Finset E}, Relation.ReflTransGen (fun s t => ∃ u, T.SameCorner u s t) a b →
      agree ε ε' a = agree ε ε' b := fun hab => by
    induction hab with
    | refl => rfl
    | tail _ hu ih => exact ih.trans (agree_eq_of_sameCorner ε ε' hu.choose_spec)
  exact hr (reflTransGen_sameCorner hT hX h.choose_spec.1 ht h.choose_spec.2.1 h3
    (h.choose_spec.2.2.trans hY))

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C] {θ : 𝟭 C ≅ 𝟭 C} {ι ι' : Type*}
  {V : ι → C} {V' : ι' → C} {r : ι → k} {r' : ι' → k}

/-- **The vertex-and-edge factor does not depend on the choices**: the objects that represent the
colours, the orientations of the regions and the frame. -/
theorem vertexEdgeFactor_eq_of_colours (hθ : IsRibbon θ)
    (h : ∀ i, θ.hom.app (V i) = r i ^ 2 • 𝟙 (V i)) (h0 : ∀ i, r i ≠ 0) (F F' : T.GermFrame)
    {φ : Regions T.space → ι} {φ' : Regions T.space → ι'} {col : Finset E → ι}
    {col' : Finset E → ι'} (hφ : Colours φ col) (hφ' : Colours φ' col')
    (hV : ∀ Y, r' (φ' Y) = r (φ Y) ∧
      Nonempty (legObj V (φ Y, regionAgree ε ε' Y) ≅ V' (φ' Y))) :
    vertexEdgeFactor k θ V' r' ε' F' col' = vertexEdgeFactor k θ V r ε F col := by
  have hval : ∀ w x, T.IsSingularEdge w x → (T.branches w).ncard = 2 ∨ (T.branches w).ncard = 4 :=
    fun w x => ncard_branches hT hX
  have hc : ∀ u s t, T.SameCorner u s t → col s = col t := fun u s t =>
    hφ.eq_of_sameCorner hT hX
  rw [vertexEdgeFactor_eq_of_iso (V := V) (r := r) (ε := ε) (col := col) hθ.1 hT hval hc
    (fun u s t => hφ'.eq_of_sameCorner hT hX) fun w x y hf => ?_]
  · exact vertexEdgeFactor_eq_of_frames hθ h h0 hT hval hc F F'
  · have ht : ({w, x, y} : Finset E) ∈ T.faces := (isOrderedFace_triple.1 hf).2.2.2
    have h3 : ({w, x, y} : Finset E).card = 3 := by
      obtain ⟨h1, h2, h3, -⟩ := isOrderedFace_triple.1 hf
      exact Finset.card_eq_three.2 ⟨w, x, y, h1, h2, h3, rfl⟩
    let Y : Regions T.space := ⟨_, _, centroid_mem_discPoints hT hX ht h3, rfl⟩
    rw [hφ _ ht h3 Y rfl, hφ' _ ht h3 Y rfl, ← agree_eq ε ε' hf,
      ← regionAgree_eq hT hX ht h3 (Y := Y) rfl]
    exact hV Y

/-- **State sums do not depend on the choices.**  Let `f Y` match the colours `V` with the colours
`V'` of the region `Y`, objects with isomorphic ones if the orientations of `Y` agree and with dual
ones otherwise.  Then the two families of colours, orientations and frames give one sum. -/
theorem finsum_vertexEdgeFactor_eq (hθ : IsRibbon θ)
    (h : ∀ i, θ.hom.app (V i) = r i ^ 2 • 𝟙 (V i)) (h0 : ∀ i, r i ≠ 0) (F F' : T.GermFrame)
    {c : (Regions T.space → ι) → Finset E → ι} (hc : ∀ φ, Colours φ (c φ))
    {c' : (Regions T.space → ι') → Finset E → ι'} (hc' : ∀ φ, Colours φ (c' φ))
    (f : Regions T.space → ι ≃ ι') (hf : ∀ Y i, r' (f Y i) = r i ∧
      Nonempty (legObj V (i, regionAgree ε ε' Y) ≅ V' (f Y i)))
    (hd : ∀ Y i, ribbonScalarDim k θ (V' (f Y i)) = ribbonScalarDim k θ (V i))
    (χ g : Regions T.space → ℤ) :
    ∑ᶠ φ, (∏ᶠ Y, ribbonScalarDim k θ (V (φ Y)) ^ χ Y * r (φ Y) ^ g Y) *
        vertexEdgeFactor k θ V r ε F (c φ) =
      ∑ᶠ φ, (∏ᶠ Y, ribbonScalarDim k θ (V' (φ Y)) ^ χ Y * r' (φ Y) ^ g Y) *
        vertexEdgeFactor k θ V' r' ε' F' (c' φ) := by
  refine finsum_eq_of_bijective (fun φ Y => f Y (φ Y)) (Equiv.piCongrRight f).bijective fun φ => ?_
  congr 1
  · exact finprod_congr fun Y => by rw [hd, (hf Y _).1]
  · exact (vertexEdgeFactor_eq_of_colours hT hX hθ h h0 F F' (hc φ) (hc' _) fun Y => hf Y _).symm

end FurtherTheory.SimpleComplex

end
