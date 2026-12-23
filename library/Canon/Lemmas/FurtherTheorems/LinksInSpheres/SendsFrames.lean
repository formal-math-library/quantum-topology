/-
Maps between manifolds that respect oriented surfaces.
-/
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.Frames
import Canon.FurtherTheorems.LinksInSpheres.Cobordism

/-!
# Maps that respect oriented surfaces

A map respects the orientations of two surfaces as soon as it carries one positive basis at each
point to a positive basis.

## Main definitions and results

* `FurtherTheorems.LinksInSpheres.SendsFrames g F F'`: one positive basis at each point of `F` is
  carried by `g` to a positive basis of `F'`.
* `FurtherTheorems.LinksInSpheres.frames_eq_union`: the bases of a surface made of two pieces.
-/

open scoped Manifold ContDiff
open Set FoamCat

noncomputable section

namespace FurtherTheorems.LinksInSpheres

variable {E E' E₁ E₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] {H H' H₁ H₂ : Type*} [TopologicalSpace H] [TopologicalSpace H']
  [TopologicalSpace H₁] [TopologicalSpace H₂] {I : ModelWithCorners ℝ E H}
  {I' : ModelWithCorners ℝ E' H'} {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
  {W W' W₁ W₂ : Type*} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W]
  [TopologicalSpace W'] [ChartedSpace H' W'] [IsManifold I' ∞ W'] [TopologicalSpace W₁]
  [ChartedSpace H₁ W₁] [IsManifold I₁ ∞ W₁] [TopologicalSpace W₂] [ChartedSpace H₂ W₂]
  [IsManifold I₂ ∞ W₂]

/-- One positive basis at each point of `F` is carried by the differential of `g` to a positive
basis of `F'`. -/
def SendsFrames (g : W → W') (F : OrientedSurface I W) (F' : OrientedSurface I' W') : Prop :=
  ∀ x ∈ F.carrier, ∃ u v : TangentSpace I x,
    ((⟨x, u⟩, ⟨x, v⟩) : TangentBundle I W × TangentBundle I W) ∈ F.frames ∧
    ((⟨g x, mfderiv I I' g x u⟩, ⟨g x, mfderiv I I' g x v⟩) :
      TangentBundle I' W' × TangentBundle I' W') ∈ F'.frames

/-- Then all positive bases are carried to positive bases. -/
theorem SendsFrames.mapFrames_subset {g : W → W'} {F : OrientedSurface I W}
    {F' : OrientedSurface I' W'} (h : SendsFrames g F F') : mapFrames g F ⊆ F'.frames := by
  rintro - ⟨⟨⟨x, u'⟩, ⟨y, v'⟩⟩, hp, rfl⟩
  obtain ⟨hx, hy⟩ := proj_of_mem_frames hp
  obtain rfl : x = y := hy
  obtain ⟨u, v, h1, h2⟩ := h x hx
  obtain ⟨a, b, c, d, hpos, rfl, rfl⟩ := (mem_frames_iff h1).1 hp
  exact (mem_frames_iff h2).2 ⟨a, b, c, d, hpos,
    by rw [map_add, map_smul, map_smul], by rw [map_add, map_smul, map_smul]⟩

/-- All positive bases at the image of a point are images of positive bases. -/
theorem SendsFrames.mem_mapFrames {g : W → W'} {F : OrientedSurface I W}
    {F' : OrientedSurface I' W'} (h : SendsFrames g F F') {x : W} (hx : x ∈ F.carrier)
    {p : TangentBundle I' W' × TangentBundle I' W'} (hp : p ∈ F'.frames) (hpx : p.1.proj = g x) :
    p ∈ mapFrames g F := by
  obtain ⟨⟨y, u'⟩, ⟨z, v'⟩⟩ := p
  obtain ⟨-, hy⟩ := proj_of_mem_frames hp
  obtain rfl : y = z := hy
  obtain rfl : y = g x := hpx
  obtain ⟨u, v, h1, h2⟩ := h x hx
  obtain ⟨a, b, c, d, hpos, rfl, rfl⟩ := (mem_frames_iff h2).1 hp
  refine ⟨(⟨x, a • u + b • v⟩, ⟨x, c • u + d • v⟩),
    (mem_frames_iff h1).2 ⟨a, b, c, d, hpos, rfl, rfl⟩, ?_⟩
  simp only [Prod.map, tangentMap, map_add, map_smul]

/-- The positive bases of a surface that is the union of the images of two surfaces. -/
theorem frames_eq_union {g₁ : W₁ → W'} {g₂ : W₂ → W'} {F₁ : OrientedSurface I₁ W₁}
    {F₂ : OrientedSurface I₂ W₂} {F' : OrientedSurface I' W'}
    (hc : F'.carrier = g₁ '' F₁.carrier ∪ g₂ '' F₂.carrier) (h₁ : SendsFrames g₁ F₁ F')
    (h₂ : SendsFrames g₂ F₂ F') : F'.frames = mapFrames g₁ F₁ ∪ mapFrames g₂ F₂ := by
  refine Subset.antisymm (fun p hp => ?_) (union_subset h₁.mapFrames_subset h₂.mapFrames_subset)
  have hx := (proj_of_mem_frames hp).1
  rw [hc] at hx
  rcases hx with ⟨x, hx, e⟩ | ⟨x, hx, e⟩
  · exact Or.inl (h₁.mem_mapFrames hx hp e.symm)
  · exact Or.inr (h₂.mem_mapFrames hx hp e.symm)

end FurtherTheorems.LinksInSpheres

end
