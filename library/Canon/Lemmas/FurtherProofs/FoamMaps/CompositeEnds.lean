/-
Composites with a part in common.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.LocalIso
import Canon.Lemmas.FurtherProofs.FoamMaps.Composite

/-!
# Composites with a part in common

If the first parts of two composites are the same bifold, then the composites are isomorphic there.
The same is true for the last parts.

## Main results

* `FurtherProofs.FoamMaps.IsPart.isIsoAt_id`: bifolds with a part in common.
* `FurtherProofs.FoamMaps.Composite.isIsoAt_early`,
  `FurtherProofs.FoamMaps.Composite.isIsoAt_late`
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

noncomputable section

namespace FurtherProofs.FoamMaps

section Parts

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
  [ChartedSpace H W] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {W' : Type*} [TopologicalSpace W']
  [ChartedSpace H' W'] {S T : Set W} {S' T' : Set W'} {A : BifoldAtlas n I W S}
  {B : BifoldAtlas n I W T} {A' : BifoldAtlas n I' W' S'} {B' : BifoldAtlas n I' W' T'}
  {j : W' → W}

/-- A part of a bifold is isomorphic to it. -/
theorem IsPart.isIsoAt {k : A'.Index → A.Index} (h : IsPart A' A j k) (p : W') :
    A'.IsIsoAt A j p := by
  obtain ⟨i, x, hx, hxp⟩ := A'.exists_chart p
  refine ⟨i, k i, id, x, hx, hxp, (h.domain_eq i).symm ▸ hx,
    (Diffeomorph.refl _ _ _).isLocalDiffeomorph x, ?_⟩
  filter_upwards [(A'.isOpen_domain i).mem_nhds hx] with y hy using h.chart_eq i hy

/-- Bifolds with a part in common are isomorphic there. -/
theorem IsPart.isIsoAt_id {k : A'.Index → A.Index} {l : B'.Index → B.Index} (h : IsPart A' A j k)
    (h' : IsPart B' B j l) (hj : IsOpen (range j)) {p : W'} (hp : A'.IsIsoAt B' id p) :
    A.IsIsoAt B id (j p) := by
  have : Nonempty W' := ⟨p⟩
  have h1 (q : W') : Function.invFun j (j q) = q := Function.leftInverse_invFun h.injective q
  have h2 := (h.isIsoAt p).symm (.of_forall h1)
  have h3 : A'.IsIsoAt B j (Function.invFun j (j p)) := by
    rw [h1]
    exact hp.trans (h'.isIsoAt p)
  refine (h2.trans h3).congr ?_
  filter_upwards [hj.mem_nhds (mem_range_self p)] with r hr
  obtain ⟨q, rfl⟩ := hr
  rw [Function.comp_apply, h1, id]

end Parts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w S' U' w' S'' U'' w'' : Set M} {A : BifoldAtlas 3 I M S} {A' : BifoldAtlas 3 I M S'}
  {A'' : BifoldAtlas 3 I M S''} {g : BifoldMetric A} {π : Perturbation A U w}
  {g' : BifoldMetric A'} {π' : Perturbation A' U' w'} {g'' : BifoldMetric A''}
  {π'' : Perturbation A'' U'' w''} {S₁ U₁ w₁ S₂ U₂ w₂ S₃ U₃ w₃ : Set (ℝ × M)}
  {X₁ X₂ : CylinderCobordism g π g' π' S₁ U₁ w₁}
  {Y₁ Y₂ : CylinderCobordism g' π' g'' π'' S₂ U₂ w₂}
  {Z₁ Z₂ : CylinderCobordism g π g'' π'' S₃ U₃ w₃}

private theorem isOpen_range_prodMap {l : ℝ → ℝ} (hl : IsOpen (range l)) :
    IsOpen (range (Prod.map l id : ℝ × M → ℝ × M)) := by
  rw [range_prodMap, range_id]
  exact hl.prod isOpen_univ

/-- **Composites with isomorphic first parts** are isomorphic there. -/
theorem Composite.isIsoAt_early (h₁ : Composite X₁ Y₁ Z₁) (h₂ : Composite X₂ Y₂ Z₂)
    (h : h₂.early = h₁.early) {p : ℝ × M} (hp : X₁.atlas.IsIsoAt X₂.atlas id p) :
    Z₁.atlas.IsIsoAt Z₂.atlas id (h₁.early p.1, p.2) :=
  h₁.isPart_early.isIsoAt_id (h ▸ h₂.isPart_early)
    (isOpen_range_prodMap (h₁.range_early ▸ isOpen_Iio)) hp

/-- **Composites with isomorphic last parts** are isomorphic there. -/
theorem Composite.isIsoAt_late (h₁ : Composite X₁ Y₁ Z₁) (h₂ : Composite X₂ Y₂ Z₂)
    (h : h₂.late = h₁.late) {p : ℝ × M} (hp : Y₁.atlas.IsIsoAt Y₂.atlas id p) :
    Z₁.atlas.IsIsoAt Z₂.atlas id (h₁.late p.1, p.2) :=
  h₁.isPart_late.isIsoAt_id (h ▸ h₂.isPart_late)
    (isOpen_range_prodMap (h₁.range_late ▸ isOpen_Ioi)) hp

end FurtherProofs.FoamMaps
