/-
Cobordisms of bifolds with an end in common.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.ExistsComposite

/-!
# Cobordisms with an end in common

Two marked bifold cobordisms, of which the first ends in the bifold, metric and perturbation in
which the second begins, are the two parts of one cobordism.

## Main result

* `FurtherProofs.FoamMaps.exists_composite_of_common_end`
-/

open Set Function InstantonWeb

noncomputable section

namespace FurtherProofs.FoamMaps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

omit [TopologicalSpace M] in
/-- Three sets make up a set in the composite. -/
theorem exists_isStacked_set {l r : ℝ → ℝ} {τ : ℝ} (hl : Injective l) (hr : Injective r)
    (hl' : range l = Iio τ) (hr' : range r = Ioi τ) (R₁ : Set (ℝ × M)) (R' : Set M)
    (R₂ : Set (ℝ × M)) : ∃ R, IsStacked l r τ R₁ R' R₂ R := by
  have h₁ t : l t < τ := hl'.subset (mem_range_self t)
  have h₂ t : τ < r t := hr'.subset (mem_range_self t)
  refine ⟨Prod.map l id '' R₁ ∪ Prod.mk τ '' R' ∪ Prod.map r id '' R₂, ?_, ?_, ?_⟩
  · ext ⟨t, y⟩
    have h3 a : r a ≠ l t := ((h₁ t).trans (h₂ a)).ne'
    simp [hl.eq_iff, (h₁ t).ne', h3]
  · ext ⟨t, y⟩
    have h3 a : l a ≠ r t := ((h₁ a).trans (h₂ t)).ne
    simp [hr.eq_iff, (h₂ t).ne, h3]
  · ext y
    simp [(h₁ _).ne, (h₂ _).ne']

variable {S U w S' U' w' S'' U'' w'' : Set M} {A : BifoldAtlas 3 I M S} {A' : BifoldAtlas 3 I M S'}
  {A'' : BifoldAtlas 3 I M S''} {g : BifoldMetric A} {π : Perturbation A U w}
  {g' : BifoldMetric A'} {π' : Perturbation A' U' w'} {g'' : BifoldMetric A''}
  {π'' : Perturbation A'' U'' w''} {S₁ U₁ w₁ S₂ U₂ w₂ : Set (ℝ × M)}

/-- The charts at the end of a cobordism have convex domains. -/
theorem convex_domain_of_end (X : CylinderCobordism g π g' π' S₁ U₁ w₁) (i : A'.Index) :
    Convex ℝ (A'.domain i) := by
  intro x hx y hy a b ha hb hab
  have h1 {v : Coord 3} (hv : v ∈ A'.domain i) :
      timeCons 2 v ∈ X.atlas.domain (X.right.index i) := by
    rw [X.right.domain_index]
    exact ⟨one_lt_two (α := ℝ), hv⟩
  have h2 := X.convex_domain _ (h1 hx) (h1 hy) ha hb hab
  rw [X.right.domain_index] at h2
  exact h2.2

/-- **Two cobordisms with an end in common are the parts of one cobordism**, whose singular set,
marked region and dual set are made up of theirs. -/
theorem exists_composite_of_common_end (X : CylinderCobordism g π g' π' S₁ U₁ w₁)
    (Y : CylinderCobordism g' π' g'' π'' S₂ U₂ w₂) :
    ∃ (S₃ U₃ w₃ : Set (ℝ × M)) (Z : CylinderCobordism g π g'' π'' S₃ U₃ w₃) (h : Composite X Y Z),
      IsStacked h.early h.late (h.middle 0) S₁ S' S₂ S₃ := by
  have h0 : (0 : ℝ) < 1 / 4 := by norm_num
  obtain ⟨l, hl⟩ := exists_isEarlyTime h0 (by norm_num)
  have hr : IsEarlyTime (1 / 4) fun t => 1 - (fun s => 1 - l (1 - s)) (1 - t) := by
    simpa using hl
  set r : ℝ → ℝ := fun s => 1 - l (1 - s)
  have key := exists_isStacked_set (M := M) (strictMono_of_deriv_pos hl.deriv_pos).injective
    (strictMono_of_deriv_pos hr.deriv_late_pos).injective (hl.range_eq h0) (hr.range_late h0)
  obtain ⟨S₃, hS⟩ := key S₁ S' S₂
  obtain ⟨U₃, hU⟩ := key U₁ U' U₂
  obtain ⟨w₃, hw⟩ := key w₁ w' w₂
  obtain ⟨Z, h, rfl, h2, -⟩ := exists_composite X Y h0 hl hr hS hU hw (convex_domain_of_end X)
  have h3 : h.middle 0 = 1 / 2 := Iio_injective (h.range_early.symm.trans (hl.range_eq h0))
  exact ⟨S₃, U₃, w₃, Z, h, by rwa [h3, h2]⟩

end FurtherProofs.FoamMaps
