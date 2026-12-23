/-
Isotopies that carry one drawn diagram onto another segment by segment.
-/
import Canon.FoamCategories.Lasagna.MoveMaps

/-!
# Diagrams carried by an isotopy

An isotopy whose last map is affine on each segment of a diagram and takes the segments and
crossings to those of another diagram carries the one diagram onto the other.

## Main results

* `FoamCat.carriesDiagram_of_lineMap`: the criterion.
* `FoamCat.carriesDiagram_refl`: the isotopy that does not move carries a diagram onto itself.
-/

open GlFoam AffineMap

namespace FoamCat

set_option maxSynthPendingDepth 3

variable {D D' : DrawnDiagram}

/-- Two segments of a diagram, one of them in no crossing, that share two points are equal. -/
theorem eq_of_lineMap_eq_lineMap {e e' : Fin D.numEdges} (he : D.IsPlain e')
    {s t s' t' : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hs' : s' ∈ Set.Icc (0 : ℝ) 1) (ht' : t' ∈ Set.Icc (0 : ℝ) 1) (hst : s < t)
    (h₁ : lineMap (D.tail e) (D.head e) s = lineMap (D.tail e') (D.head e') s')
    (h₂ : lineMap (D.tail e) (D.head e) t = lineMap (D.tail e') (D.head e') t') : e = e' := by
  by_contra hne
  have hm : lineMap (D.tail e) (D.head e) ((s + t) / 2) =
      lineMap (D.tail e') (D.head e') ((s' + t') / 2) := by
    simp only [lineMap_apply_module] at h₁ h₂ ⊢
    linear_combination (norm := module) (1 / 2 : ℝ) • h₁ + (1 / 2 : ℝ) • h₂
  have hmem : ∀ (a : Fin D.numEdges) (u : ℝ), u ∈ Set.Icc (0 : ℝ) 1 →
      lineMap (D.tail a) (D.head a) u ∈ segment ℝ (D.tail a) (D.head a) := fun a u hu => by
    rw [segment_eq_image_lineMap]
    exact ⟨u, hu, rfl⟩
  obtain ⟨hx, -⟩ := D.meet e e' hne (fun c => ⟨fun h => (he c).2 h.2, fun h => (he c).1 h.1⟩)
    ⟨hmem e _ ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩,
      hm ▸ hmem e' _ ⟨by linarith [hs'.1, ht'.1], by linarith [hs'.2, ht'.2]⟩⟩
  have hinj := lineMap_injective ℝ (D.tail_ne_head e)
  rcases hx with hx | hx
  · have := hinj (hx.trans (lineMap_apply_zero _ _).symm)
    linarith [hs.1]
  · have := hinj (hx.trans (lineMap_apply_one _ _).symm)
    linarith [ht.2]

/-- An isotopy whose last map takes the segment `e` affinely to `ε e`, crossings to crossings of
the same signs, carries the diagram onto the other one. -/
theorem carriesDiagram_of_lineMap {ψ : PlaneIsotopy}
    {σ : Fin D.numCrossings ≃ Fin D'.numCrossings} (ε : Fin D.numEdges ≃ Fin D'.numEdges)
    (hover : ∀ c, D'.overEdge (σ c) = ε (D.overEdge c))
    (hunder : ∀ c, D'.underEdge (σ c) = ε (D.underEdge c))
    (hsign : ∀ c, D'.IsPositive (σ c) ↔ D.IsPositive c)
    (hline : ∀ e (u : ℝ), ψ.toFun 1 (lineMap (D.tail e) (D.head e) u) =
      lineMap (D'.tail (ε e)) (D'.head (ε e)) u) :
    CarriesDiagram D D' ψ σ := by
  have hend : ∀ e, ψ.toFun 1 (D.tail e) = D'.tail (ε e) ∧ ψ.toFun 1 (D.head e) = D'.head (ε e) :=
    fun e => ⟨by simpa using hline e 0, by simpa using hline e 1⟩
  have hplain : ∀ e, D'.IsPlain (ε e) ↔ D.IsPlain e := fun e =>
    ⟨fun h c => ⟨fun he => (h (σ c)).1 (by rw [hover, he]),
      fun he => (h (σ c)).2 (by rw [hunder, he])⟩,
    fun h c => by
      obtain ⟨c, rfl⟩ := σ.surjective c
      rw [hover, hunder, ε.injective.ne_iff, ε.injective.ne_iff]
      exact h c⟩
  refine ⟨fun c => ?_, hsign, ?_, fun e e' _ he' s t s' t' hs ht hs' ht' h₁ h₂ hst => ?_⟩
  · rw [hover, hunder]
    exact ⟨(hend _).1, (hend _).2, (hend _).1, (hend _).2⟩
  · have himage : ∀ e, ψ.toFun 1 '' segment ℝ (D.tail e) (D.head e) =
        segment ℝ (D'.tail (ε e)) (D'.head (ε e)) := fun e => by
      simp only [segment_eq_image_lineMap, Set.image_image, hline]
    simp only [plainSupport, Set.image_iUnion₂, himage]
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    exact ⟨fun ⟨e, he, hx⟩ => ⟨ε e, (hplain e).2 he, hx⟩,
      fun ⟨e', he, hx⟩ => ⟨ε.symm e', (hplain _).1 (by simpa using he), by simpa using hx⟩⟩
  · rw [hline] at h₁ h₂
    obtain rfl := eq_of_lineMap_eq_lineMap he' hs ht hs' ht' hst h₁ h₂
    have hinj := lineMap_injective ℝ (D'.tail_ne_head (ε e))
    obtain rfl := hinj h₁
    obtain rfl := hinj h₂
    exact hst

/-- The isotopy that does not move carries a diagram onto itself. -/
theorem carriesDiagram_refl : CarriesDiagram D D PlaneIsotopy.refl (Equiv.refl _) :=
  carriesDiagram_of_lineMap (Equiv.refl _) (fun _ => rfl) (fun _ => rfl) (fun _ => Iff.rfl)
    fun _ _ => rfl

end FoamCat
