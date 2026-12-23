/-
A coloured banded graph with coloured points has one element.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelExists.PointRegion
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.Matched
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.MatchedClasses
import Canon.Lemmas.FurtherNotions.TransverseEnds.DirectedLinks
import Canon.Lemmas.FurtherNotions.TransverseEnds.ModuleMap
import Canon.Lemmas.Skein.Relative.FramedEnds

/-!
# The element of a coloured banded graph with coloured points is unique

For each choice of Temperley–Lieb diagrams on the edges any two flat relative framed links over
tangle states have one class, so the element does not depend on the choices.

## Main results

* `FurtherTheory.ColouredRelUnique.mk_eq_of_isTangleState`.
* `FurtherTheory.ColouredRelUnique.isColouredRelSkein_unique`.
-/

open scoped Manifold ContDiff
open Set Skein

noncomputable section

namespace FurtherTheory.ColouredRelUnique

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {nV nE : ℕ} {G : StripGraph F nV nE} {colour : Fin nE → ℕ}
  {D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)} {k : ℕ} {ξ : Fin k → ℝ → F × ℝ}

/-- **Flat links over tangle states of the same diagrams have one class.**  They are joined by
isotopies whose bands may touch the boundary, and the neighbourhood of the graph can be pushed
inwards at the framed points. -/
theorem mk_eq_of_isTangleState (o : Manifold.Orientation (𝓡 2) F)
    (o' : Manifold.Orientation ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)) (R : Type*) [CommRing R] (A : Rˣ)
    (hξ : G.IsPointCable colour ξ) {L L' : Set (F × ℝ)} (hL : L ⊆ univ ×ˢ {0})
    (hL' : L' ⊆ univ ×ˢ {0}) {C C' : Set F} (hC : G.IsTangleState colour D C)
    (hC' : G.IsTangleState colour D C')
    (h : IsRelFramingOf ((𝓡 2).prod 𝓘(ℝ, ℝ)) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ L (C ×ˢ {0}))
    (h' : IsRelFramingOf ((𝓡 2).prod 𝓘(ℝ, ℝ)) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ L'
      (C' ×ˢ {0})) :
    RelSkeinModule.mk o' (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ R A L =
      RelSkeinModule.mk o' (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ R A L' := by
  have hmk : Directed.RelSkeinModule.mk o' (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ R A L =
      Directed.RelSkeinModule.mk o' (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ R A L' := by
    obtain ⟨n, m, b, a, hp, rfl, rfl⟩ := exists_flatParam hL h.directed
    obtain ⟨n', m', b', a', hp', rfl, rfl⟩ := exists_flatParam hL' h'.directed
    obtain ⟨b₀, b₁, a₁, hp₀, hb₀, hp₁, hb₁, ha₁, hends, harc, hloop⟩ :=
      exists_matched_walks hξ hp hp' (isPaired_of_isTangleState hC hC'
        (IsFlatParam.isCompact_coreSet hp) (IsFlatParam.isCompact_coreSet hp'))
    rw [← hb₀, ← hb₁, ← ha₁]
    exact mk_eq_of_matched o o' R A hξ hp₀ hp₁ (fun j => ⟨hends j, harc j⟩) fun i => by
      obtain ⟨N, t, cell, -, h₀, h₁, hs, hc, ht⟩ := hloop i
      exact ⟨N, t, cell, h₀, h₁, hs, hc, ht⟩
  have hpts : IsFramedPoints ((𝓡 2).prod 𝓘(ℝ, ℝ)) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ := by
    obtain ⟨-, n, m, b, a, hp, -⟩ := h
    exact hp.isFramedPoints fun i i' he => centre_injective hξ (congrArg Prod.fst he)
  have hΦ := (ColouredRelExists.isPushable_pointRegion G hξ).exists_linearMap hpts
    (fun i t ht => mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩) (δ := fun _ => 1) (fun _ => abs_one)
    o' R A
  rw [show (fun i t => ξ i (1 * t)) = ξ from funext₂ fun i t => by rw [one_mul]] at hΦ
  obtain ⟨Φ, hΦ⟩ := hΦ
  rw [← hΦ L h.directed.1 h.1, ← hΦ L' h'.directed.1 h'.1, hmk]

/-- **A coloured banded graph with coloured points has at most one element.** -/
theorem isColouredRelSkein_unique (o : Manifold.Orientation (𝓡 2) F) (A : ℂˣ)
    (colour : Fin nE → ℕ) {k : ℕ} {ξ : Fin k → ℝ → F × ℝ}
    {x y : RelSkeinModule (thickenedOrientation o) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ ℂ A}
    (hx : G.IsColouredRelSkein o A colour ξ x) (hy : G.IsColouredRelSkein o A colour ξ y) :
    x = y := by
  obtain ⟨hξ, L, hL, rfl⟩ := hx
  obtain ⟨-, L', hL', rfl⟩ := hy
  refine Finset.sum_congr rfl fun D _ => congrArg _ ?_
  obtain ⟨h, C, hC, hf⟩ := hL D
  obtain ⟨h', C', hC', hf'⟩ := hL' D
  exact mk_eq_of_isTangleState o _ ℂ A hξ h h' hC hC' hf hf'

end FurtherTheory.ColouredRelUnique
