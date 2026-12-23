/-
Necks of all sizes, read on the surface of one of them.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.PlainNecksOver
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.SewnMulti
import Canon.Lemmas.FurtherProofs.FloerNaturality.ThinNecks.Proofs.ThinNeck
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.NearbyTriangles

/-!
# Reading necks on one surface

A diffeomorphism that carries one disc of a surface to another one, with the circles at rest,
carries the circles and generators of the stabilised diagrams to each other.  So the diagrams with a
thin pair on the necks of all sizes are read on one surface.

## Main results

* `FurtherProofs.FloerNaturality.sewnDiffeomorph_comp_curve`: the circles.
* `FurtherProofs.FloerNaturality.carries_sewnDiffeomorph_overGenerator`: the generators.
* `FurtherProofs.FloerNaturality.MultiPlace.exists_isMatched_thin`: the diffeomorphisms.
-/

open Set Function Metric HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality FurtherProofs.NeckTriangles
open FloerTheory.BorderedUniqueness
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

section Sewn

variable {n : ℕ} {D : MultiDiagram n} {c c' : BoundaryCoordinates D.Surface 1}
  (hc : (c.coord 0).target = ball 0 4)
  (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w))
  {δ : Fin n → Circle → AngleTorus} (hδ : IsTorusSystem δ)
  {ψ : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface} (hψ : IsOrientationPreservingOn ψ univ)
  (hfix : ∀ x ∈ circleUnion D ∪ range D.w, ψ x = x) (h : IsMatched c c' ψ)
  (hdis' : Disjoint (c'.coord 0).source (circleUnion D ∪ range D.w))

include hψ hfix in
/-- **The stabilised circles match**, for two discs on one surface. -/
theorem sewnDiffeomorph_comp_curve :
    (∀ i m, sewnDiffeomorph h ∘ (modelMultiDiagram D c hc hdis hδ).curve i m =
      (modelMultiDiagram D c' h.target' hdis' hδ).curve i m) ∧
    ∀ m, sewnDiffeomorph h ((modelMultiDiagram D c hc hdis hδ).w m) =
      (modelMultiDiagram D c' h.target' hdis' hδ).w m := by
  have e : markedMulti (modelMultiDiagram D c hc hdis hδ)
      (sewnMarking (markedThrough ⟨D.Surface, ψ, hψ⟩ (.refl D.Surface)) h) =
        modelMultiDiagram D c' h.target' hdis' hδ :=
    markedMulti_sewnMarking (Z := .refl D.Surface) hc hdis hδ hψ hfix h hdis'
  have key : ∀ M M' : MultiDiagram n, M = M' → HEq M.curve M'.curve ∧ HEq M.w M'.w := by
    rintro M _ rfl
    exact ⟨.rfl, .rfl⟩
  obtain ⟨h1, h2⟩ := key _ _ e
  exact ⟨fun i m => congrFun (congrFun (eq_of_heq h1) i) m, fun m => congrFun (eq_of_heq h2) m⟩

include hψ hfix in
/-- The generators over one generator and one crossing match, too. -/
theorem carries_sewnDiffeomorph_overGenerator {i j : Fin n} (x : D.Generator i j) {p : AngleTorus}
    (hp : p ∈ range (δ i) ∩ range (δ j)) :
    Carries (sewnDiffeomorph h) (overGenerator hc hdis hδ x hp).1
      (overGenerator h.target' hdis' hδ x hp).1 := by
  obtain ⟨a, ha⟩ := SymmetricProductSpace.mk_surjective (overGenerator hc hdis hδ x hp).1
  have h1 : SymFamily.symmetricHomeomorph (sewnDiffeomorph h) (overGenerator hc hdis hδ x hp).1 =
      (overGenerator h.target' hdis' hδ (markedPoint D (.refl D.Surface) i j x) hp).1 :=
    markedPoint_overGenerator (Z := .refl D.Surface) hc hdis hδ hψ hfix h hdis' x hp
  have h2 : markedPoint D (.refl D.Surface) i j x = x :=
    Subtype.ext (SymmetricProductSpace.map_id' _)
  rw [h2, ← ha] at h1
  exact ⟨a, .refl _, ha, (SymmetricProductSpace.map_mk _ a).symm.trans h1⟩

end Sewn

variable {D : MultiDiagram 3} (N : MultiPlace D) (T : MarkedCircles)
  {c₀ c : BoundaryCoordinates D.Surface 1} {l : ℝ} (hc₀ : IsShrunkCoordinate c₀ N.coord (1 / 2))
  (hc : IsShrunkCoordinate c N.coord l)

/-- **The necks of all sizes** are read on one surface, with their circles and generators. -/
theorem MultiPlace.exists_isMatched_thin (hl : l ≤ 1 / 2) (S : Set (D.Generator 0 1)) :
    ∃ (ψ : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface) (h : IsMatched c₀ c ψ),
      IsOrientationPreservingOn ψ univ ∧
      (∀ k, sewnDiffeomorph h ∘ (N.thinModel hc₀ T).lower k = (N.thinModel hc T).lower k) ∧
      (∀ k, sewnDiffeomorph h ∘ (N.thinModel hc₀ T).upper k = (N.thinModel hc T).upper k) ∧
      (∀ k, sewnDiffeomorph h ((N.thinModel hc₀ T).w k) = (N.thinModel hc T).w k) ∧
      ∀ x ∈ N.thinGenerators hc₀ T S, ∃ y ∈ N.thinGenerators hc T S,
        Carries (sewnDiffeomorph h) x.1 y.1 := by
  have hl0 := hc.pos
  have ht : 0 ≤ -Real.log (2 * l) :=
    neg_nonneg.2 (Real.log_nonpos (by linarith) (by linarith))
  have hc' : IsShrunkCoordinate c N.coord (Real.exp (-(-Real.log (2 * l))) / 2) := by
    rwa [neg_neg, Real.exp_log (by linarith), mul_div_cancel_left₀ _ two_ne_zero]
  obtain ⟨ψ, hψ, hψx, h⟩ : ∃ ψ : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface,
      IsOrientationPreservingOn ψ univ ∧ (∀ x ∉ (N.coord.coord 0).source, ψ x = x) ∧
        IsMatched c₀ c ψ :=
    ⟨_, (stretchedSurface N.coord N.target (.refl D.Surface) _).isOrientationPreservingOn,
      fun x hx => stretchedSurface_map (N := N.pair (i := 0) (j := 1) (by decide))
        (.refl D.Surface) _ (.inl hx), IsMatched.stretched (Z := .refl D.Surface) (c₀' := N.coord)
          ⟨N.target, N.target, fun _ h => h, fun _ _ => rfl⟩ hc₀ ht hc'⟩
  have hfix : ∀ x ∈ circleUnion D ∪ range D.w, ψ x = x := fun x hx =>
    hψx x fun h => disjoint_left.1 N.disjoint h hx
  have hdis₀ := disjoint_source_of_shrunk hc₀ N.disjoint
  have hdis := disjoint_source_of_shrunk hc N.disjoint
  obtain ⟨hcurve, hw⟩ := sewnDiffeomorph_comp_curve hc₀.target hdis₀ T.isTorusSystem hψ hfix h hdis
  refine ⟨ψ, h, hψ, hcurve 0, hcurve 1, hw, ?_⟩
  rintro x ⟨x₀, hx₀, e, hxe⟩
  have he : e ∈ range (T.circle 0) ∩ range (T.circle 1) :=
    ⟨mem_range_of_gluePoint_mem_torus (hc := hc₀.target) (hdis := hdis₀) T.isTorusSystem x₀.2.1
      (hxe ▸ x.2.1), mem_range_of_gluePoint_mem_torus (hc := hc₀.target) (hdis := hdis₀)
        T.isTorusSystem x₀.2.1 (hxe ▸ x.2.2)⟩
  refine ⟨overGenerator hc.target hdis T.isTorusSystem x₀ he, ⟨x₀, hx₀, e, rfl⟩, ?_⟩
  rw [hxe]
  exact carries_sewnDiffeomorph_overGenerator hc₀.target hdis₀ T.isTorusSystem hψ hfix h hdis x₀ he

end FurtherProofs.FloerNaturality

end
