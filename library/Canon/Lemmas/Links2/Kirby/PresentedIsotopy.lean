/-
Isotopies between surgery presentations run backwards.
-/
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Manifold.SmoothIsotopyRefl
import Canon.Published2.KirbyMoves.Presentation

/-!
# Isotopies between surgery presentations

On a closed 3-manifold the relation of the surgery presentations that are related by an isotopy is
symmetric.

## Main results

* `Published2.KirbyMoves.IsPresentedIsotopy.symm`
-/

open Metric Set
open scoped Manifold ContDiff

namespace Published2.KirbyMoves

variable {m n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [CompactSpace M]

/-- The end of an isotopy of a compact manifold has an inverse that is the end of an isotopy. -/
theorem exists_isotopy_inverse {φ : ℝ → M ≃ₘ⟮I, I⟯ M}
    (h : Manifold.IsCompactlySupportedIsotopy I φ) :
    ∃ ψ, Manifold.IsCompactlySupportedIsotopy I ψ ∧ ∀ x, ψ 1 (φ 1 x) = x := by
  obtain ⟨ψ, hψ, h0, h1⟩ := (Manifold.IsSmoothlyIsotopicRefl.of_family (φ := φ 1) h.1
    (fun x => by rw [h.2.1]; rfl) fun _ => rfl).symm.exists_family
  exact ⟨ψ, ⟨hψ, Diffeomorph.ext h0, univ, isCompact_univ, fun t x hx => (hx (mem_univ x)).elim⟩,
    fun x => by rw [h1, (φ 1).symm_apply_apply]⟩

variable [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {g g' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- An isotopy between two surgery presentations of a closed 3-manifold can be run backwards. -/
theorem IsPresentedIsotopy.symm (h : IsPresentedIsotopy o L g L' g') :
    IsPresentedIsotopy o L' g' L g := by
  obtain ⟨hg, hg', α, e, ε, hα, hL', T, φ, hφ, hT⟩ := h
  obtain ⟨β, hβ, hβα⟩ := exists_isotopy_inverse hα
  obtain ⟨ψ, hψ, hψφ⟩ := exists_isotopy_inverse hφ
  have hL (i : Fin n) (t : ℝ) : α 1 (L.toLink (e i) (Knot.Link.flip (ε i) t)) = L'.toLink i t :=
    ((hL' i).1 _).symm.trans (congrArg (L'.toLink i) (Knot.Link.flip_flip (ε i) t))
  refine ⟨hg', hg, β, e.symm, fun i => ε (e.symm i), hβ, fun i => ⟨fun t => ?_, ?_⟩, ?_⟩
  · rw [← hL, hβα, e.apply_symm_apply]
    rfl
  · rw [(hL' _).2, e.apply_symm_apply]
  · obtain ⟨K', f'⟩ := L'
    obtain rfl : ((L.toLink.sublink e.toEmbedding).reorient ε).mapDiffeo (α 1) = K' :=
      Knot.Link.ext hL
    refine ⟨(T.relabel e.toEmbedding ε).mapDiffeo (α 1), ψ, hψ, fun y hy => ?_⟩
    obtain ⟨x, rfl⟩ : ∃ x, α 1 x = y := (α 1).surjective y
    have hx : x ∉ T.closedTube := fun hx => hy <| by
      obtain ⟨i, p, ⟨-, hp⟩, rfl⟩ := mem_iUnion.1 hx
      refine mem_iUnion.2 ⟨e.symm i, Knot.Tube.flipCLE (ε (e.symm i)) p, ⟨mem_univ _, ?_⟩, ?_⟩
      · cases ε (e.symm i) <;> simpa using hp
      · change α 1 (T (e (e.symm i)) (Knot.Tube.flipCLE _ (Knot.Tube.flipCLE _ p))) = _
        rw [Knot.Tube.flipCLE_flipCLE, e.apply_symm_apply]
    exact (congrArg (ψ 1) (hT x hx)).symm.trans ((hψφ _).trans (congrArg g (hβα x).symm))

end Published2.KirbyMoves
