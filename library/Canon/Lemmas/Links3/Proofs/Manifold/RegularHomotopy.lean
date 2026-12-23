import Canon.Lemmas.DiscEmbedding.Dual.RegularHomotopy
import Canon.Published3.Manifold.RegularHomotopy

/-!
# Regular homotopies with compact support

In the proofs about dual spheres two maps are regularly homotopic when a regular homotopy joins them
that has compact support in a given open set and moves no point to the boundary or away from it.
There it is parametrised by all real times, the official regular homotopies by the times from `0` to
`1`: a homotopy is made to stand still before and after by a smooth change of the time.

## Main result

* `Published3.Links.RegularHomotopy.isRegularHomotopicOn_iff`
-/

open Set Function
open scoped Manifold ContDiff

namespace Published3.Links.RegularHomotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  {s O : Set X} {f g : X → M}

/-- **Regular homotopies.**  Two maps are regularly homotopic on `s` in the sense of the proofs
exactly when they are joined by an official regular homotopy `F` that is constant outside a compact
subset of `O` and keeps every point that `f` or `F t` puts on the boundary. -/
theorem isRegularHomotopicOn_iff :
    DiscEmbedding.IsRegularHomotopicOn J I s O f g ↔
      ∃ F : ℝ → X → M, IsRegularHomotopyOn J I s F ∧ F 0 = f ∧ F 1 = g ∧
        (∃ K ⊆ O, IsCompact K ∧ ∀ t ∈ Icc (0 : ℝ) 1, EqOn (F t) f Kᶜ) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ s, f x ∈ I.boundary M ∨ F t x ∈ I.boundary M → F t x = f x := by
  have hb : ∀ y : M, y ∈ I.boundary M ↔ ¬I.IsInteriorPoint y :=
    I.isBoundaryPoint_iff_not_isInteriorPoint
  constructor
  · rintro ⟨G, K, hK, hKO, hG, hinj, h0, h1, hfix, hbd⟩
    exact ⟨fun t x => G (t, x), ⟨hG.mono (prod_mono_left (subset_univ _)), fun t _ => hinj t⟩,
      funext h0, funext h1, ⟨K, hKO, hK, fun t _ x hx => hfix t x hx⟩,
      fun t _ x hx hm => hbd t x hx (hm.symm.imp (hb _).1 (hb _).1)⟩
  · rintro ⟨F, ⟨hF, hinj⟩, rfl, rfl, ⟨K, hKO, hK, hfix⟩, hbd⟩
    have hσ : ∀ t, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
      ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
    refine ⟨fun p => F (Real.smoothTransition p.1) p.2, K, hK, hKO, ?_, fun t => hinj _ (hσ t),
      fun x => by simp, fun x => by simp, fun t x hx => hfix _ (hσ t) hx,
      fun t x hx hm => hbd _ (hσ t) x hx (hm.symm.imp (hb _).2 (hb _).2)⟩
    have h : ContMDiff (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) ∞
        fun p : ℝ × X => (Real.smoothTransition p.1, p.2) :=
      (Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    exact hF.comp h.contMDiffOn fun p hp => ⟨hσ p.1, hp.2⟩

end Published3.Links.RegularHomotopy
