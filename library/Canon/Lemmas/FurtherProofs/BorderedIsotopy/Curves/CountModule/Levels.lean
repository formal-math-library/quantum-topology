/-
The sets of chords of a twisted curve have sections over the pairs met along it.
-/
import Canon.Lemmas.BorderedFloer.CountModule.Levels
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Curves.CurveOccupancy

/-!
# Levels of twisted curves

At each height the chords of a twisted curve start at different arcs met just below it and end at
different arcs, none of them met at the height.  So the chords of each level have a section over
the pairs occupied below it, and the sequence is a chain.

## Main results

* `BorderedFloer.Isotopy.isChordChain_of_isCurve`.
-/

open scoped Manifold Topology
open Set Filter HeegaardFloer

namespace BorderedFloer.Isotopy

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 2) X] [CompactSpace X] [BorderedRiemannSurface X]
  {J : H.StructureFamily} {V : Set H.Surface} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ}

omit [CompactSpace X] in
/-- The chords at one height lie in different pairs at either of their ends. -/
theorem injOn_matching_of_level (hc : H.IsCurve J x y ρs Pm Pp E u v) {T : ℝ}
    {ρ : Finset (Fin (4 * k) × Fin (4 * k))} {g : Fin (4 * k) × Fin (4 * k) → X}
    (hg : BijOn g ↑ρ {q | q ∈ E ∧ v q = 1 + T * Complex.I})
    {f : Fin (4 * k) × Fin (4 * k) → Fin (2 * k)} {l : Filter ℝ} [l.NeBot]
    (hf : ∀ c ∈ ρ, ∀ M ∈ 𝓝 (g c), ∀ᶠ t : ℝ in l, ∃ p ∈ M, p ∉ Pm ∪ Pp ∪ E ∧
      v p = 1 + t * Complex.I ∧ u p ∈ range (H.arc (f c))) :
    InjOn f (ρ : Set (Fin (4 * k) × Fin (4 * k))) := by
  have : T2Space X := BorderedRiemannSurface.toT2Space
  intro c hcρ d hdρ e
  by_contra hne
  obtain ⟨A, B, hA, hB, hcA, hdB, hAB⟩ := t2_separation fun h => hne (hg.injOn hcρ hdρ h)
  obtain ⟨t, ⟨p, hpA, hp, hvp, hup⟩, q, hqB, hq, hvq, huq⟩ :=
    ((hf c hcρ A (hA.mem_nhds hcA)).and (hf d hdρ B (hB.mem_nhds hdB))).exists
  exact disjoint_left.1 hAB hpA
    ((hc.monotone t).2.2 (f c) ⟨hp, hvp, hup⟩ ⟨hq, hvq, e ▸ huq⟩ ▸ hqB)

/-- **Counted sequences of sets of chords are chains.** -/
theorem isChordChain_of_isCurve (hc : H.IsCurve J x y ρs Pm Pp E u v) (hV : V ∈ 𝓝 H.puncture)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ w : ℂ, (J s a w : ℂ) = Complex.I * w) :
    IsChordChain Z (H.occupied x) ρs := by
  classical
  obtain ⟨τ, hτ, hstep, key⟩ := CurveOccupancy.exists_heights hc hV hJ
  refine isChordChain_of_forall fun m hm => ?_
  set L : Fin ρs.length := ⟨m, hm⟩
  obtain ⟨g, hg, hch⟩ := hstep L
  have hside := fun c (hcρ : c ∈ ρs[m]) M (hM : M ∈ 𝓝 (g c)) =>
    CurveOccupancy.eventually_exists_near_sides hc hV hJ (hg.mapsTo hcρ).1 (hch c hcρ)
      (hg.mapsTo hcρ).2 hM
  have h₂ : ∀ c ∈ ρs[m], ∀ M ∈ 𝓝 (g c), ∀ᶠ t : ℝ in 𝓝[>] τ L, ∃ p ∈ M, p ∉ Pm ∪ Pp ∪ E ∧
      v p = 1 + t * Complex.I ∧ u p ∈ range (H.arc (Z.matching c.2)) :=
    fun c h M hM => (hside c h M hM).1
  have h₁ : ∀ c ∈ ρs[m], ∀ M ∈ 𝓝 (g c), ∀ᶠ t : ℝ in 𝓝[<] τ L, ∃ p ∈ M, p ∉ Pm ∪ Pp ∪ E ∧
      v p = 1 + t * Complex.I ∧ u p ∈ range (H.arc (Z.matching c.1)) :=
    fun c h M hM => (hside c h M hM).2
  obtain ⟨-, hd⟩ := CurveOccupancy.eventually_arcsAt_eq hc hg (f := fun c => Z.matching c.2)
    (l := 𝓝[>] τ L) (nhdsWithin_mono _ fun t (ht : τ L < t) => ne_of_gt ht) h₂
  obtain ⟨hb, -⟩ := CurveOccupancy.eventually_arcsAt_eq hc hg (f := fun c => Z.matching c.1)
    (l := 𝓝[<] τ L) (nhdsWithin_mono _ fun t (ht : t < τ L) => ne_of_lt ht) h₁
  have hbelow : ∀ᶠ t in 𝓝[<] τ L, ∀ l, l < L → τ l < t :=
    eventually_all.2 fun l => eventually_imp_distrib_left.2 fun hl =>
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (hτ hl))
  obtain ⟨a, ha, hal, haT⟩ := (hb.and (hbelow.and self_mem_nhdsWithin)).exists
  have hkey := key m hm.le a (fun l hl => hal l hl) fun l hl =>
    lt_of_lt_of_le (haT : a < τ L) (hτ.monotone (show L ≤ l from hl))
  rw [ha] at hkey
  refine MatchedAlgebra.hasSection_of_injOn (fun c h => (hch c h).1)
    (injOn_matching_of_level hc hg h₁) (injOn_matching_of_level hc hg h₂) (fun c h => ?_)
    fun c h hs => ?_
  · rw [← Finset.mem_coe, ← hkey]
    exact .inr ⟨c, h, rfl⟩
  · rw [← Finset.mem_coe, ← hkey] at hs
    rcases hs with hA | ⟨c', hc', e⟩
    · exact (disjoint_left.1 hd hA ⟨c, h, rfl⟩).elim
    · exact ⟨c', hc', e⟩

end BorderedFloer.Isotopy
