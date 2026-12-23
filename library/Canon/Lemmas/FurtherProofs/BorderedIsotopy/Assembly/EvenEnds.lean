/-
The parity of the ends of twisted curves from gluing, east infinity and compactness.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Assembly.EndMaps
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Assembly.Nonconstant
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Assembly.TimedChains
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Assembly.TimedParity

/-!
# The parity of the ends of twisted curves

A one-dimensional space of embedded twisted curves has evenly many ends, if each pair of a static
and a twisted story is one end, each twisted curve that is left over at east infinity is one, and
every sequence of curves has a limit or runs into one of them.

## Main results

* `BorderedFloer.Isotopy.TwistedDiagram.even_ends`: the parity.
-/

open Set Filter Metric FloerAnalysis HeegaardFloer
open scoped Manifold Topology

noncomputable section

namespace BorderedFloer.Isotopy.TwistedDiagram

open Orbits (heights clock timed brokenNhd IsEnd IsEndAt)

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {J : H.StructureFamily}
  {x y : H.Generator} {n : H.Surface → ℤ} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {G : Type*} [MetricSpace G] {e : SymmetricProductSpace H.Surface H.genus → G} {V : Set H.Surface}

/-- **The parity of the ends.** -/
theorem even_ends (he : Topology.IsEmbedding e)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hm : IsStronglyBoundaryMonotone Z (H.occupied x) ρs) (hne : ∀ ρ ∈ ρs, ρ.Nonempty)
    (h₁ : (H.lowerEnds J x y n ρs).Finite) (h₂ : (H.upperEnds J x y n ρs).Finite)
    (h₃ : (H.joinEnds J x y n ρs).Finite) (h₄ : (H.oddShuffleEnds J x y n ρs).Finite)
    (h₅ : (H.collisionEnds J x y n ρs).Finite)
    (hchart : ∀ w : tautMaps H J x y n ρs, ∃ Φ : OpenPartialHomeomorph (tautMaps H J x y n ρs) ℝ,
      w ∈ Φ.source)
    (hlower : ∀ a l v₁ v₂, H.IsLowerPair J x y n ρs a l v₁ v₂ →
      let _ := he.comapMetricSpace
      ∃ L, IsEnd (brokenNhd (timed (tautMaps H J x y n ρs)) (v₁.prodMk (heights 0 0))
        (v₂.prodMk (heights 0 1))) L)
    (hupper : ∀ a l v₁ v₂, H.IsUpperPair J x y n ρs a l v₁ v₂ →
      let _ := he.comapMetricSpace
      ∃ L, IsEnd (brokenNhd (timed (tautMaps H J x y n ρs)) (v₁.prodMk (heights 1 0))
        (v₂.prodMk (heights 1 1))) L)
    (heast : ∀ v, H.IsEastMap J x y n ρs v →
      ∃ N L, IsEndAt (M := timed (tautMaps H J x y n ρs)) (v.prodMk clock) N L)
    (hbreak : ∀ w : ℕ → tautMaps H J x y n ρs, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∃ p : tautMaps H J x y n ρs, Tendsto (fun j => (w (φ j)).1) atTop (𝓝 p.1)) ∨
      (∃ v, H.IsEastMap J x y n ρs v ∧ Tendsto (fun j => (w (φ j)).1) atTop (𝓝 v)) ∨
      ∃ (v : Fin 2 → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus))
        (Q : Fin 3 → SymmetricProductSpace H.Surface H.genus)
        (W : Fin 2 → ℝ × ℝ → SymmetricProductSpace H.Surface H.genus) (c : ℕ → Fin 2 → ℝ),
        IsChainLimit (fun j z => e (stripForm (w (φ j)).1 z)) 2 (e ∘ Q) (fun i z => e (W i z)) c ∧
        (∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm (v i) z = W i z) ∧
        (((∀ j, c j 1 = 0) ∧ ∃ a l, H.IsLowerPair J x y n ρs a l (v 0) (v 1)) ∨
          ((∀ j, c j 0 = 0) ∧ ∃ a l, H.IsUpperPair J x y n ρs a l (v 0) (v 1))))) :
    Even ((H.lowerEnds J x y n ρs).ncard + (H.upperEnds J x y n ρs).ncard +
      (H.joinEnds J x y n ρs).ncard + (H.oddShuffleEnds J x y n ρs).ncard +
      (H.collisionEnds J x y n ρs).ncard) := by
  have : T2Space H.Surface := RiemannSurface.toT2Space
  have : CompactSpace (SymmetricProductSpace H.Surface H.genus) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have := Strips.secondCountableTopology_symmetricProduct (H := H.toAnalyticBorderedDiagram)
  let := he.comapMetricSpace
  choose v₁ hv₁ hv₁' using exists_isLowerPair (H := H) (J := J) (x := x) (y := y) (n := n)
    (ρs := ρs)
  choose v₂ hv₂ hv₂' using exists_isUpperPair (H := H) (x := x) (y := y) (n := n) (ρs := ρs) hJ
  have := h₁.to_subtype
  have := h₂.to_subtype
  have := h₃.to_subtype
  have := h₄.to_subtype
  have := h₅.to_subtype
  have key := Orbits.even_card_ends (M := tautMaps H J x y n ρs) hchart
    (k := Sum.elim (fun _ : H.lowerEnds J x y n ρs => 0) fun _ : H.upperEnds J x y n ρs => 1)
    (v := Sum.elim (fun s => ![v₁ s, s.1.2.2.2]) fun s => ![s.1.2.2.1, v₂ s])
    ?_ ?_ ?_ (injective_eastMap (J := J) (y := y) (n := n) hm hne) ?_ ?_
  · simpa only [Nat.card_sum, Nat.card_coe_set_eq, ← add_assoc] using key
  · rintro (s | s)
    · obtain ⟨-, _, _, -, hi, -, hv, -⟩ := hv₁' s
      exact exists_ne_of_mem_tautMaps (H := H.bot) (by rw [hi]; exact one_ne_zero) hv
    · obtain ⟨-, _, _, -, -, hi, -, hv⟩ := hv₂' s
      exact exists_ne_of_mem_tautMaps (H := H.top) (by rw [hi]; exact one_ne_zero) hv
  · rintro (s | s) (t | t) hk ⟨a, ha⟩ hst
    · refine congrArg Sum.inl (Subtype.ext ?_)
      replace hst : s.1.2.2.2 = t.1.2.2.2 := hst
      replace ha : translate a (v₁ s) = v₁ t := ha
      obtain ⟨h₁, h₂⟩ := (hv₁' s).eq (hst ▸ hv₁' t)
      refine Prod.ext h₁ (Prod.ext h₂ (Prod.ext ?_ hst))
      rw [← hv₁ s, ← hv₁ t, ← ha]
      simp only [Orbits.translate_translate]
      exact ((Equiv.addLeft a).surjective.range_comp fun τ => translate τ (v₁ s)).symm
    · cases hk
    · cases hk
    · refine congrArg Sum.inr (Subtype.ext ?_)
      replace hst : s.1.2.2.1 = t.1.2.2.1 := hst
      replace ha : translate a (v₂ s) = v₂ t := ha
      obtain ⟨h₁, h₂⟩ := (hv₂' s).eq (hst ▸ hv₂' t)
      refine Prod.ext h₁ (Prod.ext h₂ (Prod.ext hst ?_))
      rw [← hv₂ s, ← hv₂ t, ← ha, Strips.translates_graph_translate]
  · rintro (s | s)
    · exact hlower _ _ _ _ (hv₁' s)
    · exact hupper _ _ _ _ (hv₂' s)
  · rintro (s | s | s)
    · exact heast _ (.inl ⟨_, _, .inl s.2⟩)
    · exact heast _ (.inl ⟨_, _, .inr s.2⟩)
    · exact heast _ (.inr ⟨_, s.2⟩)
  · intro w
    obtain ⟨φ, hφ, h | ⟨v, hv, h⟩ | ⟨v, Q, W, c, hc, hW, h⟩⟩ := hbreak w
    · exact ⟨φ, hφ, .inl h⟩
    · refine ⟨φ, hφ, .inr (.inr ?_)⟩
      obtain ⟨l, τ, hs | hs⟩ | ⟨l, hs⟩ := hv
      exacts [⟨.inl ⟨_, hs⟩, h⟩, ⟨.inr (.inl ⟨_, hs⟩), h⟩, ⟨.inr (.inr ⟨_, hs⟩), h⟩]
    refine ⟨φ, hφ, .inr (.inl ?_)⟩
    rcases h with ⟨h0, a, l, hp⟩ | ⟨h0, a, l, hp⟩
    · refine ⟨.inl ⟨_, hp.mem⟩, fun ε hε => ?_⟩
      have ha : v₁ ⟨_, hp.mem⟩ ∈ range fun τ => translate τ (v 0) :=
        (Set.ext_iff.1 (hv₁ ⟨_, hp.mem⟩) _).1 ⟨0, Orbits.translate_zero _⟩
      exact Orbits.eventually_mem_brokenNhd_timed he.continuous he.injective 0 hc h0 hW
        (v' := ![v₁ ⟨_, hp.mem⟩, v 1]) ha rfl hε
    · refine ⟨.inr ⟨_, hp.mem hJ⟩, fun ε hε => ?_⟩
      have ha : ∃ τ, translate τ (v 1) = v₂ ⟨_, hp.mem hJ⟩ := by
        obtain ⟨-, _, _, -, -, -, -, h₂⟩ := hv₂' ⟨_, hp.mem hJ⟩
        obtain ⟨-, _, _, -, -, -, -, h₁⟩ := id hp
        rw [tautMaps_top hJ] at h₁ h₂
        exact Strips.exists_translate_eq_of_translates_eq h₁ h₂ (hv₂ ⟨_, hp.mem hJ⟩).symm
      exact Orbits.eventually_mem_brokenNhd_timed he.continuous he.injective 1 hc h0 hW
        (v' := ![v 0, v₂ ⟨_, hp.mem hJ⟩]) ha rfl hε

end BorderedFloer.Isotopy.TwistedDiagram
