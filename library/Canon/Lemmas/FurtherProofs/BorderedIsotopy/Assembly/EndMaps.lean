/-
The tautological maps at the ends of the one-dimensional spaces of twisted curves.
-/
import Canon.Lemmas.BorderedFloer.Strips.Assembly.EndsApart
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Assembly.ChordsOfImage
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Assembly.MovingEnds
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Lower.Top

/-!
# The maps at the ends

An end in two stories is a pair of tautological maps, one of which is twisted and the other a map of
a static twist, up to translation.  An end at east infinity is a twisted map.  The maps know the
end.

## Main definitions

* `BorderedFloer.Isotopy.TwistedDiagram.IsLowerPair`,
  `BorderedFloer.Isotopy.TwistedDiagram.IsUpperPair`: the pairs of stories.
* `BorderedFloer.Isotopy.TwistedDiagram.IsEastMap`: the maps left over at east infinity.

## Main results

* `BorderedFloer.Isotopy.TwistedDiagram.exists_isLowerPair`,
  `BorderedFloer.Isotopy.TwistedDiagram.exists_isUpperPair`: every end in two stories has a pair.
* `BorderedFloer.Isotopy.TwistedDiagram.IsLowerPair.eq`,
  `BorderedFloer.Isotopy.TwistedDiagram.IsUpperPair.eq`,
  `BorderedFloer.Isotopy.TwistedDiagram.injective_eastMap`: the maps know the end.
-/

open scoped Manifold
open Set HeegaardFloer

noncomputable section

namespace BorderedFloer.Isotopy.TwistedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : TwistedDiagram Z) (J : H.StructureFamily)
  (x y : H.Generator) (n : H.Surface → ℤ) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k))))

/-- The stories of an end below: a map of the static twist of index one and a twisted one of index
zero. -/
def IsLowerPair (a : H.Generator) (l : ℕ)
    (v₁ v₂ : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)) : Prop :=
  l ≤ ρs.length ∧ ∃ n₁ n₂ : H.Surface → ℤ,
    (∀ b ∉ H.alphaSet ∪ H.betaSet, n₁ b + n₂ b = n b) ∧
      H.embeddedIndex x a n₁ (ρs.take l) = 1 ∧ H.embeddedIndex a y n₂ (ρs.drop l) = 0 ∧
      v₁ ∈ tautMaps H.bot J x a n₁ (ρs.take l) ∧ v₂ ∈ tautMaps H J a y n₂ (ρs.drop l)

/-- The stories of an end above: a twisted map of index zero and a map without twist of index
one. -/
def IsUpperPair (a : H.Generator) (l : ℕ)
    (v₁ v₂ : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)) : Prop :=
  l ≤ ρs.length ∧ ∃ n₁ n₂ : H.Surface → ℤ,
    (∀ b ∉ H.alphaSet ∪ H.betaSet, n₁ b + n₂ b = n b) ∧
      H.embeddedIndex x a n₁ (ρs.take l) = 0 ∧ H.embeddedIndex a y n₂ (ρs.drop l) = 1 ∧
      v₁ ∈ tautMaps H J x a n₁ (ρs.take l) ∧ v₂ ∈ tautMaps H.top J a y n₂ (ρs.drop l)

/-- The twisted maps left over at the ends at east infinity. -/
def IsEastMap (v : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)) :
    Prop :=
  (∃ l τ, (l, τ, v) ∈ H.joinEnds J x y n ρs ∪ H.oddShuffleEnds J x y n ρs) ∨
    ∃ l, (l, v) ∈ H.collisionEnds J x y n ρs

variable {H J x y n ρs}

/-- Every end below has a pair. -/
theorem exists_isLowerPair (s : H.lowerEnds J x y n ρs) :
    ∃ v₁, (range fun τ => FloerAnalysis.translate τ v₁) = s.1.2.2.1 ∧
      H.IsLowerPair J x y n ρs s.1.1 s.1.2.1 v₁ s.1.2.2.2 := by
  obtain ⟨hl, n₁, n₂, hn, h₁, h₂, ⟨v₁, hv₁, he⟩, hv₂⟩ := s.2
  exact ⟨v₁, he, hl, n₁, n₂, hn, h₁, h₂, hv₁, hv₂⟩

/-- A pair is an end below. -/
theorem IsLowerPair.mem {a : H.Generator} {l : ℕ}
    {v₁ v₂ : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (h : H.IsLowerPair J x y n ρs a l v₁ v₂) :
    (a, l, (range fun τ => FloerAnalysis.translate τ v₁), v₂) ∈ H.lowerEnds J x y n ρs := by
  obtain ⟨hl, n₁, n₂, hn, h₁, h₂, hv₁, hv₂⟩ := h
  exact ⟨hl, n₁, n₂, hn, h₁, h₂, ⟨v₁, hv₁, rfl⟩, hv₂⟩

/-- The twisted map knows where the list of chords is cut. -/
theorem IsLowerPair.eq {a a' : H.Generator} {l l' : ℕ}
    {v₁ v₁' v₂ : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (h : H.IsLowerPair J x y n ρs a l v₁ v₂) (h' : H.IsLowerPair J x y n ρs a' l' v₁' v₂) :
    a = a' ∧ l = l' := by
  obtain ⟨hl, _, _, -, -, -, -, hv⟩ := h
  obtain ⟨hl', _, _, -, -, -, -, hv'⟩ := h'
  obtain ⟨he, ha, -⟩ := eq_of_mem_tautMaps hv hv'
  have := congrArg List.length he
  simp only [List.length_drop] at this
  exact ⟨ha, by omega⟩

variable {V : Set H.Surface}

/-- Every end above has a pair. -/
theorem exists_isUpperPair
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (s : H.upperEnds J x y n ρs) :
    ∃ v₂, H.translates (Strips.graph H.toAnalyticBorderedDiagram v₂) = s.1.2.2.2 ∧
      H.IsUpperPair J x y n ρs s.1.1 s.1.2.1 s.1.2.2.1 v₂ := by
  obtain ⟨hl, n₁, n₂, hn, h₁, h₂, hv₁, C, hC, he⟩ := s.2
  obtain ⟨v₂, hv₂, rfl⟩ := Strips.exists_graph_eq hC
  exact ⟨v₂, he, hl, n₁, n₂, hn, h₁, h₂, hv₁, tautMaps_top hJ ▸ hv₂⟩

/-- A pair is an end above. -/
theorem IsUpperPair.mem
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    {a : H.Generator} {l : ℕ}
    {v₁ v₂ : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (h : H.IsUpperPair J x y n ρs a l v₁ v₂) :
    (a, l, v₁, H.translates (Strips.graph H.toAnalyticBorderedDiagram v₂)) ∈
      H.upperEnds J x y n ρs := by
  obtain ⟨hl, n₁, n₂, hn, h₁, h₂, hv₁, hv₂⟩ := h
  exact ⟨hl, n₁, n₂, hn, h₁, h₂, hv₁, _, Strips.graph_mem_curves (tautMaps_top hJ ▸ hv₂), rfl⟩

/-- The twisted map knows where the list of chords is cut. -/
theorem IsUpperPair.eq {a a' : H.Generator} {l l' : ℕ}
    {v₁ v₂ v₂' : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (h : H.IsUpperPair J x y n ρs a l v₁ v₂) (h' : H.IsUpperPair J x y n ρs a' l' v₁ v₂') :
    a = a' ∧ l = l' := by
  obtain ⟨hl, _, _, -, -, -, hv, -⟩ := h
  obtain ⟨hl', _, _, -, -, -, hv', -⟩ := h'
  obtain ⟨he, -, ha⟩ := eq_of_mem_tautMaps hv hv'
  have := congrArg List.length he
  simp only [List.length_take] at this
  exact ⟨ha, by omega⟩

/-- The map left over at an end at east infinity knows the end. -/
theorem injective_eastMap (hm : IsStronglyBoundaryMonotone Z (H.occupied x) ρs)
    (hne : ∀ ρ ∈ ρs, ρ.Nonempty) :
    Function.Injective (Sum.elim (fun s : H.joinEnds J x y n ρs => s.1.2.2)
      (Sum.elim (fun s : H.oddShuffleEnds J x y n ρs => s.1.2.2)
        fun s : H.collisionEnds J x y n ρs => s.1.2)) := by
  rintro (⟨⟨l, τ, v⟩, hl, hs, _, he⟩ | ⟨⟨l, τ, v⟩, hl, hs, _, he⟩ | ⟨⟨l, v⟩, hl, hs, _, he⟩)
    (⟨⟨l', τ', v'⟩, hl', hs', _, he'⟩ | ⟨⟨l', τ', v'⟩, hl', hs', _, he'⟩ |
      ⟨⟨l', v'⟩, hl', hs', _, he'⟩) h
  all_goals simp only [Sum.elim_inl, Sum.elim_inr] at h
  all_goals subst h
  all_goals have h := (eq_of_mem_tautMaps he he').1
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (by_contra fun c =>
      Strips.set_ne_set hl (Strips.ne_of_isWeak (.inl hs)) c h : (l, τ) = (l', τ'))
    rfl
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (by_contra fun c =>
      Strips.set_ne_set hl (Strips.ne_of_isWeak (.inl hs)) c h : (l, τ) = (l', τ'))
    exact absurd hs' (not_isWeakShuffle_of_isWeakSplitting hs)
  · exact absurd h (Strips.set_ne_collide hl')
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (by_contra fun c =>
      Strips.set_ne_set hl (Strips.ne_of_isWeak (.inr hs)) c h : (l, τ) = (l', τ'))
    exact absurd hs (not_isWeakShuffle_of_isWeakSplitting hs')
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (by_contra fun c =>
      Strips.set_ne_set hl (Strips.ne_of_isWeak (.inr hs)) c h : (l, τ) = (l', τ'))
    rfl
  · exact absurd h (Strips.set_ne_collide hl')
  · exact absurd h.symm (Strips.set_ne_collide hl)
  · exact absurd h.symm (Strips.set_ne_collide hl)
  · rcases lt_trichotomy l l' with hlt | rfl | hlt
    · exact absurd h (Strips.collide_ne_collide hm hne hl hlt hs)
    · rfl
    · exact absurd h.symm (Strips.collide_ne_collide hm hne hl' hlt hs')

end BorderedFloer.Isotopy.TwistedDiagram
