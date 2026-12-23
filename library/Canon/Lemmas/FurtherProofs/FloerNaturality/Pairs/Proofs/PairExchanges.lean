/-
Exchanges of pairs of handlebodies over a Riemann surface.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.PairVertices

/-!
# Exchanges of pairs of handlebodies on a surface

Let two pairs of handlebodies with a common first one be exchanged. On the surface of a diagram the
families of circles of the three handlebodies, with guarded periodic domains, make exchanges between
the generators of the two pairs, and the upper ones have top generators.

## Main definitions

* `FurtherProofs.FloerNaturality.exchangeSides`: circles of the three handlebodies.
* `FurtherProofs.FloerNaturality.exchangeTuples`: the generators of the pair of each side.

## Main results

* `FurtherProofs.FloerNaturality.exists_isExchangeSetting_labelGenerators`,
  `FurtherProofs.FloerNaturality.isExchangeSetting_exchangeTuples`: the exchanges.
* `FurtherProofs.FloerNaturality.haveTops_exchangeSides`: the top generators.
-/

open Set Function Canon HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality Bruschlinsky
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

/-- An exchange depends on the sets of generators of a lower and an upper family only. -/
theorem IsExchangeSetting.congr {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {f : Flavour}
    {T T' T'' : Set (Fin N)} {S S' : ∀ a b : Fin N, Set (D.Generator a b)}
    (H : IsExchangeSetting D m f T T' T'' S) (h : ∀ a ∈ T, ∀ b ∈ T' ∪ T'', S a b = S' a b) :
    IsExchangeSetting D m f T T' T'' S' where
  fst := H.fst.congr fun a ha b hb => h a ha b (.inl hb)
  snd := H.snd.congr fun a ha b hb => h a ha b (.inr hb)
  turn := H.turn
  span := H.span
  pure := H.pure
  guard a ha b hb := h a ha b (.inr hb) ▸ H.guard a ha b hb
  strong hf a ha b hb := h a ha b (.inr hb) ▸ H.strong hf a ha b hb

variable {F : BasedSurface} {P Q : BodyPair F}

/-- A class with the label of the second pair of an exchange has that of the first. -/
theorem BodyPair.IsExchange.label_eq (h : P.IsExchange Q) {κ : H1 F}
    (hκ : Q.label = chernLabel Q.lower Q.upper κ) : P.label = chernLabel P.lower P.upper κ := by
  obtain ⟨κ', hκ'⟩ := P.exists_label
  have key : ∀ L ∈ P.lower.windings ⊓ P.upper.windings, L κ = L κ' := fun L hL => by
    have h1 : (L, L κ') ∈ P.label := hκ' ▸ ⟨hL, rfl⟩
    have h2 := h.label_subset h1
    rw [hκ] at h2
    exact h2.2
  rw [hκ']
  ext ⟨L, k⟩
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (key L h1).trans h2⟩, fun ⟨h1, h2⟩ => ⟨h1, (key L h1).symm.trans h2⟩⟩

variable {E : PointedDiagram} {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {m : Fin E.k}

/-- The pairings of the second pair of an exchange are ones of the first. -/
theorem BodyPair.IsExchange.pairPairings_subset (h : P.IsExchange Q) :
    pairPairings d Q ⊆ pairPairings d P :=
  fun _ ⟨κ, hκ, hχ⟩ => ⟨κ, h.label_eq hκ, hχ⟩

variable (d m) in
/-- Circles of the common first handlebody of two pairs and of their second ones. -/
def exchangeSides (P Q : BodyPair F) : Fin 3 → CircleFamily E :=
  ![bodyCircles d m P.lower, bodyCircles d m P.upper, bodyCircles d m Q.upper]

variable (d m) in
/-- The tuples of the pair of each side. -/
def exchangeTuples (P Q : BodyPair F) : Fin 3 → TupleSystem E :=
  ![pairTuples d m P, pairTuples d m P, pairTuples d m Q]

section Sides

variable (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d) (h : P.IsExchange Q)
include hk hd

variable (P Q) in
/-- The circles of each side are a system. -/
theorem isSystem_exchangeSides (i : Fin 3) : MOV.IsSystem {E.w m} (exchangeSides d m P Q i) := by
  fin_cases i
  exacts [(bodyCircles_spec hk hd P.exists_lower).1, (bodyCircles_spec hk hd P.exists_upper).1,
    (bodyCircles_spec hk hd Q.exists_upper).1]

include h

/-- The sides of an exchange have good spans. -/
theorem hasExchangeSpan_exchangeSides : HasExchangeSpan (exchangeSides d m P Q 0)
    (exchangeSides d m P Q 1) (exchangeSides d m P Q 2) := by
  have := E.isOfType.compactSpace
  obtain ⟨g, b, b', hb⟩ := h.exists_system
  obtain rfl : g = E.d := by
    have := hb.left.isOfType.genus_unique (E.isOfType.of_homeomorph d.toHomeomorph)
    have := E.d_add_one
    omega
  have h₀ := bodyCircles_spec hk hd P.exists_lower
  have h₁ := bodyCircles_spec hk hd P.exists_upper
  have h₂ := bodyCircles_spec hk hd Q.exists_upper
  exact hb.hasExchangeSpan hd h₀.2 h₁.2 h₂.2 h₀.1.isSmoothEmbedding h₁.1.isSmoothEmbedding
    h₂.1.isSmoothEmbedding

variable {N : ℕ} {c : Fin N → CircleFamily E} {σ : Fin N → Fin 3}
  {χ : C(E.Surface, AddCircle (1 : ℝ)) →+ ℝ} (hχ : χ ∈ pairPairings d Q)
  (hg : IsGuardedFamily χ m (exchangeSides d m P Q) 0 c σ)
include hχ

/-- **Guarded families of the three handlebodies** make exchanges between the generators with one
label, which are those of the pairs. -/
theorem exists_isExchangeSetting_labelGenerators (f : Flavour) : ∃ κ : H1 E.Surface,
    (∀ a ∈ σ ⁻¹' {0}, ∀ b ∈ σ ⁻¹' {1} ∪ σ ⁻¹' {2}, labelGenerators hg.areFamilies.multi m κ a b =
      {x | x.1 ∈ exchangeTuples d m P Q (σ b) (c a) (c b)}) ∧
    IsExchangeSetting hg.areFamilies.multi m f (σ ⁻¹' {0}) (σ ⁻¹' {1}) (σ ⁻¹' {2})
      (labelGenerators hg.areFamilies.multi m κ) := by
  obtain ⟨κ, hκ, hχ⟩ := hχ
  refine ⟨_, fun a ha b hb => ?_, hg.isExchangeSetting hk hχ.apply_realClass
    (isSystem_exchangeSides P Q hk hd) (by decide) (by decide) (by decide)
    (hasExchangeSpan_exchangeSides hk hd h) (hχ.isPairedSystem hk m _ _)
    (hχ.isPairedSystem hk m _ _) f⟩
  have hab : a ≠ b := by
    rintro rfl
    rcases hb with hb | hb <;> exact absurd (ha.symm.trans hb) (by decide)
  have hj := hg.joined b
  have ha' := hg.joined_of_mem ha
  have hcr := hg.areFamilies.crosses a b hab
  have hda := hg.areFamilies.isDiagramFamily a
  have hdb := hg.areFamilies.isDiagramFamily b
  rcases hb with hb | hb
  all_goals
    rw [mem_preimage, mem_singleton_iff] at hb
    rw [hb] at hj
    simp only [hb]
  · exact congrArg (preimage Subtype.val)
      (pairTuples_eq hk hd (h.label_eq hκ) hda hdb hcr ha' hj).symm
  · exact congrArg (preimage Subtype.val)
      (pairTuples_eq hk hd hκ hda hdb hcr (h.lower_eq ▸ ha') hj).symm

/-- **Guarded families of the three handlebodies** make exchanges between the generators of the
pairs. -/
theorem isExchangeSetting_exchangeTuples (f : Flavour) :
    IsExchangeSetting hg.areFamilies.multi m f (σ ⁻¹' {0}) (σ ⁻¹' {1}) (σ ⁻¹' {2})
      fun a b => {x | x.1 ∈ exchangeTuples d m P Q (σ b) (c a) (c b)} :=
  have ⟨_, e, H⟩ := exists_isExchangeSetting_labelGenerators hk hd h hχ hg f
  H.congr e

/-- **The top generators** of the two upper handlebodies, over all marked surfaces. -/
theorem haveTops_exchangeSides [Fact (1 ≤ (3 : ℝ≥0∞))] (Z : MarkedSurface E.Surface)
    (Δ : MultiAnalyticData hg.areFamilies.multi) :
    HaveTops (markedMultiData Z Δ) m (σ ⁻¹' {1}) (σ ⁻¹' {2}) := by
  intro b hb b' hb' hbb
  obtain ⟨g, x, y, hxy⟩ := h.exists_system
  obtain ⟨Y, r, hr⟩ := hg.hasTopClass_of_isExchangeSystem hk (hχ.choose_spec.2.apply_realClass)
    (isSystem_exchangeSides P Q hk hd) (i := 1) (j := 2) (by decide) (by decide) hxy hd
    (bodyCircles_spec hk hd P.exists_upper).2 (bodyCircles_spec hk hd Q.exists_upper).2 hb hb' hbb
  exact (isExchangeSetting_exchangeTuples hk hd h hχ hg .minus).haveTops_marked hb hb' r hr Z Δ b hb
    b' hb' hbb

end Sides

end FurtherProofs.FloerNaturality
