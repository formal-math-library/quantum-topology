/-
Two exchanges of pairs of handlebodies in a row, over a Riemann surface.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.ComposedExchanges
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.PairExchanges

/-!
# Two exchanges of pairs of handlebodies on a surface

Let a pair of handlebodies be exchanged for a second pair, and this for a third one, such that each
circle of the second pair belongs to the first or to the third one.  On the surface of a diagram
there are guarded families of circles of the four handlebodies that make a double exchange between
the generators of the three pairs, in which the product of the top generators is a top generator.

## Main definitions

* `FurtherProofs.FloerNaturality.doubleSides`: circles of the four handlebodies.
* `FurtherProofs.FloerNaturality.doubleTuples`: the generators of the pair of each side.

## Main results

* `FurtherProofs.FloerNaturality.exists_isDoubleExchange`: the double exchange.
-/

open Set Function Canon HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality Bruschlinsky
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

/-- A double exchange depends on the sets of generators of a lower and an upper family only. -/
theorem IsDoubleExchange.congr {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {f : Flavour}
    {T T' T'' T''' : Set (Fin N)} {S S' : ∀ a b : Fin N, Set (D.Generator a b)}
    (H : IsDoubleExchange D m f T T' T'' T''' S)
    (h : ∀ a ∈ T, ∀ b ∈ T' ∪ T'' ∪ T''', S a b = S' a b) :
    IsDoubleExchange D m f T T' T'' T''' S' where
  fst := H.fst.congr fun a ha b hb => h a ha b (.inl hb)
  snd := H.snd.congr fun a ha b hb => h a ha b (hb.imp_left .inr)
  both := H.both.congr fun a ha b hb => h a ha b (hb.imp_left .inl)
  middle := H.middle
  ends := H.ends
  guard a ha b hb := h a ha b (.inr hb) ▸ H.guard a ha b hb
  turn := H.turn
  mem a ha b hb b' hb' hne z hz p v hv hψ := h a ha b (.inl (.inr hb)) ▸
    H.mem a ha b hb b' hb' hne z hz p v ((h a ha b' (.inr hb')).symm ▸ hv) hψ

variable {F : BasedSurface} {E : PointedDiagram} {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
  {m : Fin E.k}

variable (d m) in
/-- Circles of the common first handlebody of three pairs and of their second ones. -/
def doubleSides (P Q R : BodyPair F) : Fin 4 → CircleFamily E :=
  ![bodyCircles d m P.lower, bodyCircles d m P.upper, bodyCircles d m Q.upper,
    bodyCircles d m R.upper]

variable (d m) in
/-- The tuples of the pair of each side. -/
def doubleTuples (P Q R : BodyPair F) : Fin 4 → TupleSystem E :=
  ![pairTuples d m P, pairTuples d m P, pairTuples d m Q, pairTuples d m R]

/-- **Two exchanges of pairs** in a row: guarded families in which the product of the top generators
is a top generator. -/
theorem exists_isDoubleExchange [Fact (1 ≤ (3 : ℝ≥0∞))] (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d)
    {P Q R : BodyPair F} (hPQ : P.IsExchange Q) (hQR : Q.IsExchange R) {g : ℕ}
    {b b' b'' : Fin g → SimpleClosedCurve (𝓡 2) F}
    (hb : IsDoubleExchangeSystem P.lower P.upper Q.upper R.upper b b' b'')
    (ht : HasTopTriple E m d P.upper Q.upper R.upper)
    {χ : C(E.Surface, AddCircle (1 : ℝ)) →+ ℝ} (hχ : χ ∈ pairPairings d R) (f : Flavour) :
    ∃ (a b b' b'' : CircleFamily E)
      (hg : IsGuardedFamily χ m (doubleSides d m P Q R) 0 ![a, b, b', b''] ![0, 1, 2, 3]),
      IsDoubleExchange hg.areFamilies.multi m f {0} {1} {2} {3} (fun i j =>
        {x | x.1 ∈ doubleTuples d m P Q R j (![a, b, b', b''] i) (![a, b, b', b''] j)}) ∧
      ∃ Z : MarkedSurface E.Surface, ∀ Δ : MultiAnalyticData hg.areFamilies.multi,
        HasTopImage (markedMultiData Z Δ) m (show (1 : Fin 4) ≠ 2 by decide)
          (show (2 : Fin 4) ≠ 3 by decide) (show (1 : Fin 4) ≠ 3 by decide) := by
  obtain ⟨κ, hκ, hχ⟩ := hχ
  have h₀ := bodyCircles_spec hk hd P.exists_lower
  have h₁ := bodyCircles_spec hk hd P.exists_upper
  have h₂ := bodyCircles_spec hk hd Q.exists_upper
  have h₃ := bodyCircles_spec hk hd R.exists_upper
  have := E.isOfType.compactSpace
  obtain rfl : g = E.d := by
    have := hb.fst.left.isOfType.genus_unique (E.isOfType.of_homeomorph d.toHomeomorph)
    have := E.d_add_one
    omega
  have hβ : ∀ i, MOV.IsSystem {E.w m} (doubleSides d m P Q R i) := fun i => by
    fin_cases i
    exacts [h₀.1, h₁.1, h₂.1, h₃.1]
  have hspan := hb.hasDoubleExchangeSpan hd h₀.2 h₁.2 h₂.2 h₃.2 h₀.1.isSmoothEmbedding
    h₁.1.isSmoothEmbedding h₂.1.isSmoothEmbedding h₃.1.isSmoothEmbedding
  have hS := fun a₀ b₀ : CircleFamily E => hχ.isPairedSystem hk m a₀ b₀
  obtain ⟨a, b, b', b'', hg, Z, hZ⟩ := ht.exists_isGuardedFamily (β := doubleSides d m P Q R)
    (o := 0) (i := 1) (j := 2) (l := 3) hk hd hχ.apply_realClass hβ hS (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hspan h₁.2 h₂.2 h₃.2
  have hσ : ∀ i : Fin 4, (![0, 1, 2, 3] : Fin 4 → Fin 4) ⁻¹' {i} = {i} := fun i => by
    ext a
    fin_cases a <;> simp
  have H := hg.isDoubleExchange (i := 1) (j := 2) (l := 3) hk hχ.apply_realClass hβ hS (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hspan f
  rw [hσ, hσ, hσ, hσ] at H
  refine ⟨a, b, b', b'', hg, H.congr fun i hi j hj' => ?_, Z, hZ⟩
  have hij : i ≠ j := by
    rintro rfl
    rcases hj' with (hb | hb) | hb <;> exact absurd (hi.symm.trans hb) (by decide)
  have ha := hg.joined i
  have hb := hg.joined j
  have hcr := hg.areFamilies.crosses i j hij
  have hdi := hg.areFamilies.isDiagramFamily i
  have hdj := hg.areFamilies.isDiagramFamily j
  have hκ' := hQR.label_eq hκ
  obtain rfl : i = 0 := hi
  rcases hj' with (rfl | rfl) | rfl
  · exact congrArg (preimage Subtype.val)
      (pairTuples_eq hk hd (hPQ.label_eq hκ') hdi hdj hcr ha hb).symm
  · exact congrArg (preimage Subtype.val)
      (pairTuples_eq hk hd hκ' hdi hdj hcr (hPQ.lower_eq ▸ ha) hb).symm
  · exact congrArg (preimage Subtype.val)
      (pairTuples_eq hk hd hκ hdi hdj hcr ((hQR.lower_eq.trans hPQ.lower_eq) ▸ ha) hb).symm

end FurtherProofs.FloerNaturality
