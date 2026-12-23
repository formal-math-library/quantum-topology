/-
Signs of the linearised monopole equations over a cylinder, at ends of either sign.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EndSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineTransposed
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.Degrees
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SliceSigns

/-!
# Signs of monopoles at ends of either sign

At an end of the sign `-1` the earlier times of the cylinder lie further out.  So if the cylinder is
cut, the piece with the later times stands first.  Signs of the linearised monopole equations in
normal form for this order give signs at ends of the sign `1`, too.  There one more sign comes from
the order of the pieces.  It belongs to the degrees of the limits.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.lines_of_neg`: a cylinder which is read backwards.
* `FurtherProofs.MonopoleKnot.SliceDatum.multiplies_endSigns`: **the signs at ends of either
  sign** multiply.
* `FurtherProofs.MonopoleKnot.SliceDatum.isMultiple_endSigns`: gauge transformations keep them.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {N : SliceDatum}

/-- **A cylinder which is read backwards** has the limits in the other order. -/
theorem lines_of_neg {ε ε' : ℝ} (hε : ε * ε = 1) (hε' : ε' * ε' = 1) (h : ε' = -ε)
    (β₀ β₁ : N.ZeroTerm) : N.lines ε' hε' β₀ β₁ = N.lines ε hε β₁ β₀ := by
  subst h
  exact MetricBundle.lineOperators_neg (T := N.metric) (hε := hε) (F := N.pairs)
    (F' := N.spinc.pairs) (γ := pairSymbol) (L := slicePair.toContinuousLinearEquiv)
    (L' := slicePair.symm.toContinuousLinearEquiv) hε' β₀ β₁

/-- Translations keep the signs of the operators over the cylinder. -/
private theorem areKept_lines {ε : ℝ} (hε : ε * ε = 1) {β₀ β₁ : N.ZeroTerm}
    {σ : BorderFunction N.spinc.pairs.jets (Lp PairSpace 2 N.metric.cylinder.volume)}
    (h : IsOperatorClass (N.lines ε hε β₀ β₁)) (hσ : Orients (N.lines ε hε β₀ β₁) σ) :
    AreKept (MetricFrame.translations N.isIdentification_pairs PairSpace) (N.lines ε hε β₀ β₁)
      σ := by
  rintro _ ⟨c, rfl⟩
  exact MetricBundle.keepsSigns_lineOperators (Ψ := N.metric.cylinderEnd ε hε) (F := N.pairs)
    (F' := N.spinc.pairs) (γ := pairSymbol) (L := slicePair.toContinuousLinearEquiv)
    (L' := slicePair.symm.toContinuousLinearEquiv) N.isIdentification_pairs h hσ c

section Cuts

variable (hN : N.IsRegular) {ε : ℝ} (hε : ε * ε = 1) {a : ℝ} {r s t : N.Label} {χ : ℤ}
  {σ₀ σ₁ σ₂ : BorderFunction N.spinc.pairs.jets (Lp PairSpace 2 N.metric.cylinder.volume)}
  (h₀ : Orients (N.lines ε hε r.term t.term) σ₀) (h₁ : Orients (N.lines ε hε r.term s.term) σ₁)
  (h₂ : Orients (N.lines ε hε s.term t.term) σ₂)
  (h : Multiplies atTop (N.cuts ε hε a) χ (N.lines ε hε r.term t.term) σ₀
    (N.lines ε hε r.term s.term) σ₁ (N.lines ε hε s.term t.term) σ₂)

include hN h₀ h₁ h₂ h

/-- Signs which multiply at one place of the cut do so at all places. -/
private theorem multiplies_cuts (a' : ℝ) :
    Multiplies atTop (N.cuts ε hε a') χ (N.lines ε hε r.term t.term) σ₀
      (N.lines ε hε r.term s.term) σ₁ (N.lines ε hε s.term t.term) σ₂ :=
  have hG := isGlueing_lines hN.hasRegularLines ε hε a r s t
  h.of_areMoved hG.isExhausting (MetricFrame.areMoved_linePieces _ _ hε a a')
    (areKept_lines hε hG.whole h₀) (areKept_lines hε hG.first h₁) (areKept_lines hε hG.second h₂)

/-- The cylinder is read backwards. -/
private theorem multiplies_cuts_neg {ε' : ℝ} (hε' : ε' * ε' = 1) (h' : ε' = -ε) {e₁ e₂ : ZMod 2}
    (he₁ : HasParity (N.lines ε hε r.term s.term) e₁)
    (he₂ : HasParity (N.lines ε hε s.term t.term) e₂) (a' : ℝ) :
    Multiplies atTop (N.cuts ε' hε' a') ((-1) ^ (e₁ * e₂).val * χ) (N.lines ε hε r.term t.term) σ₀
      (N.lines ε hε s.term t.term) σ₂ (N.lines ε hε r.term s.term) σ₁ := by
  subst h'
  have hG := isGlueing_lines hN.hasRegularLines ε hε a' r s t
  exact (hG.multiplies_swap h₀ he₁ he₂ (multiplies_cuts hN hε h₀ h₁ h₂ h a')).of_areMoved
    hG.isExhausting.swap (MetricFrame.areMoved_linePieces_neg _ _ hε hε' a')
      (areKept_lines hε hG.whole h₀) (areKept_lines hε hG.second h₂) (areKept_lines hε hG.first h₁)

end Cuts

variable {h : (-1 : ℝ) * -1 = 1} {ρ : N.Label → N.Label →
    BorderFunction N.spinc.pairs.jets (Lp PairSpace 2 N.metric.cylinder.volume)}
  (hρ : IsNormalLine atTop (fun a : Ioi (0 : ℝ) => N.cuts (-1) h a)
    (fun s t : N.Label => N.lines (-1) h s.term t.term) N.jetTurns N.lpTurns (range .inr)
    (fun _ _ => complexSigns N.jetsI N.lpI) ρ) {ε : ℝ} (hε : ε * ε = 1)
include hρ

/-- The signs at an end of either sign are an orientation. -/
theorem orients_endSigns (s t : N.Label) :
    Orients (N.lines ε hε s.term t.term) (endSigns ε ρ s t) :=
  orients_endSigns_of_neg (𝒟 := fun ε hε (s t : N.Label) => N.lines ε hε s.term t.term) hε
    (fun h h' _ _ => lines_of_neg h' h rfl _ _) (fun _ => hρ.orients) s t

/-- **Gauge transformations of the slice keep the signs** at an end of either sign. -/
theorem isMultiple_endSigns (g : N.turns) (s t : N.Label) :
    IsMultiple 1 (N.lines ε hε s.term t.term) (endSigns ε ρ s t)
      ((endSigns ε ρ (g • s) (g • t)).carried (N.jetTurns g).symm (N.lpTurns g).symm) :=
  isMultiple_carried_endSigns_of_neg
    (𝒟 := fun ε hε (s t : N.Label) => N.lines ε hε s.term t.term) hε
    (fun h h' _ _ => lines_of_neg h' h rfl _ _) (fun _ => hρ.isKept g s t) fun _ => hρ.isKept g t s

variable (hN : N.IsRegular) {d : N.Label → ZMod 2}
  (hd : ∀ s t : N.Label, HasParity (N.lines (-1) h s.term t.term) (d s + d t))
include hN

/-- The signs multiply at ends of the sign `-1`, wherever the cylinder is cut. -/
private theorem multiplies_neg_one (a : ℝ) (r s t : N.Label) :
    Multiplies atTop (N.cuts (-1) h a) 1 (N.lines (-1) h r.term t.term) (ρ r t)
      (N.lines (-1) h r.term s.term) (ρ r s) (N.lines (-1) h s.term t.term) (ρ s t) :=
  multiplies_cuts hN h (hρ.orients r t) (hρ.orients r s) (hρ.orients s t)
    (hρ.multiplies r s t).exists.choose_spec a

include hd

/-- **The signs at an end of either sign multiply** wherever the cylinder is cut. -/
theorem multiplies_endSigns (a : ℝ) (r s t : N.Label) : Multiplies atTop (N.cuts ε hε a)
    (if ε = 1 then (-1) ^ ((d r + d s) * (d s + d t)).val else 1)
    (N.lines ε hε r.term t.term) (endSigns ε ρ r t) (N.lines ε hε r.term s.term) (endSigns ε ρ r s)
    (N.lines ε hε s.term t.term) (endSigns ε ρ s t) :=
  multiplies_endSigns_of_neg (𝒟 := fun ε hε (s t : N.Label) => N.lines ε hε s.term t.term)
    (P := fun ε hε => N.cuts ε hε a) hε (fun h h' _ _ => lines_of_neg h' h rfl _ _)
    (fun _ => multiplies_neg_one hρ hN a r s t) fun h h' => by
      have h1 : (-1 : ℤ) ^ ((d r + d s) * (d s + d t)).val =
          (-1) ^ ((d t + d s) * (d s + d r)).val * 1 := by
        rw [mul_one, mul_comm, add_comm (d r), add_comm (d t)]
      rw [h1]
      exact multiplies_cuts_neg hN h (hρ.orients t r) (hρ.orients t s) (hρ.orients s r)
        (multiplies_neg_one hρ hN a t s r) h' (neg_neg 1).symm (hd t s) (hd s r) a

end FurtherProofs.MonopoleKnot.SliceDatum
