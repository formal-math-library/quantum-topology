/-
Rows of balls of a lasagna diagram that touch a concentric sphere in caps beside one another.
-/
import Canon.Lemmas.FurtherTheory.TreeChart.Proofs.CutRow
import Canon.Lemmas.FurtherTheory.TreeChart.Proofs.EmptyRow
import Canon.Lemmas.FurtherTheory.TreeChart.Proofs.PairOfBalls
import Canon.Lemmas.FurtherTheory.TreeChart.RowUnion

/-!
# The product of foam homology from a row of balls

A radial row of balls, from left to right, multiplies classes by putting their foams side by side:
all but the last ball are put into one ball, and what is left is a row of two.

## Main results

* `FurtherTheory.TreeChart.eval_row`: **the value of a radial row of balls.**
-/

open Set Function Filter Metric Knot GlFoam FoamCat Lasagna
open scoped ContDiff Topology Manifold DirectSum

noncomputable section

namespace FurtherTheory.TreeChart

variable {N : ℕ} {k : Type} [CommRing k] {A : Theory.{0} k N}
  {e : ∀ (X : DrawnLink) (K : SphereLink), IsVerticalLink K X.link →
    ∀ p : ℤ × ℤ, A.space K p ≃ₗ[k] KhR.part N k X.diagram (framedDegree N X p)}

/-- **The value of a radial row of balls**, from left to right: it multiplies classes by putting
their foams side by side. -/
theorem eval_row (hA : IsReading A e) {n : ℕ} {L : Fin n → SphereLink} {T : SphereLink}
    {D : Lasagna.Diagram L T} {K : Fin n → Set Space} {s : ℝ} (h : IsRadialRow D K fun _ => s)
    (hK : ∀ i j, i < j → ∀ x ∈ K i, ∀ y ∈ K j, x 0 < y 0) {X : Fin n → DrawnLink}
    {Y : Fin (n + 1) → DrawnLink} (hX : ∀ i, IsVerticalLink (L i) (X i).link)
    (hT : IsVerticalLink T (Y (Fin.last n)).link) (hY : IsRow X Y) (d : Fin n → ℤ × ℤ)
    (v : ∀ i, A.space (L i) (d i)) {y : ∀ j, KhR N k (Y j).diagram}
    (hy : IsRowProduct N k (fun i => (e (X i) (L i) (hX i) (d i) (v i)).1) y) :
    (e (Y (Fin.last n)) T hT _ (A.evaluate D d v)).1 = y (Fin.last n) := by
  induction n generalizing T s with
  | zero =>
    refine eval_of_isEmptyClass hA hY.1 hT D ?_ d v hy.1
    rw [h.carrier]
    exact eq_empty_of_forall_notMem fun x ⟨i, _⟩ => i.elim0
  | succ n ih =>
    obtain ⟨M, hM⟩ := exists_isVerticalLink (Y (Fin.last n).castSucc)
    obtain ⟨ht, hf⟩ := tangents_framing_of_isRow (isRow_castSucc hY) (fun i => hX i.castSucc) hM
    obtain ⟨D₁, s₁, D₂, K₂, s₂, c, h₁, h₂, hc, hc', hv⟩ := exists_cutRow A h hK ht hf
    have hi := ih h₁ (fun i j hij => hK _ _ hij) (fun i => hX i.castSucc) hM (isRow_castSucc hY)
      (fun i => d i.castSucc) (fun i => v i.castSucc) (y := fun j => y j.castSucc)
      ⟨hy.1, fun i => hy.2 i.castSucc⟩
    rw [← coe_eq_of_of_eq hT (hv d v (fun b => bif b then d (Fin.last n) else _)
      (fun b => match b with
        | false => A.evaluate D₁ _ fun i => v i.castSucc
        | true => v (Fin.last n)) rfl rfl)]
    refine eval_pair hA h₂ hc hc' hM (hX (Fin.last n)) hT (isPair_of_isRow hY (Fin.last n)) _ _ ?_
    exact hi ▸ hy.2 (Fin.last n)

end FurtherTheory.TreeChart

end
