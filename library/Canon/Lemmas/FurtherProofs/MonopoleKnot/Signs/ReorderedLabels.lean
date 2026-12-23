/-
Coherent signs in normal form over a manifold whose ends are put in another order.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.UnionDegrees
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.NormalSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ReorderedSigns

/-!
# Coherent signs in normal form and the order of the ends

Signs in normal form for the linearised monopole equations over a four-manifold depend on the labels
of the limits at its ends.  They stay coherent if the ends and the labels are put in another order.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.AreCoherent.exists_reorder`: ends in another order.
-/

open scoped Manifold ContDiff
open Function Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

namespace SpincBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {κ κ' : Type*} [Fintype κ] [DecidableEq κ]
  [Fintype κ'] [DecidableEq κ'] {N : κ → SliceDatum} {ε : κ → ℝ} {N' : κ' → SliceDatum}
  {ε' : κ' → ℝ} {W : S.Ends N ε} {W' : S.Ends N' ε'} {f : κ' → κ}

/-- **Coherent signs for an order of the ends**, if the ends are put in another order. -/
theorem AreCoherent.exists_reorder {r : κ → ℕ} {p : ∀ k, (N k).CriticalClass → ZMod 2}
    {s : ∀ k, (N k).NormalSigns} {a : (∀ k, (N k).Label) → ZMod 2} {σ}
    (h : W.AreCoherent (endSign ε r (fun k t => t.degree (p k)) a)
      (fun k => endSigns (ε k) (s k).line) σ) (hf : f.Bijective)
    (hW : ∀ k, W'.toEnd k = W.toEnd (f k)) (ht : W'.time = W.time)
    {p' : ∀ k, (N' k).CriticalClass → ZMod 2} {s' : ∀ k, (N' k).NormalSigns}
    (hp : ∀ k, HEq (p' k) (p (f k))) (hs : ∀ k, HEq (s' k) (s (f k))) :
    ∃ g : (∀ k, (N' k).Label) → ∀ k, (N k).Label,
      (∀ x y, (∀ k, HEq (x k) (y (f k))) → g x = y) ∧
      (∀ x, W'.operators x = W.operators (g x)) ∧
      W'.AreCoherent (endSign ε' (fun k => r (f k)) (fun k t => t.degree (p' k)) fun x => a (g x))
        (fun k => endSigns (ε' k) (s' k).line) fun x => σ (g x) := by
  obtain rfl : N' = fun k => N (f k) := funext fun k => congrArg (fun e : S.End => e.datum) (hW k)
  obtain rfl : p' = fun k => p (f k) := funext fun k => eq_of_heq (hp k)
  obtain rfl : s' = fun k => s (f k) := funext fun k => eq_of_heq (hs k)
  have h1 (k) : ε' k = ε (f k) := congrArg (fun e : S.End => e.sign) (hW k)
  let e := (Equiv.ofBijective f hf).piCongrLeft fun k => (N k).Label
  have he (x) (k) : e x (f k) = x k :=
    (Equiv.ofBijective f hf).piCongrLeft_apply_apply (fun k => (N k).Label) x k
  have h2 (x y) (h : ∀ k, HEq (x k) (y (f k))) : e x = y :=
    funext (hf.surjective.forall.2 fun k => (he x k).trans (eq_of_heq (h k)))
  refine ⟨e, h2, fun x => operators_reorder hf hW ht fun k => heq_of_eq (he x k).symm,
    h.reorder hf hW ht (fun x y k s t hx hs => ?_) (fun k s t s' t' hs ht => ?_)
      fun x y hx => congrArg σ (h2 x y hx)⟩
  · exact endSign_reorder hf h1 (fun _ => rfl) (fun _ _ _ h => eq_of_heq h ▸ rfl) hx
      (congrArg a (h2 x y hx)) k hs
  · obtain rfl := eq_of_heq hs
    obtain rfl := eq_of_heq ht
    exact heq_of_eq (by rw [h1])

end SpincBundle.Ends

end FurtherProofs.MonopoleKnot
