/-
Paths of pairs of a section and a one-form with bounds by a weight in the charts of a bifold.
-/
import Canon.InstantonFloer.Webs.FloerComplex
import Canon.Lemmas.GaugeAnalysis.WebElliptic.FormPairs
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.ExponentWeight

/-!
# Weighted paths of pairs

The paths of pairs of forms over a three-dimensional bifold which decay at both ends are those which
are bounded with all derivatives by an exponential weight.

## Main definition

* `FurtherProofs.InstantonKnot.Official.IsWeightedPair`: a path of pairs bounded by a weight.

## Main results

* `FurtherProofs.InstantonKnot.Official.isWeightedPair_weightExponent_iff`: the bounds.
* `FurtherProofs.InstantonKnot.Official.mem_cylinderSections_iff`: paths which decay.
-/

open scoped ContDiff
open Set InstantonWeb GaugeAnalysis
open FarTopology.InstantonClosed.Cylinder (weightExponent)

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {K : Set M} {A : BifoldAtlas 3 I M K}
  {P : BifoldBundle A} {u : ℝ → FramePair A}

/-- The components of a path of pairs in the charts are bounded by the weight. -/
def IsWeightedPair (w : ℝ → ℝ) (u : ℝ → FramePair A) : Prop :=
  ∀ i, IsWeightedOn w (A.domain i) (fun z : ℝ × Coord 3 => (u z.1).1 i z.2) ∧
    ∀ μ, IsWeightedOn w (A.domain i) fun z : ℝ × Coord 3 => (u z.1).2 i z.2 μ

/-- Bounds of all components by one constant. -/
theorem exists_bound_iff {S : Set ℝ} {e : ℝ → ℝ} (he : ∀ t, 0 ≤ e t) {i : A.Index}
    {C : Set (Coord 3)} {k : ℕ} :
    (∃ c : ℝ, ∀ t ∈ S, ∀ x ∈ C,
      ‖iteratedFDeriv ℝ k (fun p : ℝ × Coord 3 => (u p.1).1 i p.2) (t, x)‖ ≤ c * e t ∧
        ∀ μ, ‖iteratedFDeriv ℝ k (fun p : ℝ × Coord 3 => (u p.1).2 i p.2 μ) (t, x)‖ ≤ c * e t) ↔
      (∃ c, ∀ t ∈ S, ∀ x ∈ C,
        ‖iteratedFDeriv ℝ k (fun p : ℝ × Coord 3 => (u p.1).1 i p.2) (t, x)‖ ≤ c * e t) ∧
        ∀ μ, ∃ c, ∀ t ∈ S, ∀ x ∈ C,
          ‖iteratedFDeriv ℝ k (fun p : ℝ × Coord 3 => (u p.1).2 i p.2 μ) (t, x)‖ ≤ c * e t := by
  refine ⟨fun ⟨c, hc⟩ => ⟨⟨c, fun t ht x hx => (hc t ht x hx).1⟩, fun μ =>
    ⟨c, fun t ht x hx => (hc t ht x hx).2 μ⟩⟩, fun ⟨⟨c, hc⟩, h⟩ => ?_⟩
  choose d hd using h
  refine ⟨|c| + ∑ μ, |d μ|, fun t ht x hx => ⟨(hc t ht x hx).trans
    (mul_le_mul_of_nonneg_right ((le_abs_self c).trans (le_add_of_nonneg_right (by positivity)))
      (he t)), fun μ => (hd μ t ht x hx).trans (mul_le_mul_of_nonneg_right ?_ (he t))⟩⟩
  exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun μ => |d μ|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ μ)).trans (le_add_of_nonneg_left (abs_nonneg c)))

/-- The components of a path of pairs with exponential bounds towards both ends. -/
theorem isWeightedPair_weightExponent_iff {r s : ℝ} :
    IsWeightedPair (fun t => Real.exp (-weightExponent r s t)) u ↔
      (∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => (u p.1).1 i p.2) (univ ×ˢ A.domain i) ∧
        ∀ μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => (u p.1).2 i p.2 μ) (univ ×ˢ A.domain i)) ∧
      ∀ i (C : Set (Coord 3)), IsCompact C → C ⊆ A.domain i → ∀ k : ℕ,
        (∃ c : ℝ, ∀ t ∈ Iic (0 : ℝ), ∀ x ∈ C,
          ‖iteratedFDeriv ℝ k (fun p : ℝ × Coord 3 => (u p.1).1 i p.2) (t, x)‖ ≤
              c * Real.exp (r * |t|) ∧
            ∀ μ, ‖iteratedFDeriv ℝ k (fun p : ℝ × Coord 3 => (u p.1).2 i p.2 μ) (t, x)‖ ≤
              c * Real.exp (r * |t|)) ∧
        ∃ c : ℝ, ∀ t ∈ Ici (0 : ℝ), ∀ x ∈ C,
          ‖iteratedFDeriv ℝ k (fun p : ℝ × Coord 3 => (u p.1).1 i p.2) (t, x)‖ ≤
              c * Real.exp (-s * |t|) ∧
            ∀ μ, ‖iteratedFDeriv ℝ k (fun p : ℝ × Coord 3 => (u p.1).2 i p.2 μ) (t, x)‖ ≤
              c * Real.exp (-s * |t|) := by
  have h1 (i : A.Index) (C : Set (Coord 3)) (k : ℕ) := exists_bound_iff (u := u) (S := Iic 0)
    (e := fun t => Real.exp (r * |t|)) (fun t => (Real.exp_pos _).le) (i := i) (C := C) (k := k)
  have h2 (i : A.Index) (C : Set (Coord 3)) (k : ℕ) := exists_bound_iff (u := u) (S := Ici 0)
    (e := fun t => Real.exp (-s * |t|)) (fun t => (Real.exp_pos _).le) (i := i) (C := C) (k := k)
  simp only [h1, h2, IsWeightedPair, isWeightedOn_weightExponent_iff]
  constructor
  · exact fun h => ⟨fun i => ⟨(h i).1.1, fun μ => ((h i).2 μ).1⟩, fun i C hC hCU k =>
      ⟨⟨((h i).1.2 C hC hCU k).1, fun μ => (((h i).2 μ).2 C hC hCU k).1⟩,
        ((h i).1.2 C hC hCU k).2, fun μ => (((h i).2 μ).2 C hC hCU k).2⟩⟩
  · exact fun ⟨hs, h⟩ i => ⟨⟨(hs i).1, fun C hC hCU k => ⟨(h i C hC hCU k).1.1,
      (h i C hC hCU k).2.1⟩⟩, fun μ => ⟨(hs i).2 μ, fun C hC hCU k => ⟨(h i C hC hCU k).1.2 μ,
        (h i C hC hCU k).2.2 μ⟩⟩⟩

/-- **The sections which decay at both ends** in the charts. -/
theorem mem_cylinderSections_iff (hu : ∀ t, u t ∈ pairForms P) : u ∈ cylinderSections P ↔
    ∃ δ > 0, IsWeightedPair (fun t => Real.exp (-weightExponent (-δ) δ t)) u := by
  simp only [isWeightedPair_weightExponent_iff]
  constructor
  · rintro ⟨-, hs, ⟨δ, hδ, h⟩⟩
    refine ⟨δ, hδ, hs, fun i C hC hCU k => ?_⟩
    obtain ⟨c, hc⟩ := h i C hC hCU k
    exact ⟨⟨c, fun t _ x hx => hc t (mem_univ t) x hx⟩, c, fun t _ x hx => hc t (mem_univ t) x hx⟩
  · rintro ⟨δ, hδ, hs, h⟩
    refine ⟨hu, hs, ⟨δ, hδ, fun i C hC hCU k => ?_⟩⟩
    obtain ⟨⟨c, hc⟩, d, hd⟩ := h i C hC hCU k
    have h1 (t : ℝ) := mul_le_mul_of_nonneg_right ((le_abs_self c).trans (le_max_left |c| |d|))
      (Real.exp_pos (-δ * |t|)).le
    have h2 (t : ℝ) := mul_le_mul_of_nonneg_right ((le_abs_self d).trans (le_max_right |c| |d|))
      (Real.exp_pos (-δ * |t|)).le
    refine ⟨max |c| |d|, fun t _ x hx => ?_⟩
    rcases le_total t 0 with ht | ht
    · exact ⟨(hc t ht x hx).1.trans (h1 t), fun μ => ((hc t ht x hx).2 μ).trans (h1 t)⟩
    · exact ⟨(hd t ht x hx).1.trans (h2 t), fun μ => ((hd t ht x hx).2 μ).trans (h2 t)⟩

end FurtherProofs.InstantonKnot.Official
