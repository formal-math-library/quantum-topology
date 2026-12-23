/-
Holonomy perturbations over some charts of a bifold atlas.
-/
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.JointMetric
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.MarkedConnections
import Canon.Lemmas.GaugeAnalysis.MarkedExamples.Compatible
import Canon.Lemmas.GaugeAnalysis.WebValueGauge
import Canon.Lemmas.Supplements.InstantonWeb.GoodOver

/-!
# Cylinder functions and the charts of an atlas

The holonomies of a marked connection may be read in some charts which cover.  So a cylinder
function has the same value at a marked connection and at its restriction to these charts.  The
restriction of a lift is given up to isomorphism.

## Main results

* `InstantonWeb.CylinderDatum.eval_part`: cylinder functions.
* `InstantonWeb.Perturbation.eval_part`: perturbations.
-/

open scoped Manifold ContDiff Quaternion
open Set GaugeAnalysis MeasureTheory

noncomputable section

namespace InstantonWeb

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas n I M S} {ι : Type} {κ : ι → A.Index}
  {hκ : A.Covers κ} (hi : κ.Injective) {Q : BifoldBundle A} {B : FrameOneForm A}

/-- Holonomies in the frame of a chart `κ j` may be read in these charts. -/
theorem IsHolonomy.part {c : ℝ → M} {j : ι} {x : Coord n} {v : End3}
    (h : IsHolonomy Q B c (κ j) x v) : IsHolonomy (Q.part hκ) (B ∘ κ) c j x v := by
  obtain ⟨u, h0, h1, h2, h3⟩ := h
  exact ⟨fun t k => u t (κ k), h0, h1, fun t ht k l => h2 t ht (κ k) (κ l),
    fun a b k => h3 a b (κ k)⟩

/-- Holonomies in a lift over the charts `κ j` may be read in these charts. -/
theorem IsSpinHolonomy.part {R : Set M} {L : SpinLift (Q.part hκ) R} {c : ℝ → M}
    {p : ι × Set (Coord n)} {x : Coord n} {v : ℍ[ℝ]}
    (h : IsSpinHolonomy (L.ofPart hi) B c (Prod.map κ id p) x v) :
    IsSpinHolonomy L (B ∘ κ) c p x v := by
  obtain ⟨u, h0, h1, h2, h3⟩ := h
  refine ⟨fun t q => u t (Prod.map κ id q), h0, h1, fun t ht q hq o ho => ?_,
    fun a b q γ hq => h3 a b _ γ (mem_image_of_mem _ hq)⟩
  have h := h2 t ht _ (mem_image_of_mem _ hq) _ (mem_image_of_mem _ ho)
  simp only [SpinLift.ofPart_lift] at h
  exact h

variable [IsManifold I ∞ M] (hB : Q.IsConnection B)

include hB in
/-- The value of a cylinder datum at a point of the disc may be read in some charts. -/
theorem CylinderDatum.value_ofPart (D : CylinderDatum A U w)
    (L : SpinLift (Q.part hκ) (U \ (S ∪ w))) {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 1) :
    (D.onAtlas (A.part hκ)).value L (B ∘ κ) y = D.value (L.ofPart hi) B y := by
  by_cases hne : 0 < D.l ∨ ∃ j x, A.IsRegularPoint (κ j) x
  · obtain ⟨p, x, hx, hp, hc⟩ : ∃ (p : ι × Set (Coord n)) (x : Coord n),
        A.IsRegularPoint (κ p.1) x ∧ ((∃ k, D.marked k = true) → p ∈ L.pieces ∧ x ∈ p.2) ∧
          ∀ k, A.chart (κ p.1) x = D.q k 0 y := by
      by_cases hl : 0 < D.l
      · exact exists_baseFrame (D.onAtlas (A.part hκ)) L hy ⟨0, hl⟩
      · obtain ⟨j, x, hx⟩ := hne.resolve_left hl
        exact ⟨(j, ∅), x, hx, fun ⟨k, _⟩ => absurd k.pos hl, fun k => absurd k.pos hl⟩
    choose R hR using fun k => exists_isHolonomy D hB k hy hx (hc k)
    have hg : ∀ k, ∃ g, (D.marked k = true →
        IsSpinHolonomy (L.ofPart hi) B (fun t => D.q k t y) (Prod.map κ id p) x g) ∧
          (D.marked k = false → g = 1) := fun k => by
      cases hm : D.marked k
      · exact ⟨1, fun h => absurd h (by simp), fun _ => rfl⟩
      · obtain ⟨g, hg⟩ := exists_isSpinHolonomy D (L.ofPart hi) hB hm hy
          (mem_image_of_mem _ (hp ⟨k, hm⟩).1) (hp ⟨k, hm⟩).2 (hc k)
        exact ⟨g, fun _ => hg, fun h => absurd h (by simp)⟩
    choose g hg using hg
    rw [value_eq_of_isValue D (L.ofPart hi) hB hy ⟨Prod.map κ id p, x, g, R, hx,
        fun hm => ⟨mem_image_of_mem _ (hp hm).1, (hp hm).2⟩, fun k => ⟨hc k, hR k, hg k⟩, rfl⟩,
      value_eq_of_isValue (D.onAtlas (A.part hκ)) L (hB.part hκ) hy ⟨p, x, g, R, hx, hp,
        fun k => ⟨hc k, (hR k).part, fun hm => ((hg k).1 hm).part hi, (hg k).2⟩, rfl⟩]
    rfl
  · rw [CylinderDatum.value, CylinderDatum.value, dif_neg, dif_neg]
    · rintro ⟨v, ⟨p, x, g, R, hx, -⟩, -⟩
      exact hne (.inr ⟨_, _, hκ.isRegularPoint hx⟩)
    · rintro ⟨v, ⟨p, x, g, R, hx, -⟩, -⟩
      exact hne (.inr ⟨_, _, hx⟩)

variable {hi} {L : SpinLift Q (U \ (S ∪ w))} {L' : SpinLift (Q.part hκ) (U \ (S ∪ w))}
  (hL : (L'.ofPart hi).IsCompatible L (U \ (S ∪ w)) fun _ _ => 1)

include hB hL in
/-- **A cylinder function has the same value at the restriction** of a marked connection. -/
theorem CylinderDatum.eval_part (D : CylinderDatum A U w) :
    (D.onAtlas (A.part hκ)).eval L' (B ∘ κ) = D.eval L B := by
  rw [← eval_eq_of_isBundleIso (BifoldConnection.isBundleIso_refl Q)
    (BifoldConnection.carries_refl B) hB hB (MarkedExamples.isOpen_range L) hL
    fun k hk t y hy => marked_mem D hk hy t]
  obtain ⟨r, hr, hμ⟩ := D.support_μ
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  by_cases hy : ‖y‖ ≤ 1
  · exact congrArg (· * D.μ y) (D.value_ofPart hi hB L' hy)
  · have h0 : D.μ y = 0 := hμ y (hr.le.trans (not_le.1 hy).le)
    show _ * D.μ y = _ * D.μ y
    rw [h0, mul_zero, mul_zero]

include hB hL in
/-- **A perturbation has the same value at the restriction** of a marked connection. -/
theorem Perturbation.eval_part (π : Perturbation A U w) :
    (π.onAtlas (A.part hκ)).eval L' (B ∘ κ) = π.eval L B :=
  congrArg List.sum (List.map_map.trans (List.map_congr_left fun t _ =>
    congrArg (t.1 * ·) (t.2.eval_part hB hL)))

end InstantonWeb
