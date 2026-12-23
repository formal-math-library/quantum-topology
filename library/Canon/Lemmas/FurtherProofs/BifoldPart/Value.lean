/-
Cylinder functions are computed in an open part of the bifold.
-/
import Canon.Lemmas.GaugeAnalysis.WebValue
import Canon.Lemmas.FurtherProofs.BifoldPart.Datum
import Canon.Lemmas.FurtherProofs.BifoldPart.Lift

/-!
# Cylinder functions in an open part

The holonomies of a bifold connection around loops in an open part without singular points are those
of its restriction.  So a cylinder function of a marked connection is one of the restriction to an
open part which contains its solid tori.

## Main results

* `FurtherProofs.BifoldPart.isHolonomy_oneForm`, `FurtherProofs.BifoldPart.isSpinHolonomy_oneForm`
* `FurtherProofs.BifoldPart.eval_datum`: the cylinder functions agree.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb TopologicalSpace MeasureTheory

noncomputable section

namespace FurtherProofs.BifoldPart

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas n I M S} {O : Opens M}
  (hO : Disjoint (O : Set M) S) {P : BifoldBundle A} {B : FrameOneForm A} {c : ℝ → O}

/-- **Holonomies of the restriction** of a connection. -/
theorem isHolonomy_oneForm {p : Piece A O} {x : Coord n} {v : End3}
    (h : IsHolonomy P B (fun t => c t) p.index x v) :
    IsHolonomy (bundle hO P) (oneForm A O hO B) c p x v := by
  obtain ⟨u, h1, h2, h3, h4⟩ := h
  have h0 {q : Piece A O} {y : Coord n} {t : ℝ} (hy : y ∈ q.domain) (h : q.chart y = c t) :
      A.chart q.index y = c t := by rw [← q.coe_chart hy, h]
  refine ⟨fun t (q : Piece A O) => u t q.index, h1, h2, fun t ht q r y z hy hz hqy hrz =>
    h3 t ht _ _ y z (q.isRegularPoint hy.1) (r.isRegularPoint hz.1) (h0 hy.1 hqy) (h0 hz.1 hrz),
    fun a b q γ ha hb hγ hc => ?_⟩
  obtain ⟨h5, h6⟩ := h4 a b q.index γ ha hb hγ fun t ht =>
    ⟨q.isRegularPoint (hc t ht).1.1, h0 (hc t ht).1.1 (hc t ht).2⟩
  refine ⟨h5, fun t ht => ?_⟩
  rw [oneForm_apply hO B (hc t (Ioo_subset_Icc_self ht)).1.1]
  exact h6 t ht

/-- **Holonomies in the restriction** of a lift. -/
theorem isSpinHolonomy_oneForm {R : Set M} {L : SpinLift P R} {R' : Set O}
    (hR : R' = Subtype.val ⁻¹' R) {p : Piece A O × Set (Coord n)} {x : Coord n} {v : ℍ[ℝ]}
    (h : IsSpinHolonomy L B (fun t => c t) (origin L p) x v) :
    IsSpinHolonomy (spinLift hO L hR) (oneForm A O hO B) c p x v := by
  obtain ⟨u, h1, h2, h3, h4⟩ := h
  have h0 {q : Piece A O × Set (Coord n)} (hq : q ∈ subpieces O L) {y : Coord n} {t : ℝ}
      (hy : y ∈ q.2) (h : q.1.chart y = c t) : A.chart q.1.index y = c t := by
    rw [← q.1.coe_chart (hq.2.1 hy), h]
  refine ⟨fun t q => u t (origin L q), h1, h2, fun t ht q hq r hr y hy z hz hqy hrz =>
    h3 t ht _ (origin_mem hq) _ (origin_mem hr) y (subset_origin hq hy) z (subset_origin hr hz)
      (h0 hq hy hqy) (h0 hr hz hrz), fun a b q γ hq ha hb hγ hc => ?_⟩
  obtain ⟨h5, h6⟩ := h4 a b (origin L q) γ (origin_mem hq) ha hb hγ fun t ht =>
    ⟨subset_origin hq (hc t ht).1, h0 hq (hc t ht).1 (hc t ht).2⟩
  refine ⟨h5, fun t ht => ?_⟩
  rw [oneForm_apply hO B (hq.2.1 (hc t (Ioo_subset_Icc_self ht)).1)]
  exact h6 t ht

include hO in
theorem marked_eq : (Subtype.val ⁻¹' U \ (∅ ∪ Subtype.val ⁻¹' w) : Set O) =
    Subtype.val ⁻¹' (U \ (S ∪ w)) := by
  ext x
  simp [disjoint_left.1 hO x.2]

variable [IsManifold I ∞ M] {D : CylinderDatum A U w} (χ : DiscBump D O)
  (L : SpinLift P (U \ (S ∪ w)))

/-- The values of a cylinder function. -/
theorem value_datum (hne : (O : Set M).Nonempty) (hB : P.IsConnection B)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 1) :
    (datum hO χ).value (spinLift hO L (marked_eq hO)) (oneForm A O hO B) y = D.value L B y := by
  set L' := spinLift hO L (marked_eq hO) with hL'
  obtain ⟨p, x, hx, hp, hc⟩ : ∃ (p : Piece A O × Set (Coord n)) (x : Coord n), x ∈ p.1.domain ∧
      ((∃ k, D.marked k = true) → p ∈ subpieces O L ∧ x ∈ p.2) ∧
        ∀ k, p.1.chart x = χ.loop k 0 y := by
    rcases Nat.eq_zero_or_pos D.l with hl | hl
    · have : IsEmpty (Fin D.l) := by rw [hl]; infer_instance
      obtain ⟨m, hm⟩ := hne
      obtain ⟨p, x, hx, -⟩ := (atlas A O hO).exists_chart ⟨m, hm⟩
      exact ⟨(p, ∅), x, hx, fun ⟨k, _⟩ => isEmptyElim k, fun k => isEmptyElim k⟩
    · obtain ⟨p, x, hx, hp, hc⟩ := GaugeAnalysis.exists_baseFrame (datum hO χ) L' hy ⟨0, hl⟩
      exact ⟨p, x, hx.1, hp, hc⟩
  have hc' (k : Fin D.l) : A.chart p.1.index x = D.q k 0 y := by
    rw [← p.1.coe_chart hx, hc k, χ.coe_loop k 0 hy]
  have hloop (k : Fin D.l) : (fun t => D.q k t y) = fun t => (χ.loop k t y : M) :=
    funext fun t => (χ.coe_loop k t hy).symm
  choose R hR using fun k => GaugeAnalysis.exists_isHolonomy D hB k hy (p.1.isRegularPoint hx) (hc' k)
  have hg : ∀ k, ∃ g, (D.marked k = true → IsSpinHolonomy L B (fun t => D.q k t y)
      (origin L p) x g) ∧ (D.marked k = false → g = 1) := fun k => by
    cases hm : D.marked k
    · exact ⟨1, fun h => absurd h (by simp), fun _ => rfl⟩
    · obtain ⟨h1, h2⟩ := hp ⟨k, hm⟩
      obtain ⟨g, hg⟩ := GaugeAnalysis.exists_isSpinHolonomy D L hB hm hy (origin_mem h1)
        (subset_origin h1 h2) (hc' k)
      exact ⟨g, fun _ => hg, fun h => absurd h (by simp)⟩
  choose g hg using hg
  rw [GaugeAnalysis.value_eq_of_isValue D L hB hy (v := D.h (g, R)) ⟨origin L p, x, g, R,
    p.1.isRegularPoint hx, fun h => ⟨origin_mem (hp h).1, subset_origin (hp h).1 (hp h).2⟩,
    fun k => ⟨hc' k, hR k, hg k⟩, rfl⟩]
  refine GaugeAnalysis.value_eq_of_isValue (datum hO χ) L' (isConnection_oneForm hO hB) hy
    ⟨p, x, g, R, ⟨hx, FlatModel.isFree_empty x⟩, hp, fun k => ⟨hc k, isHolonomy_oneForm hO
      ((congrArg (IsHolonomy P B · p.1.index x (R k)) (hloop k)).mp (hR k)),
        fun hk => isSpinHolonomy_oneForm hO _ ((congrArg (IsSpinHolonomy L B · (origin L p) x (g k))
          (hloop k)).mp ((hg k).1 hk)), (hg k).2⟩, rfl⟩

/-- **Cylinder functions** are computed in an open part which contains the solid tori. -/
theorem eval_datum (hne : (O : Set M).Nonempty) (hB : P.IsConnection B) :
    (datum hO χ).eval (spinLift hO L (marked_eq hO)) (oneForm A O hO B) = D.eval L B := by
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  by_cases hy : ‖y‖ ≤ 1
  · exact congrArg (· * D.μ y) (value_datum hO χ L hne hB hy)
  · obtain ⟨r, hr, h⟩ := D.support_μ
    have h1 : D.μ y = 0 := h y (hr.le.trans (not_le.1 hy).le)
    show _ * D.μ y = _ * D.μ y
    rw [h1, mul_zero, mul_zero]

end FurtherProofs.BifoldPart
