/-
Cylinders over manifolds which consist of framed slices.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Extend
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Wedge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OrientedCylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Trivial
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trace.Basic

/-!
# Cylinders over divided manifolds

A closed oriented three-manifold consists of framed slices.  The cylinder over it consists of the
cylinders over the slices.  With their metrics it is a bordism.

## Main results

* `FurtherProofs.MonopoleKnot.IsDivision.exists_isPositive`: the cylinder over a slice is a part.
* `FurtherProofs.MonopoleKnot.IsDivision.exists_isCylinder`: the cylinder as a bordism.
-/

open scoped ContDiff Quaternion
open Set Manifold Function
open Manifold3 (realLine)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The lines of a cylinder are connected. -/
theorem mem_connectedComponent_line {Y : Type*} [TopologicalSpace Y] (x : ℝ × Y) (s : ℝ) :
    (s, x.2) ∈ connectedComponent x :=
  (isPreconnected_univ.image (fun s : ℝ => (s, x.2)) (by fun_prop)).subset_connectedComponent
    ⟨x.1, trivial, rfl⟩ ⟨s, trivial, rfl⟩

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {m : ℕ} {N : Fin m → FramedSlice}
  {a : ∀ i, (N i).Slice → Y}

/-- The cylinders over the slices are parts of the cylinder over the manifold. -/
theorem IsDivision.exists_isPositive (ha : IsDivision o a) (i : Fin m) :
    ∃ e : OpenPartialHomeomorph (ℝ × (N i).Slice) (ℝ × Y), e.source = univ ∧
      e.target = univ ×ˢ range (a i) ∧ (∀ p, e p = (p.1, a i p.2)) ∧
      ∀ T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y) 4, T.IsOriented (realLine.prod o) →
        (N i).metric.cylinder.IsPositive T e := by
  obtain ⟨o', ho', hp⟩ := ha.exists_isOriented i
  have hinj : Injective (a i) := fun y y' h =>
    sigma_mk_injective (β := fun i => (N i).Slice)
      (ha.bijective.injective (a₁ := ⟨i, y⟩) (a₂ := ⟨i, y'⟩) h)
  have hl := ha.isLocalDiffeomorph i
  obtain ⟨e, h1, h2, h3, h4, h5⟩ := exists_openPartialHomeomorph_of_injOn
    (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) (J := 𝓘(ℝ, ℝ).prod (𝓡 3)) (n := ∞) (f := Prod.map (id : ℝ → ℝ) (a i))
    isOpen_univ (injective_id.prodMap hinj).injOn fun p _ =>
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph p.1).prodMap (hl p.2)
  refine ⟨e, h1, by rw [h2, image_univ, range_prodMap, range_id], fun p => congrFun h3 p,
    fun T hT => ho'.cylinder.isPositive hT h4 h5 fun p _ => ?_⟩
  rw [h3]
  exact (Orientation.Preserves.id _).prodMap hp mdifferentiable_id
    (hl.contMDiff.mdifferentiable (by simp)) p

/-- The time on the two ends of a line. -/
private theorem exists_lineTime {b : ℝ} (hb : 0 < b) : ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧
    (∀ t, 0 < τ t ↔ b < |t|) ∧ ∀ t, b < |t| → τ t = |t| - b := by
  let s (t : ℝ) : ℝ := 2 * Real.smoothTransition ((t / b + 1) / 2) - 1
  have hs : ContDiff ℝ ∞ s := (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (((contDiff_id.div_const b).add contDiff_const).div_const 2))).sub contDiff_const
  have h1 (t : ℝ) (ht : b < |t|) : t * s t = |t| := by
    rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg h] at ht ⊢
      have := (one_lt_div hb).2 ht
      simp only [s]
      rw [Real.smoothTransition.one_of_one_le (by linarith)]
      ring
    · rw [abs_of_neg h] at ht ⊢
      have := (one_lt_div hb).2 ht
      rw [neg_div] at this
      simp only [s]
      rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
      ring
  refine ⟨fun t => t * s t - b, (contDiff_id.mul hs).sub contDiff_const, fun t => ?_, fun t ht =>
    congrArg (· - b) (h1 t ht)⟩
  refine ⟨fun h => not_le.1 fun ht => ?_, fun h => by linarith [h1 t h]⟩
  have h2 : |s t| ≤ 1 := abs_le.2
    ⟨by linarith [Real.smoothTransition.nonneg ((t / b + 1) / 2)],
      by linarith [Real.smoothTransition.le_one ((t / b + 1) / 2)]⟩
  have := (le_abs_self _).trans_eq (abs_mul t (s t))
  nlinarith [abs_nonneg t]

/-- **The cylinder over the slices**, with the product metric. -/
theorem IsDivision.exists_isCylinder [CompactSpace Y] [T2Space Y] (ha : IsDivision o a)
    {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y) 4} (hT : T.IsOriented (realLine.prod o)) {b : ℝ}
    (hb : 0 < b) : ∃ (X : Bordism N N) (c : _) (f : _), X.IsCylinder c ∧ X.IsEmbedded T univ
      (fun i p => (p.1 - b, a i p.2)) (fun i p => (p.1 + b, a i p.2)) f := by
  choose e hs ht he hp using ha.exists_isPositive
  have hd : Pairwise (onFun Disjoint fun i => (e i).target) := fun i j hij => by
    refine disjoint_left.2 fun x hx hx' => hij ?_
    obtain ⟨y, hy⟩ := ((ht i).le hx).2
    obtain ⟨y', hy'⟩ := ((ht j).le hx').2
    exact (Sigma.mk.inj (ha.bijective.injective (a₁ := ⟨i, y⟩) (a₂ := ⟨j, y'⟩)
      (hy.trans hy'.symm))).1
  have hU : ⋃ i, (e i).target = univ := eq_univ_of_forall fun x => by
    obtain ⟨⟨i, y⟩, hy⟩ := ha.bijective.surjective x.2
    exact mem_iUnion.2 ⟨i, (ht i).ge ⟨trivial, y, hy⟩⟩
  obtain ⟨T₁, hT₁, hid⟩ : ∃ T₁ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y) 4,
      T₁.IsPositive T (.refl _) ∧ ∀ i, (N i).metric.cylinder.IsIdentification T₁ (e i) := by
    obtain ⟨T₁, F₁, hF₁, hid⟩ := QuaternionBundle.exists_forall_isIdentification
      (F := .trivial T) (F' := fun i => .trivial (N i).metric.cylinder)
      (fun i => ⟨hp i T hT, fun _ _ _ _ _ _ =>
        contMDiffAt_const (c := ContinuousLinearMap.id ℝ ℍ[ℝ])⟩) hd
      (C := fun i => (e i).target) (fun i => by
        rw [ht i]
        exact isClosed_univ.prod
          (isCompact_range (ha.isLocalDiffeomorph i).contMDiff.continuous).isClosed)
      fun i => subset_rfl
    refine ⟨T₁, hF₁.isPositive.symm, fun i => ?_⟩
    obtain ⟨s, h1, h2, h3⟩ := hid i
    have h4 : (e i).restrOpen s h1 = e i := OpenPartialHomeomorph.ext _ _ (fun _ => rfl)
      (fun _ => rfl) (inter_eq_left.2 fun p hp => by
        have h5 := (h2 ((e i).map_source hp)).2
        rwa [mem_preimage, (e i).left_inv hp] at h5)
    exact h4 ▸ h3.toIsIdentification
  obtain ⟨τ, hτ, h0, h1⟩ := exists_lineTime hb
  let E (i : Fin m) (ε : ℝ) : OpenPartialHomeomorph (ℝ × (N i).Slice) (ℝ × Y) :=
    ((translate (N i).Slice (ε * b)).trans (e i)).restrOpen {p | 0 < ε * p.1}
      (isOpen_lt continuous_const (continuous_const.mul continuous_fst))
  have hE (i : Fin m) (ε : ℝ) (p : ℝ × (N i).Slice) : p ∈ (E i ε).source ↔ 0 < ε * p.1 :=
    and_iff_right ⟨trivial, (hs i).ge trivial⟩
  have hE' (i : Fin m) (ε : ℝ) (p : ℝ × (N i).Slice) : E i ε p = (p.1 + ε * b, a i p.2) :=
    he i _
  have hEi (i : Fin m) (ε : ℝ) : (N i).metric.cylinder.IsIdentification T₁ (E i ε) :=
    (((((N i).metric.isIdentification_translate (ε * b)).trivial (V := ℝ)).trans
      (hid i).trivial).restrOpen _).toIsIdentification
  have hε1 {ε : ℝ} (h : |ε| = 1) : ε * ε = 1 := by rw [← abs_mul_abs_self, h, one_mul]
  have hEτ (i : Fin m) (ε : ℝ) (hε : |ε| = 1) (p : ℝ × (N i).Slice) (hp : 0 < ε * p.1) :
      τ (E i ε p).1 = ε * p.1 := by
    have h2 : |p.1 + ε * b| = ε * p.1 + b := by
      rw [← one_mul |_|, ← hε, ← abs_mul, mul_add, ← mul_assoc, hε1 hε, one_mul,
        abs_of_pos (by linarith)]
    rw [hE', h1 _ (by linarith), h2, add_sub_cancel_right]
  have hEt (i : Fin m) (ε : ℝ) (hε : |ε| = 1) (x : ℝ × Y) :
      x ∈ (E i ε).target ↔ b < ε * x.1 ∧ x.2 ∈ range (a i) := by
    rw [← (E i ε).image_source_eq_target]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have h2 := (hE i ε p).1 hp
      rw [hE', mul_add, ← mul_assoc, hε1 hε, one_mul]
      exact ⟨by linarith, p.2, rfl⟩
    · rintro ⟨h2, y, hy⟩
      refine ⟨(x.1 - ε * b, y), (hE i ε _).2 ?_, (hE' i ε _).trans
        (Prod.ext (sub_add_cancel _ _) hy)⟩
      rw [mul_sub, ← mul_assoc, hε1 hε, one_mul]
      linarith
  have hEd (i j : Fin m) (ε δ : ℝ) (hε : |ε| = 1) (hδ : |δ| = 1) (h : i ≠ j ∨ ε ≠ δ) :
      Disjoint (E i ε).target (E j δ).target := disjoint_left.2 fun x hx hx' => by
    obtain ⟨h2, y, hy⟩ := (hEt i ε hε x).1 hx
    obtain ⟨h3, y', hy'⟩ := (hEt j δ hδ x).1 hx'
    rcases h with h | h
    · exact h (Sigma.mk.inj (ha.bijective.injective (a₁ := ⟨i, y⟩) (a₂ := ⟨j, y'⟩)
        (hy.trans hy'.symm))).1
    · rcases abs_eq_abs.1 (hε.trans hδ.symm) with rfl | rfl
      · exact h rfl
      · linarith
  let X : Bordism N N :=
    { Space := ℝ × Y
      frame := T₁
      incoming i := ⟨E i (-1), hE i (-1), hEi i (-1)⟩
      outgoing i := ⟨E i 1, hE i 1, hEi i 1⟩
      time p := τ p.1
      isEndSystem :=
        { contMDiff := hτ.contMDiff.comp contMDiff_fst
          isCompact_le := fun R => by
            refine (isCompact_Icc (a := -(|R| + b)).prod isCompact_univ).of_isClosed_subset
              (isClosed_le (hτ.continuous.comp continuous_fst) continuous_const) fun x hx =>
                ⟨abs_le.1 (not_lt.1 fun h => ?_), trivial⟩
            have h2 := h1 x.1 (by linarith [abs_nonneg R])
            linarith [show τ x.1 ≤ R from hx, le_abs_self R]
          apply_map := by
            rintro (i | i) p hp
            · exact hEτ i (-1) (by norm_num) p ((hE i _ p).1 hp)
            · exact hEτ i 1 (by norm_num) p ((hE i _ p).1 hp)
          iUnion_target := by
            ext x
            obtain ⟨⟨i, y⟩, hy⟩ := ha.bijective.surjective x.2
            refine (mem_iUnion.trans ⟨?_, fun h => ?_⟩).trans (h0 x.1).symm
            · rintro ⟨j | j, hj⟩
              · exact (((hEt j (-1) (by norm_num) x).1 hj).1).trans_le (by
                  rw [neg_one_mul]
                  exact neg_le_abs _)
              · exact (((hEt j 1 (by norm_num) x).1 hj).1).trans_le (by
                  rw [one_mul]
                  exact le_abs_self _)
            · rcases lt_abs.1 h with h | h
              · exact ⟨.inr i, (hEt i 1 (by norm_num) x).2 ⟨by rwa [one_mul], y, hy⟩⟩
              · exact ⟨.inl i, (hEt i (-1) (by norm_num) x).2 ⟨by rwa [neg_one_mul], y, hy⟩⟩
          disjoint := by
            rintro (i | i) (j | j) hij
            · exact hEd _ _ _ _ (by norm_num) (by norm_num) (.inl fun h => hij (congrArg _ h))
            · exact hEd _ _ _ _ (by norm_num) (by norm_num) (.inr (by norm_num))
            · exact hEd _ _ _ _ (by norm_num) (by norm_num) (.inr (by norm_num))
            · exact hEd _ _ _ _ (by norm_num) (by norm_num) (.inl fun h => hij (congrArg _ h)) }
      exists_pos := fun x => ⟨(b + 1, x.2), mem_connectedComponent_line x _,
        (h0 _).2 ((lt_add_one b).trans_le (le_abs_self _))⟩ }
  refine ⟨X, e, .refl _, ⟨hs, hid, hd, hU, b, fun i p => ⟨fun h => ?_, fun h => ?_⟩⟩,
    hT₁, rfl, rfl, fun i p h => ?_, fun i p h => ?_⟩
  · exact (hE' i (-1) p).trans ((congrArg (·, a i p.2) (by ring)).trans (he i (p.1 - b, p.2)).symm)
  · exact (hE' i 1 p).trans ((congrArg (·, a i p.2) (by ring)).trans (he i (p.1 + b, p.2)).symm)
  · exact (hE' i (-1) p).trans (congrArg (·, a i p.2) (by ring))
  · exact (hE' i 1 p).trans (congrArg (·, a i p.2) (by ring))

end FurtherProofs.MonopoleKnot
