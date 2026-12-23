/-
Connections over bifolds which are constant in time on the ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ExistsBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PieceForms
import Canon.Lemmas.FurtherProofs.Orbifold.Partition
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.Series

/-!
# Connections which are constant on the ends

Let a bundle over a bifold of dimension four have a connection.  Then it also has one which on the
ends is that of the slices at all times.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.exists_isConnection`: the difference of the
  connections along a map of bundles, cut off.
* `FurtherProofs.Orbifold.Official.BifoldEnds.exists_isConstantAfter`
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb
open FurtherProofs.InstantonKnot (consForm formMap formMap_formMap formMap_one_id)
open FurtherProofs.InstantonKnot.Official (quaternionTurn_mul)

noncomputable section

namespace FurtherProofs.Orbifold

section

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph X' X} {U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {B : X' → Matrix (Fin n) (Fin n) ℝ}
  {b : X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]} [I.Boundaryless] [I'.Boundaryless]

/-- The difference of the connections along a map of bundles, cut off. -/
theorem QuaternionBundle.IsBundleMap.exists_isConnection (h : F'.IsBundleMap F j U B b)
    (hj : T'.IsPositive T j) {ψ : X → ℝ} (hψ : IsSmoothFunction I ψ) (h0 : tsupport ψ ⊆ j.target) :
    ∃ a, F.IsConnection a ∧ (∀ y, ψ y = 0 → a y = 0) ∧
      ∀ x ∈ j.source, ψ (j x) = 1 → formMap (B x) (U x).symm (a (j x)) = -b x := by
  have h2 := h.symm hj
  refine ⟨fun y => ψ y • -formMap (B (j.symm y))⁻¹ (U (j.symm y) : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (b (j.symm y)),
    ⟨MetricBundle.isSmooth_iff.2 fun y => ?_, fun y i => ?_⟩, fun y hy => ?_, fun x hx hx1 => ?_⟩
  · by_cases hy : y ∈ tsupport ψ
    · exact (h2.isSmoothAt_shift (h0 hy)).smul (hψ.isSmoothFunctionAt y)
    · refine (MetricBundle.isSmooth_zero.isSmoothAt y).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
      simp [hz]
  · have := h2.re_eq_zero y i
    rw [PiLp.smul_apply, Quaternion.re_smul, this, smul_zero]
  · beta_reduce
    rw [hy, zero_smul]
  · beta_reduce
    have h3 : ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∘L (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) = .id ℝ _ := by
      ext1 q
      exact (U x).symm_apply_apply q
    rw [hx1, one_smul, j.left_inv hx, map_neg, formMap_formMap,
      Matrix.mul_nonsing_inv _ (h.det_pos hj hx).ne'.isUnit, h3, formMap_one_id]
    rfl

end

namespace Official

section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} [LindelofSpace M] [T2Space M] {A : BifoldAtlas n I M S}
  {P : BifoldBundle A}

/-- A section which vanishes at the regular points is zero. -/
theorem eq_zero_of_toSection {γ : FrameZeroForm A} (hγ : P.IsZeroForm γ)
    (h : ∀ p ∉ S, toSection γ (p : Bifold A) = 0) : γ = 0 := by
  funext i x
  by_cases hx : x ∈ A.domain i
  · refine eqOn_of_isFree (T := A.axes i) (g := 0) (A.isOpen_domain i) (hγ.1 i).continuousOn
      continuousOn_const (fun r hr hf => ?_) hx
    have h1 := h (A.chart i r) fun h2 => (A.chart_mem_iff i r hr).1 h2 hf
    rw [← ofSection_toSection hγ, ofSection, if_pos hr, h1, map_zero, mul_zero, zero_mul]
    rfl
  · exact hγ.2.1 i x hx

/-- A one-form which vanishes at the regular points is zero. -/
theorem eq_zero_of_toForm (g : BifoldMetric A) (hA : ∀ i, Convex ℝ (A.domain i))
    {b : FrameOneForm A} (hb : P.IsOneForm b)
    (h : ∀ p ∉ S, toForm g hA b (p : Bifold A) = 0) : b = 0 := by
  funext i x μ
  by_cases hx : x ∈ A.domain i
  · refine eqOn_of_isFree (T := A.axes i) (f := fun x => b i x μ) (g := 0) (A.isOpen_domain i)
      (hb.1 i μ).continuousOn continuousOn_const (fun r hr hf => ?_) hx
    have h1 := h (A.chart i r) fun h2 => (A.chart_mem_iff i r hr).1 h2 hf
    have h2 : toForm g hA (0 : FrameOneForm A) (A.chart i r : Bifold A) = 0 := by
      have h3 := toForm_sub g hA b b
      rw [sub_self, sub_self] at h3
      exact congrFun h3 _
    have h3 := congrFun (congrFun (congrFun
      (ofForm_toForm g hA (P := P) GaugeAnalysis.isOneForm_zero) i) r) μ
    beta_reduce
    rw [← ofForm_toForm g hA hb, ofForm, if_pos hr, h1, ← h2]
    rw [ofForm, if_pos hr] at h3
    exact h3
  · exact congrFun (hb.2.1 i x hx) μ

end

namespace BifoldEnds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [LindelofSpace W] [T2Space W] {R : Set W} {A : BifoldAtlas 4 I W R} {κ : Type*} [Finite κ]
  {g : BifoldMetric A} {P : BifoldBundle A} {N : κ → BifoldSlice} {ε ρ : κ → ℝ}

/-- **Connections which are constant in time on the ends.** -/
theorem exists_isConstantAfter (D : BifoldEnds g P N ε ρ) (ho : A.IsOriented)
    (hA : ∀ i, Convex ℝ (A.domain i)) {B : FrameOneForm A} (hB : P.IsConnection B) {δ : ℝ}
    (hδ : 0 < δ) : ∃ B', P.IsConnection B' ∧ D.IsConstantAfter B' δ := by
  have := Fintype.ofFinite κ
  have hj (e : κ) :=
    ((D.isPiece e).isIsometry ho hA (N e).isOriented (N e).convex_domain).isPositive
  have h1 (e : κ) : ∃ C s, (N e).quaternions.cylinder.IsBundleMap (quaternionBundle g ho hA hB)
      (D.isPiece e).map (pieceTurn P (D.index e)) C s := by
    obtain ⟨C, s, h, -⟩ := QuaternionBundle.exists_isBundleMap (F' := (N e).quaternions.cylinder)
      (F := quaternionBundle g ho hA hB) (hj e) (fun q => quaternionTurn_mul _)
      ((D.isPiece e).isCovered (D.isPullBack e) ho hA (N e).isOriented (N e).convex_domain hB
        (N e).isConnection)
    exact ⟨C, s, h⟩
  choose C s hC using h1
  have h2 (e : κ) : ∃ a, (quaternionBundle g ho hA hB).IsConnection a ∧
      (∀ y ∉ (D.isPiece e).map.target, a y = 0) ∧ ∀ q, ρ e + δ < ε e * q.1 →
        formMap (C e q) (pieceTurn P (D.index e) q).symm (a ((D.isPiece e).map q)) = -s e q := by
    have hT {q : ℝ × Bifold (N e).atlas} (hq : ρ e + δ ≤ ε e * q.1) :
        q ∈ (D.isPiece e).map.source := ⟨(lt_add_of_pos_right (ρ e) hδ).trans_le hq, mem_univ _⟩
    obtain ⟨φ, hφ, h0, h1, -⟩ := exists_isSmoothFunction_zero_one_nhds (X := Bifold A)
      𝓘(ℝ, Coord 4) (D.isPiece e).map.open_target.isClosed_compl
      (D.isClosed e (lt_add_of_pos_right (ρ e) hδ)) (disjoint_compl_left_iff_subset.2 (by
        rintro _ ⟨q, hq, rfl⟩
        exact (D.isPiece e).map.map_source (hT hq)))
    obtain ⟨a, ha, ha0, has⟩ := (hC e).exists_isConnection (hj e) hφ fun y hy => by_contra fun h =>
      notMem_tsupport_iff_eventuallyEq.2 (eventually_nhdsSet_iff_forall.1 h0 y h) hy
    exact ⟨a, ha, fun y hy => ha0 y (h0.self_of_nhdsSet y hy), fun q hq => has q (hT hq.le)
      (h1.self_of_nhdsSet _ ⟨q, hq.le, rfl⟩)⟩
  choose a ha ha0 has using h2
  have hre (y : Bifold A) (i : Fin 4) : ((∑ e, a e y) i).re = 0 :=
    Finset.sum_induction (fun e => a e y) (fun v => ∀ i, (v i).re = 0)
      (fun v w hv hw i => by simp [hv i, hw i]) (by simp) (fun e _ => (ha e).2 y) i
  have hb : P.IsOneForm (ofForm g hA P fun y => ∑ e, a e y) :=
    isOneForm_ofForm g ho hA hB (MetricBundle.isSmooth_sum Finset.univ fun e => (ha e).1)
  have hB' := GaugeAnalysis.isConnection_add hB hb
  have hbf := toForm_ofForm g hA P hre
  set b := ofForm g hA P fun y => ∑ e, a e y
  refine ⟨B + b, hB', fun e t ht => ?_⟩
  have htT : t ∈ {t | ρ e < ε e * t} := (lt_add_of_pos_right (ρ e) hδ).trans ht
  have h3 (m : Bifold (N e).atlas) (hm : m ∉ (N e).singular) :
      toSection (timePart (D.index e) (B + b) t) m = 0 ∧
        toForm (N e).metric (N e).convex_domain (slicePart (D.index e) (B + b) t - (N e).form) m =
          0 := by
    have h4 := (D.isPiece e).formMap_toForm ho hA (N e).isOriented (N e).convex_domain hB
      (N e).isConnection (hC e) hb (q := (t, m)) htT hm
    have h5 := (D.isPiece e).shift_eq ho hA (N e).isOriented (N e).convex_domain hB
      (N e).isConnection (hC e) (D.isPullBack e) (q := (t, m)) htT hm
    have h6 : toForm g hA b ((D.isPiece e).map (t, m)) = a e ((D.isPiece e).map (t, m)) := by
      rw [hbf]
      refine Finset.sum_eq_single e (fun e' _ he => ha0 e' _ fun h7 => ?_) (by simp)
      exact disjoint_left.1 (D.disjoint he) ⟨_, ((D.isPiece e').map.map_target h7).1,
        (D.isPiece e').map.right_inv h7⟩ ⟨(t, m), htT, rfl⟩
    rw [h6, has e (t, m) ht, h5, ← map_neg] at h4
    have h7 := (consForm 3 ℍ[ℝ]).injective h4
    have h8 : -toSection (timePart (D.index e) B t) m = toSection (timePart (D.index e) b t) m :=
      congrArg WithLp.fst h7
    have h9 : -toForm (N e).metric (N e).convex_domain (slicePart (D.index e) B t - (N e).form) m =
        toForm (N e).metric (N e).convex_domain (slicePart (D.index e) b t) m :=
      congrArg WithLp.snd h7
    constructor
    · rw [show timePart (D.index e) (B + b) t = timePart (D.index e) B t + timePart (D.index e) b t
        from rfl, toSection_add, Pi.add_apply, ← h8, add_neg_cancel]
    · rw [show slicePart (D.index e) (B + b) t - (N e).form = slicePart (D.index e) B t -
        (N e).form + slicePart (D.index e) b t from add_sub_right_comm _ _ _, toForm_add,
        Pi.add_apply, ← h9, add_neg_cancel]
  have h4 := (D.isPiece e).isConnection_slicePart (D.isPullBack e) htT hB'
  exact ⟨eq_zero_of_toSection h4.1 fun m hm => (h3 m hm).1, sub_eq_zero.1 (eq_zero_of_toForm
    (N e).metric (N e).convex_domain (GaugeAnalysis.isOneForm_sub h4.2 (N e).isConnection)
    fun m hm => (h3 m hm).2)⟩

end BifoldEnds

end Official

end FurtherProofs.Orbifold
