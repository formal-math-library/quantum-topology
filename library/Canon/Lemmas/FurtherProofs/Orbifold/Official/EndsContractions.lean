/-
Sections and self-dual two-forms over a bifold which are given on the ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsLinear

/-!
# Sections and self-dual two-forms on the ends

A smooth path of sections and one-forms on the slices of the ends of a bifold of dimension four,
which is zero at the first times, belongs to a section and a self-dual two-form that are zero
between the ends.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsFibreMap.isSmooth_indicator`: sections extended by zero.
* `FurtherProofs.Orbifold.Official.BifoldEnds.exists_slices_eq`: sections and self-dual two-forms.
* `FurtherProofs.Orbifold.Official.BifoldEnds.exists_timeContraction_eq`: self-dual two-forms.
* `FurtherProofs.Orbifold.Official.BifoldEnds.exists_eq_slicePart`: the slices at all times.
-/

open scoped ContDiff Quaternion Matrix
open Set InstantonWeb
open FarTopology.Excision (selfDual)
open GaugeAnalysis (isOneForm_add isOneForm_smul)
open GaugeAnalysis.WebProductCylinder (IsSmoothPath)
open FurtherProofs.InstantonKnot (consForm formMap formMap_formMap formMap_one_id transpose_mem
  transpose_mul_of_mem valueTurn_mul)
open FurtherProofs.InstantonKnot.Official (quaternionTurn_mul)
open FurtherProofs.PropertyP (FormSpace valueTurn)

noncomputable section

namespace FurtherProofs.Orbifold

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {V V' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V] [FiniteDimensional ℝ V']
  {F : MetricBundle T V} {F' : MetricBundle T' V'} {j : OpenPartialHomeomorph X' X}
  {P : X' → V →L[ℝ] V'} [I.Boundaryless] [I'.Boundaryless]

/-- A smooth section which is carried to another orbifold and extended by zero. -/
theorem MetricBundle.IsFibreMap.isSmooth_indicator (h : F'.IsFibreMap F j P) {s : X → V}
    (hs : F.IsSmooth s) {C : Set X'} (hC : IsClosed C) (hCj : C ⊆ j.source)
    (h0 : ∀ x ∈ j.source, x ∉ C → s (j x) = 0) :
    F'.IsSmooth (j.source.indicator fun x => P x (s (j x))) := by
  refine isSmooth_iff.2 fun x => ?_
  by_cases hx : x ∈ j.source
  · refine (h.isSmoothAt hx (hs.isSmoothAt _)).congr_of_eventuallyEq ?_
    filter_upwards [j.open_source.mem_nhds hx] with y hy using indicator_of_mem hy _
  · refine (isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq ?_
    filter_upwards [hC.isOpen_compl.mem_nhds fun h => hx (hCj h)] with y hy
    by_cases hy' : y ∈ j.source
    · rw [indicator_of_mem hy', h0 y hy' hy, map_zero, Pi.zero_apply]
    · exact indicator_of_notMem hy' _

end

namespace Official.BifoldEnds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [LindelofSpace W] [T2Space W] {R : Set W} {A : BifoldAtlas 4 I W R} {κ : Type*} [Finite κ]
  {g : BifoldMetric A} {P : BifoldBundle A} {N : κ → BifoldSlice} {ε ρ : κ → ℝ}

/-- The matrices of values of inverse rotations. -/
private theorem valueTurn_mul_inv {S : Matrix (Fin 4) (Fin 4) ℝ}
    (hS : S ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) : valueTurn S * valueTurn S⁻¹ = 1 := by
  have h1 : S⁻¹ = Sᵀ := Matrix.inv_eq_left_inv (transpose_mul_of_mem hS)
  rw [h1, ← valueTurn_mul hS (transpose_mem hS), mul_eq_one_comm.1 (transpose_mul_of_mem hS),
    InstantonKnot.valueTurn_eq_sum (one_mem _)]
  simp [Matrix.one_apply, InstantonKnot.symbolMatrix]

variable (D : BifoldEnds g P N ε ρ) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))
  {B : FrameOneForm A} (hB : P.IsConnection B) {δ : ℝ} (hδ : 0 < δ)
include hδ

/-- Values on the ends, extended by zero. -/
private theorem exists_formMap_toValue_eq {C : ∀ e, ℝ × (N e).Slice → Matrix (Fin 4) (Fin 4) ℝ}
    {s : ∀ e, ℝ × (N e).Slice → FormSpace} (hC : ∀ e, (N e).quaternions.cylinder.IsBundleMap
      (quaternionBundle g ho hA hB) (D.isPiece e).map (pieceTurn P (D.index e)) (C e) (s e))
    {b : ∀ e, ℝ × (N e).Slice → FormSpace} (hb : ∀ e, (N e).quaternions.cylinder.values.IsSmooth
      (b e)) (hbr : ∀ e q i, (b e q i).re = 0) (h0 : ∀ e q, ε e * q.1 < ρ e + δ → b e q = 0) :
    ∃ v : FrameZeroForm A × FrameTwoForm A, (P.IsZeroForm v.1 ∧ P.IsTwoForm v.2 ∧
      ∀ i, ∀ x ∈ A.domain i, ∀ μ ν, selfDual g v.2 i x μ ν = v.2 i x μ ν) ∧
      (∀ x : W, (∀ e (p : ℝ × (N e).Slice), ρ e < ε e * p.1 → D.collar e p = x → b e p = 0) →
        toValue g hA v x = 0) ∧
      ∀ e (q : ℝ × (N e).Slice), ρ e < ε e * q.1 → formMap (valueTurn (C e q))
        (pieceTurn P (D.index e) q).symm (toValue g hA v ((D.isPiece e).map q)) = b e q := by
  have := Fintype.ofFinite κ
  have hj (e : κ) := (D.isPiece e).isIsometry ho hA (N e).isOriented (N e).convex_domain
  have hS (e : κ) {q : ℝ × (N e).Slice} (hq : q ∈ (D.isPiece e).map.source) :=
    (hC e).mem_specialOrthogonalGroup (hj e) hq
  have h1 (e : κ) := ((hC e).symm (hj e).isPositive).isFibreMap_values fun x hx => by
    have h1 := hS e ((D.isPiece e).map.map_target hx)
    rw [Matrix.inv_eq_left_inv (transpose_mul_of_mem h1)]
    exact transpose_mem h1
  have h2 (e : κ) := (h1 e).isSmooth_indicator (hb e) (D.isClosed e (lt_add_of_pos_right (ρ e) hδ))
    (by
      rintro _ ⟨q, hq, rfl⟩
      exact (D.isPiece e).map.map_source ⟨(lt_add_of_pos_right (ρ e) hδ).trans_le hq, mem_univ _⟩)
    fun x hx hx' => h0 e _ (not_le.1 fun h => hx' ⟨_, h, (D.isPiece e).map.right_inv hx⟩)
  obtain ⟨v, hv, hvy⟩ := exists_toValue_eq g ho hA hB (MetricBundle.isSmooth_sum Finset.univ h2)
    fun p i => Finset.sum_induction _ (fun v : FormSpace => (v i).re = 0)
      (fun v w hv hw => by simp [hv, hw]) (by simp) fun e _ => by
        by_cases hp : p ∈ (D.isPiece e).map.symm.source
        · rw [indicator_of_mem hp, InstantonKnot.formMap_apply_eq]
          exact (InstantonKnot.re_apply_of_map_mul (U := pieceTurn P (D.index e) _)
            (quaternionTurn_mul _) _).trans (InstantonKnot.QuaternionBundle.re_sum_eq_zero
              fun l => by rw [Quaternion.re_smul, hbr, smul_zero])
        · rw [indicator_of_notMem hp]
          rfl
  refine ⟨v, hv, fun x hx => ?_, fun e q hq => ?_⟩
  · rw [hvy]
    refine Finset.sum_eq_zero fun e _ => ?_
    by_cases h : x ∈ (D.isPiece e).map.target
    · refine (indicator_of_mem h _).trans ((congrArg _ (hx e _ ((D.isPiece e).map.map_target h).1
        ((D.isPiece e).map.right_inv h))).trans (map_zero _))
    · exact indicator_of_notMem h _
  · have hq' : q ∈ (D.isPiece e).map.source := ⟨hq, mem_univ _⟩
    have h3 : toValue g hA v ((D.isPiece e).map q) = formMap (valueTurn (C e q)⁻¹)
        (pieceTurn P (D.index e) q : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (b e q) := by
      rw [hvy]
      refine (Finset.sum_eq_single e (fun e' _ he => indicator_of_notMem (fun h => ?_) _)
        (by simp)).trans ?_
      · exact disjoint_left.1 (D.disjoint he) ⟨_, ((D.isPiece e').map.map_target h).1,
          (D.isPiece e').map.right_inv h⟩ ⟨q, hq, rfl⟩
      · refine (indicator_of_mem ((D.isPiece e).map.map_source hq') _).trans ?_
        rw [(D.isPiece e).map.left_inv hq']
        rfl
    have h4 : ((pieceTurn P (D.index e) q).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∘L
        (pieceTurn P (D.index e) q : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) = .id ℝ _ := by
      ext1 p
      exact (pieceTurn P (D.index e) q).symm_apply_apply p
    rw [h3, formMap_formMap, valueTurn_mul_inv (hS e hq'), h4, formMap_one_id]
    rfl

include ho hA hB in
/-- **Sections and self-dual two-forms** which are given on the ends.  They are zero between the
ends, and where they are given as zero. -/
theorem exists_slices_eq {u : ∀ e, ℝ → FramePair (N e).atlas}
    (hu : ∀ e t, (N e).bundle.IsZeroForm (u e t).1 ∧ (N e).bundle.IsOneForm (u e t).2)
    (hus : ∀ e, IsSmoothPath univ (u e)) (h0 : ∀ e t, ε e * t < ρ e + δ → u e t = 0) :
    ∃ v : FrameZeroForm A × FrameTwoForm A, (P.IsZeroForm v.1 ∧ P.IsTwoForm v.2 ∧
      ∀ i, ∀ x ∈ A.domain i, ∀ μ ν, selfDual g v.2 i x μ ν = v.2 i x μ ν) ∧
      (∀ i, ∀ x ∈ A.domain i, (∀ e (p : ℝ × (N e).Space), ρ e < ε e * p.1 →
        D.collar e p = A.chart i x → u e p.1 = 0) → v.1 i x = 0 ∧ v.2 i x = 0) ∧
      ∀ e t, ρ e < ε e * t → (fun i x => v.1 (D.index e i) (timeCons t x)) = (u e t).1 ∧
        timeContraction (D.index e) v.2 t = (u e t).2 := by
  choose C s hC using fun e => (D.isPiece e).exists_isBundleMap (D.isPullBack e) ho hA
    (N e).isOriented (N e).convex_domain hB (N e).isConnection
  let b (e : κ) (q : ℝ × (N e).Slice) : FormSpace := consForm 3 ℍ[ℝ] (WithLp.toLp 2
    (toSection (u e q.1).1 q.2,
      toForm (N e).metric (N e).convex_domain ((2 : ℝ) • (u e q.1).2) q.2))
  have hb (e : κ) : (N e).quaternions.cylinder.values.IsSmooth (b e) := by
    have h1 : (N e).quaternions.forms.cylinder.IsSmooth fun q : ℝ × (N e).Slice =>
        toForm (N e).metric (N e).convex_domain ((2 : ℝ) • (u e q.1).2) q.2 :=
      fun k => (isSmoothFamily_toForm (N e).metric (N e).isOriented (N e).convex_domain
        (N e).isConnection isOpen_univ (fun t => isOneForm_smul 2 (hu e t).2)
          (fun i μ => ((hus e i).2 μ).const_smul (2 : ℝ)) k).mono fun _ hz => ⟨mem_univ _, hz⟩
    have h2 : (N e).quaternions.toMetricBundle.cylinder.IsSmooth fun q : ℝ × (N e).Slice =>
        toSection (u e q.1).1 q.2 :=
      fun k => (isSmoothFamily_toSection (N e).metric (N e).isOriented (N e).convex_domain
        (N e).isConnection isOpen_univ (fun t => (hu e t).1) (fun i => (hus e i).1) k).mono
          fun _ hz => ⟨mem_univ _, hz⟩
    exact (N e).quaternions.toMetricBundle.cylinder_values ▸
      MetricBundle.isSmooth_forms_cylinder_iff.2 ⟨h2, h1⟩
  have hbr (e : κ) (q : ℝ × (N e).Slice) (i : Fin 4) : (b e q i).re = 0 :=
    Fin.cases (re_toSection _ _) (fun i => (isConnection_toForm (N e).metric (N e).isOriented
      (N e).convex_domain (N e).isConnection (isOneForm_smul 2 (hu e q.1).2)).2 q.2 i) i
  have hb0 (e : κ) (q : ℝ × (N e).Slice) (hq : u e q.1 = 0) : b e q = 0 := by
    have h1 : toForm (N e).metric (N e).convex_domain 0 = 0 := by
      simpa using toForm_add (N e).metric (N e).convex_domain 0 0
    have h2 : toSection (0 : FrameZeroForm (N e).atlas) = 0 := by
      simpa using toSection_add (0 : FrameZeroForm (N e).atlas) 0
    show consForm 3 ℍ[ℝ] (WithLp.toLp 2 (toSection (u e q.1).1 q.2,
      toForm (N e).metric (N e).convex_domain ((2 : ℝ) • (u e q.1).2) q.2)) = 0
    rw [hq, toForm_smul, Prod.fst_zero, Prod.snd_zero, h1, h2, smul_zero, Pi.zero_apply,
      Pi.zero_apply]
    exact map_zero _
  obtain ⟨v, hv, hv0, hve⟩ := D.exists_formMap_toValue_eq ho hA hB hδ hC hb hbr
    fun e q hq => hb0 e q (h0 e _ hq)
  refine ⟨v, hv, fun i x hx hi => ?_, fun e t ht => ?_⟩
  · have h1 := hv0 (A.chart i x) fun e p hp h => hb0 e p (hi e p hp h)
    refine ⟨?_, funext₂ fun μ ν => ?_⟩
    · have h2 : toSection v.1 (A.chart i x) = 0 := congrArg (fun w : FormSpace => w 0) h1
      rw [← ofSection_toSection hv.1, ofSection, if_pos hx, h2, map_zero, mul_zero, zero_mul]
    · rw [← hv.2.2 i x hx]
      exact (selfDual_eq_zero_iff g ho hA hv.2.1 hx).2
        (fun a => congrArg (fun w : FormSpace => w a.succ) h1) μ ν
  · have h1 (m : (N e).Slice) (hm : m ∉ (N e).singular) := WithLp.toLp_injective 2
      ((consForm 3 ℍ[ℝ]).injective (((D.isPiece e).formMap_toValue ho hA (N e).isOriented
        (N e).convex_domain hB (N e).isConnection (hC e) (q := (t, m)) ht hm hv.1 hv.2.1
          hv.2.2).symm.trans (hve e (t, m) ht)))
    have h2 := isZeroForm_add_smul ((D.isPiece e).isZeroForm_slice (D.isPullBack e) ht hv.1)
      (hu e t).1 (-1)
    have h3 := isOneForm_add ((D.isPiece e).isOneForm_timeContraction (D.isPullBack e) hv.2.1 ht)
      (isOneForm_smul (-1) (hu e t).2)
    have h4 := eq_zero_of_toSection h2 fun m hm => by
      rw [toSection_add, toSection_smul]
      have h4 : toSection (fun i x => v.1 (D.index e i) (timeCons t x)) m = toSection (u e t).1 m :=
        congrArg Prod.fst (h1 m hm)
      exact (congrArg₂ (· + ·) h4 (neg_one_smul ℝ _)).trans (add_neg_cancel _)
    have h5 := eq_zero_of_toForm (N e).metric (N e).convex_domain h3 fun m hm => by
      have h5 := congrArg Prod.snd (h1 m hm)
      rw [toForm_smul, toForm_smul] at h5
      rw [toForm_add, toForm_smul]
      exact (congrArg₂ (· + ·) (smul_right_injective _ (two_ne_zero' ℝ) h5)
        (neg_one_smul ℝ _)).trans (add_neg_cancel _)
    have h6 (x : End3) : (-1 : ℝ) • x = -x := neg_one_smul ℝ x
    refine ⟨funext₂ fun i x => ?_, funext₂ fun i x => funext fun μ => ?_⟩
    · have h7 : v.1 (D.index e i) (timeCons t x) + (-1 : ℝ) • (u e t).1 i x = 0 :=
        congrFun (congrFun h4 i) x
      rwa [h6, add_neg_eq_zero] at h7
    · have h7 : timeContraction (D.index e) v.2 t i x μ + (-1 : ℝ) • (u e t).2 i x μ = 0 :=
        congrFun (congrFun (congrFun h5 i) x) μ
      rwa [h6, add_neg_eq_zero] at h7

include ho hA hB in
/-- **Self-dual two-forms** which are given on the ends. -/
theorem exists_timeContraction_eq {V : ∀ e, ℝ → FrameOneForm (N e).atlas}
    (hV : ∀ e t, (N e).bundle.IsOneForm (V e t)) (hVs : ∀ e i μ, ContDiffOn ℝ ∞
      (fun r : ℝ × Coord 3 => V e r.1 i r.2 μ) (univ ×ˢ (N e).atlas.domain i))
    (h0 : ∀ e t, ε e * t < ρ e + δ → V e t = 0) : ∃ β, P.IsTwoForm β ∧
      (∀ i, ∀ x ∈ A.domain i, ∀ μ ν, selfDual g β i x μ ν = β i x μ ν) ∧
      (∀ i, ∀ x ∈ A.domain i, (∀ e (p : ℝ × (N e).Space), ρ e < ε e * p.1 →
        A.chart i x ≠ D.collar e p) → β i x = 0) ∧
      ∀ e t, ρ e < ε e * t → timeContraction (D.index e) β t = V e t := by
  obtain ⟨v, hv, h1, h2⟩ := D.exists_slices_eq ho hA hB hδ (u := fun e t => (0, V e t))
    (fun e t => ⟨⟨fun _ => contDiffOn_const, fun _ _ _ => rfl,
      fun _ _ => by simp [FlatModel.star_zero_end], fun _ _ _ _ _ _ _ _ => by simp⟩, hV e t⟩)
    (fun e i => ⟨contDiffOn_const, hVs e i⟩)
    fun e t h => congrArg (Prod.mk 0) (h0 e t h)
  exact ⟨v.2, hv.2.1, hv.2.2, fun i x hx hi =>
    (h1 i x hx fun e p hp h => (hi e p hp h.symm).elim).2, fun e t ht => (h2 e t ht).2⟩

omit [LindelofSpace W] [T2Space W] [Finite κ] in
include hB in
/-- **The slices of an end** as a path of connections at all times. -/
theorem exists_eq_slicePart (e : κ) : ∃ C : ℝ → FrameOneForm (N e).atlas,
    (∀ t, (N e).bundle.IsConnection (C t)) ∧
    (∀ i μ, ContDiffOn ℝ ∞ (fun r : ℝ × Coord 3 => C r.1 i r.2 μ)
      (univ ×ˢ (N e).atlas.domain i)) ∧
    ∀ t, ρ e + δ ≤ ε e * t → C t = slicePart (D.index e) B t := by
  let θ (t : ℝ) : ℝ := Real.smoothTransition ((ε e * t - (ρ e + δ / 2)) / (δ / 2))
  let φ (t : ℝ) : ℝ := ε e * (ρ e + δ / 2 + θ t * (ε e * t - (ρ e + δ / 2)))
  have hφ (t : ℝ) : φ t ∈ {t | ρ e < ε e * t} := by
    have h1 : 0 ≤ θ t * (ε e * t - (ρ e + δ / 2)) := by
      rcases le_total (ρ e + δ / 2) (ε e * t) with h | h
      · exact mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.2 h)
      · have h2 : θ t = 0 := Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (half_pos hδ).le)
        rw [h2, zero_mul]
    show ρ e < ε e * φ t
    rw [← mul_assoc, D.sign_mul_self, one_mul]
    linarith
  have hφs : ContDiff ℝ ∞ φ := by
    have h1 : ContDiff ℝ ∞ θ := Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const _)
    fun_prop
  refine ⟨fun t => slicePart (D.index e) B (φ t), fun t =>
    ((D.isPiece e).isConnection_slicePart (D.isPullBack e) (hφ t) hB).2, fun i μ => ?_,
      fun t ht => congrArg _ ?_⟩
  · exact (hB.1 (D.index e i) μ.succ).comp (timeEquiv.contDiff.comp
      ((hφs.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn
        fun r hr => (D.isPiece e).timeCons_mem (hφ r.1) hr.2
  · have h1 : θ t = 1 := Real.smoothTransition.one_of_one_le
      ((one_le_div (half_pos hδ)).2 (by linarith))
    show ε e * (ρ e + δ / 2 + θ t * (ε e * t - (ρ e + δ / 2))) = t
    rw [h1, one_mul, add_sub_cancel, ← mul_assoc, D.sign_mul_self, one_mul]

end Official.BifoldEnds

end FurtherProofs.Orbifold
