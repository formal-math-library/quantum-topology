import Canon.Lemmas.Links3.Khovanov.SquareFlow
import Canon.Lemmas.StatementNotions.KhovanovFlow.Neat
import Canon.Published3.Khovanov.FramingFamily
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Transverse families of framings

The official smooth families of framings of a flow category are transverse families in the sense of
`StatementNotions.KhovanovFlow.IsTransverseFamily`.  They are the transverse families that are smooth
and perpendicular to the faces of the spaces of morphisms.  The proofs need less, and there are
transverse families that are not smooth: a framing of the flow category of an interval may move
along a path that has a continuous derivative, but no second derivative.

## Main results

* `Published3.Links.TransverseFamilies.isFramingFamily_iff`: the smooth families among the
  transverse ones.
* `Published3.Links.TransverseFamilies.exists_isTransverseFamily`: smooth families are transverse.
* `Published3.Links.TransverseFamilies.exists_not_isFramingFamily`: not conversely.
-/

noncomputable section

open CategoryTheory StatementNotions StatementNotions.FlowCategory StatementNotions.KhovanovFlow
open scoped ContDiff

universe u

namespace Published3.Links.TransverseFamilies

/-- Every smooth family of framings is a transverse family. -/
theorem exists_isTransverseFamily {n N b : ℕ} {d : Fin N → ℕ}
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{u}}
    {ι : unitInterval → PointMap F d} {φ : unitInterval → FrameMap F d} (hN : b + n ≤ N)
    (h : IsFramingFamily b ι φ) : ∃ I : unitInterval → FlowFraming (FlowCategory F) (level b) d,
      (∀ t, (I t).immersion = ι t ∧ (I t).frame = φ t) ∧ IsTransverseFamily I :=
  ⟨IsFramedFamily.framing h hN, fun _ => ⟨rfl, rfl⟩, IsFramedFamily.isTransverseFamily h hN⟩

/-- **Transverse families and smooth families of framings**: a family of framings is an official
smooth family exactly when it is transverse, the points and vectors on every permutohedron extend to
smooth maps, and the immersions are perpendicular to the faces. -/
theorem isFramingFamily_iff {n N b : ℕ} {d : Fin N → ℕ}
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{u}}
    (hN : b + n ≤ N) {I : unitInterval → FlowFraming (FlowCategory F) (level b) d} :
    IsFramingFamily b (fun t => (I t).immersion) (fun t => (I t).frame) ↔
      IsTransverseFamily I ∧ ∀ ⦃x y : FlowCategory F⦄ (s : x.Sheet y),
        ∃ (U : Set (ℝ × (Fin n → ℝ))) (v : ℝ × (Fin n → ℝ) → FlowSpace d)
          (w : (Σ i : Fin N, Fin (d i)) → ℝ × (Fin n → ℝ) → FlowSpace d),
          IsOpen U ∧ ContDiffOn ℝ ∞ v U ∧ (∀ k, ContDiffOn ℝ ∞ (w k) U) ∧
            ∀ (t : unitInterval) (p : permutohedron (dropped x.vertex y.vertex)),
              (t.1, p.1) ∈ U ∧ v (t, p) = (I t).immersion (show x ⟶ y from (s, p)) ∧
              (∀ k, w k (t, p) = (I t).frame (show x ⟶ y from (s, p)) k) ∧
              ∀ i : Fin N, y.level b < i → i < x.level b → v (t, p) (.inl i) = 0 →
                EuclideanSpace.single (.inl i) 1 ∈
                  (vectorSpan ℝ (permutohedron (dropped x.vertex y.vertex))).map
                    (fderiv ℝ (fun q => v (t, q)) p).toLinearMap := by
  constructor
  · intro h
    refine ⟨IsFramedFamily.isTransverseFamily h hN, fun x y s => ?_⟩
    obtain ⟨U, v, w, hU, hv, hw, hp⟩ := h.2 s
    exact ⟨U, v, w, hU, hv, hw, fun t p =>
      ⟨(hp t p).1, (hp t p).2.1, (hp t p).2.2.1, (hp t p).2.2.2.2.1⟩⟩
  · rintro ⟨h, hs⟩
    refine ⟨fun t x y f => ⟨(I t).isBetween_immersion f, (I t).isBetween_frame f,
      (I t).frame_eq_zero f, fun z f' => ⟨(I t).immersion_comp f f',
        funext fun k => (I t).frame_comp f f' k⟩, (I t).immersion_nonneg f,
      (I t).immersion_eq_zero_iff f⟩, fun x y s => ?_⟩
    obtain ⟨ι, φ, hι, ht⟩ := h s
    obtain ⟨U, v, w, hU, hv, hw, hp⟩ := hs s
    refine ⟨U, v, w, hU, hv, hw, fun t p => ?_⟩
    obtain ⟨hpU, hvp, hwp, hface⟩ := hp t p
    obtain ⟨-, hφ, hinj, -⟩ := ht t p
    have hd {τ : Fin n → ℝ} (hτ : τ ∈ vectorSpan ℝ (permutohedron (dropped x.vertex y.vertex))) :
        fderiv ℝ (fun q => v (t, q)) p τ = fderiv ℝ ι (t, p) (0, τ) := by
      have h₁ : HasFDerivAt (fun q => ι (t, q))
          ((fderiv ℝ ι (t, p)).comp (.inr ℝ ℝ (Fin n → ℝ))) (p : Fin n → ℝ) :=
        ((hι t p).1.differentiableAt one_ne_zero).hasFDerivAt.comp (p : Fin n → ℝ)
          (hasFDerivAt_prodMk_right (t : ℝ) (p : Fin n → ℝ))
      exact (fderiv_eq_of_mem_vectorSpan (convex_permutohedron _) p.2
        (((hv.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)).comp (p : Fin n → ℝ)
          (hasFDerivAt_prodMk_right (t : ℝ) (p : Fin n → ℝ)).differentiableAt)
        h₁.differentiableAt (fun q hq => (hp t ⟨q, hq⟩).2.1.trans (ht t ⟨q, hq⟩).1) hτ).trans
          (congrArg (· τ) h₁.fderiv)
    refine ⟨hpU, hvp, hwp, fun τ hτ h0 => ?_, hface, ?_⟩
    · refine (hinj τ (vectorSpan_permutohedron (dropped x.vertex y.vertex) ▸ hτ) 0 ?_).1
      simp [← hd hτ, h0]
    · refine Fintype.linearIndependent_iff.2 fun c hc k => ?_
      simp only [← map_smul, ← map_sum] at hc
      obtain ⟨τ, hτ, hτc⟩ := (Submodule.Quotient.mk_eq_zero _).1 hc
      let c' (k : Σ i : Fin N, Fin (d i)) : ℝ :=
        if hk : y.level b ≤ k.1 ∧ k.1 < x.level b then c ⟨k, hk⟩ else 0
      have hsum : ∑ k : {k : Σ i : Fin N, Fin (d i) // y.level b ≤ k.1 ∧ k.1 < x.level b},
          c k • w k (t, p) = ∑ k, c' k • φ k (t, p) := by
        refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun k hk => ?_)
          fun k => ?_
        · rw [show c' k = 0 from dif_neg fun h => hk ⟨⟨k, h⟩, rfl⟩, zero_smul]
        · rw [show c' k = c k from dif_pos k.2, hwp, hφ]
      have h := (hinj (-τ) (vectorSpan_permutohedron (dropped x.vertex y.vertex) ▸ neg_mem hτ) c'
        (by rw [← hd (neg_mem hτ), map_neg, ← hsum]; exact neg_add_eq_zero.2 hτc)).2 k k.2.1 k.2.2
      rwa [show c' k = c k from dif_pos k.2] at h

/-- A unit vector of the space for the flow category of an interval. -/
def unitVector : FlowSpace fun _ : Fin 1 => 1 := EuclideanSpace.single (.inr ⟨0, 0⟩) 1

/-- A multiple of the unit vector for a morphism that lowers the level. -/
def lineVector (c : ℝ) (x y : CubeFlowCategory.{u} 1) : FlowSpace fun _ : Fin 1 => 1 :=
  if y.level 0 < x.level 0 then c • unitVector else 0

theorem level_le_one (x : CubeFlowCategory.{u} 1) : x.level 0 ≤ 1 := by
  have := x.vertex.weight_le
  simp only [level]
  omega

theorem lineVector_inl (c : ℝ) (x y : CubeFlowCategory.{u} 1) (i : Fin 1) :
    lineVector c x y (.inl i) = 0 := by
  unfold lineVector
  split_ifs <;> simp [unitVector]

theorem isBetween_lineVector (c : ℝ) (x y : CubeFlowCategory.{u} 1) :
    (lineVector c x y).IsBetween (y.level 0) (x.level 0) := by
  refine ⟨fun i _ => lineVector_inl c x y i, fun k hk => ?_⟩
  have hx := level_le_one x
  have hk0 : (k.1 : ℕ) = 0 := by omega
  rw [lineVector, if_neg fun h => hk (by omega)]
  rfl

theorem lineVector_comp (c : ℝ) {x y z : CubeFlowCategory.{u} 1} (f : x ⟶ y) (f' : y ⟶ z) :
    lineVector c x z = lineVector c x y + lineVector c y z := by
  have hx := level_le_one x
  have h1 := level_eq_add_card (b := 0) f
  have h2 := level_eq_add_card (b := 0) f'
  unfold lineVector
  split_ifs <;> first | omega | simp

/-- A framing of the flow category of an interval: its morphism is sent to a point of a line. -/
def intervalFraming (c : ℝ) :
    FlowFraming (CubeFlowCategory.{u} 1) (level 0) fun _ : Fin 1 => 1 where
  immersion x y _ := lineVector c x y
  frame x y _ _ := lineVector 1 x y
  finite := inferInstance
  compactSpace := inferInstance
  eq_id_or_lt _ _ f := (eq_id_or_weight_lt f).imp_right (Nat.add_lt_add_left · 0)
  level_le := level_le_one
  continuous_immersion _ _ := continuous_const
  continuous_frame _ _ _ := continuous_const
  isBetween_immersion x y _ := isBetween_lineVector c x y
  isBetween_frame x y _ _ := isBetween_lineVector 1 x y
  frame_eq_zero x y f k h := by
    have hx := level_le_one x
    have hk0 : (k.1 : ℕ) = 0 := by omega
    exact if_neg fun h' => h (by omega)
  immersion_comp _ _ _ f f' := lineVector_comp c f f'
  frame_comp _ _ _ f f' _ := lineVector_comp 1 f f'
  immersion_nonneg x y _ i := (lineVector_inl c x y i).ge
  immersion_eq_zero_iff x y _ i h h' := by
    have hx := level_le_one x
    omega

/-- A path on the line with a continuous derivative. -/
def path (t : ℝ) : ℝ := ∫ s in (0)..t, |s - 1 / 2|

theorem deriv_path : deriv path = fun t => |t - 1 / 2| :=
  funext fun t => Continuous.deriv_integral _ (by fun_prop) 0 t

theorem contDiff_path : ContDiff ℝ 1 path := by
  refine contDiff_one_iff_deriv.2 ⟨fun t => ?_, ?_⟩
  · exact (intervalIntegral.integral_hasDerivAt_right
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.stronglyMeasurableAtFilter (by fun_prop) _ _)
      (Continuous.continuousAt (by fun_prop))).differentiableAt
  · rw [deriv_path]
    fun_prop

/-- The path has no second derivative in the middle. -/
theorem not_contDiffAt_path : ¬ ContDiffAt ℝ ∞ path (1 / 2) := by
  intro h
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ path) (1 / 2) := h.fderiv_right (m := ∞) le_rfl
  have h2 : DifferentiableAt ℝ (deriv path) (1 / 2) :=
    (h1.differentiableAt (by simp)).clm_apply (differentiableAt_const 1)
  rw [deriv_path] at h2
  refine not_differentiableAt_abs_zero ?_
  have h3 : DifferentiableAt ℝ (fun t : ℝ => t + 1 / 2) 0 := by fun_prop
  have h4 := DifferentiableAt.comp (0 : ℝ) (g := fun t : ℝ => |t - 1 / 2|) (by simpa using h2) h3
  simpa [Function.comp_def] using h4

/-- A permutohedron on at most one letter is a point. -/
theorem eq_zero_of_mem_tangent {S : Finset (Fin 1)} {τ : Fin 1 → ℝ} (h : τ ∈ tangent S) :
    τ = 0 := by
  funext i
  by_cases hi : i ∈ S
  · have h2 := h.2
    rwa [Finset.sum_eq_single_of_mem i hi fun j _ hj => absurd (Subsingleton.elim j i) hj] at h2
  · exact h.1 i hi

/-- **There are transverse families that are not smooth.** -/
theorem exists_not_isFramingFamily :
    ∃ I : unitInterval → FlowFraming (CubeFlowCategory.{u} 1) (level 0) fun _ : Fin 1 => 1,
      IsTransverseFamily I ∧
        ¬ IsFramingFamily 0 (fun t => (I t).immersion) fun t => (I t).frame := by
  refine ⟨fun t => intervalFraming (path t), fun x y s => ?_, fun h => ?_⟩
  · refine ⟨fun q => lineVector (path q.1) x y, fun _ _ => lineVector 1 x y, fun t p =>
      ⟨?_, fun _ => contDiffAt_const⟩, fun t p => ⟨rfl, rfl, fun τ hτ c hc => ?_,
        fun i hi hi' _ => ?_⟩⟩
    · unfold lineVector
      split_ifs
      · exact ((contDiff_path.comp contDiff_fst).smul contDiff_const).contDiffAt
      · exact contDiffAt_const
    · have h0 : τ = 0 := eq_zero_of_mem_tangent hτ
      refine ⟨h0, fun k hk hk' => ?_⟩
      rw [h0, show ((0, 0) : ℝ × (Fin 1 → ℝ)) = 0 from rfl, map_zero, zero_add, lineVector,
        if_pos (hk.trans_lt hk')] at hc
      have h1 : ∑ j, c j = 0 := by
        simpa [unitVector] using congrArg (fun v => v (.inr ⟨0, 0⟩)) hc
      have h2 : ∀ j k : Σ _ : Fin 1, Fin 1, j = k := by decide
      rwa [Fintype.sum_eq_single k fun j hj => absurd (h2 j k) hj] at h1
    · have hx := level_le_one x
      omega
  · let x : CubeFlowCategory.{u} 1 := mk ⟨fun _ => true⟩ PUnit.unit
    let y : CubeFlowCategory.{u} 1 := mk ⟨fun _ => false⟩ PUnit.unit
    have hxy : level 0 y < level 0 x := by
      change 0 + Finset.card _ < 0 + Finset.card _
      decide
    obtain ⟨U, v, w, hU, hv, -, hp⟩ := h.2 (x := x) (y := y)
      (pointSheet ⟨⟨fun _ => Bool.false_le _⟩⟩)
    have hc := faceCenter_mem (Finset.empty_subset (dropped x.vertex y.vertex))
    have h1 : ContDiffAt ℝ ∞ (fun t : ℝ => v (t, faceCenter _ ∅) (.inr ⟨0, 0⟩)) (1 / 2) :=
      contDiffAt_euclidean.1 ((hv.contDiffAt (hU.mem_nhds
        (hp ⟨1 / 2, by norm_num, by norm_num⟩ ⟨_, hc⟩).1)).comp (1 / 2)
          (contDiffAt_id.prodMk contDiffAt_const)) _
    refine not_contDiffAt_path (h1.congr_of_eventuallyEq ?_)
    filter_upwards [Icc_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 1 by norm_num)] with t ht
    rw [(hp ⟨t, ht⟩ ⟨_, hc⟩).2.1]
    simp [intervalFraming, lineVector, unitVector, if_pos hxy]

end Published3.Links.TransverseFamilies
