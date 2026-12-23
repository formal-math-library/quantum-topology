/-
Slice terms of an open manifold as slice terms of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SliceBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SmoothTermSum
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.ExtendedField
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceBound

/-!
# Extended slice terms

A perturbation of the Chern-Simons function on a window of an orbifold of dimension three, whose
averages are taken in a compact set, is a perturbation on the orbifold.

## Main definition

* `FurtherProofs.Orbifold.MetricBundle.IsWindow.extendTerm`: the perturbation on the orbifold.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsWindow.isBound_extendField`: the constants of the
  estimates.
* `FurtherProofs.Orbifold.MetricBundle.IsWindow.isSmoothTerm_extendField`: smooth fields are
  extended to smooth fields.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace Topology
open Set Manifold MeasureTheory
open FurtherProofs.InstantonKnot.SliceField (toFun_eq_zero_of_notMem)

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle.IsWindow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] {e : N → X} {K : Set N}

section Gauge

variable {n : ℕ} {T : MetricFrame I X n} {S : InstantonKnot.MetricFrame I' N n}
  {F : QuaternionBundle T} {G : InstantonKnot.QuaternionBundle S}
  (h : F.toMetricBundle.IsWindow G.toMetricBundle e) {u : X → ℍ[ℝ]}
include h

omit [FiniteDimensional ℝ E'] in
/-- The restriction of a gauge transformation. -/
theorem comp_mem_gaugeGroup (hu : u ∈ F.gaugeGroup) : u ∘ e ∈ G.gaugeGroup :=
  ⟨h.isBelow.isSmooth_comp hu.1, fun x => hu.2 (e x)⟩

omit [FiniteDimensional ℝ E'] in
/-- The restriction of a gauge transform. -/
theorem gaugeTransform_comp (hu : u ∈ F.gaugeGroup) (A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    F.gaugeTransform u A ∘ e = G.gaugeTransform (u ∘ e) (A ∘ e) := by
  funext x
  refine PiLp.ext fun i => ?_
  exact congrArg (fun p => (u (e x))⁻¹ * A (e x) i * u (e x) + (u (e x))⁻¹ * p)
    (h.isBelow.deriv_comp (hu.1.isDiffAt _) i).symm

end Gauge

variable [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]
  [BoundarylessManifold I' N] [SigmaCompactSpace N] [T2Space N] [T2Space X]
  {T : MetricFrame I X 3} {S : InstantonKnot.MetricFrame I' N 3} {F : QuaternionBundle T}
  {G : InstantonKnot.QuaternionBundle S} (h : F.toMetricBundle.IsWindow G.toMetricBundle e)

/-- **The extension of a perturbation** whose averages are taken in a compact set. -/
def extendTerm (P : InstantonKnot.SliceTerm G) (hK : IsCompact K)
    (hP : DependsOn P.majorant.toFun K) : SliceTerm F where
  toSliceField := h.extendField P.toSliceField hK hP
  function A := P.function (A ∘ e)
  abs_function_le hA := P.abs_function_le (h.isConnection_comp hA)
  function_gaugeTransform {A u} hA hu := by
    rw [h.gaugeTransform_comp hu]
    exact P.function_gaugeTransform (h.isConnection_comp hA) (h.comp_mem_gaugeGroup hu)
  hasDerivAt_function {A} t hA := by
    refine (P.hasDerivAt_function t (h.isConnectionPath_comp hA)).congr_deriv ?_
    rw [← h.integral_extend]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : ∃ y, e y = x
    · obtain ⟨y, rfl⟩ := hx
      rw [h.isOpenEmbedding.injective.extend_apply]
      exact congrArg (fun v => ⟪v, _root_.deriv (fun s => A s (e y)) t⟫)
        (h.isOpenEmbedding.injective.extend_apply _ _ _).symm
    · rw [Function.extend_apply' _ _ _ hx]
      refine Eq.trans ?_ (congrArg (fun v => ⟪v, _root_.deriv (fun s => A s x) t⟫)
        (Function.extend_apply' _ _ _ hx).symm)
      exact (inner_zero_left _).symm

section Smooth

variable {P : InstantonKnot.SliceField G} {m : ℕ} {C : ℝ≥0}

/-- **The constants** in the estimates of the extension of a field. -/
theorem isBound_extendField (hPs : P.IsSmoothTerm) (hC : P.IsBound m C) (hK : IsCompact K)
    (hP : DependsOn P.majorant.toFun K) : (h.extendField P hK hP).IsBound m C := by
  have : CompleteSpace E' := FiniteDimensional.complete ℝ E'
  have hi := h.isOpenEmbedding.injective
  have hK' := (hK.image h.isOpenEmbedding.continuous).isClosed
  -- the derivatives along lines
  have hd (A a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (x : X) :
      iteratedDeriv (m + 1) (fun s : ℝ => (h.extendField P hK hP).toFun (A + s • a) x) 0 =
        Function.extend e (fun y =>
          iteratedDeriv (m + 1) (fun s : ℝ => P.toFun (A ∘ e + s • a ∘ e) y) 0) 0 x := by
    by_cases hx : ∃ y, e y = x
    · obtain ⟨y, rfl⟩ := hx
      rw [hi.extend_apply]
      exact congrArg (iteratedDeriv (m + 1) · 0) (funext fun s => hi.extend_apply _ _ y)
    · rw [Function.extend_apply' _ _ _ hx]
      have h1 : (fun s : ℝ => (h.extendField P hK hP).toFun (A + s • a) x) = fun _ => 0 :=
        funext fun s => Function.extend_apply' _ _ _ hx
      rw [h1]
      simp
  have hd0 {A a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : G.IsConnection A)
      (ha : G.IsConnection a) {y : N} (hy : y ∉ K) :
      iteratedDeriv (m + 1) (fun s : ℝ => P.toFun (A + s • a) y) 0 = 0 := by
    have h1 : (fun s : ℝ => P.toFun (A + s • a) y) = fun _ => 0 := funext fun s =>
      toFun_eq_zero_of_notMem hK hP ((hA.line ha).isConnection s) hy
    rw [h1]
    simp
  exact
    { majorant_bound_le := hC.majorant_bound_le
      bound_le := hC.bound_le
      majorant_le := fun {a} p ha => by
        by_cases hx : p.2 ∈ e '' K
        · obtain ⟨y, hy, hyp⟩ := hx
          have ha' : G.cylinder.IsConnection (a ∘ Prod.map id e) :=
            ⟨h.cylinder.forms.isBelow.isSmooth_comp ha.1, fun p => ha.2 (Prod.map id e p)⟩
          have h1 : G.cylinder.forms.orderSize 2 (a ∘ Prod.map id e) =
              F.cylinder.forms.orderSize 2 a ∘ Prod.map id e :=
            funext fun p => (h.cylinder.forms.isBelow.orderSize_comp 2 (ha.1.isSmoothAt _)).trans
              (Function.comp_apply (f := F.cylinder.forms.orderSize 2 a)).symm
          rw [← hyp]
          refine (h.extendField_majorant hK hP hy _).trans_le ((hC.majorant_le (p.1, y) ha').trans
            (mul_le_mul_right ?_ _))
          rw [h1]
          exact h.cylinder.eLpNorm_comp_le _ 2
        · refine (extend_eq_zero hi (fun y hy => ?_) hx).trans_le zero_le
          exact indicator_of_notMem hy _
      orderSize_le := fun t x _ hA hR h1 =>
        h.orderSize_extend_toFun_le hK hP (fun y => hC.orderSize_le t y) hA hR h1
      orderSize_deriv_le := fun t x _ _ hA ha hR h1 h2 =>
        h.orderSize_extend_deriv_le hK hP (fun y => hC.orderSize_deriv_le t y) hA ha hR h1 h2
      iteratedDeriv_le := fun {A a} x hA ha => by
        have hA' := h.isConnection_comp hA
        have ha' := h.isConnection_comp ha
        rw [hd]
        by_cases hx : x ∈ e '' K
        · obtain ⟨y, hy, rfl⟩ := hx
          rw [hi.extend_apply]
          exact (hC.iteratedDeriv_le y hA' ha').trans_eq (congrArg
            (fun r => (C : ℝ≥0∞) * r ^ (m + 1))
              (h.extendField_majorant hK hP hy fun y => ‖a y‖ₑ).symm)
        · rw [extend_eq_zero hi (fun y hy => hd0 hA' ha' hy) hx, enorm_zero]
          exact zero_le
      gradient_iteratedDeriv_le := fun {A a} t x hA ha => by
        have hA' := h.isConnectionPath_comp hA
        have ha' := h.isConnectionPath_comp ha
        set B : ℝ × N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] := fun p =>
          iteratedDeriv (m + 1) (fun s : ℝ => P.toFun (A p.1 ∘ e + s • a p.1 ∘ e) p.2) 0
        have h0 (p : ℝ × N) (hp : p ∉ (univ : Set ℝ) ×ˢ K) : B p = 0 :=
          hd0 (hA'.isConnection p.1) (ha'.isConnection p.1) fun hp' => hp ⟨mem_univ _, hp'⟩
        have h1 : Prod.map (id : ℝ → ℝ) e '' (univ ×ˢ K) = univ ×ˢ (e '' K) := by
          rw [prodMap_image_prod, image_id]
        have h2 := h.forms.cylinder.isSmooth_extend (h1 ▸ isClosed_univ.prod hK')
          (hPs.isSmooth_iteratedDeriv hA' ha' (m + 1)) h0
        have h3 : (fun p : ℝ × X => iteratedDeriv (m + 1) (fun s : ℝ =>
            (h.extendField P hK hP).toFun (A p.1 + s • a p.1) p.2) 0) =
              Function.extend (Prod.map id e) B 0 := funext fun p =>
          (hd (A p.1) (a p.1) p.2).trans (extend_prodMap hi B p).symm
        rw [h3]
        by_cases hx : x ∈ e '' K
        · obtain ⟨y, hy, rfl⟩ := hx
          have h4 := h.forms.cylinder.isBelow.gradient_comp (x := (t, y)) (h2.isDiffAt _)
          have h5 : Function.extend (Prod.map id e) B 0 ∘ Prod.map id e = B :=
            funext fun p => h.cylinder.isOpenEmbedding.injective.extend_apply _ _ p
          rw [h5] at h4
          refine (congrArg enorm h4).symm.trans_le
            ((hC.gradient_iteratedDeriv_le t y hA' ha').trans_eq ?_)
          have h6 := (h.extendField_majorant hK hP hy fun y => ‖a t y‖ₑ).symm
          have h7 := h.majorant_orderSize P.majorant hK.measurableSet hA 1 t hy
          have h8 := h.majorant_orderSize P.majorant hK.measurableSet ha 1 t hy
          exact congrArg₂ (fun r q => (C : ℝ≥0∞) * r ^ m * q) h6
            (congrArg₂ (· + ·) h8 (congrArg₂ (· * ·) h7 h6))
        · rw [gradient_eq_zero_of_notMem_tsupport, enorm_zero]
          · exact zero_le
          · refine notMem_tsupport_iff_eventuallyEq.2 ?_
            filter_upwards [(hK'.isOpen_compl.preimage continuous_snd).mem_nhds hx] with p hp
            rw [extend_prodMap hi]
            exact extend_eq_zero hi (fun y hy => h0 (p.1, y) fun h' => hy h'.2) hp }

/-- **The extension of a smooth field** is smooth. -/
theorem isSmoothTerm_extendField (hPs : P.IsSmoothTerm) (hK : IsCompact K)
    (hP : DependsOn P.majorant.toFun K) : (h.extendField P hK hP).IsSmoothTerm := by
  have h1 (m : ℕ) : ∃ C, (h.extendField P hK hP).IsBound m C :=
    (hPs.exists_isBound m).imp fun _ hC => h.isBound_extendField hPs hC hK hP
  exact
    { isSmoothFamily := fun hA hA' => h.forms.isSmoothFamily_extend
        (hK.image h.isOpenEmbedding.continuous).isClosed
        (hPs.isSmoothFamily (h.forms.isSmoothFamily_comp hA) fun c => h.isConnection_comp (hA' c))
          fun c _ y hy => toFun_eq_zero_of_notMem hK hP (h.isConnection_comp (hA' c)) hy
      exists_iteratedDeriv_le := fun m => (h1 m).imp fun _ hC _ _ => hC.iteratedDeriv_le
      exists_gradient_iteratedDeriv_le := fun m => (h1 m).imp fun _ hC _ _ =>
        hC.gradient_iteratedDeriv_le
      exists_majorant_le := (h1 0).imp fun _ hC _ => hC.majorant_le }

end Smooth

end FurtherProofs.Orbifold.MetricBundle.IsWindow
