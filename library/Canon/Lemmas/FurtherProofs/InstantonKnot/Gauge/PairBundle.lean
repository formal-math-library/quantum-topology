/-
Sections over two parts of a manifold which differ by a gauge transformation.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Cocycle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Regauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SmoothAt

/-!
# Pairs of sections

Let two open sets cover a manifold, and let `h` be a gauge transformation where they overlap.  The
pairs of a section `p` over the one set and a section `q` over the other with `p = h q` are the
sections of another bundle.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_pairBundle`: the bundle.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Multiplication by a quaternion of norm one. -/
private theorem exists_apply_eq_mul {c : ℍ[ℝ]} (hc : ‖c‖ = 1) :
    ∃ U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], ∀ p, U p = c * p :=
  have h0 : c ≠ 0 := norm_ne_zero_iff.1 (hc.trans_ne one_ne_zero)
  ⟨{  toFun p := c * p
      invFun p := c⁻¹ * p
      map_add' := mul_add c
      map_smul' r p := mul_smul_comm r c p
      left_inv := inv_mul_cancel_left₀ h0
      right_inv := mul_inv_cancel_left₀ h0
      norm_map' p := (norm_mul c p).trans (by rw [hc, one_mul]) }, fun _ => rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] {n : ℕ}
  {T : MetricFrame I M n}

/-- **The bundle of the pairs of sections** over the two sets of a cover which differ by a gauge
transformation `h` where both sets meet. -/
theorem QuaternionBundle.exists_pairBundle (F : QuaternionBundle T) {A : Bool → Set M}
    (hA : ∀ b, IsOpen (A b)) (hAB : ∀ x, ∃ b, x ∈ A b) {h : M → ℍ[ℝ]}
    (hh : ∀ x ∈ A true ∩ A false, F.IsSmoothAt h x ∧ ‖h x‖ = 1) :
    ∃ (T₁ : MetricFrame I M n) (F₁ : MetricBundle T₁ ℍ[ℝ]) (u : Bool → M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      (∀ b, ∀ x ∈ A b, ∀ f, F₁.IsSmoothAt f x ↔ F.IsSmoothAt (fun y => u b y (f y)) x) ∧
        ∀ x ∈ A true ∩ A false, ∀ p, u true x p = h x * u false x p := by
  classical
  have hU (b : Bool) (x : M) : ∃ U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], ∀ p,
      U p = (if b ∧ x ∈ A true ∩ A false then h x else 1) * p := exists_apply_eq_mul <| by
    split_ifs with h1
    exacts [(hh x h1.2).2, norm_one]
  choose U hU using hU
  have hU1 (x : M) (p : ℍ[ℝ]) : U false x p = p := by simp [hU]
  have hU2 {x : M} (hx : x ∈ A true ∩ A false) (p : ℍ[ℝ]) : U true x p = h x * p := by
    rw [hU, if_pos ⟨rfl, hx⟩]
  have hUU (b c : Bool) {x : M} (hb : x ∈ A b) (hc : x ∈ A c) {s : M → ℍ[ℝ]}
      (hs : F.IsSmoothAt s x) : F.IsSmoothAt (fun y => U b y ((U c y).symm (s y))) x := by
    have hn : ∀ᶠ y in 𝓝 x, y ∈ A b ∩ A c := inter_mem ((hA b).mem_nhds hb) ((hA c).mem_nhds hc)
    match b, c with
    | true, true | false, false => simpa using hs
    | true, false =>
      refine (isSmoothAt_mul (hh x ⟨hb, hc⟩).1 hs).congr_of_eventuallyEq ?_
      filter_upwards [hn] with y hy
      rw [hU2 hy, ← hU1 y ((U false y).symm (s y)), LinearIsometryEquiv.apply_symm_apply]
    | false, true =>
      have h0 {y : M} (hy : y ∈ A true ∩ A false) : h y ≠ 0 :=
        norm_ne_zero_iff.1 ((hh y hy).2.trans_ne one_ne_zero)
      refine (isSmoothAt_mul (isSmoothAt_inv (hh x ⟨hc, hb⟩).1 (h0 ⟨hc, hb⟩))
        hs).congr_of_eventuallyEq ?_
      filter_upwards [hn] with y hy
      rw [hU1, eq_inv_mul_iff_mul_eq₀ (h0 hy.symm), ← hU2 hy.symm,
        LinearIsometryEquiv.apply_symm_apply]
  let C : FrameCover I M n :=
    { Index := T.Index × Bool
      countable_index := have := T.countable_index; inferInstance
      source k := T.source k.1 ∩ A k.2
      isOpen_source k := (T.isOpen_source k.1).inter (hA k.2)
      exists_mem_source x := (hAB x).elim fun b hb => ⟨(T.index x, b), T.mem_source_index x, hb⟩
      frame k i x := ∑ j, T.turn k.1 x i j • T.frame j x
      isLocalFrameOn k := (T.isLocalFrameOn k.1).mono inter_subset_left
      exists_turn k l x _ _ := ⟨T.turn k.1 x * (T.turn l.1 x).transpose,
        mul_mem (T.turn_mem k.1 x) (transpose_mem (T.turn_mem l.1 x)), fun i => by
          rw [← sum_mul_smul, Matrix.mul_assoc, transpose_mul_of_mem (T.turn_mem l.1 x), mul_one]⟩ }
  let G (k : C.Index) (x : M) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := (U k.2 x).trans (F.turn k.1 x)
  have hG (k l : C.Index) (p : ℍ[ℝ]) : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun x => (G l x).symm.trans (G k x) p) (C.source k ∩ C.source l) := fun x hx => by
    have hs : F.IsSmoothAt (fun y => (F.turn l.1 y).symm p) x :=
      (MetricBundle.isSmoothAt_iff hx.2.1).2 (contMDiffAt_const.congr_of_eventuallyEq
        (.of_forall fun y => (F.turn l.1 y).apply_symm_apply p))
    exact ((MetricBundle.isSmoothAt_iff hx.1.1).1 (hUU _ _ hx.1.2 hx.2.2 hs)).contMDiffWithinAt
  obtain ⟨B, hB, -⟩ := FrameCover.exists_bundleCover (C := C) hG fun k l m x p _ _ _ =>
      congrArg (G k x) ((G l x).symm_apply_apply _)
  refine ⟨C.toMetricFrame, B.toMetricBundle, fun b x => (G (C.first x) x).symm.trans (U b x),
    fun b x hx f => ?_, fun x hx p => (hU2 hx _).trans (congrArg (h x * ·) (hU1 x _).symm)⟩
  have hk : x ∈ C.source (T.index x, b) := ⟨T.mem_source_index x, hx⟩
  refine (MetricBundle.isSmoothAt_iff (F := B.toMetricBundle) hk).trans
    (EventuallyEq.contMDiffAt_iff ?_)
  filter_upwards [(C.isOpen_source _).mem_nhds hk] with y hy
  show B.turn _ y (f y) = _
  rw [B.turn_of_mem hy, hB]
  rfl

end FurtherProofs.InstantonKnot
