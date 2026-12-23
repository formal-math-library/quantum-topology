/-
Spin-c structures for metrics whose frames differ by factors.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Structures
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Metrics
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.TimeChange

/-!
# Spin-c structures for scaled frames

Let the frames of two metrics on a four-manifold differ by positive factors, as after a change of
the time on a neck.  Then spin-c structures for the two metrics are isomorphic if they have the same
smooth spinors, up to a function of length one.  This is a local condition.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.IsScaledAt S' S j g x`: near `x` the map `j` carries the
  structure `S'` to `S`, and the frames to multiples.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.IsScaledAt.comp_time`: a change of the time on a
  cylinder.
* `FurtherProofs.MonopoleKnot.SpincBundle.agreesAlong_of_isScaledAt`: such structures agree.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix MatrixOrder
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T T' : MetricFrame I M 4}

/-- A metric whose frame has the directions of the given one is a stretched metric. -/
theorem exists_stretch_frame_eq (h : T'.IsPositive T (.refl M))
    (hc : ∀ x, ∃ c : Fin 4 → ℝ, (∀ i, 0 < c i) ∧ ∀ i, T'.frame i x = c i • T.frame i x) :
    ∃ G : T.Stretch, (∀ x, (G.toFun x).PosDef) ∧ (T.stretch G).frame = T'.frame := by
  obtain ⟨G, hG, hT, -⟩ := MetricFrame.exists_isIsometry_stretch_refl h
  refine ⟨G, hG, funext₂ fun i x => ?_⟩
  obtain ⟨c, hc0, hc⟩ := hc x
  obtain ⟨R, hR, hR'⟩ := hT.exists_turn x (mem_univ x)
  have hD : (Matrix.diagonal c).PosDef := Matrix.PosDef.diagonal hc0
  have hRG : R * G.toFun x = Matrix.diagonal c := by
    have h1 : (Matrix.diagonal c)⁻¹ * (R * G.toFun x) = 1 :=
      MetricFrame.eq_one_of_sum_smul_frame (T := T) (x := x) fun i => by
        have h2 (i : Fin 4) : ∑ l, (R * G.toFun x) i l • T.frame l x =
            ∑ l, Matrix.diagonal c i l • T.frame l x := by
          have h2 : mfderiv I I id x (T'.frame i x) = ∑ l, R i l • (T.stretch G).frame l x := hR' i
          rw [mfderiv_id] at h2
          rw [sum_mul_smul]
          refine h2.symm.trans ((hc i).trans ?_)
          simp [Matrix.diagonal_apply]
        rw [sum_mul_smul]
        simp only [h2]
        rw [← sum_mul_smul, Matrix.nonsing_inv_mul _ hD.det_pos.ne'.isUnit]
        simp [Matrix.one_apply]
    calc R * G.toFun x = Matrix.diagonal c * ((Matrix.diagonal c)⁻¹ * (R * G.toFun x)) := by
          rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hD.det_pos.ne'.isUnit, one_mul]
      _ = _ := by rw [h1, mul_one]
  have hGD : G.toFun x = Matrix.diagonal c := by
    have hGT : (G.toFun x)ᵀ = G.toFun x := by simpa using (hG x).isHermitian.eq
    have h1 : G.toFun x * G.toFun x = Matrix.diagonal c * Matrix.diagonal c := by
      calc G.toFun x * G.toFun x = (R * G.toFun x)ᵀ * (R * G.toFun x) := by
            rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Rᵀ,
              transpose_mul_of_mem hR, one_mul, hGT]
        _ = _ := by rw [hRG, Matrix.diagonal_transpose]
    rw [← CFC.sqrt_mul_self (G.toFun x) (hG x).posSemidef.nonneg, h1,
      CFC.sqrt_mul_self _ hD.posSemidef.nonneg]
  show ∑ l, G.toFun x i l • T.frame l x = _
  rw [hGD, hc]
  simp [Matrix.diagonal_apply]

variable [CompleteSpace E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] {T₀ : MetricFrame I' N 4} {S₀ : SpincBundle T₀}
  {S : SpincBundle T} {S' : SpincBundle T'} {j : N → M} {g f : N → ℂ} {x : N}

namespace SpincBundle

/-- Near `x` the function `g` carries the spinors of `S` to those of `S₀` along the map `j`, which
carries the vectors of the frame to positive multiples. -/
structure IsScaledAt (S₀ : SpincBundle T₀) (S : SpincBundle T) (j : N → M) (g : N → ℂ) (x : N) :
    Prop where
  mdifferentiableAt : MDifferentiableAt I' I j x
  exists_factor : ∃ c : Fin 4 → ℝ, (∀ i, 0 < c i) ∧
    ∀ i, mfderiv I' I j x (T₀.frame i x) = c i • T.frame i (j x)
  isSmoothAt_iff (φ : M → ℍ[ℝ]) :
    S₀.plus.IsSmoothAt (fun y => phase (g y) (φ (j y))) x ↔ S.plus.IsSmoothAt φ (j x)

/-- Isomorphisms do not change the frames. -/
theorem IsIso.isScaledAt {j : OpenPartialHomeomorph N M} (h : S₀.IsIso S j g) (hx : x ∈ j.source) :
    S₀.IsScaledAt S j g x where
  mdifferentiableAt := (h.contMDiffAt hx).mdifferentiableAt (by simp)
  exists_factor := ⟨1, fun _ => one_pos, fun i =>
    (h.mfderiv_frame i x hx).trans (one_smul ℝ _).symm⟩
  isSmoothAt_iff φ := h.isSmoothAt_iff φ x hx

namespace IsScaledAt

/-- Only the maps near the point matter. -/
theorem congr (h : S₀.IsScaledAt S j g x) {i : N → M} (hi : i =ᶠ[𝓝 x] j) (hf : f =ᶠ[𝓝 x] g) :
    S₀.IsScaledAt S i f x where
  mdifferentiableAt := h.mdifferentiableAt.congr_of_eventuallyEq hi
  exists_factor := by
    obtain ⟨c, hc, h1⟩ := h.exists_factor
    refine ⟨c, hc, fun l => ?_⟩
    rw [hi.mfderiv_eq]
    exact (h1 l).trans (congrArg (fun y => (c l • T.frame l y : E)) hi.eq_of_nhds.symm)
  isSmoothAt_iff φ := by
    have h1 : (fun y => phase (f y) (φ (i y))) =ᶠ[𝓝 x] fun y => phase (g y) (φ (j y)) := by
      filter_upwards [hi, hf] with y hy hy'
      rw [hy, hy']
    rw [hi.eq_of_nhds, ← h.isSmoothAt_iff]
    exact ⟨fun h => h.congr_of_eventuallyEq h1.symm, fun h => h.congr_of_eventuallyEq h1⟩

/-- Structures for two metrics which come from a third one along the same map. -/
theorem id_of_common (h' : S₀.IsScaledAt S' j f x) (h : S₀.IsScaledAt S j g x) {γ : M → ℂ}
    (hγ : ∀ᶠ y in 𝓝 x, f y * γ (j y) = g y) : S'.IsScaledAt S id γ (j x) where
  mdifferentiableAt := mdifferentiableAt_id
  exists_factor := by
    obtain ⟨c', hc', h1'⟩ := h'.exists_factor
    obtain ⟨c, hc, h1⟩ := h.exists_factor
    refine ⟨fun i => (c' i)⁻¹ * c i, fun i => mul_pos (inv_pos.2 (hc' i)) (hc i), fun i => ?_⟩
    have h2 : T'.frame i (j x) = (c' i)⁻¹ • mfderiv I' I j x (T₀.frame i x) := by
      rw [h1', smul_smul, inv_mul_cancel₀ (hc' i).ne', one_smul]
    rw [mfderiv_id, mul_smul]
    exact h2.trans (congrArg _ (h1 i))
  isSmoothAt_iff φ := by
    rw [← h'.isSmoothAt_iff]
    refine Iff.trans ?_ (h.isSmoothAt_iff φ)
    have h1 : (fun y => phase (f y) (phase (γ (j y)) (φ (id (j y))))) =ᶠ[𝓝 x]
        fun y => phase (g y) (φ (j y)) := by
      filter_upwards [hγ] with y hy
      rw [← phase_mul, hy]
      rfl
    exact ⟨fun h => h.congr_of_eventuallyEq h1.symm, fun h => h.congr_of_eventuallyEq h1⟩

/-- **A cylinder does not see a change of the time.** -/
theorem comp_time {N : SliceDatum} {j : ℝ × N.Slice → M} {g : ℝ × N.Slice → ℂ}
    {θ : OpenPartialHomeomorph ℝ ℝ} (hθ : ContDiffOn ℝ ∞ θ θ.source)
    (hθ' : ContDiffOn ℝ ∞ θ.symm θ.target) {p : ℝ × N.Slice} (hp : p.1 ∈ θ.source)
    (hd : 0 < deriv θ p.1) (h : N.spinc.IsScaledAt S j g (θ p.1, p.2)) :
    N.spinc.IsScaledAt S (fun q => j (θ q.1, q.2)) (fun q => g (θ q.1, q.2)) p := by
  set τ := θ.prod (.refl N.Slice)
  have hτp : p ∈ τ.source := ⟨hp, mem_univ _⟩
  have hτ : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ τ p :=
    (hθ.contMDiffOn.prodMap contMDiffOn_id).contMDiffAt (τ.open_source.mem_nhds hτp)
  have hτ' : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ τ.symm (τ p) :=
    (hθ'.contMDiffOn.prodMap contMDiffOn_id).contMDiffAt
      (τ.open_target.mem_nhds (τ.map_source hτp))
  have hd' := (hθ.contDiffAt (θ.open_source.mem_nhds hp)).differentiableAt (n := ∞) (by simp)
  have h1 : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) τ p = _ :=
    (hd'.mdifferentiableAt.hasMFDerivAt.prodMap
      (mdifferentiableAt_id (I := 𝓡 3) (x := p.2)).hasMFDerivAt).mfderiv
  have h2 := mfderiv_comp p h.mdifferentiableAt (hτ.mdifferentiableAt (by simp))
  refine ⟨h.mdifferentiableAt.comp p (hτ.mdifferentiableAt (by simp)), ?_, fun φ => ?_⟩
  · obtain ⟨c, hc, h3⟩ := h.exists_factor
    have h4 (i : Fin 4) : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) I (j ∘ τ) p (N.metric.cylinder.frame i p) =
        mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) I j (τ p) (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3))
          (𝓘(ℝ, ℝ).prod (𝓡 3)) τ p (N.metric.cylinder.frame i p)) := by
      rw [h2]
      rfl
    have h5 (v : ℝ × EuclideanSpace ℝ (Fin 3)) :
        mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) τ p v = (deriv θ p.1 * v.1, v.2) := by
      rw [h1]
      refine Prod.ext ?_ ?_
      · exact (congrArg (fun L : ℝ →L[ℝ] ℝ => L v.1) mfderiv_eq_fderiv).trans
          ((fderiv_eq_smul_deriv v.1).trans (mul_comm _ _))
      · show mfderiv (𝓡 3) (𝓡 3) id p.2 v.2 = _
        rw [mfderiv_id]
        rfl
    refine ⟨Fin.cons (deriv θ p.1 * c 0) fun i => c i.succ, Fin.cases (mul_pos hd (hc 0)) fun i =>
      hc i.succ, fun i => (h4 i).trans ?_⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · have h6 : (deriv θ p.1 * (1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) =
          deriv θ p.1 • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) := by simp
      refine (congrArg (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) I j (τ p)) ((h5 _).trans h6)).trans ?_
      refine (map_smul (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) I j (τ p)) _ _).trans ?_
      exact (congrArg (deriv θ p.1 • ·) (h3 0)).trans (mul_smul _ _ _).symm
    · have h6 : (deriv θ p.1 * (0 : ℝ), (N.frame i p.2 : EuclideanSpace ℝ (Fin 3))) =
          ((0 : ℝ), (N.frame i p.2 : EuclideanSpace ℝ (Fin 3))) := by simp
      refine (congrArg (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) I j (τ p)) ((h5 _).trans h6)).trans ?_
      exact h3 i.succ
  · refine Iff.trans ?_ (h.isSmoothAt_iff φ)
    obtain ⟨k, hk⟩ := N.metric.exists_mem_source p.2
    set u : ℝ × N.Slice → ℍ[ℝ] := fun y => phase (g y) (φ (j y))
    refine (MetricBundle.isSmoothAt_iff (F := N.spinc.plus) (k := k) hk).trans
      (Iff.trans ?_ (MetricBundle.isSmoothAt_iff (F := N.spinc.plus) (x := (θ p.1, p.2))
        (k := k) hk).symm)
    change ContMDiffAt _ _ _ (N.spinc.plus.read (T := N.metric.cylinder) k u ∘ τ) p ↔
      ContMDiffAt _ _ _ (N.spinc.plus.read (T := N.metric.cylinder) k u) (τ p)
    refine ⟨fun h => ?_, fun h => h.comp p hτ⟩
    have h3 := ContMDiffAt.comp (τ p) (by rwa [τ.left_inv hτp]) hτ'
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [τ.open_target.mem_nhds (τ.map_source hτp)] with q hq
    exact congrArg _ (τ.right_inv hq).symm

end IsScaledAt

/-- **Structures for scaled frames agree** if they have the same smooth spinors, up to a function of
length one. -/
theorem agreesAlong_of_isScaledAt {γ : M → ℂ} (hγ : ∀ x, ‖γ x‖ = 1)
    (h : ∀ x, S'.IsScaledAt S id γ x) :
    T'.IsPositive T (.refl M) ∧ S'.AgreesAlong S (.refl M) := by
  have hc (x : M) : ∃ c : Fin 4 → ℝ, (∀ i, 0 < c i) ∧ ∀ i, T'.frame i x = c i • T.frame i x := by
    obtain ⟨c, hc, h1⟩ := (h x).exists_factor
    refine ⟨c, hc, fun i => ?_⟩
    have h2 := h1 i
    rwa [mfderiv_id] at h2
  have hT : T'.IsPositive T (.refl M) := ⟨contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn,
    fun x _ => by
      obtain ⟨c, hc, h1⟩ := hc x
      refine ⟨Matrix.diagonal c, (Matrix.PosDef.diagonal hc).det_pos, fun i => ?_⟩
      show mfderiv I I id x (T'.frame i x) = ∑ l, Matrix.diagonal c i l • T.frame l x
      rw [mfderiv_id]
      exact (h1 i).trans (by simp [Matrix.diagonal_apply])⟩
  obtain ⟨G, hG, hG'⟩ := exists_stretch_frame_eq hT hc
  obtain ⟨A, hA, hA'⟩ := exists_spinTurn (M := M) (R := fun _ => 1) (fun _ => one_mem _)
    fun i j => measurable_const
  refine ⟨hT, G, A, γ, hG, MetricFrame.isIdentification_refl_iff.2 (funext₂ fun i x => ?_),
    fun x _ => hγ x, fun φ x _ => ?_⟩
  · show _ = ∑ l, A.matrix x i l • (T.stretch G).frame l x
    rw [hG', hA]
    simp [Matrix.one_apply]
  · refine ((h x).isSmoothAt_iff φ).trans (Iff.trans (Eq.to_iff (congrArg (S.plus.IsSmoothAt · x)
      (funext fun y => ?_))) (Iff.rfl : _ ↔ S.plus.IsSmoothAt (fun y => star (A.left y : ℍ[ℝ]) *
        φ y) x))
    rw [(hA' y rfl).1]
    simp

end SpincBundle

end FurtherProofs.MonopoleKnot
