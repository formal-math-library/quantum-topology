/-
Twisted spaces with a turned frame.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.TorusTime
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Translations
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.NeckFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Reframe
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Spin
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.TurnedField

/-!
# Turned frames

The frame of a twisted space may be turned by a family of rotations which does not depend on the
time far out on the ends.

## Main definitions

* `FurtherProofs.PropertyP.TorusEnd.turned`: a torus end in a turned frame.
* `FurtherProofs.PropertyP.TwistedSpace.turned`: a twisted space with a turned frame.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]

/-- A torus end in a frame turned by rotations which do not depend on the time. -/
def TorusEnd.turned (Φ : TorusEnd e G) {D : M → Matrix (Fin 4) (Fin 4) ℝ}
    (hD : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => D x i j)
    (hD1 : ∀ x, D x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hDt : ∀ t y, 0 < t → D (Φ.toFun (t, y)) = D (Φ.toFun (1, y))) :
    TorusEnd (fun i x => ∑ j, D x i j • e j x) G where
  toFun := Φ.toFun
  length := Φ.length
  turn y := Φ.turn y * (D (Φ.toFun (1, y)))ᵀ
  shift := Φ.shift
  length_pos := Φ.length_pos
  contDiff_turn i j := by
    have h1 : ∀ k, ContDiff ℝ ∞ fun y => D (Φ.toFun (1, y)) j k := fun k => by
      have h2 : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) I ∞ fun y => Φ.toFun (1, y) :=
        Φ.contMDiffOn_toFun.comp_contMDiff (contDiff_prodMk_right 1).contMDiff fun _ =>
          show (0 : ℝ) < 1 from one_pos
      exact contMDiff_iff_contDiff.1 ((hD j k).comp h2)
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact ContDiff.sum fun k _ => (Φ.contDiff_turn i k).mul (h1 k)
  turn_mem y := mul_mem (Φ.turn_mem y) (by
    have h1 := Matrix.mem_specialOrthogonalGroup_iff.1 (hD1 (Φ.toFun (1, y)))
    refine Matrix.mem_specialOrthogonalGroup_iff.2 ⟨(Matrix.mem_orthogonalGroup_iff _ _).2 ?_, ?_⟩
    · rw [Matrix.transpose_transpose]
      exact (Matrix.mem_orthogonalGroup_iff' _ _).1 h1.1
    · rw [Matrix.det_transpose, h1.2])
  contMDiffOn_toFun := Φ.contMDiffOn_toFun
  mfderiv_toFun t y i ht := by
    have h1 := (Matrix.mem_orthogonalGroup_iff' _ _).1
      (Matrix.mem_specialOrthogonalGroup_iff.1 (hD1 (Φ.toFun (1, y)))).1
    rw [Φ.mfderiv_toFun t y i ht, sum_smul_sum_smul, hDt t y ht, mul_assoc, h1, mul_one]
  toFun_eq_iff := Φ.toFun_eq_iff
  smul_toFun := Φ.smul_toFun

/-- **Functions which do not depend on the time** far out on the ends have bounded derivatives
there. -/
theorem IsTorusTime.exists_frameDeriv_le [FiniteDimensional ℝ E] [IsManifold I ∞ M] {κ : Type*}
    [Finite κ] {τ : M → ℝ} {Φ : κ → TorusEnd e G} (h : IsTorusTime τ Φ)
    (he : IsLocalFrameOn I E ∞ e univ) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {w : M → V} (hw : ContMDiff I 𝓘(ℝ, V) ∞ w) {r : ℝ} (hr : 0 ≤ r) (hwt : ∀ k t t' y, r < t →
      r < t' → w ((Φ k).toFun (t, y)) = w ((Φ k).toFun (t', y))) :
    ∃ C, ∀ i x, r < τ x → ‖frameDeriv e i w x‖ ≤ C := by
  have h0 : r + 1 ∈ Ioi (0 : ℝ) := show 0 < r + 1 by linarith
  have h1 (k : κ) (i : Fin 4) : ∃ C, ∀ y, ‖frameDeriv e i w ((Φ k).toFun (r + 1, y))‖ ≤ C := by
    obtain ⟨C, hC⟩ := (h.isCompact_inter k isCompact_singleton
      (singleton_subset_iff.2 h0)).exists_bound_of_continuousOn
        (contMDiff_frameDeriv (i := i) (contMDiffOn_univ.1 (he.contMDiffOn i))
          hw).continuous.continuousOn
    refine ⟨C, fun y => hC _ ⟨⟨torusPoint (Φ k).length (r + 1, y), ?_, ?_⟩, h.height k _ y h0⟩⟩
    · exact torusPoint_mem_slab.2 h0
    · rw [TorusEnd.coord, torusCoord_torusPoint (Φ k).length_pos]
  choose C hC using h1
  have h2 (k : κ) (i : Fin 4) (t : ℝ) (y : Fin 3 → ℝ) (ht : r < t) :
      ‖frameDeriv e i w ((Φ k).toFun (t, y))‖ ≤ C k i := by
    obtain ⟨σ, hσ, hσs, hσt⟩ := h.exists_translation he (t - (r + 1))
    have h3 : σ ((Φ k).toFun (r + 1, y)) = (Φ k).toFun (t, y) := by
      rw [hσt k _ y h0 (by linarith), add_sub_cancel]
    have h4 : (Φ k).toFun (r + 1, y) ∈ σ.source := (hσs _).2 (by
      rw [h.height k _ y h0]
      exact ⟨h0, by linarith⟩)
    have h5 : w ∘ σ =ᶠ[𝓝 ((Φ k).toFun (r + 1, y))] w := by
      have h6 : r < τ ((Φ k).toFun (r + 1, y)) ∧
          r < τ ((Φ k).toFun (r + 1, y)) + (t - (r + 1)) := by
        rw [h.height k _ y h0]
        constructor <;> linarith
      filter_upwards [σ.open_source.mem_nhds h4,
        h.contMDiff.continuous.continuousAt.eventually_const_lt h6.1,
        (h.contMDiff.continuous.add continuous_const).continuousAt.eventually_const_lt h6.2]
        with z hz hz1 hz2
      obtain ⟨h7, h8⟩ := (hσs z).1 hz
      obtain ⟨l, v, hv⟩ := h.exists_eq z h7
      rw [Function.comp_apply, ← hv, hσt l _ v h7 h8]
      exact hwt l _ _ v hz2 hz1
    have h6 := hσ.frameDeriv_comp h4 i ((hw _).mdifferentiableAt (by simp))
    rw [h3] at h6
    rw [← h6, frameDeriv, h5.mfderiv_eq]
    exact hC k i y
  obtain ⟨B, hB⟩ := (finite_range fun p : κ × Fin 4 => C p.1 p.2).bddAbove
  refine ⟨B, fun i x hx => ?_⟩
  obtain ⟨k, y, hy⟩ := h.exists_eq x (hr.trans_lt hx)
  rw [← hy]
  exact (h2 k i _ y hx).trans (hB ⟨(k, i), rfl⟩)

/-- **Functions which do not depend on the time on the ends** have bounded derivatives. -/
theorem IsEndSystem.exists_frameDeriv_le [FiniteDimensional ℝ E] [IsManifold I ∞ M] {κ : Type*}
    [Finite κ] {τ : M → ℝ} {Φ : κ → TorusEnd e G} (h : IsEndSystem τ Φ)
    (he : IsLocalFrameOn I E ∞ e univ) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {w : M → V} (hw : ContMDiff I 𝓘(ℝ, V) ∞ w)
    (hwt : ∀ k t y, 0 < t → w ((Φ k).toFun (t, y)) = w ((Φ k).toFun (1, y))) :
    ∃ C, ∀ i x, ‖frameDeriv e i w x‖ ≤ C := by
  have h1 (i : Fin 4) : ∃ C, ∀ x, τ x ≤ 0 → ‖frameDeriv e i w x‖ ≤ C :=
    (h.isCompact_le 0).exists_bound_of_continuousOn (contMDiff_frameDeriv (contMDiffOn_univ.1
      (he.contMDiffOn i)) hw).continuous.continuousOn
  choose C hC using h1
  obtain ⟨B, hB⟩ := h.toIsTorusTime.exists_frameDeriv_le he hw le_rfl fun k t t' y ht ht' =>
    (hwt k t y ht).trans (hwt k t' y ht').symm
  refine ⟨max (∑ i, |C i|) B, fun i x => ?_⟩
  rcases le_or_gt (τ x) 0 with hx | hx
  · exact (hC i x hx).trans ((le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |C i|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ i)).trans (le_max_left _ _)))
  · exact (hB i x hx).trans (le_max_right _ _)

/-- The deformation operator stays complex linear in a turned frame. -/
theorem leftCommutator_turn_eq_zero [CompleteSpace E] [IsManifold I ∞ M]
    {he : IsLocalFrameOn I E ∞ e univ} {f : Fin 4 → (x : M) → TangentSpace I x}
    {hf : IsLocalFrameOn I E ∞ f univ} {R : M → Matrix (Fin 4) (Fin 4) ℝ} {s t : M → ℍ[ℝ]}
    (hR : ∀ x, R x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hfe : ∀ x i, f i x = ∑ j, R x i j • e j x) (hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s)
    (ht : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ t) (hst : ∀ x, t x = quaternionTurn (R x) (s x)) {x : M}
    (h : leftCommutator he s x = 0) : leftCommutator hf t x = 0 := by
  have hRx : ∀ x, frameMatrix he f x = R x := fun x => frameMatrix_eq he (hfe x)
  refine ContinuousLinearMap.ext fun a => ?_
  have h1 : a = formTurn (R x) (formTurn (R x)ᵀ a) := by
    rw [← formTurn_mul, (Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).1
      (Matrix.mem_specialOrthogonalGroup_iff.1 (hR x)).1]
    ext i : 1
    simp [formTurn_apply, Matrix.one_apply]
  have h2 := leftCommutator_turn (he := he) (hf := hf) (fun x => by rw [hRx]; exact hR x) hs ht
    (fun x => by rw [hRx, hst]) x (formTurn (R x)ᵀ a)
  rw [hRx, ← h1, h] at h2
  rw [h2]
  simp

/-- The deformation operator stays complex linear in a turned frame. -/
theorem leftCommutator_pairTurn [CompleteSpace E] [IsManifold I ∞ M]
    {he : IsLocalFrameOn I E ∞ e univ} {f : Fin 4 → (x : M) → TangentSpace I x}
    {hf : IsLocalFrameOn I E ∞ f univ} {u v s : M → ℍ[ℝ]} (hu : ∀ x, ‖u x‖ = 1)
    (hv : ∀ x, ‖v x‖ = 1) (hfe : ∀ x i, f i x = ∑ j, pairTurn (u x) (v x) i j • e j x)
    (hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s)
    (ht : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => u x * s x * star (u x)) {x : M}
    (h : leftCommutator he s x = 0) :
    leftCommutator hf (fun x => u x * s x * star (u x)) x = 0 :=
  leftCommutator_turn_eq_zero (fun x => pairTurn_mem (hu x) (hv x)) hfe hs ht
    (fun x => (quaternionTurn_pairTurn (hu x) (hv x) (s x)).symm) h

/-- The derivatives of a complex structure in a turned frame. -/
theorem norm_frameDeriv_pairTurn_le {f : Fin 4 → (x : M) → TangentSpace I x} {u v s : M → ℍ[ℝ]}
    {x : M} (hu : ‖u x‖ = 1) (hv : ‖v x‖ = 1) (hs : ‖s x‖ = 1)
    (hfe : ∀ i, f i x = ∑ j, pairTurn (u x) (v x) i j • e j x)
    (hu' : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ u) (hs' : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s) {B C : ℝ}
    (hB : ∀ j, ‖frameDeriv e j s x‖ ≤ B) (hC : ∀ j, ‖frameDeriv e j u x‖ ≤ C) (i : Fin 4) :
    ‖frameDeriv f i (fun x => u x * s x * star (u x)) x‖ ≤ 4 * (B + 2 * C) := by
  have h1 : ∀ j, ‖frameDeriv e j (fun x => u x * s x * star (u x)) x‖ ≤ B + 2 * C := fun j => by
    have h1 : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => u x * s x :=
      contDiff_mul.comp_contMDiff (hu'.prodMk_space hs')
    have h2 : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => star (u x) :=
      conjugation.contDiff.comp_contMDiff hu'
    have h4 := frameDeriv_fun_mul (e := e) (i := j) ((h1 x).mdifferentiableAt (by simp))
      ((h2 x).mdifferentiableAt (by simp))
    have h5 := frameDeriv_fun_mul (e := e) (i := j) ((hu' x).mdifferentiableAt (by simp))
      ((hs' x).mdifferentiableAt (by simp))
    have h6 := frameDeriv_clm_apply e j conjugation ((hu' x).mdifferentiableAt (by simp))
    have h7 : ‖frameDeriv e j (fun x => star (u x)) x‖ ≤ C := by
      refine (congrArg norm h6).trans_le ?_
      rw [conjugation_apply, norm_star]
      exact hC j
    rw [h4, h5]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_star, hu, hs, one_mul, one_mul, mul_one]
    have h8 := norm_add_le (u x * frameDeriv e j s x) (frameDeriv e j u x * s x)
    rw [norm_mul, norm_mul, hu, hs, one_mul, mul_one] at h8
    linarith [hC j, hB j]
  have h2 : frameDeriv f i (fun x => u x * s x * star (u x)) x =
      ∑ j, pairTurn (u x) (v x) i j • frameDeriv e j (fun x => u x * s x * star (u x)) x := by
    rw [frameDeriv, hfe, map_sum]
    exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
  rw [h2]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (B + 2 * C)
    fun j _ => ?_).trans_eq (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat]))
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (entry_norm_bound_of_unitary
    (Matrix.mem_specialOrthogonalGroup_iff.1 (pairTurn_mem hu hv)).1 i j)).trans (h1 j)

/-- The quaternion to which another one is carried by a rotation is a smooth function. -/
theorem contDiff_quaternionTurn :
    ContDiff ℝ ∞ fun p : (Fin 4 → Fin 4 → ℝ) × ℍ[ℝ] => quaternionTurn (Matrix.of p.1) p.2 := by
  let e := Quaternion.linearIsometryEquivTuple
  have h1 : ∀ k, ContDiff ℝ ∞ fun p : (Fin 4 → Fin 4 → ℝ) × ℍ[ℝ] => e p.2 k := fun k =>
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff.comp
      (e.contDiff.comp contDiff_snd)
  have h2 : ∀ i j, ContDiff ℝ ∞ fun p : (Fin 4 → Fin 4 → ℝ) × ℍ[ℝ] =>
      selfDualTurn (Matrix.of p.1) i j := fun i j => by
    have h : ∀ k l : Fin 4, ContDiff ℝ ∞ fun p : (Fin 4 → Fin 4 → ℝ) × ℍ[ℝ] => p.1 k l :=
      fun k l => by fun_prop
    exact (((h _ _).mul (h _ _)).sub ((h _ _).mul (h _ _))).add
      (((h _ _).mul (h _ _)).sub ((h _ _).mul (h _ _)))
  have h3 : ∀ i, ContDiff ℝ ∞ fun p : (Fin 4 → Fin 4 → ℝ) × ℍ[ℝ] =>
      (selfDualTurn (Matrix.of p.1) *ᵥ ![p.2.imI, p.2.imJ, p.2.imK]) i := fun i => by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    exact (((h2 i 0).mul (h1 1)).add ((h2 i 1).mul (h1 2))).add ((h2 i 2).mul (h1 3))
  refine e.toContinuousLinearEquiv.comp_contDiff_iff.1 (contDiff_euclidean.2 fun k => ?_)
  fin_cases k
  exacts [h1 0, h3 0, h3 1, h3 2]

namespace TwistedSpace

variable (X : TwistedSpace) {D : X → Matrix (Fin 4) (Fin 4) ℝ}

/-- An invariant family of rotations which does not depend on the time on the ends. -/
structure IsEndRotation (D : X → Matrix (Fin 4) (Fin 4) ℝ) : Prop where
  contMDiff (i j : Fin 4) : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ fun x => D x i j
  mem (x : X) : D x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ
  smul (g : Fin 2 → ℤˣ) (x : X) : D (g • x) = D x
  apply_toFun (k : Fin X.card) (t : ℝ) (y : Fin 3 → ℝ) : 0 < t →
    D ((X.ends k).toFun (t, y)) = D ((X.ends k).toFun (1, y))

variable {X}

namespace IsEndRotation

variable (hD : X.IsEndRotation D)
include hD

theorem isLocalFrameOn : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞
    (fun i x => ∑ j, D x i j • X.frame j x) univ :=
  (isLocalFrameOn_sum_smul X.isLocalFrameOn hD.contMDiff fun x => by
    rw [(Matrix.mem_specialOrthogonalGroup_iff.1 (hD.mem x)).2]
    norm_num).1

theorem isTwist : IsTwist (fun i x => ∑ j, D x i j • X.frame j x) pairTwist where
  contMDiff_smul := X.isTwist.contMDiff_smul
  eq_one_of_smul_eq := X.isTwist.eq_one_of_smul_eq
  mfderiv_smul g i x := by
    rw [map_sum, hD.smul]
    exact Finset.sum_congr rfl fun j _ => by rw [_root_.map_smul, X.isTwist.mfderiv_smul]
  norm_eq_one := X.isTwist.norm_eq_one
  mul := X.isTwist.mul

theorem isComplexField : IsComplexField hD.isLocalFrameOn (Fin 2 → ℤˣ)
    fun x => quaternionTurn (D x) (X.complexField x) := by
  have hs := X.isComplexField
  let F (p : (Fin 4 → Fin 4 → ℝ) × ℍ[ℝ]) : ℍ[ℝ] := quaternionTurn (Matrix.of p.1) p.2
  let w (x : X) : (Fin 4 → Fin 4 → ℝ) × ℍ[ℝ] := (D x, X.complexField x)
  have hDs : ContMDiff (𝓡 4) 𝓘(ℝ, Fin 4 → Fin 4 → ℝ) ∞ fun x i j => D x i j :=
    contMDiff_pi_space.2 fun i => contMDiff_pi_space.2 fun j => hD.contMDiff i j
  have hw : ContMDiff (𝓡 4) 𝓘(ℝ, (Fin 4 → Fin 4 → ℝ) × ℍ[ℝ]) ∞ w :=
    hDs.prodMk_space hs.contMDiff
  have h2 : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => quaternionTurn (D x) (X.complexField x) :=
    contDiff_quaternionTurn.comp_contMDiff hw
  refine ⟨h2, fun x => ?_, fun g x => by rw [hD.smul, hs.smul], ?_, ?_⟩
  · rw [← quaternionTurn_mul (hD.mem x), hs.mul_self, quaternionTurn_neg_one]
  · obtain ⟨C, hC⟩ := X.isEndSystem.exists_frameDeriv_le X.isLocalFrameOn hDs
      fun k t y ht => hD.apply_toFun k t y ht
    obtain ⟨B, hB⟩ := hs.exists_bound
    obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : (Fin 4 → Fin 4 → ℝ) × ℍ[ℝ]) 1
      ).exists_bound_of_continuousOn
        (contDiff_quaternionTurn.continuous_fderiv (by simp)).continuousOn
    have hD1 : ∀ x i j, |D x i j| ≤ 1 := fun x => entry_norm_bound_of_unitary
      (Matrix.mem_specialOrthogonalGroup_iff.1 (hD.mem x)).1
    have h3 : ∀ i x, ‖frameDeriv X.frame i (fun x => quaternionTurn (D x) (X.complexField x)) x‖ ≤
        A * max C B := fun i x => by
      have h4 := hw.mdifferentiable (by simp) x
      have h5 : HasFDerivAt F (fderiv ℝ F (w x)) (w x) :=
        (contDiff_quaternionTurn.differentiable (by simp) _).hasFDerivAt
      have h6 : ‖frameDeriv X.frame i w x‖ ≤ max C B := by
        refine max_le_max ?_ ?_
        · exact (congrArg norm (frameDeriv_clm_apply X.frame i
            (ContinuousLinearMap.fst ℝ (Fin 4 → Fin 4 → ℝ) ℍ[ℝ]) h4)).symm.trans_le (hC i x)
        · exact (congrArg norm (frameDeriv_clm_apply X.frame i
            (ContinuousLinearMap.snd ℝ (Fin 4 → Fin 4 → ℝ) ℍ[ℝ]) h4)).symm.trans_le (hB i x)
      have h7 : w x ∈ Metric.closedBall (0 : (Fin 4 → Fin 4 → ℝ) × ℍ[ℝ]) 1 := by
        rw [mem_closedBall_zero_iff]
        refine max_le ?_ (hs.norm_eq_one x).le
        exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i =>
          (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => hD1 x i j
      have h8 := hA _ h7
      refine (congrArg (norm : ℍ[ℝ] → ℝ) (DFunLike.congr_fun (h5.hasMFDerivAt.comp x
        h4.hasMFDerivAt).mfderiv (X.frame i x))).trans_le ?_
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul h8 h6 (norm_nonneg _)
        ((norm_nonneg _).trans h8))
    refine ⟨4 * (A * max C B), fun i x => ?_⟩
    have h4 : frameDeriv (fun i x => ∑ j, D x i j • X.frame j x) i
        (fun x => quaternionTurn (D x) (X.complexField x)) x =
          ∑ j, D x i j • frameDeriv X.frame j
            (fun x => quaternionTurn (D x) (X.complexField x)) x := by
      rw [frameDeriv, map_sum]
      exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
    rw [h4]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (A * max C B)
      fun j _ => ?_).trans_eq (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat]))
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hD1 x i j)).trans (h3 j x)
  · refine HasCompactSupport.intro hs.hasCompactSupport.isCompact fun x hx => ?_
    exact leftCommutator_turn_eq_zero hD.mem (fun _ _ => rfl) hs.contMDiff h2 (fun _ => rfl)
      (image_eq_zero_of_notMem_tsupport hx)

end IsEndRotation

/-- The twisted space `X` with the frame turned by the rotations `D`. -/
def turned (hD : X.IsEndRotation D) : TwistedSpace where
  carrier := X
  frame i x := ∑ j, D x i j • X.frame j x
  isLocalFrameOn := hD.isLocalFrameOn
  isTwist := hD.isTwist
  time := X.time
  card := X.card
  ends k := (X.ends k).turned hD.contMDiff hD.mem (hD.apply_toFun k)
  isEndSystem :=
    { contMDiff := X.isEndSystem.contMDiff
      isCompact_le := X.isEndSystem.isCompact_le
      smul := X.isEndSystem.smul
      height := X.isEndSystem.height
      exists_eq := X.isEndSystem.exists_eq
      disjoint := X.isEndSystem.disjoint }
  complexField x := quaternionTurn (D x) (X.complexField x)
  isComplexField := hD.isComplexField

end TwistedSpace

end FurtherProofs.PropertyP
