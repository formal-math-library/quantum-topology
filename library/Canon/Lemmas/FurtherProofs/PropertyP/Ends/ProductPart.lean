/-
Parts of a framed four-manifold which are products of an interval with a closed three-manifold.
-/
import Canon.Lemmas.Manifold.FrameChange
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.Forms
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.TurnedDeformation
import Canon.Lemmas.FurtherProofs.PropertyP.Index.RelatedFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Index.SliceField
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductPart.Core

/-!
# Product parts

The ends and the necks of a framed four-manifold are products of an interval of times with a closed
three-manifold `N`, which need not be connected.  The frame of the four-manifold may turn against
that of the product, by rotations which do not depend on the time.  On such a part the deformation
operator is `d/dt` plus an operator on the slices.

## Main definitions

* `FurtherProofs.PropertyP.IsProductPart`: products of an open set of times and a manifold.

## Main results

* `FurtherProofs.PropertyP.IsProductPart.exists_mono`: parts of a product part.
* `FurtherProofs.PropertyP.IsProductPart.formTurn_deformation`: the deformation operator.
-/

open scoped Manifold ContDiff Topology Quaternion Matrix
open Set Manifold
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The part of the manifold `M` where `τ` lies in `S` is the product of `S` with the manifold `N`,
with the coordinates `j`: the frame of the product is that of `M` up to the rotations `R`, which do
not depend on the time, and the group acts on the slices. -/
structure IsProductPart (G : Type*) [Group G] [MulAction G N] [MulAction G M]
    (f : Fin 3 → (y : N) → TangentSpace J y) (e : Fin 4 → (x : M) → TangentSpace I x) (S : Set ℝ)
    (τ : M → ℝ) (R : N → Matrix (Fin 4) (Fin 4) ℝ) (j : OpenPartialHomeomorph (ℝ × N) M) :
    Prop where
  source_eq : j.source = S ×ˢ univ
  target_eq : j.target = {x | τ x ∈ S}
  contMDiffOn : ContMDiffOn (𝓘(ℝ, ℝ).prod J) I ∞ j j.source
  contMDiffOn_symm : ContMDiffOn I (𝓘(ℝ, ℝ).prod J) ∞ j.symm j.target
  contMDiff_turn (i k : Fin 4) : ContMDiff J 𝓘(ℝ) ∞ fun y => R y i k
  turn_mem (y : N) : R y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ
  mfderiv_eq (p : ℝ × N) (i : Fin 4) : p.1 ∈ S →
    mfderiv (𝓘(ℝ, ℝ).prod J) I j p (cylinderFrame f i p) = ∑ k, R p.2 i k • e k (j p)
  height (p : ℝ × N) : p.1 ∈ S → τ (j p) = p.1
  smul (g : G) (t : ℝ) (y : N) : t ∈ S → j (t, g • y) = g • j (t, y)

variable {f : Fin 3 → (y : N) → TangentSpace J y} {R : N → Matrix (Fin 4) (Fin 4) ℝ}

/-- The turned frame is a frame. -/
theorem isLocalFrameOn_turnedFrame [IsManifold J ∞ N] (hf : IsLocalFrameOn J E' ∞ f univ)
    (hR : ∀ i k, ContMDiff J 𝓘(ℝ) ∞ fun y => R y i k)
    (hR' : ∀ y, R y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) :
    IsLocalFrameOn (𝓘(ℝ, ℝ).prod J) (ℝ × E') ∞ (turnedFrame f R) univ := by
  have hdet : ∀ y, IsUnit (R y)ᵀ.det := fun y => by
    rw [Matrix.det_transpose, (Matrix.mem_specialOrthogonalGroup_iff.1 (hR' y)).2]
    exact isUnit_one
  have hF := isLocalFrameOn_cylinderFrame hf
  exact
    { linearIndependent := fun {p} hp =>
        (isLocalFrameOn_matrix_smul hF (hdet p.2)).linearIndependent hp
      generating := fun {p} hp => (isLocalFrameOn_matrix_smul hF (hdet p.2)).generating hp
      contMDiffOn := fun k => ContMDiffOn.sum_section fun i _ =>
        ((hR i k).comp contMDiff_snd).contMDiffOn.smul_section (hF.contMDiffOn i) }

/-- The rows of a rotation are orthonormal. -/
theorem sum_row_mul_row {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (i l : Fin 4) :
    ∑ k, A i k * A l k = if i = l then 1 else 0 := by
  have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).1
    (Matrix.mem_specialOrthogonalGroup_iff.1 hA).1) i) l
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  exact h

/-- The fields of the cylinder in the turned frame. -/
theorem cylinderFrame_eq_sum (hR' : ∀ y, R y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (i : Fin 4) (p : ℝ × N) :
    cylinderFrame f i p = ∑ k, R p.2 i k • turnedFrame f R k p := by
  simp only [turnedFrame, Finset.smul_sum, smul_smul, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, sum_row_mul_row (hR' _), ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

namespace IsProductPart

variable {G : Type*} [Group G] [MulAction G N] [MulAction G M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {S : Set ℝ} {τ : M → ℝ}
  {j : OpenPartialHomeomorph (ℝ × N) M} (h : IsProductPart G f e S τ R j) {p : ℝ × N}
include h

theorem mem_source (hp : p.1 ∈ S) : p ∈ j.source := by
  rw [h.source_eq]
  exact ⟨hp, mem_univ _⟩

/-- The times near those of the product part belong to it. -/
theorem eventually_mem (hp : p.1 ∈ S) : ∀ᶠ q in 𝓝 p, q.1 ∈ S := by
  filter_upwards [j.open_source.mem_nhds (h.mem_source hp)] with q hq
  rw [h.source_eq] at hq
  exact hq.1

theorem contMDiffAt (hp : p.1 ∈ S) : ContMDiffAt (𝓘(ℝ, ℝ).prod J) I ∞ j p :=
  h.contMDiffOn.contMDiffAt (j.open_source.mem_nhds (h.mem_source hp))

/-- The time of a point of the product part is its first coordinate. -/
theorem symm_fst {x : M} (hx : τ x ∈ S) : (j.symm x).1 = τ x := by
  have h1 : x ∈ j.target := h.target_eq.superset hx
  have h2 := j.map_target h1
  rw [h.source_eq] at h2
  rw [← h.height _ h2.1, j.right_inv h1]

/-- A product part for fewer times. -/
theorem exists_mono {S' : Set ℝ} (hS' : IsOpen S') (hS : S' ⊆ S) :
    ∃ j' : OpenPartialHomeomorph (ℝ × N) M, IsProductPart G f e S' τ R j' ∧ ∀ p, j' p = j p := by
  have h1 : (S' ×ˢ univ : Set (ℝ × N)) ⊆ j.source := by
    rw [h.source_eq]
    exact prod_mono hS Subset.rfl
  have h2 : (j.restrOpen (S' ×ˢ univ) (hS'.prod isOpen_univ)).source = S' ×ˢ univ := by
    rw [OpenPartialHomeomorph.restrOpen_source, inter_eq_right.2 h1]
  have h3 : (j.restrOpen (S' ×ˢ univ) (hS'.prod isOpen_univ)).target = {x | τ x ∈ S'} := by
    ext x
    refine ⟨fun hx => ?_, fun hx => ⟨h.target_eq.superset (hS hx), ?_, mem_univ _⟩⟩
    · show τ x ∈ S'
      rw [← h.symm_fst (h.target_eq.subset hx.1)]
      exact hx.2.1
    · rw [h.symm_fst (hS hx)]
      exact hx
  exact ⟨j.restrOpen (S' ×ˢ univ) (hS'.prod isOpen_univ),
    ⟨h2, h3, h.contMDiffOn.mono inter_subset_left, h.contMDiffOn_symm.mono inter_subset_left,
      h.contMDiff_turn, h.turn_mem, fun p i hp => h.mfderiv_eq p i (hS hp),
      fun p hp => h.height p (hS hp), fun g t y ht => h.smul g t y (hS ht)⟩, fun _ => rfl⟩

/-- The coordinates carry the turned frame to that of the manifold. -/
theorem mfderiv_turnedFrame (hp : p.1 ∈ S) (k : Fin 4) :
    mfderiv (𝓘(ℝ, ℝ).prod J) I j p (turnedFrame f R k p) = e k (j p) := by
  rw [turnedFrame, map_sum]
  simp only [map_smul, h.mfderiv_eq p _ hp, Finset.smul_sum, smul_smul, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, sum_column_mul_column (h.turn_mem _), ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- Derivatives of functions on the end. -/
theorem frameDeriv_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (hp : p.1 ∈ S)
    {w : M → V} (hw : MDifferentiableAt I 𝓘(ℝ, V) w (j p)) (k : Fin 4) :
    frameDeriv (turnedFrame f R) k (fun p => w (j p)) p = frameDeriv e k w (j p) := by
  unfold frameDeriv
  rw [show (fun p => w (j p)) = w ∘ j from rfl,
    mfderiv_comp p hw ((h.contMDiffAt hp).mdifferentiableAt (by simp))]
  exact congrArg (mfderiv I 𝓘(ℝ, V) w (j p)) (h.mfderiv_turnedFrame hp k)

variable [IsManifold J ∞ N]

/-- The turned frame is a frame. -/
theorem isLocalFrameOn (hf : IsLocalFrameOn J E' ∞ f univ) :
    IsLocalFrameOn (𝓘(ℝ, ℝ).prod J) (ℝ × E') ∞ (turnedFrame f R) univ :=
  isLocalFrameOn_turnedFrame hf h.contMDiff_turn h.turn_mem

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
  (hf : IsLocalFrameOn J E' ∞ f univ) (he : IsLocalFrameOn I E ∞ e univ)

/-- Structure functions on the end. -/
theorem structureFunction_eq (hp : p.1 ∈ S) (i k l : Fin 4) :
    structureFunction (h.isLocalFrameOn hf) i k l p = structureFunction he i k l (j p) := by
  refine structureFunction_eq_of_mfderiv he _ (h.contMDiffAt hp) ?_ i k l
  filter_upwards [h.eventually_mem hp] with q hq
  exact h.mfderiv_turnedFrame hq

/-- **The deformation operator on the end**, in the turned frame. -/
theorem deformation_comp (hp : p.1 ∈ S) (A a : Fin 4 → M → ℍ[ℝ])
    (ha : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (a i) (j p)) (i : Fin 4) :
    deformation (h.isLocalFrameOn hf) (fun i p => A i (j p)) (fun i p => a i (j p)) i p =
      deformation he A a i (j p) := by
  have h1 : ∀ k l, frameDeriv (turnedFrame f R) k (fun p => a l (j p)) p =
      frameDeriv e k (a l) (j p) := fun k l => h.frameDeriv_comp hp (ha l) k
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [deformation, Fin.cons_zero, covDivergence, frameDivergence, h1,
      h.structureFunction_eq hf he hp]
  · simp only [deformation, Fin.cons_succ, selfDual, covExtDeriv, extDeriv, h1,
      h.structureFunction_eq hf he hp]

variable [BoundarylessManifold J N] [CompactSpace N] [T2Space N]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [BoundarylessManifold J N] [CompactSpace N]
  [T2Space N] [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- Forms in the frame of the product are smooth. -/
theorem contMDiffAt_formTurn (hp : p.1 ∈ S) {w : M → FormSpace}
    (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, FormSpace) ∞ (fun p => formTurn (R p.2) (w (j p))) p := by
  have h1 : ∀ k, ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p => w (j p) k) p := fun k =>
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) k).contDiff.comp_contMDiff hw _).comp p
      (h.contMDiffAt hp)
  have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, Fin 4 → ℍ[ℝ]) ∞
      (fun p i => ∑ k, R p.2 i k • w (j p) k) p := contMDiffAt_pi_space.2 fun i =>
    contMDiffAt_finsetSum fun k _ =>
      ((h.contMDiff_turn i k).comp contMDiff_snd).contMDiffAt.smul (h1 k)
  have h3 := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm.contDiff (n := ∞)
  exact h3.contMDiff.contMDiffAt.comp p h2

/-- **The deformation operator on the end** in terms of the slices. -/
theorem formTurn_deformation (hp : p.1 ∈ S) (A : Fin 4 → M → ℍ[ℝ]) {w : M → FormSpace}
    (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w) :
    formTurn (valueTurn (R p.2)) (WithLp.toLp 2 fun i => deformation he A (components w) i (j p)) =
      deriv (fun t => formTurn (R p.2) (w (j (t, p.2)))) p.1 +
        ∑ k, sliceSymbol k (frameDeriv f k (fun y => formTurn (R y) (w (j (p.1, y)))) p.2) +
        (halfField hf sliceSymbol p.2 + sliceField hf p.2 +
          formBracket (formTurn (R p.2) (WithLp.toLp 2 fun i => A i (j p))))
            (formTurn (R p.2) (w (j p))) := by
  set he' := h.isLocalFrameOn hf
  set hF := isLocalFrameOn_cylinderFrame hf
  have hM : ∀ p, frameMatrix he' (cylinderFrame f) p = R p.2 := fun p =>
    frameMatrix_eq he' fun i => cylinderFrame_eq_sum h.turn_mem i p
  have hwi : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (components w i) (j p) := fun i =>
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i).contDiff.comp_contMDiff
      hw).mdifferentiableAt (by simp)
  have hd := (h.contMDiffAt_formTurn hp hw).mdifferentiableAt (by simp)
  have h1 := deformation_formIn (he := he') (hf := hF) (A := fun i p => A i (j p))
    (a := fun i p => components w i (j p)) (x := p) (fun q => by rw [hM]; exact h.turn_mem q.2)
    fun i => (hwi i).comp p ((h.contMDiffAt hp).mdifferentiableAt (by simp))
  simp only [hM, h.deformation_comp hf he hp A _ hwi] at h1
  have h2 : ∀ B : Fin 4 → M → ℍ[ℝ], formIn he' (cylinderFrame f) (fun i p => B i (j p)) =
      fun i p => formTurn (R p.2) (WithLp.toLp 2 fun i => B i (j p)) i := fun B => by
    funext i q
    rw [formIn, hM]
    rfl
  rw [← h1, toLp_deformation, h2, h2, Fin.sum_univ_succ]
  have h3 : ∀ k, (WithLp.toLp 2 fun i => frameDeriv (cylinderFrame f) k
      (fun p => formTurn (R p.2) (WithLp.toLp 2 fun i => components w i (j p)) i) p) =
      frameDeriv (cylinderFrame f) k (fun p => formTurn (R p.2) (w (j p))) p := fun k => by
    ext i : 1
    exact frameDeriv_clm_apply _ k (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i) hd
  rw [h3, frameDeriv_cylinderFrame_zero hd, deformationSymbol_zero]
  have h4 : deformationPotential hF 0 p = halfField hf sliceSymbol p.2 + sliceField hf p.2 := by
    rw [sliceField, add_sub_cancel]
    refine ContinuousLinearMap.ext fun a => ?_
    rw [deformationPotential_cylinderFrame hf, deformationPotential_cylinderFrame hf]
  simp only [h3, frameDeriv_cylinderFrame_succ hd]
  rw [deformationPotential_eq, h4]
  rfl

end IsProductPart

end FurtherProofs.PropertyP
