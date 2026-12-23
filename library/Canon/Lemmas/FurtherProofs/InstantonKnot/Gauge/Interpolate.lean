/-
Connections which agree with a given one along a piece.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Isometry
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Twist

/-!
# Interpolation of connections

Let one bundle be given over a manifold and, along an open piece of it, with another connection.
With a function `φ` whose support lies in the piece one passes from the first connection to the
second: the new one is the given one where `φ = 0` and the other one where `φ = 1`.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricBundle.IsIsomorphism`: bundles which agree along a piece, but
  for their connections.
* `FurtherProofs.InstantonKnot.MetricBundle.connectionSub`: the difference of the connections.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsIsomorphism.isIdentification_twist`: where `φ = 1`,
  the new connection is the prescribed one.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_interpolation`: the same for bundles of
  quaternion algebras.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology Matrix
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {j : OpenPartialHomeomorph N M}

namespace MetricBundle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A partial diffeomorphism which carries the frames of `F'` to those of `F`, where the fibres are
identified by the identity.  The connections may differ. -/
structure IsIsomorphism (F' : MetricBundle T' V) (F : MetricBundle T V)
    (j : OpenPartialHomeomorph N M) : Prop extends T'.IsIdentification T j where
  contMDiffAt_transition {k : T.Index} {l : T'.Index} {x : N} : x ∈ j.source → j x ∈ T.source k →
    x ∈ T'.source l → ContMDiffAt I' 𝓘(ℝ, V →L[ℝ] V) ∞ (F'.transition F j k l) x

variable {F' : MetricBundle T' V} {F : MetricBundle T V} {k : T.Index} {l : T'.Index} {x : N}

/-- The difference of the connections of `F'` and `F` over the image of `j`. -/
def connectionSub (F' : MetricBundle T' V) (F : MetricBundle T V) (j : OpenPartialHomeomorph N M)
    (i : Fin n) (y : M) : V →ₗ[ℝ] V :=
  (F'.turn (T'.index (j.symm y)) (j.symm y)).symm.toLinearEquiv.conj
      (F'.form (T'.index (j.symm y)) i (j.symm y)) -
    ((F.turn (T.index y) y).symm.toLinearEquiv.toLinearMap ∘ₗ
      (frameDeriv T'.frame i (F'.transition F j (T.index y) (T'.index (j.symm y)))
        (j.symm y)).toLinearMap ∘ₗ
          (F'.turn (T'.index (j.symm y)) (j.symm y)).toLinearEquiv.toLinearMap +
      (F.turn (T.index y) y).symm.toLinearEquiv.conj (F.form (T.index y) i y))

namespace IsIsomorphism

private theorem read_comp (f : M → V) (k : T.Index) (l : T'.Index) (y : N) : F'.read l (f ∘ j) y =
    (F'.transition F j k l y).inverse (F.read k f (j y)) := by
  rw [transition, ContinuousLinearMap.inverse_equiv]
  simp [read]

variable [FiniteDimensional ℝ V] (h : F'.IsIsomorphism F j)
include h

private theorem contMDiffAt_inverse (hx : x ∈ j.source) : ContMDiffAt I' 𝓘(ℝ, V →L[ℝ] V) ∞
    (fun y => (F'.transition F j (T.index (j x)) (T'.index x) y).inverse) x := by
  have h1 : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (V →L[ℝ] V) → V →L[ℝ] V)
      (F'.transition F j (T.index (j x)) (T'.index x) x) := contDiffAt_map_inverse _
  exact h1.comp_contMDiffAt
    (h.contMDiffAt_transition hx (T.mem_source_index _) (T'.mem_source_index x))

/-- Smooth sections are carried to smooth sections. -/
theorem isSmoothAt_comp {f : M → V} (hx : x ∈ j.source) (hf : F.IsSmoothAt f (j x)) :
    F'.IsSmoothAt (f ∘ j) x :=
  ((h.contMDiffAt_inverse hx).clm_apply (hf.comp x (h.contMDiffAt hx))).congr_of_eventuallyEq
    (.of_forall fun y => read_comp f _ _ y)

theorem isDiffAt_comp {f : M → V} (hx : x ∈ j.source) (hf : F.IsDiffAt f (j x)) :
    F'.IsDiffAt (f ∘ j) x :=
  (((h.contMDiffAt_inverse hx).mdifferentiableAt (by simp)).clm_apply (MDifferentiableAt.comp x hf
    ((h.contMDiffAt hx).mdifferentiableAt (by simp)))).congr_of_eventuallyEq
      (.of_forall fun y => read_comp f _ _ y)

/-- The difference of the connections on a section. -/
theorem connectionSub_apply {f : M → V} (hx : x ∈ j.source) (hf : F.IsDiffAt f (j x)) (i : Fin n) :
    F'.connectionSub F j i (j x) (f (j x)) = F'.deriv i (f ∘ j) x - F.deriv i f (j x) := by
  have h1 := frameDeriv_fun_apply T'.frame i ((h.contMDiffAt_transition hx (T.mem_source_index _)
    (T'.mem_source_index x)).mdifferentiableAt (by simp)) (h.isDiffAt_comp hx hf)
  have h2 : (fun y => F'.transition F j (T.index (j x)) (T'.index x) y
      (F'.read (T'.index x) (f ∘ j) y)) = F.read (T.index (j x)) f ∘ j :=
    funext fun y => transition_read f _ _ y
  rw [h2, h.toIsIdentification.frameDeriv_comp hx i hf] at h1
  have h3 : F.deriv i f (j x) = (F.turn (T.index (j x)) (j x)).symm
      (frameDeriv T.frame i (F.read (T.index (j x)) f) (j x)) +
        (F.turn (T.index (j x)) (j x)).symm (F.form (T.index (j x)) i (j x)
          (F.read (T.index (j x)) f (j x))) := map_add _ _ _
  rw [h3, h1]
  have h4 (v : V) : (F.turn (T.index (j x)) (j x)).symm
      (F'.transition F j (T.index (j x)) (T'.index x) x v) = (F'.turn (T'.index x) x).symm v := by
    simp [transition_apply]
  have h5 : F'.deriv i (f ∘ j) x = (F'.turn (T'.index x) x).symm
      (frameDeriv T'.frame i (F'.read (T'.index x) (f ∘ j)) x) + (F'.turn (T'.index x) x).symm
        (F'.form (T'.index x) i x (F'.read (T'.index x) (f ∘ j) x)) := map_add _ _ _
  rw [map_add, h4, h5]
  have h6 : F'.connectionSub F j i (j x) (f (j x)) = (F'.turn (T'.index x) x).symm
        (F'.form (T'.index x) i x (F'.turn (T'.index x) x (f (j x)))) -
      ((F.turn (T.index (j x)) (j x)).symm (frameDeriv T'.frame i
        (F'.transition F j (T.index (j x)) (T'.index x)) x (F'.turn (T'.index x) x (f (j x)))) +
      (F.turn (T.index (j x)) (j x)).symm (F.form (T.index (j x)) i (j x)
        (F.turn (T.index (j x)) (j x) (f (j x))))) := by
    rw [connectionSub, j.left_inv hx]
    rfl
  rw [h6]
  simp only [read, Function.comp_apply]
  abel

theorem inner_connectionSub (hx : x ∈ j.source) (i : Fin n) (p q : V) :
    ⟪F'.connectionSub F j i (j x) p, q⟫ + ⟪p, F'.connectionSub F j i (j x) q⟫ = 0 := by
  let f (p : V) (y : M) : V := (F.turn (T.index (j x)) y).symm (F.turn (T.index (j x)) (j x) p)
  have hf (p : V) : F.IsDiffAt (f p) (j x) := by
    have h1 : F.read (T.index (j x)) (f p) = fun _ => F.turn (T.index (j x)) (j x) p :=
      funext fun y => LinearIsometryEquiv.apply_symm_apply _ _
    rw [IsDiffAt, h1]
    exact mdifferentiableAt_const
  have h1 (p : V) : f p (j x) = p := LinearIsometryEquiv.symm_apply_apply _ _
  have h2 (y : M) : ⟪f p y, f q y⟫ = ⟪p, q⟫ := by
    simp only [f, LinearIsometryEquiv.inner_map_map]
  have h3 := frameDeriv_inner (i := i) (hf p) (hf q)
  have h4 := frameDeriv_inner (i := i) (h.isDiffAt_comp hx (hf p)) (h.isDiffAt_comp hx (hf q))
  simp only [Function.comp_apply, h2, frameDeriv_fun_const, h1] at h3 h4
  rw [← h1 p, ← h1 q, h.connectionSub_apply hx (hf p), h.connectionSub_apply hx (hf q), h1, h1,
    inner_sub_left, inner_sub_right]
  linarith

omit [FiniteDimensional ℝ V] in
/-- The change between gauges which correspond is smooth. -/
private theorem contMDiffAt_turn_mul (hx : x ∈ j.source) (hk : j x ∈ T.source k)
    (hl : x ∈ T'.source l) (i a : Fin n) : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun y => (T.turn k y * (T'.turn l (j.symm y))ᵀ) i a) (j x) := by
  have h1 : j.target ∩ j.symm ⁻¹' T'.source l ∩ T.source k ∈ 𝓝 (j x) :=
    ((j.isOpen_inter_preimage_symm (T'.isOpen_source l)).inter (T.isOpen_source k)).mem_nhds
      ⟨⟨j.map_source hx, by rwa [mem_preimage, j.left_inv hx]⟩, hk⟩
  refine ((MetricFrame.contMDiffOn_pushMatrix h.contMDiffOn h.contMDiffOn_symm k l a i).contMDiffAt
    h1).congr_of_eventuallyEq ?_
  filter_upwards [h1] with y hy
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ j.source, j z = y := ⟨_, j.map_target hy.1.1, j.right_inv hy.1.1⟩
  rw [MetricFrame.pushMatrix_eq (B := 1) l hy.2 fun i => (push_apply (T'.frame i) hz).trans
    ((h.mfderiv_frame i z hz).trans (by simp [Matrix.one_apply])), mul_one,
    ← Matrix.transpose_apply (T'.turn l (j.symm (j z)) * (T.turn k (j z))ᵀ), Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- The covariant derivative of a section which is constant in a gauge, carried over. -/
private theorem contMDiffAt_turn_deriv [CompleteSpace E'] (hx : x ∈ j.source)
    (hk : j x ∈ T.source k) (i : Fin n) (p : V) :
    ContMDiffAt I 𝓘(ℝ, V) ∞ (fun y => ∑ m, T.turn k y i m •
      F.turn k y (F'.deriv m ((fun z => (F.turn k z).symm p) ∘ j) (j.symm y))) (j x) := by
  set f : M → V := fun z => (F.turn k z).symm p
  have hread : F.read k f = fun _ => p := funext fun y => LinearIsometryEquiv.apply_symm_apply _ _
  have hf : F.IsSmoothAt f (j x) := (isSmoothAt_iff hk).2 (by
    rw [hread]
    exact contMDiffAt_const)
  set l := T'.index x
  have hl : x ∈ T'.source l := T'.mem_source_index x
  have h2 (a : Fin n) : ContMDiffAt I' 𝓘(ℝ, V) ∞
      (fun z => F'.forms.read l (F'.gradient (f ∘ j)) z a) x :=
    (PiLp.proj 2 (fun _ : Fin n => V) a : _ →L[ℝ] V).contMDiff.contMDiffAt.comp x
      (h.isSmoothAt_comp hx hf).gradient
  have h4 (a : Fin n) := ((h.contMDiffAt_transition hx hk hl).clm_apply (h2 a)).comp_of_eq
    (h.contMDiffAt_symm hx) (j.left_inv hx)
  refine (contMDiffAt_finsetSum fun a (_ : a ∈ Finset.univ) =>
    (h.contMDiffAt_turn_mul hx hk hl i a).smul (h4 a)).congr_of_eventuallyEq ?_
  filter_upwards [j.open_target.mem_nhds (j.map_source hx)] with y hy
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ j.source, j z = y := ⟨_, j.map_target hy, j.right_inv hy⟩
  have h5 (a : Fin n) : F'.transition F j k l z (F'.forms.read l (F'.gradient (f ∘ j)) z a) =
      ∑ m, T'.turn l z a m • F.turn k (j z) (F'.deriv m (f ∘ j) z) := by
    rw [read, forms_turn_apply, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, transition_apply, LinearIsometryEquiv.symm_apply_apply]
    rfl
  show ∑ m, T.turn k (j z) i m • F.turn k (j z) (F'.deriv m (f ∘ j) (j.symm (j z))) =
    ∑ a, (T.turn k (j z) * (T'.turn l (j.symm (j z)))ᵀ) i a • F'.transition F j k l (j.symm (j z))
      (F'.forms.read l (F'.gradient (f ∘ j)) (j.symm (j z)) a)
  rw [j.left_inv hz]
  simp only [h5]
  rw [sum_smul_sum_smul, Matrix.mul_assoc, transpose_mul_of_mem (T'.turn_mem l z), mul_one]

/-- Connections which differ from that of `F` where a function with support in the image of `j` does
not vanish, and which agree with that of `F'` where it is one. -/
theorem isSkewForm_smul [CompleteSpace E'] {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (h0 : tsupport φ ⊆ j.target) :
    F.IsSkewForm fun i y => φ y • F'.connectionSub F j i y where
  inner i y p q := by
    by_cases hy : y ∈ j.target
    · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = y := ⟨_, j.map_target hy, j.right_inv hy⟩
      rw [LinearMap.smul_apply, LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right,
        ← mul_add, h.inner_connectionSub hx, mul_zero]
    · simp [image_eq_zero_of_notMem_tsupport (mt (@h0 y) hy)]
  contMDiffOn k i p y hk := by
    refine ContMDiffAt.contMDiffWithinAt ?_
    by_cases hy : y ∈ tsupport φ
    · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = y :=
        ⟨_, j.map_target (h0 hy), j.right_inv (h0 hy)⟩
      set f : M → V := fun z => (F.turn k z).symm p
      have hread : F.read k f = fun _ => p :=
        funext fun y => LinearIsometryEquiv.apply_symm_apply _ _
      refine ((hφ (j x)).smul ((h.contMDiffAt_turn_deriv hx hk i p).sub ((F.contMDiffOn_form k i
        p).contMDiffAt ((T.isOpen_source k).mem_nhds hk)))).congr_of_eventuallyEq ?_
      filter_upwards [(j.isOpen_inter_preimage_symm (j.isOpen_inter_preimage
        (T.isOpen_source k))).mem_nhds ⟨j.map_source hx, by simpa [j.left_inv hx] using ⟨hx, hk⟩⟩]
        with y hy
      obtain ⟨z, hz, rfl⟩ : ∃ z ∈ j.source, j z = y := ⟨_, j.map_target hy.1, j.right_inv hy.1⟩
      have hkz : j z ∈ T.source k := by simpa [j.left_inv hz] using hy.2.2
      have hd : F.IsDiffAt f (j z) := (isDiffAt_iff hkz).2 (by
        rw [hread]
        exact mdifferentiableAt_const)
      have h1 (m : Fin n) : F.turn k (j z) (F.deriv m f (j z)) = F.form k m (j z) p := by
        rw [turn_deriv hkz hd, hread, frameDeriv_fun_const, zero_add]
      show _ = φ (j z) • (∑ m, T.turn k (j z) i m • F.turn k (j z)
        (F'.deriv m (f ∘ j) (j.symm (j z))) - ∑ m, T.turn k (j z) i m • F.form k m (j z) p)
      rw [← Finset.sum_sub_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have h2 := h.connectionSub_apply hz hd m
      rw [LinearMap.smul_apply, h2, j.left_inv hz, map_smul, map_sub, h1, ← smul_sub, smul_comm]
    · refine (contMDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
      simp [hz]

/-- The difference of the connections in the gauges. -/
theorem turn_connectionSub (hx : x ∈ j.source) (hk : j x ∈ T.source k) (hl : x ∈ T'.source l)
    (i : Fin n) (p : V) : F.turn k (j x) (F'.connectionSub F j i (j x)
        ((F.turn k (j x)).symm (F'.transition F j k l x p))) =
      F'.transition F j k l x (F'.form l i x p) -
        frameDeriv T'.frame i (F'.transition F j k l) x p -
        F.form k i (j x) (F'.transition F j k l x p) := by
  set f : M → V := fun z => (F.turn k z).symm (F'.transition F j k l x p)
  have hread : F.read k f = fun _ => F'.transition F j k l x p :=
    funext fun y => LinearIsometryEquiv.apply_symm_apply _ _
  have hf : F.IsDiffAt f (j x) := (isDiffAt_iff hk).2 (by
    rw [hread]
    exact mdifferentiableAt_const)
  have h1 := frameDeriv_fun_apply T'.frame i ((h.contMDiffAt_transition hx hk hl).mdifferentiableAt
    (by simp)) ((isDiffAt_iff hl).1 (h.isDiffAt_comp hx hf))
  have h2 : F'.read l (f ∘ j) x = p := by
    simp [read, f, transition_apply]
  simp only [transition_read, hread, frameDeriv_fun_const, h2] at h1
  have h3 : F.turn k (j x) (F'.deriv i (f ∘ j) x) =
      F'.transition F j k l x (F'.turn l x (F'.deriv i (f ∘ j) x)) := by
    rw [transition_apply, LinearIsometryEquiv.symm_apply_apply]
  refine (congrArg (F.turn k (j x)) (h.connectionSub_apply hx hf i)).trans ?_
  rw [map_sub, h3, turn_deriv hl (h.isDiffAt_comp hx hf), turn_deriv hk hf, hread,
    frameDeriv_fun_const, zero_add, map_add, h2, eq_neg_of_add_eq_zero_right h1.symm]
  abel

/-- **Where the function is one, the connection is that of `F'`.** -/
theorem isIdentification_twist {φ : M → ℝ}
    (hb : F.IsSkewForm fun i y => φ y • F'.connectionSub F j i y) {s : Set N} (hs : IsOpen s)
    (h1 : ∀ x ∈ s, φ (j x) = 1) : F'.IsIdentification (F.twist hb) (j.restrOpen s hs) where
  contMDiffOn := h.contMDiffOn.mono inter_subset_left
  contMDiffOn_symm := h.contMDiffOn_symm.mono inter_subset_left
  mfderiv_frame i x hx := h.mfderiv_frame i x hx.1
  contMDiffAt_transition hx := h.contMDiffAt_transition hx.1
  transition_form {k l x} i p hx hk hl := by
    have h2 : (F.twist hb).form k i (j x) (F'.transition F j k l x p) =
        F.form k i (j x) (F'.transition F j k l x p) + F.turn k (j x)
          (φ (j x) • F'.connectionSub F j i (j x)
            ((F.turn k (j x)).symm (F'.transition F j k l x p))) := rfl
    refine Eq.trans ?_ (congrArg (frameDeriv T'.frame i (F'.transition F j k l) x p + ·) h2.symm)
    rw [h1 x hx.2, one_smul, h.turn_connectionSub hx.1 hk hl]
    abel

end IsIsomorphism

end MetricBundle

namespace QuaternionBundle

variable {F' : QuaternionBundle T'} {F : QuaternionBundle T} {x : N}

/-- For bundles of quaternion algebras the difference of the connections is a derivation. -/
theorem connectionSub_mul (h : F'.IsIsomorphism F.toMetricBundle j) (hx : x ∈ j.source) (i : Fin n)
    (p q : ℍ[ℝ]) : F'.connectionSub F.toMetricBundle j i (j x) (p * q) =
      F'.connectionSub F.toMetricBundle j i (j x) p * q +
        p * F'.connectionSub F.toMetricBundle j i (j x) q := by
  let f (p : ℍ[ℝ]) (y : M) : ℍ[ℝ] :=
    (F.turn (T.index (j x)) y).symm (F.turn (T.index (j x)) (j x) p)
  have hf (p : ℍ[ℝ]) : F.IsDiffAt (f p) (j x) := by
    have h1 : F.read (T.index (j x)) (f p) = fun _ => F.turn (T.index (j x)) (j x) p :=
      funext fun y => LinearIsometryEquiv.apply_symm_apply _ _
    rw [MetricBundle.IsDiffAt, h1]
    exact mdifferentiableAt_const
  have h1 (p : ℍ[ℝ]) : f p (j x) = p := LinearIsometryEquiv.symm_apply_apply _ _
  have h2 := h.connectionSub_apply hx (isDiffAt_mul (hf p) (hf q)) i
  have h3 : F'.deriv i ((fun y => f p y * f q y) ∘ j) x =
      F'.deriv i (f p ∘ j) x * f q (j x) + f p (j x) * F'.deriv i (f q ∘ j) x :=
    deriv_mul (h.isDiffAt_comp hx (hf p)) (h.isDiffAt_comp hx (hf q))
  rw [h3, deriv_mul (hf p) (hf q)] at h2
  have h4 (r : ℍ[ℝ]) : F'.connectionSub F.toMetricBundle j i (j x) r =
      F'.deriv i (f r ∘ j) x - F.deriv i (f r) (j x) :=
    (congrArg (F'.connectionSub F.toMetricBundle j i (j x)) (h1 r).symm).trans
      (h.connectionSub_apply hx (hf r) i)
  rw [h1, h1] at h2
  rw [h2, h4, h4]
  noncomm_ring

/-- **Interpolation of connections** of bundles of quaternion algebras. -/
theorem exists_interpolation [CompleteSpace E'] (h : F'.IsIsomorphism F.toMetricBundle j)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (h0 : tsupport φ ⊆ j.target) :
    ∃ G : QuaternionBundle T, G.turn = F.turn ∧
      (∀ k i y, φ y = 0 → G.form k i y = F.form k i y) ∧
      ∀ {s : Set N} (hs : IsOpen s), (∀ x ∈ s, φ (j x) = 1) →
        F'.IsIdentification G.toMetricBundle (j.restrOpen s hs) := by
  refine ⟨F.twist (h.isSkewForm_smul hφ h0) fun i y p q => ?_, rfl, fun k i y hy => ?_,
    fun hs h1 => h.isIdentification_twist (h.isSkewForm_smul hφ h0) hs h1⟩
  · by_cases hy : y ∈ j.target
    · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = y := ⟨_, j.map_target hy, j.right_inv hy⟩
      simp only [LinearMap.smul_apply, connectionSub_mul h hx, smul_add, smul_mul_assoc,
        mul_smul_comm]
    · simp [image_eq_zero_of_notMem_tsupport (mt (@h0 y) hy)]
  · refine LinearMap.ext fun p => ?_
    have h2 : (F.toMetricBundle.twist (h.isSkewForm_smul hφ h0)).form k i y p =
      F.form k i y p + F.turn k y (φ y • F'.connectionSub F.toMetricBundle j i y
        ((F.turn k y).symm p)) := rfl
    exact h2.trans (by rw [hy, zero_smul, map_zero, add_zero])

end QuaternionBundle

end FurtherProofs.InstantonKnot
