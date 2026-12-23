/-
Tensor products of a metric bundle with a bundle given by matrices.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Forms

/-!
# Tensor products

A vector bundle of rank `m` with a metric connection can be given by orthogonal matrices and
antisymmetric matrices.  Its tensor product with any metric bundle is a metric bundle whose fibre is
a power of the given fibre.

## Main definitions

* `FurtherProofs.InstantonKnot.MatrixBundle T m`: a vector bundle given by matrices.
* `FurtherProofs.InstantonKnot.MetricBundle.tensor`: the tensor product.
-/

open scoped Manifold ContDiff MeasureTheory RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n m : ℕ}

/-- A vector bundle with a metric connection over a Riemannian manifold, given by orthogonal
matrices and the antisymmetric matrices of the connection in the gauges. -/
structure MatrixBundle (T : MetricFrame I M n) (m : ℕ) where
  /-- The rotation from the frame of the fibre to that of the gauge. -/
  turn : T.Index → M → Matrix (Fin m) (Fin m) ℝ
  turn_mul_transpose (k : T.Index) (x : M) : turn k x * (turn k x).transpose = 1
  measurable_turn (k : T.Index) (a b : Fin m) : Measurable[borel M] fun x => turn k x a b
  contMDiffOn_turn (k l : T.Index) (a b : Fin m) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => (turn k x * (turn l x).transpose) a b)
      (T.source k ∩ T.source l)
  /-- The connection in the gauge. -/
  form : T.Index → Fin n → M → Matrix (Fin m) (Fin m) ℝ
  form_swap (k : T.Index) (i : Fin n) (x : M) (a b : Fin m) : form k i x a b = -form k i x b a
  contMDiffOn_form (k : T.Index) (i : Fin n) (a b : Fin m) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => ∑ j, T.turn k x i j * form k j x a b) (T.source k)
  form_mul (k l : T.Index) (i : Fin n) (x : M) (a b : Fin m) : x ∈ T.source k → x ∈ T.source l →
    (form k i x * (turn k x * (turn l x).transpose)) a b =
      (turn k x * (turn l x).transpose * form l i x) a b +
        frameDeriv T.frame i (fun y => (turn k y * (turn l y).transpose) a b) x

variable {T : MetricFrame I M n} {x : M} {k l : T.Index} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V]

namespace MetricBundle

/-- The rotation of the values of sections of the tensor product to a gauge. -/
private def tensorTurn (F : MetricBundle T V) (Q : MatrixBundle T m) (k : T.Index) (x : M) :
    (PiLp 2 fun _ : Fin m => V) ≃ₗᵢ[ℝ] PiLp 2 fun _ : Fin m => V :=
  (LinearIsometryEquiv.piLpCongrRight 2 fun _ => F.turn k x).trans
    (rotateForm (Q.turn k x) (Q.turn_mul_transpose k x))

private theorem tensorTurn_tensorTurn_symm (F : MetricBundle T V) (Q : MatrixBundle T m)
    (k l : T.Index) (x : M) (p : PiLp 2 fun _ : Fin m => V) (i : Fin m) :
    F.tensorTurn Q k x ((F.tensorTurn Q l x).symm p) i =
      ∑ j, (Q.turn k x * (Q.turn l x).transpose) i j • F.turn k x ((F.turn l x).symm (p j)) := by
  have h0 : F.tensorTurn Q k x ((F.tensorTurn Q l x).symm p) i =
    ∑ j, Q.turn k x i j • F.turn k x ((F.tensorTurn Q l x).symm p j) := rfl
  rw [← sum_smul_sum_smul, h0]
  refine Finset.sum_congr rfl fun j _ => congrArg (fun v : V => Q.turn k x i j • v) ?_
  have h : (F.tensorTurn Q l x).symm p j =
    (F.turn l x).symm (∑ m, (Q.turn l x).transpose j m • p m) := rfl
  show F.turn k x ((F.tensorTurn Q l x).symm p j) = _
  rw [h, map_sum, map_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [map_smul, map_smul]

private theorem contMDiffAt_tensorTurn (F : MetricBundle T V) (Q : MatrixBundle T m)
    (hk : x ∈ T.source k) (hl : x ∈ T.source l) (p : PiLp 2 fun _ : Fin m => V) :
    ContMDiffAt I 𝓘(ℝ, PiLp 2 fun _ : Fin m => V) ∞
      (fun x => F.tensorTurn Q k x ((F.tensorTurn Q l x).symm p)) x := by
  have h : (fun x => F.tensorTurn Q k x ((F.tensorTurn Q l x).symm p)) =
      fun x => WithLp.toLp 2 fun i => ∑ j, (Q.turn k x * (Q.turn l x).transpose) i j •
        F.turn k x ((F.turn l x).symm (p j)) :=
    funext fun x => PiLp.ext fun i => F.tensorTurn_tensorTurn_symm Q k l x p i
  have hU := ((T.isOpen_source k).inter (T.isOpen_source l)).mem_nhds ⟨hk, hl⟩
  rw [h]
  exact (PiLp.contDiff_toLp (n := ∞)).contMDiff.contMDiffAt.comp x
    (contMDiffAt_pi_space.2 fun i => contMDiffAt_finsetSum fun j _ =>
      ((Q.contMDiffOn_turn k l i j).contMDiffAt hU).smul
        ((F.contMDiffOn_turn k l (p j)).contMDiffAt hU))

/-- **The tensor product** with a bundle given by matrices. -/
def tensor [FiniteDimensional ℝ V] (F : MetricBundle T V) (Q : MatrixBundle T m) :
    MetricBundle T (PiLp 2 fun _ : Fin m => V) where
  turn := F.tensorTurn Q
  measurable_turn k p := by
    borelize M V
    have hg : Measurable fun x => fun i : Fin m => ∑ j, Q.turn k x i j • F.turn k x (p j) :=
      measurable_pi_lambda _ fun i => Finset.measurable_sum _ fun j _ =>
        (Q.measurable_turn k i j).smul (F.measurable_turn k (p j))
    have h := (PiLp.continuous_toLp 2 fun _ : Fin m => V).measurable.comp hg
    rwa [BorelSpace.measurable_eq (α := PiLp 2 fun _ : Fin m => V)] at h
  contMDiffOn_turn k l p := fun x hx => (F.contMDiffAt_tensorTurn Q hx.1 hx.2 p).contMDiffWithinAt
  form k i x :=
    { toFun := fun a => WithLp.toLp 2 fun j => F.form k i x (a j) - ∑ b, Q.form k i x j b • a b
      map_add' := fun a b => by
        ext j
        simp [Finset.sum_add_distrib]
        abel
      map_smul' := fun c a => by
        ext j
        simp [Finset.smul_sum, smul_comm c, smul_sub] }
  contMDiffOn_form k i p := fun x hx => by
    have h : ContMDiffAt I 𝓘(ℝ, PiLp 2 fun _ : Fin m => V) ∞ (fun x => WithLp.toLp 2 fun j =>
        ∑ b, T.turn k x i b • F.form k b x (p j) -
          ∑ c, (∑ b, T.turn k x i b * Q.form k b x j c) • p c) x :=
      (PiLp.contDiff_toLp (n := ∞)).contMDiff.contMDiffAt.comp x (contMDiffAt_pi_space.2 fun j =>
        ((F.contMDiffOn_form k i (p j)).contMDiffAt ((T.isOpen_source k).mem_nhds hx)).sub
          (contMDiffAt_finsetSum fun c _ =>
            ((Q.contMDiffOn_form k i j c).contMDiffAt ((T.isOpen_source k).mem_nhds hx)).smul
              contMDiffAt_const))
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).contMDiffWithinAt
    ext j
    simp [smul_sub, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
  inner_form k i x p q := by
    have h (j : Fin m) : ⟪F.form k i x (p j) - ∑ b, Q.form k i x j b • p b, q j⟫ =
        ⟪F.form k i x (p j), q j⟫ - ∑ b, Q.form k i x j b * ⟪p b, q j⟫ := by
      simp [inner_sub_left, sum_inner, real_inner_smul_left]
    have h' (j : Fin m) : ⟪p j, F.form k i x (q j) - ∑ b, Q.form k i x j b • q b⟫ =
        ⟪p j, F.form k i x (q j)⟫ - ∑ b, Q.form k i x j b * ⟪p j, q b⟫ := by
      simp [inner_sub_right, inner_sum, real_inner_smul_right]
    have h1 : ∑ j, ∑ b, Q.form k i x j b * ⟪p b, q j⟫ =
        -∑ j, ∑ b, Q.form k i x j b * ⟪p j, q b⟫ := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun b _ => by rw [Q.form_swap, neg_mul]
    simp only [PiLp.inner_apply]
    show ∑ j, ⟪F.form k i x (p j) - ∑ b, Q.form k i x j b • p b, q j⟫ +
      ∑ j, ⟪p j, F.form k i x (q j) - ∑ b, Q.form k i x j b • q b⟫ = 0
    simp only [h, h', Finset.sum_sub_distrib, h1]
    have h2 : ∑ j, ⟪F.form k i x (p j), q j⟫ + ∑ j, ⟪p j, F.form k i x (q j)⟫ = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j _ => F.inner_form k i x _ _
    linarith
  turn_form k l i x p hk hl := by
    have hU := ((T.isOpen_source k).inter (T.isOpen_source l)).mem_nhds ⟨hk, hl⟩
    have hA (a b) : MDifferentiableAt I 𝓘(ℝ)
        (fun y => (Q.turn k y * (Q.turn l y).transpose) a b) x :=
      ((Q.contMDiffOn_turn k l a b).contMDiffAt hU).mdifferentiableAt (by simp)
    have hG (q : V) : MDifferentiableAt I 𝓘(ℝ, V)
        (fun y => F.turn k y ((F.turn l y).symm q)) x :=
      ((F.contMDiffOn_turn k l q).contMDiffAt hU).mdifferentiableAt (by simp)
    ext j
    set g : Fin m → V := fun b => F.turn k x ((F.turn l x).symm (p b)) with hg
    set A := Q.turn k x * (Q.turn l x).transpose with hAdef
    have h1 : (frameDeriv T.frame i
          (fun y => F.tensorTurn Q k y ((F.tensorTurn Q l y).symm p)) x) j =
        ∑ b, (A j b • frameDeriv T.frame i (fun y => F.turn k y ((F.turn l y).symm (p b))) x +
          frameDeriv T.frame i (fun y => (Q.turn k y * (Q.turn l y).transpose) j b) x • g b) := by
      have h := frameDeriv_clm_apply T.frame i (PiLp.proj 2 (fun _ : Fin m => V) j)
        ((F.contMDiffAt_tensorTurn Q hk hl p).mdifferentiableAt (by simp))
      refine Eq.trans h.symm ?_
      have h' : (fun y => (PiLp.proj 2 (fun _ : Fin m => V) j : _ →L[ℝ] V)
          (F.tensorTurn Q k y ((F.tensorTurn Q l y).symm p))) =
          fun y => ∑ b, (Q.turn k y * (Q.turn l y).transpose) j b •
            F.turn k y ((F.turn l y).symm (p b)) :=
        funext fun y => F.tensorTurn_tensorTurn_symm Q k l y p j
      rw [h']
      refine (frameDeriv_finsetSum T.frame i Finset.univ
        fun b _ => (hA j b).smul (hG (p b))).trans ?_
      exact Finset.sum_congr rfl fun b _ => frameDeriv_fun_smul _ _ (hA j b) (hG (p b))
    have h2 := sum_smul_sum_smul A (Q.form l i x) g j
    have h3 := sum_smul_sum_smul (Q.form k i x) A g j
    have h4 (c : Fin m) : (Q.form k i x * A) j c = (A * Q.form l i x) j c +
        frameDeriv T.frame i (fun y => (Q.turn k y * (Q.turn l y).transpose) j c) x :=
      Q.form_mul k l i x j c hk hl
    simp only [h4, add_smul, Finset.sum_add_distrib] at h3
    rw [PiLp.add_apply, h1]
    refine (F.tensorTurn_tensorTurn_symm Q k l x _ j).trans ?_
    have h5 (b : Fin m) : F.turn k x ((F.turn l x).symm
        (F.form l i x (p b) - ∑ c, Q.form l i x b c • p c)) =
        frameDeriv T.frame i (fun y => F.turn k y ((F.turn l y).symm (p b))) x +
          F.form k i x (g b) - ∑ c, Q.form l i x b c • g c := by
      rw [map_sub, map_sub, F.turn_form k l i x (p b) hk hl]
      simp only [map_sum, map_smul, hg]
    have h6 : F.form k i x (∑ b, A j b • g b) = ∑ b, A j b • F.form k i x (g b) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun b _ => map_smul _ _ _
    have h7 (c : Fin m) : F.tensorTurn Q k x ((F.tensorTurn Q l x).symm p) c =
      ∑ b, A c b • g b := F.tensorTurn_tensorTurn_symm Q k l x p c
    show ∑ b, A j b • F.turn k x ((F.turn l x).symm
        (F.form l i x (p b) - ∑ c, Q.form l i x b c • p c)) = _ +
      (F.form k i x (F.tensorTurn Q k x ((F.tensorTurn Q l x).symm p) j) -
        ∑ c, Q.form k i x j c • F.tensorTurn Q k x ((F.tensorTurn Q l x).symm p) c)
    simp only [h5, h7, h6, h3, ← h2, smul_add, smul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    abel

variable [FiniteDimensional ℝ V] (F : MetricBundle T V) (Q : MatrixBundle T m)

theorem tensor_turn_apply (k : T.Index) (x : M) (a : PiLp 2 fun _ : Fin m => V) (i : Fin m) :
    (F.tensor Q).turn k x a i = ∑ j, Q.turn k x i j • F.turn k x (a j) := rfl

theorem tensor_form_apply (k : T.Index) (i : Fin n) (x : M) (a : PiLp 2 fun _ : Fin m => V)
    (j : Fin m) : (F.tensor Q).form k i x a j =
      F.form k i x (a j) - ∑ b, Q.form k i x j b • a b := rfl

end MetricBundle

end FurtherProofs.InstantonKnot
