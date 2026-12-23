/-
One-forms with values in a bundle, and their covariant derivatives.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Deriv
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LeviCivita
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# One-forms with values in a bundle

A one-form with values in a metric bundle is given by its components in the frame of the manifold.
So it is a section of a bundle whose fibre is a power of the given fibre, with the connection made
of the given one and of the Levi-Civita connection.

## Main definitions

* `FurtherProofs.InstantonKnot.rotateForm`: an orthogonal matrix acting on components.
* `FurtherProofs.InstantonKnot.MetricFrame.connection`: the Levi-Civita connection in a gauge,
  along the frame.
* `FurtherProofs.InstantonKnot.MetricBundle.forms`: the bundle of one-forms.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

section Rotation

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The product of two matrices acting on vectors with entries in `W`. -/
theorem sum_smul_sum_smul {W : Type*} [AddCommGroup W] [Module ℝ W]
    (A B : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → W) (i : Fin n) :
    ∑ j, A i j • ∑ m, B j m • a m = ∑ m, (A * B) i m • a m := by
  simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

/-- An orthogonal matrix acting on vectors with entries in `V`. -/
def rotateForm (A : Matrix (Fin n) (Fin n) ℝ) (hA : A * A.transpose = 1) :
    (PiLp 2 fun _ : Fin n => V) ≃ₗᵢ[ℝ] PiLp 2 fun _ : Fin n => V where
  toFun a := WithLp.toLp 2 fun i => ∑ j, A i j • a j
  invFun a := WithLp.toLp 2 fun i => ∑ j, A.transpose i j • a j
  map_add' a b := by
    ext i
    simp [Finset.sum_add_distrib]
  map_smul' c a := by
    ext i
    simp [Finset.smul_sum, smul_comm c]
  left_inv a := by
    ext i
    have h := sum_smul_sum_smul A.transpose A a i
    rw [mul_eq_one_comm.1 hA] at h
    simpa [Matrix.one_apply] using h
  right_inv a := by
    ext i
    have h := sum_smul_sum_smul A A.transpose a i
    rw [hA] at h
    simpa [Matrix.one_apply] using h
  norm_map' a := by
    have h (b : PiLp 2 fun _ : Fin n => V) : ‖b‖ ^ 2 = ∑ i, ⟪b i, b i⟫ := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [h, h]
    show ∑ i, ⟪∑ j, A i j • a j, ∑ j, A i j • a j⟫ = _
    have h1 (j : Fin n) : ∑ i, A i j • ∑ m, A i m • a m = a j := by
      have h := sum_smul_sum_smul A.transpose A a j
      rw [mul_eq_one_comm.1 hA] at h
      simpa [Matrix.one_apply] using h
    simp only [sum_inner, real_inner_smul_left]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Eq.trans ?_ (congrArg (fun v => ⟪a j, v⟫) (h1 j))
    rw [inner_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_right]

theorem rotateForm_apply (A : Matrix (Fin n) (Fin n) ℝ) (hA : A * A.transpose = 1)
    (a : PiLp 2 fun _ : Fin n => V) (i : Fin n) : rotateForm A hA a i = ∑ j, A i j • a j := rfl

theorem rotateForm_symm_apply (A : Matrix (Fin n) (Fin n) ℝ) (hA : A * A.transpose = 1)
    (a : PiLp 2 fun _ : Fin n => V) (i : Fin n) :
    (rotateForm A hA).symm a i = ∑ j, A j i • a j := rfl

end Rotation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {x : M} {k l : T.Index}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace MetricFrame

variable (T)

/-- The Levi-Civita connection in a gauge along the `i`-th vector of the frame: the functions
`g (∇ (e j), e m)` for the frame `e` of the gauge. -/
def connection (k : T.Index) (i : Fin n) (x : M) : Matrix (Fin n) (Fin n) ℝ :=
  fun j m => ∑ a, T.turn k x a i * T.leviCivita k a j m x

omit [CompleteSpace E] in
theorem connection_swap (k : T.Index) (i j m : Fin n) (x : M) :
    T.connection k i x j m = -T.connection k i x m j := by
  rw [connection, connection, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ => by rw [T.leviCivita_swap, mul_neg]

omit [CompleteSpace E] in
theorem sum_turn_mul_connection (k : T.Index) (i j m : Fin n) (x : M) :
    ∑ b, T.turn k x i b * T.connection k b x j m = T.leviCivita k i j m x := by
  simp only [connection, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  have h (a : Fin n) : ∑ b, T.turn k x i b * T.turn k x a b =
    (1 : Matrix (Fin n) (Fin n) ℝ) i a := congrFun (congrFun (T.turn_mul_transpose k x) i) a
  simp [← Finset.sum_mul, h, Matrix.one_apply]

omit [CompleteSpace E] in
theorem frame_eq_sum_gauge (k : T.Index) (i : Fin n) (x : M) :
    T.frame i x = ∑ a, T.turn k x a i • T.gauge k a x := by
  have h := sum_smul_sum_smul (T.turn k x).transpose (T.turn k x) (fun j => T.frame j x) i
  rw [transpose_mul_turn] at h
  simpa [Matrix.one_apply, gauge] using h.symm

/-- **The Levi-Civita connection in two gauges**, along the frame. -/
theorem connection_change (hk : x ∈ T.source k) (hl : x ∈ T.source l) (i j m : Fin n) :
    ∑ p, T.connection k i x j p * T.change k l x p m =
      ∑ b, T.change k l x j b * T.connection l i x b m +
        frameDeriv T.frame i (fun y => T.change k l y j m) x := by
  have h1 : frameDeriv T.frame i (fun y => T.change k l y j m) x =
      ∑ a, T.turn k x a i * frameDeriv (T.gauge k) a (fun y => T.change k l y j m) x := by
    unfold frameDeriv
    conv_lhs => rw [T.frame_eq_sum_gauge k i x]
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
  have h2 (c : Fin n) : ∑ a, T.turn k x a i * T.change k l x a c = T.turn l x c i := by
    have h : (T.turn k x).transpose * T.change k l x = (T.turn l x).transpose := by
      rw [change, ← Matrix.mul_assoc, transpose_mul_turn, Matrix.one_mul]
    exact congrFun (congrFun h i) c
  have h3 : ∑ p, T.connection k i x j p * T.change k l x p m =
      ∑ a, T.turn k x a i * ∑ p, T.leviCivita k a j p x * T.change k l x p m := by
    simp only [connection, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  have h4 : ∑ b, T.change k l x j b * T.connection l i x b m =
      ∑ a, T.turn k x a i * ∑ c, ∑ b, T.change k l x a c * T.change k l x j b *
        T.leviCivita l c b m x := by
    simp only [connection, ← h2, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_comm.trans ((Finset.sum_congr rfl fun c _ => Finset.sum_comm).trans
      (Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun b _ => ?_)))
    ring
  rw [h1, h3, h4, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by rw [T.leviCivita_change hk hl, mul_add]

end MetricFrame

namespace MetricBundle

/-- The rotation of the values of one-forms to a gauge. -/
private def formsTurn (F : MetricBundle T V) (k : T.Index) (x : M) :
    (PiLp 2 fun _ : Fin n => V) ≃ₗᵢ[ℝ] PiLp 2 fun _ : Fin n => V :=
  (LinearIsometryEquiv.piLpCongrRight 2 fun _ => F.turn k x).trans
    (rotateForm (T.turn k x) (T.turn_mul_transpose k x))

omit [CompleteSpace E] in
private theorem formsTurn_formsTurn_symm (F : MetricBundle T V) (k l : T.Index) (x : M)
    (p : PiLp 2 fun _ : Fin n => V) (i : Fin n) : F.formsTurn k x ((F.formsTurn l x).symm p) i =
      ∑ j, T.change k l x i j • F.turn k x ((F.turn l x).symm (p j)) := by
  have h0 : F.formsTurn k x ((F.formsTurn l x).symm p) i =
    ∑ j, T.turn k x i j • F.turn k x ((F.formsTurn l x).symm p j) := rfl
  rw [MetricFrame.change, ← sum_smul_sum_smul, h0]
  refine Finset.sum_congr rfl fun j _ => congrArg (fun v : V => T.turn k x i j • v) ?_
  have h : (F.formsTurn l x).symm p j =
    (F.turn l x).symm (∑ m, (T.turn l x).transpose j m • p m) := rfl
  show F.turn k x ((F.formsTurn l x).symm p j) = _
  rw [h, map_sum, map_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [map_smul, map_smul]

omit [CompleteSpace E] in
private theorem contMDiffAt_formsTurn (F : MetricBundle T V) (hk : x ∈ T.source k)
    (hl : x ∈ T.source l) (p : PiLp 2 fun _ : Fin n => V) :
    ContMDiffAt I 𝓘(ℝ, PiLp 2 fun _ : Fin n => V) ∞
      (fun x => F.formsTurn k x ((F.formsTurn l x).symm p)) x := by
  have h : (fun x => F.formsTurn k x ((F.formsTurn l x).symm p)) = fun x => WithLp.toLp 2 fun i =>
      ∑ j, T.change k l x i j • F.turn k x ((F.turn l x).symm (p j)) :=
    funext fun x => PiLp.ext fun i => F.formsTurn_formsTurn_symm k l x p i
  rw [h]
  exact (PiLp.contDiff_toLp (n := ∞)).contMDiff.contMDiffAt.comp x
    (contMDiffAt_pi_space.2 fun i => contMDiffAt_finsetSum fun j _ =>
      (T.contMDiffAt_change hk hl i j).smul ((F.contMDiffOn_turn k l (p j)).contMDiffAt
        (((T.isOpen_source k).inter (T.isOpen_source l)).mem_nhds ⟨hk, hl⟩)))

/-- The bundle of one-forms with values in a bundle, with the Levi-Civita connection. -/
def forms [FiniteDimensional ℝ V] (F : MetricBundle T V) :
    MetricBundle T (PiLp 2 fun _ : Fin n => V) where
  turn := F.formsTurn
  measurable_turn k p := by
    borelize M V
    have hg : Measurable fun x => fun i : Fin n => ∑ j, T.turn k x i j • F.turn k x (p j) :=
      measurable_pi_lambda _ fun i => Finset.measurable_sum _ fun j _ =>
        (T.measurable_turn k i j).smul (F.measurable_turn k (p j))
    have h := (PiLp.continuous_toLp 2 fun _ : Fin n => V).measurable.comp hg
    rwa [BorelSpace.measurable_eq (α := PiLp 2 fun _ : Fin n => V)] at h
  contMDiffOn_turn k l p := fun x hx => (F.contMDiffAt_formsTurn hx.1 hx.2 p).contMDiffWithinAt
  form k i x :=
    { toFun := fun a => WithLp.toLp 2 fun j =>
        F.form k i x (a j) - ∑ m, T.connection k i x j m • a m
      map_add' := fun a b => by
        ext j
        simp [Finset.sum_add_distrib]
        abel
      map_smul' := fun c a => by
        ext j
        simp [Finset.smul_sum, smul_comm c, smul_sub] }
  contMDiffOn_form k i p := fun x hx => by
    have h : ContMDiffAt I 𝓘(ℝ, PiLp 2 fun _ : Fin n => V) ∞ (fun x => WithLp.toLp 2 fun j =>
        ∑ b, T.turn k x i b • F.form k b x (p j) - ∑ m, T.leviCivita k i j m x • p m) x :=
      (PiLp.contDiff_toLp (n := ∞)).contMDiff.contMDiffAt.comp x (contMDiffAt_pi_space.2 fun j =>
        ((F.contMDiffOn_form k i (p j)).contMDiffAt ((T.isOpen_source k).mem_nhds hx)).sub
          (contMDiffAt_finsetSum fun m _ =>
            (T.contMDiffAt_leviCivita hx i j m).smul contMDiffAt_const))
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).contMDiffWithinAt
    ext j
    simp [smul_sub, Finset.smul_sum, smul_smul, ← T.sum_turn_mul_connection, Finset.sum_smul]
    rw [Finset.sum_comm]
  inner_form k i x p q := by
    have h (j : Fin n) : ⟪F.form k i x (p j) - ∑ m, T.connection k i x j m • p m, q j⟫ =
        ⟪F.form k i x (p j), q j⟫ - ∑ m, T.connection k i x j m * ⟪p m, q j⟫ := by
      simp [inner_sub_left, sum_inner, real_inner_smul_left]
    have h' (j : Fin n) : ⟪p j, F.form k i x (q j) - ∑ m, T.connection k i x j m • q m⟫ =
        ⟪p j, F.form k i x (q j)⟫ - ∑ m, T.connection k i x j m * ⟪p j, q m⟫ := by
      simp [inner_sub_right, inner_sum, real_inner_smul_right]
    have h1 : ∑ j, ∑ m, T.connection k i x j m * ⟪p m, q j⟫ =
        -∑ j, ∑ m, T.connection k i x j m * ⟪p j, q m⟫ := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun m _ => by rw [T.connection_swap, neg_mul]
    simp only [PiLp.inner_apply]
    show ∑ j, ⟪F.form k i x (p j) - ∑ m, T.connection k i x j m • p m, q j⟫ +
      ∑ j, ⟪p j, F.form k i x (q j) - ∑ m, T.connection k i x j m • q m⟫ = 0
    simp only [h, h', Finset.sum_sub_distrib, h1]
    have h2 : ∑ j, ⟪F.form k i x (p j), q j⟫ + ∑ j, ⟪p j, F.form k i x (q j)⟫ = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j _ => F.inner_form k i x _ _
    linarith
  turn_form k l i x p hk hl := by
    have hA (a b) : MDifferentiableAt I 𝓘(ℝ) (fun y => T.change k l y a b) x :=
      (T.contMDiffAt_change hk hl a b).mdifferentiableAt (by simp)
    have hG (q : V) : MDifferentiableAt I 𝓘(ℝ, V)
        (fun y => F.turn k y ((F.turn l y).symm q)) x :=
      ((F.contMDiffOn_turn k l q).contMDiffAt
        (((T.isOpen_source k).inter (T.isOpen_source l)).mem_nhds ⟨hk, hl⟩)).mdifferentiableAt
          (by simp)
    ext j
    set g : Fin n → V := fun b => F.turn k x ((F.turn l x).symm (p b)) with hg
    set A := T.change k l x with hAdef
    have h1 : (frameDeriv T.frame i (fun y => F.formsTurn k y ((F.formsTurn l y).symm p)) x) j =
        ∑ b, (A j b • frameDeriv T.frame i (fun y => F.turn k y ((F.turn l y).symm (p b))) x +
          frameDeriv T.frame i (fun y => T.change k l y j b) x • g b) := by
      have h := frameDeriv_clm_apply T.frame i (PiLp.proj 2 (fun _ : Fin n => V) j)
        ((F.contMDiffAt_formsTurn hk hl p).mdifferentiableAt (by simp))
      refine Eq.trans h.symm ?_
      have h' : (fun y => (PiLp.proj 2 (fun _ : Fin n => V) j : _ →L[ℝ] V)
          (F.formsTurn k y ((F.formsTurn l y).symm p))) =
          fun y => ∑ b, T.change k l y j b • F.turn k y ((F.turn l y).symm (p b)) :=
        funext fun y => F.formsTurn_formsTurn_symm k l y p j
      rw [h']
      refine (frameDeriv_finsetSum T.frame i Finset.univ
        fun b _ => (hA j b).smul (hG (p b))).trans ?_
      exact Finset.sum_congr rfl fun b _ => frameDeriv_fun_smul _ _ (hA j b) (hG (p b))
    have h2 := sum_smul_sum_smul A (T.connection l i x) g j
    have h3 := sum_smul_sum_smul (T.connection k i x) A g j
    have h4 (c : Fin n) : (T.connection k i x * A) j c =
        (A * T.connection l i x) j c + frameDeriv T.frame i (fun y => T.change k l y j c) x :=
      T.connection_change hk hl i j c
    simp only [h4, add_smul, Finset.sum_add_distrib] at h3
    rw [PiLp.add_apply, h1]
    refine (F.formsTurn_formsTurn_symm k l x _ j).trans ?_
    have h5 (b : Fin n) : F.turn k x ((F.turn l x).symm
        (F.form l i x (p b) - ∑ m, T.connection l i x b m • p m)) =
        frameDeriv T.frame i (fun y => F.turn k y ((F.turn l y).symm (p b))) x +
          F.form k i x (g b) - ∑ m, T.connection l i x b m • g m := by
      rw [map_sub, map_sub, F.turn_form k l i x (p b) hk hl]
      simp only [map_sum, map_smul, hg]
    have h6 : F.form k i x (∑ b, A j b • g b) = ∑ b, A j b • F.form k i x (g b) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun b _ => map_smul _ _ _
    have h7 (m : Fin n) : F.formsTurn k x ((F.formsTurn l x).symm p) m = ∑ b, A m b • g b :=
      F.formsTurn_formsTurn_symm k l x p m
    show ∑ b, A j b • F.turn k x ((F.turn l x).symm
        (F.form l i x (p b) - ∑ m, T.connection l i x b m • p m)) = _ +
      (F.form k i x (F.formsTurn k x ((F.formsTurn l x).symm p) j) -
        ∑ m, T.connection k i x j m • F.formsTurn k x ((F.formsTurn l x).symm p) m)
    simp only [h5, h7, h6, h3, ← h2, smul_add, smul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    abel

variable [FiniteDimensional ℝ V] (F : MetricBundle T V)

theorem forms_turn_apply (k : T.Index) (x : M) (a : PiLp 2 fun _ : Fin n => V) (i : Fin n) :
    F.forms.turn k x a i = ∑ j, T.turn k x i j • F.turn k x (a j) := rfl

theorem forms_form_apply (k : T.Index) (i : Fin n) (x : M) (a : PiLp 2 fun _ : Fin n => V)
    (j : Fin n) : F.forms.form k i x a j =
      F.form k i x (a j) - ∑ m, T.connection k i x j m • a m := rfl

end MetricBundle

end FurtherProofs.InstantonKnot
