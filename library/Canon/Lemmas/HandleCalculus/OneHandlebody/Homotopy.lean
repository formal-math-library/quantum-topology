/-
The homotopy type of the model 1-handlebody.
-/
import Canon.Lemmas.HandleCalculus.Model.Basic
import Canon.Lemmas.Manifold3.HandlebodyCrossing
import Canon.Lemmas.Manifold3.SmoothHandlebody
import Canon.Lemmas.Manifold3.SmoothHandlebodyModel
import Mathlib.Topology.Homotopy.Equiv

/-!
# The homotopy type of the model 1-handlebody

Dropping the last coordinate retracts `Trisection.model k` onto the smooth 3-dimensional
handlebody of genus `k`, so its fundamental group is free of rank `k`. With one handle it is
homeomorphic to the product of a circle and a 3-ball.

## Main results

* `HandleCalculus.OneHandlebody.nonempty_mulEquiv_freeGroup`: the fundamental group.
* `HandleCalculus.OneHandlebody.rank_unique`: free groups of different finite rank differ.
* `HandleCalculus.OneHandlebody.nonempty_homeomorph_model_one`: one handle gives `S¹ × B³`.
* `HandleCalculus.OneHandlebody.nonempty_homeomorph_frontier_model_one`: with boundary `S¹ × S²`.
-/

open Set Metric

noncomputable section

namespace HandleCalculus.OneHandlebody

open Manifold3

/-- The slice `w = 0` of the model. -/
def slice (k : ℕ) : C(smoothHandlebody k, Trisection.model k) where
  toFun q := ⟨!₂[q.1 0, q.1 1, q.1 2, 0], by
    have h : q.1 2 ^ 2 ≤ Surface.StandardModel.profile k (q.1 0) (q.1 1) := q.2
    rw [Model.mem_model_iff]
    simp only [Model.height, Matrix.cons_val]
    linarith⟩
  continuous_toFun := by fun_prop

/-- Forgetting the last coordinate. -/
def forget (k : ℕ) : C(Trisection.model k, smoothHandlebody k) where
  toFun q := ⟨!₂[q.1 0, q.1 1, q.1 2], by
    have h := Model.mem_model_iff.1 q.2
    unfold Model.height at h
    show _ ≤ Surface.StandardModel.profile k _ _
    simp only [Matrix.cons_val]
    nlinarith [sq_nonneg (q.1 3)]⟩
  continuous_toFun := by fun_prop

/-- The model retracts by deformation onto the slice. -/
def homotopyEquiv (k : ℕ) :
    ContinuousMap.HomotopyEquiv (Trisection.model k) (smoothHandlebody k) where
  toFun := forget k
  invFun := slice k
  left_inv := ⟨{
    toFun := fun p => ⟨!₂[p.2.1 0, p.2.1 1, p.2.1 2, (p.1 : ℝ) * p.2.1 3], by
      have h := Model.mem_model_iff.1 p.2.2
      rw [Model.mem_model_iff]
      unfold Model.height at h ⊢
      simp only [Matrix.cons_val]
      have ht : (p.1 : ℝ) ^ 2 ≤ 1 := pow_le_one₀ p.1.2.1 p.1.2.2
      nlinarith [sq_nonneg (p.2.1 3)]⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun q => by
      refine Subtype.ext ?_
      ext i
      fin_cases i <;> simp [slice, forget]
    map_one_left := fun q => by
      refine Subtype.ext ?_
      ext i
      fin_cases i <;> simp }⟩
  right_inv := by
    have : (forget k).comp (slice k) = ContinuousMap.id _ := by
      ext q i
      fin_cases i <;> simp [slice, forget]
    rw [this]

/-- The fundamental group of the model with `k` handles is free of rank `k`. -/
theorem nonempty_mulEquiv_freeGroup (k : ℕ) (x : Trisection.model k) :
    Nonempty (FundamentalGroup (Trisection.model k) x ≃* FreeGroup (Fin k)) := by
  obtain ⟨ψ, -⟩ := exists_isHandleCrossing k
  obtain ⟨e₀, -⟩ := exists_homeomorph_smoothHandlebody_handlebody k
  have : PathConnectedSpace (smoothHandlebody k) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_smoothHandlebody k)
  have : PathConnectedSpace (handlebody k) := e₀.surjective.pathConnectedSpace e₀.continuous
  let e := (homotopyEquiv k).trans e₀.toHomotopyEquiv
  exact ⟨(FundamentalGroup.mulEquivOfHomotopyEquiv e x).trans
    ((FundamentalGroup.fundamentalGroupMulEquivOfPathConnected _ _).trans ψ)⟩

/-- Isomorphic free groups of finite rank have the same rank. -/
theorem rank_unique {k l : ℕ} (e : FreeGroup (Fin k) ≃* FreeGroup (Fin l)) : k = l := by
  let G := Multiplicative (ZMod 2)
  have h : (Fin k → G) ≃ (Fin l → G) :=
    FreeGroup.lift.trans ((e.monoidHomCongrLeftEquiv (N := G)).trans FreeGroup.lift.symm)
  have h2 := Fintype.card_congr h
  simp [G] at h2
  exact h2

/-- The map that wraps a circle of balls onto the model with one handle: the unit circle times
the disc profile `(t - 5/9)² + z² + w² ≤ (4/9)²` in the squared radius `t`. -/
def wrap (p : Circle × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    EuclideanSpace ℝ (Fin 4) :=
  !₂[Real.sqrt (5 / 9 + 4 / 9 * p.2.1 0) * (p.1 : ℂ).re,
    Real.sqrt (5 / 9 + 4 / 9 * p.2.1 0) * (p.1 : ℂ).im, 4 / 9 * p.2.1 1, 4 / 9 * p.2.1 2]

/-- A point of the unit 3-ball has squared coordinates of sum at most one, so the squared radius
of its image by `wrap` is positive. -/
theorem wrap_radius_pos (v : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    v.1 0 ^ 2 + v.1 1 ^ 2 + v.1 2 ^ 2 ≤ 1 ∧ 0 < 5 / 9 + 4 / 9 * v.1 0 := by
  have h := pow_le_one₀ (n := 2) (norm_nonneg _) (mem_closedBall_zero_iff.1 v.2)
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h
  exact ⟨h, by nlinarith [sq_nonneg (v.1 0 + 1), sq_nonneg (v.1 1), sq_nonneg (v.1 2)]⟩

/-- A point of the circle has squared coordinates of sum one. -/
theorem circle_sq_add_sq (u : Circle) : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe u
  rw [Complex.normSq_apply] at h
  linarith

/-- The wrapping map is continuous. -/
theorem continuous_wrap : Continuous wrap := by unfold wrap; fun_prop

/-- The wrapping map is injective. -/
theorem injective_wrap : Function.Injective wrap := by
  have ha := fun v => (wrap_radius_pos v).2
  have hcirc := circle_sq_add_sq
  rintro ⟨u, v⟩ ⟨u', v'⟩ h
  have hi : ∀ i, wrap (u, v) i = wrap (u', v') i := fun i => by rw [h]
  have h0 := hi 0
  have h1 := hi 1
  have h2 := hi 2
  have h3 := hi 3
  simp only [wrap, Matrix.cons_val] at h0 h1 h2 h3
  have hs := Real.sq_sqrt (ha v).le
  have hs' := Real.sq_sqrt (ha v').le
  have hv0 : v.1 0 = v'.1 0 := by
    have := congrArg₂ (fun a b : ℝ => a ^ 2 + b ^ 2) h0 h1
    simp only [mul_pow, ← mul_add, hcirc, mul_one, hs, hs'] at this
    linarith
  rw [hv0] at h0 h1
  have hne : Real.sqrt (5 / 9 + 4 / 9 * v'.1 0) ≠ 0 := (Real.sqrt_pos.2 (ha v')).ne'
  refine Prod.ext (Subtype.ext (Complex.ext (mul_left_cancel₀ hne h0) (mul_left_cancel₀ hne h1)))
    (Subtype.ext ?_)
  ext i
  fin_cases i
  · exact hv0
  · show v.1 1 = v'.1 1
    linarith
  · show v.1 2 = v'.1 2
    linarith

/-- The height of the model with one handle at a wrapped point. -/
theorem height_wrap (p : Circle × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Model.height 1 (wrap p) = 16 / 81 * (‖p.2.1‖ ^ 2 - 1) := by
  obtain ⟨u, v⟩ := p
  rw [Model.height, Surface.StandardModel.profile, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three]
  simp only [wrap, Matrix.cons_val, Fin.prod_univ_one, Fin.val_zero, Nat.cast_one, Nat.cast_zero]
  have hs := Real.sq_sqrt (wrap_radius_pos v).2.le
  generalize Real.sqrt (5 / 9 + 4 / 9 * v.1 0) = s at hs
  have e : (s * (u : ℂ).re) ^ 2 + (s * (u : ℂ).im) ^ 2 = 5 / 9 + 4 / 9 * v.1 0 := by
    rw [mul_pow, mul_pow, ← mul_add, circle_sq_add_sq, mul_one, hs]
  linear_combination ((s * (u : ℂ).re) ^ 2 + (s * (u : ℂ).im) ^ 2 + 4 / 9 * v.1 0 - 5 / 9) * e

/-- The wrapping map covers the model with one handle. -/
theorem range_wrap : range wrap = Trisection.model 1 := by
  have hsq := fun v => (wrap_radius_pos v).1
  have ha := fun v => (wrap_radius_pos v).2
  have hcirc := circle_sq_add_sq
  ext q
  rw [Model.mem_model_iff, Model.height, Surface.StandardModel.profile]
  constructor
  · rintro ⟨⟨u, v⟩, rfl⟩
    simp only [wrap, Matrix.cons_val, Fin.prod_univ_one, Fin.val_zero, Nat.cast_one,
      Nat.cast_zero]
    have hs := Real.sq_sqrt (ha v).le
    generalize Real.sqrt (5 / 9 + 4 / 9 * v.1 0) = s at hs
    have e : (s * (u : ℂ).re) ^ 2 + (s * (u : ℂ).im) ^ 2 = 5 / 9 + 4 / 9 * v.1 0 := by
      rw [mul_pow, mul_pow, ← mul_add, hcirc, mul_one, hs]
    have := hsq v
    nlinarith [e]
  · intro hq
    simp only [Fin.prod_univ_one, Fin.val_zero, Nat.cast_one, Nat.cast_zero] at hq
    norm_num at hq
    set t := q 0 ^ 2 + q 1 ^ 2 with ht
    have ht0 : (1 : ℝ) / 9 ≤ t := by
      nlinarith [sq_nonneg (q 2), sq_nonneg (q 3), sq_nonneg (q 0), sq_nonneg (q 1),
        sq_nonneg (t - 1)]
    have hs0 : 0 < Real.sqrt t := Real.sqrt_pos.2 (by linarith)
    have hs := Real.sq_sqrt (show 0 ≤ t by linarith)
    let v : EuclideanSpace ℝ (Fin 3) := !₂[9 / 4 * (t - 5 / 9), 9 / 4 * q 2, 9 / 4 * q 3]
    have hv : v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _),
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp only [v, Matrix.cons_val]
      nlinarith
    have hu : (⟨q 0 / Real.sqrt t, q 1 / Real.sqrt t⟩ : ℂ) ∈ Submonoid.unitSphere ℂ := by
      rw [Submonoid.unitSphere, ← SetLike.mem_coe]
      show _ ∈ sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
        Complex.sq_norm, Complex.normSq_mk]
      field_simp
      linarith [hs, ht]
    refine ⟨(⟨_, hu⟩, ⟨v, hv⟩), ?_⟩
    have harg : 5 / 9 + 4 / 9 * (9 / 4 * (t - 5 / 9)) = t := by ring
    ext i
    fin_cases i <;> simp [wrap, v, harg] <;> field_simp

/-- With one handle the model is homeomorphic to `S¹ × B³`. -/
theorem nonempty_homeomorph_model_one :
    Nonempty ((Circle × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ≃ₜ Trisection.model 1) :=
  ⟨(continuous_wrap.isClosedEmbedding injective_wrap).toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr range_wrap)⟩

/-- With one handle the boundary of the model is homeomorphic to `S¹ × S²`. -/
theorem nonempty_homeomorph_frontier_model_one :
    Nonempty ((Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ≃ₜ
      frontier (Trisection.model 1)) := by
  let f : Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 4) :=
    fun p => wrap (p.1, ⟨p.2.1, sphere_subset_closedBall p.2.2⟩)
  have hf : Continuous f := continuous_wrap.comp (by fun_prop)
  have hinj : Function.Injective f := fun p q h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (injective_wrap h)
    exact Prod.ext h1 (Subtype.ext (congrArg Subtype.val h2 :))
  have hr : range f = frontier (Trisection.model 1) := by
    rw [Model.frontier_model]
    ext q
    constructor
    · rintro ⟨p, rfl⟩
      show Model.height 1 (wrap _) = 0
      rw [height_wrap, mem_sphere_zero_iff_norm.1 p.2.2]
      norm_num
    · intro (hq : Model.height 1 q = 0)
      obtain ⟨⟨u, v⟩, rfl⟩ := range_wrap.symm.subset (Model.mem_model_iff.2 hq.le)
      rw [height_wrap] at hq
      refine ⟨(u, ⟨v.1, mem_sphere_zero_iff_norm.2 ?_⟩), rfl⟩
      show ‖v.1‖ = 1
      rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
      linarith
  exact ⟨(hf.isClosedEmbedding hinj).toIsEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)⟩

end HandleCalculus.OneHandlebody
