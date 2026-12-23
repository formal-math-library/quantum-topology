import Canon.KashiwaraVergne.FreeLie
import Canon.Lemmas.LieSuper.Duflo.ConvExp

/-!
# Evaluation of noncommutative series in the convolution algebra

A family `φ i : s → A` of linear maps gives the maps `evGen s hs φ i = φ i ∘ linearPart` of
degree one in the convolution algebra, and `LieSuper.UniversalEnveloping.ev s hs φ` evaluates a
noncommutative formal series in variables indexed by `X` at them.  The evaluation commutes with
exponential and logarithm, so it carries the Campbell–Hausdorff series to the logarithm of a
product of exponentials (`cexp_ev_mul_cexp_ev`).
-/

namespace LieSuper

namespace UniversalEnveloping

open scoped TensorProduct

section Ev

variable {k : Type*} [Field k] [CharZero k] {W : Type*} [AddCommGroup W] [Module k W]
  (s : LieSuperalgebraB k W) (hs : s.bracket = 0) {A : Type*} [Ring A] [Algebra k A] {X : Type*}

/-- The linear map `U(s) → A` of degree one attached to a linear map `φ i` on the module of
`s`: the projection onto the component of degree one, followed by `φ i`. -/
noncomputable def evGen (φ : X → W →ₗ[k] A) (i : X) :
    WithConv (UniversalEnveloping s →ₗ[k] A) :=
  WithConv.toConv (φ i ∘ₗ linearPart s hs)

omit [CharZero k] in
/-- The value of a noncommutative polynomial that is homogeneous of degree `d` at the maps
`evGen s hs φ i` is supported in degree `d`. -/
theorem lift_evGen_mem (φ : X → W →ₗ[k] A) (d : ℕ) (a : FreeAlgebra k X)
    (ha : a ∈ FreeAlgebra.gradedPart k X d) :
    FreeAlgebra.lift k (evGen s hs φ) a ∈ convDegree s hs A d := by
  have h1 : ∀ m ∈ Submodule.span k (Set.range (FreeAlgebra.ι k (X := X))),
      FreeAlgebra.lift k (evGen s hs φ) m ∈ convDegree s hs A 1 := by
    intro m hm
    induction hm using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [FreeAlgebra.lift_ι_apply]
      exact toConv_comp_linearPart_mem s hs (φ i)
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      rw [map_smul]
      exact Submodule.smul_mem _ c hx
  unfold FreeAlgebra.gradedPart at ha
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r SetLike.GradedOne.one_mem
  | add x y i hx hy ihx ihy =>
    rw [map_add]
    exact Submodule.add_mem _ ihx ihy
  | mem_mul m hm i x hx ih =>
    rw [map_mul, Nat.succ_eq_add_one, add_comm]
    exact SetLike.mul_mem_graded (h1 m hm) ih

/-- The value of a noncommutative formal series in the letters `X` at the maps
`evGen s hs φ i` of the convolution algebra: the term of degree `d` of the series is a
noncommutative polynomial, whose value is supported on the component of degree `d`. -/
noncomputable def ev (φ : X → W →ₗ[k] A) :
    KV.Ass k X →ₐ[k] WithConv (UniversalEnveloping s →ₗ[k] A) :=
  ((pieces s hs (A := A)).symm : GradedCompletion (convDegree s hs A) →ₐ[k]
      WithConv (UniversalEnveloping s →ₗ[k] A)).comp
    (GradedCompletion.map (FreeAlgebra.lift k (evGen s hs φ)) (lift_evGen_mem s hs φ))

variable {s hs}

omit [CharZero k] in
/-- The value of a series is the map whose formal sum of pieces is the series of the values of
its terms. -/
theorem ev_apply (φ : X → W →ₗ[k] A) (Φ : KV.Ass k X) :
    ev s hs φ Φ = (pieces s hs).symm
      (GradedCompletion.map (FreeAlgebra.lift k (evGen s hs φ)) (lift_evGen_mem s hs φ) Φ) :=
  rfl

omit [CharZero k] in
/-- The formal sum of the pieces of the value of a series. -/
theorem pieces_ev (φ : X → W →ₗ[k] A) (Φ : KV.Ass k X) :
    pieces s hs (ev s hs φ Φ) =
      GradedCompletion.map (FreeAlgebra.lift k (evGen s hs φ)) (lift_evGen_mem s hs φ) Φ := by
  rw [ev_apply, AlgEquiv.apply_symm_apply]

omit [CharZero k] in
/-- The part in degree `d` of the value of a series: the value of its term of degree `d`. -/
theorem piece_ev (φ : X → W →ₗ[k] A) (Φ : KV.Ass k X) (d : ℕ) :
    piece s hs d (ev s hs φ Φ) = FreeAlgebra.lift k (evGen s hs φ)
      (GradedCompletion.component (FreeAlgebra.gradedPart k X) d Φ) := by
  rw [ev_apply, piece_pieces_symm, GradedCompletion.component_map]

omit [CharZero k] in
/-- The value of a letter. -/
theorem ev_gen (φ : X → W →ₗ[k] A) (i : X) : ev s hs φ (KV.Ass.gen i) = evGen s hs φ i := by
  refine conv_ext s hs fun d => ?_
  have h1 : GradedCompletion.component (FreeAlgebra.gradedPart k X) d (KV.Ass.gen i) =
      if d = 1 then FreeAlgebra.ι k i else 0 :=
    PowerSeries.coeff_monomial d 1 (FreeAlgebra.ι k i)
  have h2 : piece s hs d (evGen s hs φ i) = if d = 1 then evGen s hs φ i else 0 :=
    piece_of_mem s hs (toConv_comp_linearPart_mem s hs (φ i)) d
  rw [piece_ev, h1, h2]
  split_ifs
  · rw [FreeAlgebra.lift_ι_apply]
  · rw [map_zero]

omit [CharZero k] in
/-- The value at `1` of a convolution product is the product of the values at `1`. -/
theorem mul_ofConv_apply_one (f h : WithConv (UniversalEnveloping s →ₗ[k] A)) :
    (f * h).ofConv 1 = f.ofConv 1 * h.ofConv 1 := by
  change LinearMap.mul' k A (TensorProduct.map f.ofConv h.ofConv (comul s 1)) = _
  rw [comul_one, TensorProduct.map_tmul, LinearMap.mul'_apply]

omit [CharZero k] in
/-- The value at `1` of the value of a series: its constant term. -/
theorem ev_apply_one (φ : X → W →ₗ[k] A) (Φ : KV.Ass k X) :
    (ev s hs φ Φ).ofConv 1 = algebraMap k A (KV.Ass.coeff [] Φ) := by
  have h0 : GradedCompletion.component (FreeAlgebra.gradedPart k X) 0 Φ =
      algebraMap k (FreeAlgebra k X) (KV.Ass.coeff [] Φ) := by
    have h1 := GradedCompletion.mem_degreeGE.mp (KV.Ass.sub_algebraMap_coeff_nil_mem Φ) 0
      Nat.zero_lt_one
    rw [map_sub, GradedCompletion.component_algebraMap, if_pos rfl, sub_eq_zero] at h1
    exact h1
  have h2 := piece_zero_apply s hs (ev s hs φ Φ) 1
  rw [show counit s (1 : UniversalEnveloping s) = 1 from map_one _, one_smul, piece_ev, h0,
    AlgHom.commutes] at h2
  rw [← h2]
  change KV.Ass.coeff [] Φ • algebraMap k A (counit s 1) = _
  rw [show counit s (1 : UniversalEnveloping s) = 1 from map_one _, map_one,
    Algebra.algebraMap_eq_smul_one]

/-- Evaluation commutes with the exponential. -/
theorem ev_exp (φ : X → W →ₗ[k] A) (Φ : KV.Ass k X) :
    ev s hs φ (GradedCompletion.exp Φ) = cexp s hs (ev s hs φ Φ) := by
  rw [cexp, pieces_ev, ← GradedCompletion.map_exp, ← ev_apply]

/-- Evaluation commutes with the logarithm. -/
theorem ev_log (φ : X → W →ₗ[k] A) (Φ : KV.Ass k X) :
    ev s hs φ (GradedCompletion.log Φ) = clog s hs (ev s hs φ Φ) := by
  rw [clog, pieces_ev, ← GradedCompletion.map_log, ← ev_apply]

/-- The Campbell–Hausdorff formula in the convolution algebra. -/
theorem cexp_ev_mul_cexp_ev (φ : X → W →ₗ[k] A) (a b : KV.Ass k X) :
    cexp s hs (ev s hs φ a) * cexp s hs (ev s hs φ b) = cexp s hs (ev s hs φ (KV.ch a b)) := by
  have h1 : (cexp s hs (ev s hs φ a) * cexp s hs (ev s hs φ b)).ofConv 1 = 1 := by
    rw [mul_ofConv_apply_one, cexp_apply_one, cexp_apply_one, mul_one]
  rw [KV.ch, ev_log, map_mul, ev_exp, ev_exp, cexp_clog h1]

omit [CharZero k] in
/-- The part in degree `n` of the value of a sum of series `F d` of order at least `d`: only
the terms with `d ≤ n` enter. -/
theorem piece_ev_sum (φ : X → W →ₗ[k] A) (F : ℕ → KV.Ass k X) (n : ℕ) :
    piece s hs n (ev s hs φ (KV.Ass.sum F)) =
      ∑ d ∈ Finset.range (n + 1), piece s hs n (ev s hs φ (F d)) := by
  rw [piece_ev, KV.Ass.component_sum, map_sum]
  exact Finset.sum_congr rfl fun d _ => (piece_ev φ (F d) n).symm

omit [CharZero k] in
/-- The value of a series of order at least `N` has no parts in the degrees below `N`. -/
theorem piece_ev_eq_zero {φ : X → W →ₗ[k] A} {Φ : KV.Ass k X} {N : ℕ}
    (hΦ : Φ ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart k X) N) {n : ℕ} (hn : n < N) :
    piece s hs n (ev s hs φ Φ) = 0 := by
  rw [piece_ev, GradedCompletion.mem_degreeGE.mp hΦ n hn, map_zero]

omit [CharZero k] in
/-- An algebra map of the coefficients commutes with evaluation. -/
theorem algHom_comp_ev {B : Type*} [Ring B] [Algebra k B] (ρ : A →ₐ[k] B)
    (φ : X → W →ₗ[k] A) (Φ : KV.Ass k X) :
    ρ.toLinearMap ∘ₗ (ev s hs φ Φ).ofConv =
      (ev s hs (fun i => ρ.toLinearMap ∘ₗ φ i) Φ).ofConv := by
  have h1 : (convMapRight ρ).comp (FreeAlgebra.lift k (evGen s hs φ)) =
      FreeAlgebra.lift k (evGen s hs fun i => ρ.toLinearMap ∘ₗ φ i) := by
    refine FreeAlgebra.hom_ext (funext fun i => ?_)
    simp only [Function.comp_apply, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply]
    rfl
  have h2 : convMapRight ρ (ev s hs φ Φ) = ev s hs (fun i => ρ.toLinearMap ∘ₗ φ i) Φ := by
    refine conv_ext s hs fun d => ?_
    have h3 : piece s hs d (convMapRight ρ (ev s hs φ Φ)) =
        convMapRight ρ (piece s hs d (ev s hs φ Φ)) := rfl
    rw [h3, piece_ev, piece_ev, ← h1]
    rfl
  exact congrArg WithConv.ofConv h2

end Ev

end UniversalEnveloping

end LieSuper
