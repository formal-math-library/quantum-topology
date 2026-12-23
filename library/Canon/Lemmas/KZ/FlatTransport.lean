import Canon.KZ.Monodromy
import Canon.Lemmas.KZ.Flat
import Canon.Lemmas.KZ.IteratedIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Formal horizontal sections over a square of configurations

A family of configurations of distinct points with two real parameters carries, for formal `ℏ`,
solutions of the Knizhnik–Zamolodchikov equations in both parameters at once: the coefficient of
`ℏ ^ (m + 1)` is a primitive of a closed form made from the coefficient of `ℏ ^ m`, the closedness
being the flatness of the connection. Hence the transports round the square agree.

## Main results

* `KZ.exists_squareSection`: the solutions on the plane of parameters.
* `KZ.exists_formalTransport`: the transport along a path, as a power series of endomorphisms
  with constant term `1`.
* `KZ.formalTransport_square`: the transports round a square of configurations agree.
-/

namespace KZ

open scoped TensorProduct
open Finset Function

variable {n : ℕ} {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule 𝔤 V] [LieModule ℂ 𝔤 V]
  [FiniteDimensional ℂ V]

section Square

/-- A family of configurations of `n` distinct points with two real parameters, twice
continuously differentiable in each point. -/
def IsConfigSquare (H : ℝ × ℝ → Fin n → ℂ) : Prop :=
  (∀ a, ContDiff ℝ 2 fun x => H x a) ∧ ∀ x, Injective (H x)

variable {H : ℝ × ℝ → Fin n → ℂ}

/-- The logarithmic differential of the difference of two points of a family. -/
noncomputable def logForm (H : ℝ × ℝ → Fin n → ℂ) (a b : Fin n) (x : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℂ :=
  ((4 * Real.pi * Complex.I)⁻¹ * (H x a - H x b)⁻¹) • fderiv ℝ (fun y => H y a - H y b) x

/-- On a velocity the logarithmic differential is the coefficient of the connection form. -/
theorem logForm_apply (hH : IsConfigSquare H) (a b : Fin n) (x e : ℝ × ℝ) :
    logForm H a b x e = formCoeff (H x) (fun k => fderiv ℝ (fun y => H y k) x e) a b := by
  have h : ∀ k, DifferentiableAt ℝ (fun y => H y k) x := fun k =>
    ((hH.1 k).differentiable (by norm_num)).differentiableAt
  rw [logForm, formCoeff, fderiv_fun_sub (h a) (h b)]
  simp [mul_assoc]

/-- The logarithmic differential is closed. -/
theorem exists_hasFDerivAt_logForm (hH : IsConfigSquare H) (a b : Fin n) (x : ℝ × ℝ) :
    ∃ D : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℂ, HasFDerivAt (logForm H a b) D x ∧
      ∀ e f, D e f = D f e := by
  by_cases hab : a = b
  · subst hab
    refine ⟨0, ?_, fun e f => rfl⟩
    have : logForm H a a = fun _ => 0 := funext fun y => by
      simp only [logForm, sub_self, fderiv_fun_const, Pi.zero_apply]
      refine ContinuousLinearMap.ext fun e => ?_
      simp
    rw [this]
    exact hasFDerivAt_const _ _
  set F : ℝ × ℝ → ℂ := fun y => H y a - H y b with hF
  have hC : ContDiff ℝ 2 F := (hH.1 a).sub (hH.1 b)
  have hne : F x ≠ 0 := sub_ne_zero.2 fun h => hab (hH.2 x h)
  have hd : HasFDerivAt F (fderiv ℝ F x) x :=
    (hC.differentiable (by norm_num)).differentiableAt.hasFDerivAt
  have hdd : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) x) x :=
    (((hC.fderiv_right (m := 1) (by norm_num)).differentiable
      (by norm_num)).differentiableAt).hasFDerivAt
  have hinv : HasFDerivAt (fun y => (4 * Real.pi * Complex.I : ℂ)⁻¹ * (F y)⁻¹)
      ((4 * Real.pi * Complex.I : ℂ)⁻¹ • ((-(F x ^ 2)⁻¹ : ℂ) • fderiv ℝ F x)) x :=
    ((hasDerivAt_inv hne).comp_hasFDerivAt x hd).const_mul _
  refine ⟨_, hinv.smul hdd, fun e f => ?_⟩
  have hsym := (hC.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  simp only [add_apply,
    ContinuousLinearMap.smulRight_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hsym e f]
  ring

/-- `W m` is the coefficient of `ℏ ^ m` of a solution on the plane of parameters: it is constant
for `m = 0`, and the differential of `W (m + 1)` is the connection form applied to `W m`. -/
def IsSquareSection (t : 𝔤 ⊗[ℂ] 𝔤) (H : ℝ × ℝ → Fin n → ℂ) (W : ℕ → ℝ × ℝ → ⨂[ℂ]^n V) :
    Prop :=
  (∀ x, W 0 x = W 0 0) ∧
    ∀ m (φ : Module.Dual ℂ (⨂[ℂ]^n V)) x, ∃ D : ℝ × ℝ →L[ℝ] ℂ,
      HasFDerivAt (fun y => φ (W (m + 1) y)) D x ∧
        ∀ e, D e = φ (connectionForm V t (H x) (fun a => fderiv ℝ (fun y => H y a) x e) (W m x))

/-- A primitive of the connection form applied to a function whose differential is the connection
form applied to another one, normalised at the origin. -/
theorem exists_primitive {t : 𝔤 ⊗[ℂ] 𝔤} (ht : LieAlgebra.IsSymmInvariantTensor ℂ t)
    (hH : IsConfigSquare H) (W U : ℝ × ℝ → ⨂[ℂ]^n V)
    (hW : ∀ (φ : Module.Dual ℂ (⨂[ℂ]^n V)) x, ∃ D : ℝ × ℝ →L[ℝ] ℂ,
      HasFDerivAt (fun y => φ (W y)) D x ∧
        ∀ e, D e = φ (connectionForm V t (H x) (fun a => fderiv ℝ (fun y => H y a) x e) (U x))) :
    ∃ X : ℝ × ℝ → ⨂[ℂ]^n V, X 0 = 0 ∧
      ∀ (φ : Module.Dual ℂ (⨂[ℂ]^n V)) x, ∃ D : ℝ × ℝ →L[ℝ] ℂ,
        HasFDerivAt (fun y => φ (X y)) D x ∧
          ∀ e, D e = φ (connectionForm V t (H x) (fun a => fderiv ℝ (fun y => H y a) x e) (W x)) := by
  set B := Module.finBasis ℂ (⨂[ℂ]^n V)
  let α : Module.Dual ℂ (⨂[ℂ]^n V) → ℝ × ℝ → ℝ × ℝ →L[ℝ] ℂ := fun φ x =>
    ∑ a, ∑ b, φ (offDiagLeg V t a b (W x)) • logForm H a b x
  have hα : ∀ φ x e, α φ x e =
      φ (connectionForm V t (H x) (fun a => fderiv ℝ (fun y => H y a) x e) (W x)) := by
    intro φ x e
    simp only [α, connectionForm, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, LinearMap.coe_sum, map_sum,
      LinearMap.smul_apply, map_smul, smul_eq_mul, logForm_apply hH]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_comm _ _
  have hclosed : ∀ φ x, ∃ D : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℂ,
      HasFDerivAt (α φ) D x ∧ ∀ e f, D e f = D f e := by
    intro φ x
    choose Dg hDg hDge using fun a b => hW (φ.comp (offDiagLeg V t a b)) x
    choose Dl hDl hDls using fun a b => exists_hasFDerivAt_logForm hH a b x
    refine ⟨_, HasFDerivAt.fun_sum fun a _ => HasFDerivAt.fun_sum fun b _ =>
      (hDg a b).smul (hDl a b), fun e f => ?_⟩
    let ω : ℝ × ℝ → Module.End ℂ (⨂[ℂ]^n V) := fun d =>
      connectionForm V t (H x) fun a => fderiv ℝ (fun y => H y a) x d
    have main : ∀ d d', ∑ a, ∑ b, Dg a b d • logForm H a b x d' = φ (ω d' (ω d (U x))) := by
      intro d d'
      simp only [hDge, logForm_apply hH, LinearMap.comp_apply, ω]
      conv_rhs => rw [connectionForm]
      simp only [LinearMap.coe_sum, Finset.sum_apply, map_sum, LinearMap.smul_apply, map_smul,
        smul_eq_mul]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_comm _ _
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_add, Pi.add_apply,
      ContinuousLinearMap.smulRight_apply, FunLike.coe_smul, Pi.smul_apply, Finset.sum_add_distrib,
      LinearMap.comp_apply, main, hDls _ _ e f]
    congr 1
    exact congrArg φ (LinearMap.congr_fun
      (connectionForm_commute (V := V) ht (hH.2 x) _ _).eq (U x))
  choose Dα hDα hsym using hclosed
  have hp : ∀ k, ∃ f : ℝ × ℝ → ℂ, ∀ x, HasFDerivAt f (α (B.coord k) x) x := fun k => by
    obtain ⟨f, hf⟩ := convex_univ.exists_forall_hasFDerivWithinAt_of_hasFDerivWithinAt_symmetric
      (fun x _ => (hDα (B.coord k) x).hasFDerivWithinAt)
      fun x _ e _ f _ => hsym (B.coord k) x e f
    exact ⟨f, fun x => hasFDerivWithinAt_univ.1 (hf x trivial)⟩
  choose f hf using hp
  refine ⟨fun x => ∑ k, (f k x - f k 0) • B k, by simp, fun φ x => ⟨∑ k, φ (B k) • α (B.coord k) x,
    ?_, fun e => ?_⟩⟩
  · simp only [map_sum, map_smul, smul_eq_mul]
    exact HasFDerivAt.fun_sum fun k _ => ((hf k x).sub_const _).mul_const (φ (B k))
  · simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      hα, smul_eq_mul]
    conv_rhs => rw [← B.sum_repr (connectionForm V t (H x) _ (W x))]
    simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply, mul_comm (φ _)]

/-- Through every vector at the origin of the parameters there is a solution on the plane of
parameters. -/
theorem exists_squareSection {t : 𝔤 ⊗[ℂ] 𝔤} (ht : LieAlgebra.IsSymmInvariantTensor ℂ t)
    (hH : IsConfigSquare H) (v : ⨂[ℂ]^n V) :
    ∃ W, IsSquareSection t H W ∧ W 0 0 = v ∧ ∀ m, W (m + 1) 0 = 0 := by
  let P : (ℝ × ℝ → ⨂[ℂ]^n V) → Prop := fun W => ∃ U : ℝ × ℝ → ⨂[ℂ]^n V,
    ∀ (φ : Module.Dual ℂ (⨂[ℂ]^n V)) x, ∃ D : ℝ × ℝ →L[ℝ] ℂ,
      HasFDerivAt (fun y => φ (W y)) D x ∧
        ∀ e, D e = φ (connectionForm V t (H x) (fun a => fderiv ℝ (fun y => H y a) x e) (U x))
  have step : ∀ W : {W // P W}, ∃ X : {X // P X}, X.1 0 = 0 ∧
      ∀ (φ : Module.Dual ℂ (⨂[ℂ]^n V)) x, ∃ D : ℝ × ℝ →L[ℝ] ℂ,
        HasFDerivAt (fun y => φ (X.1 y)) D x ∧
          ∀ e, D e =
            φ (connectionForm V t (H x) (fun a => fderiv ℝ (fun y => H y a) x e) (W.1 x)) := by
    rintro ⟨W, U, hW⟩
    obtain ⟨X, h0, hX⟩ := exists_primitive ht hH W U hW
    exact ⟨⟨X, W, hX⟩, h0, hX⟩
  choose next hnext0 hnext using step
  have h0 : P fun _ => v :=
    ⟨fun _ => 0, fun φ x => ⟨0, hasFDerivAt_const _ _, fun e => by simp⟩⟩
  let Ws : ℕ → {W // P W} := fun m => next^[m] ⟨fun _ => v, h0⟩
  have hs : ∀ m, Ws (m + 1) = next (Ws m) := fun m => Function.iterate_succ_apply' next m _
  exact ⟨fun m => (Ws m).1, ⟨fun x => rfl, fun m φ x => by simpa [hs m] using hnext (Ws m) φ x⟩,
    rfl, fun m => by simpa [hs m] using hnext0 (Ws m)⟩

omit [FiniteDimensional ℂ V] in
/-- A solution on the plane of parameters is a horizontal section along every horizontal line of
parameters. -/
theorem IsSquareSection.horizontal_snd {t : 𝔤 ⊗[ℂ] 𝔤}
    (ht : LieAlgebra.IsSymmInvariantTensor ℂ t) (hH : IsConfigSquare H)
    {W : ℕ → ℝ × ℝ → ⨂[ℂ]^n V} (hW : IsSquareSection t H W) (u : ℝ) :
    IsFormalHorizontal V t (fun s => H (u, s)) fun m s => W m (u, s) := by
  intro φ s
  have hp : HasDerivAt (fun s : ℝ => (u, s)) ((0, 1) : ℝ × ℝ) s :=
    (hasDerivAt_const s u).prodMk (hasDerivAt_id' s)
  refine ⟨?_, fun m => ?_⟩
  · simp only [hW.1 (u, _)]
    exact hasDerivAt_const _ _
  · obtain ⟨D, hD, hDe⟩ := hW.2 m φ (u, s)
    refine ((hD.comp_hasDerivAt s hp).congr_deriv ?_)
    rw [hDe, pathOperator_eq_connectionForm ht]
    refine congrArg (fun d => φ (connectionForm V t _ d _)) (funext fun a => ?_)
    exact (((hH.1 a).differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt
      s hp).deriv.symm

omit [FiniteDimensional ℂ V] in
/-- A solution on the plane of parameters is a horizontal section along every vertical line of
parameters. -/
theorem IsSquareSection.horizontal_fst {t : 𝔤 ⊗[ℂ] 𝔤}
    (ht : LieAlgebra.IsSymmInvariantTensor ℂ t) (hH : IsConfigSquare H)
    {W : ℕ → ℝ × ℝ → ⨂[ℂ]^n V} (hW : IsSquareSection t H W) (s : ℝ) :
    IsFormalHorizontal V t (fun u => H (u, s)) fun m u => W m (u, s) := by
  intro φ u
  have hp : HasDerivAt (fun u : ℝ => (u, s)) ((1, 0) : ℝ × ℝ) u :=
    (hasDerivAt_id' u).prodMk (hasDerivAt_const u s)
  refine ⟨?_, fun m => ?_⟩
  · simp only [hW.1 (_, s)]
    exact hasDerivAt_const _ _
  · obtain ⟨D, hD, hDe⟩ := hW.2 m φ (u, s)
    refine ((hD.comp_hasDerivAt u hp).congr_deriv ?_)
    rw [hDe, pathOperator_eq_connectionForm ht]
    refine congrArg (fun d => φ (connectionForm V t _ d _)) (funext fun a => ?_)
    exact (((hH.1 a).differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt
      u hp).deriv.symm

end Square

section Transport

omit [FiniteDimensional ℂ V] in
/-- Formal horizontal sections with the same initial series are equal. -/
theorem formalHorizontal_ext {t : 𝔤 ⊗[ℂ] 𝔤} {γ : ℝ → Fin n → ℂ} {G G' : ℕ → ℝ → ⨂[ℂ]^n V}
    (hG : IsFormalHorizontal V t γ G) (hG' : IsFormalHorizontal V t γ G')
    (h0 : ∀ m, G m 0 = G' m 0) (m : ℕ) (s : ℝ) : G m s = G' m s := by
  induction m generalizing s with
  | zero =>
    refine IteratedIntegral.eq_of_forall_dual_apply_eq fun φ => ?_
    exact IteratedIntegral.eq_of_hasDerivAt_of_eq_zero (fun u => φ (G 0 u)) (fun u => φ (G' 0 u))
      (fun _ => 0) (fun u => (hG φ u).1) (fun u => (hG' φ u).1) (congrArg φ (h0 0)) s
  | succ m ih =>
    refine IteratedIntegral.eq_of_forall_dual_apply_eq fun φ => ?_
    exact IteratedIntegral.eq_of_hasDerivAt_of_eq_zero (fun u => φ (G (m + 1) u))
      (fun u => φ (G' (m + 1) u)) (fun u => φ (pathOperator V t γ u (G m u)))
      (fun u => (hG φ u).2 m) (fun u => ih u ▸ (hG' φ u).2 m) (congrArg φ (h0 (m + 1))) s

/-- `A` is the formal transport along `γ` from time `0` to time `1`: it carries the initial series
of every horizontal section to its end series, and every series is the initial one of a
horizontal section. -/
def IsFormalTransportSeries (t : 𝔤 ⊗[ℂ] 𝔤) (γ : ℝ → Fin n → ℂ)
    (A : PowerSeries (Module.End ℂ (⨂[ℂ]^n V))) : Prop :=
  (∀ v, ∃ G, IsFormalHorizontal V t γ G ∧ G 0 0 = v ∧ ∀ m, G (m + 1) 0 = 0) ∧
    ∀ G, IsFormalHorizontal V t γ G →
      ∀ m, G m 1 = ∑ p ∈ antidiagonal m, PowerSeries.coeff p.1 A (G p.2 0)

/-- The transport along a twice continuously differentiable path of distinct points exists, and
its constant term is `1`. -/
theorem exists_formalTransport {t : 𝔤 ⊗[ℂ] 𝔤} (ht : LieAlgebra.IsSymmInvariantTensor ℂ t)
    {γ : ℝ → Fin n → ℂ} (hγ : ∀ a, ContDiff ℝ 2 fun s => γ s a) (hinj : ∀ s, Injective (γ s)) :
    ∃ A : (PowerSeries (Module.End ℂ (⨂[ℂ]^n V)))ˣ,
      IsFormalTransportSeries t γ A.val ∧ PowerSeries.coeff 0 A.val = 1 := by
  have hH : IsConfigSquare fun x : ℝ × ℝ => γ x.2 :=
    ⟨fun a => (hγ a).comp contDiff_snd, fun x => hinj x.2⟩
  choose W hW hW0 hWs using fun v : ⨂[ℂ]^n V => exists_squareSection ht hH v
  let S : (⨂[ℂ]^n V) → ℕ → ℝ → ⨂[ℂ]^n V := fun v m s => W v m (0, s)
  have hS : ∀ v, IsFormalHorizontal V t γ (S v) := fun v => (hW v).horizontal_snd ht hH 0
  have hS0 : ∀ v, S v 0 0 = v := fun v => hW0 v
  have hSs : ∀ v m, S v (m + 1) 0 = 0 := fun v m => hWs v m
  have hSm : ∀ v m, S v m 0 = if m = 0 then v else 0 := fun v m => by
    cases m <;> simp [hS0, hSs]
  have hlin : ∀ (v w : ⨂[ℂ]^n V) (c : ℂ) m s, S (c • v + w) m s = c • S v m s + S w m s := by
    intro v w c m s
    refine formalHorizontal_ext (hS _) (G' := fun m s => c • S v m s + S w m s) (fun φ u => ?_)
      (fun m => by simp only [hSm]; split_ifs <;> simp) m s
    simp only [map_add, map_smul, smul_eq_mul]
    exact ⟨by simpa using ((hS v φ u).1.const_mul c).fun_add (hS w φ u).1,
      fun m => ((hS v φ u).2 m |>.const_mul c).fun_add ((hS w φ u).2 m)⟩
  have hzero : ∀ m s, S 0 m s = 0 := fun m s => by simpa using hlin 0 0 1 m s
  let L : ℕ → ℝ → Module.End ℂ (⨂[ℂ]^n V) := fun m s =>
    { toFun := fun v => S v m s
      map_add' := fun v w => by simpa using hlin v w 1 m s
      map_smul' := fun c v => by simpa [hzero] using hlin v 0 c m s }
  set A : PowerSeries (Module.End ℂ (⨂[ℂ]^n V)) := PowerSeries.mk fun m => L m 1
  have hA0 : PowerSeries.coeff 0 A = 1 := by
    refine LinearMap.ext fun v => ?_
    rw [PowerSeries.coeff_mk]
    change S v 0 1 = v
    simpa [S, (hW v).1 (0, 1)] using hW0 v
  have hc : PowerSeries.constantCoeff A = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hA0]
  refine ⟨(PowerSeries.isUnit_iff_constantCoeff.2 (hc ▸ isUnit_one)).unit, ⟨fun v =>
    ⟨S v, hS v, hS0 v, hSs v⟩, fun G hG m => ?_⟩, by simpa using hA0⟩
  have key : ∀ m s, G m s = ∑ p ∈ antidiagonal m, S (G p.2 0) p.1 s := by
    intro m s
    refine formalHorizontal_ext hG (G' := fun m s => ∑ p ∈ antidiagonal m, S (G p.2 0) p.1 s)
      (fun φ u => ⟨?_, fun m => ?_⟩) (fun m => ?_) m s
    · simpa using (hS (G 0 0) φ u).1
    · simp only [map_sum, Finset.Nat.sum_antidiagonal_succ]
      simpa using (hS (G (m + 1) 0) φ u).1.fun_add
        (HasDerivAt.fun_sum fun p (_ : p ∈ antidiagonal m) => (hS (G p.2 0) φ u).2 p.1)
    · rcases m with _ | m
      · simp [hS0]
      · simp [Finset.Nat.sum_antidiagonal_succ, hS0, hSs]
  simpa [A, L] using key m 1

/-- Round a square of configurations the formal transports agree: going along the bottom edge and
then along the right one gives the same as along the left and then the top one. -/
theorem formalTransport_square {t : 𝔤 ⊗[ℂ] 𝔤} (ht : LieAlgebra.IsSymmInvariantTensor ℂ t)
    {H : ℝ × ℝ → Fin n → ℂ} (hH : IsConfigSquare H)
    {L R B T : PowerSeries (Module.End ℂ (⨂[ℂ]^n V))}
    (hL : IsFormalTransportSeries t (fun s => H (0, s)) L)
    (hR : IsFormalTransportSeries t (fun s => H (1, s)) R)
    (hB : IsFormalTransportSeries t (fun u => H (u, 0)) B)
    (hT : IsFormalTransportSeries t (fun u => H (u, 1)) T) : R * B = T * L := by
  refine PowerSeries.ext fun m => LinearMap.ext fun v => ?_
  obtain ⟨W, hW, hW0, hWs⟩ := exists_squareSection ht hH v
  have start : ∀ (A : PowerSeries (Module.End ℂ (⨂[ℂ]^n V))) k,
      ∑ p ∈ antidiagonal k, PowerSeries.coeff p.1 A (W p.2 (0, 0)) = PowerSeries.coeff k A v := by
    intro A k
    rw [Finset.sum_eq_single (k, 0)]
    · exact congrArg _ hW0
    · rintro ⟨i, j⟩ hij hne
      cases j with
      | zero => simp only [mem_antidiagonal] at hij; simp_all
      | succ j =>
        have : W (j + 1) (0, 0) = 0 := hWs j
        simp [this]
    · simp
  have b : ∀ k, W k (1, 0) = PowerSeries.coeff k B v := fun k =>
    (hB.2 _ (hW.horizontal_fst ht hH 0) k).trans (start B k)
  have l : ∀ k, W k (0, 1) = PowerSeries.coeff k L v := fun k =>
    (hL.2 _ (hW.horizontal_snd ht hH 0) k).trans (start L k)
  have r : W m (1, 1) = _ := hR.2 _ (hW.horizontal_snd ht hH 1) m
  have u : W m (1, 1) = _ := hT.2 _ (hW.horizontal_fst ht hH 1) m
  simpa [PowerSeries.coeff_mul, Module.End.mul_apply, b, l] using r.symm.trans u

end Transport

end KZ
