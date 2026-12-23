import Canon.Lemmas.RingTheory.GradedCompletionFlow
import Canon.Lemmas.KashiwaraVergne.TanExp
import Canon.KashiwaraVergne.Tder
import Canon.Lemmas.NumberTheory.ModifiedBernoulli

/-!
# The Kashiwara–Vergne equations in a complete graded algebra with traces

Let `𝒜` be the family of the graded pieces of an algebra over a field `k` of characteristic
zero, with completion `Â`, and let `x₀, x₁` be two elements of degree one. The noncommutative
formal series in two variables are evaluated at them by an algebra map
`KV.Ass.evalGen x : KV.Ass k (Fin 2) → Â`. This file transports the two equations of the
Kashiwara–Vergne problem to `Â`, along the following data:

* a derivation `D` of `Â` that raises the degree and acts on the two elements `x_i` as the
  tangential derivation of a tuple `u` of series acts on the variables;
* a linear map `W` from the series to the centre of `Â`, a *trace*: it kills `1`, takes the
  same value on `f * g` and on `g * f`, does not lower the starting degree, and intertwines the
  tangential derivation of `u` with `D`;
* the element `c = W (∑ x_i ∂_i u_i)`, the image of the divergence of `u`.

If `exp u (x₀ + x₁) = ch(x₀, x₁)` and the Jacobian cocycle of `exp u` is the class of
`a(x₀) + a(x₁) - a(ch(x₀, x₁))` for a power series `a` in one variable, then

`exp (D + c ·) (exp (W a(x₀ + x₁)) * exp (x₀ + x₁)) =
  exp (W a(x₀)) * exp (W a(x₁)) * (exp x₀ * exp x₁)`

(`KV.expOp_add_mulLeft_kernel`). For Jacobi diagrams `D` is the grafting of the trees of `u`,
`W` closes a strand into a wheel, and `D + c ·` takes its values in the link relators; the
identity is then the diagrammatic form of the Kashiwara–Vergne theorem that underlies the
Wheeling theorem. `KV.expOp_add_mulLeft_kernel_modifiedBernoulli` is the same identity with
the series of the modified Bernoulli numbers in place of `a`, for traces that kill the odd
powers of `x₀`, `x₁` and `x₀ + x₁`.
-/

open GradedCompletion (degreeGE component sumSeq expOp exp)
open FreeAlgebra (gradedPart basisFreeMonoid basisFreeMonoid_apply basisFreeMonoid_mul
  gradedPart_eq_span_basis)

namespace KV

section Sum

variable {K : Type*} [Field K] {X : Type*}

/-- The sum of a sequence of noncommutative series is the sum of the sequence in the graded
completion of the free algebra. -/
theorem Ass.sum_eq_sumSeq :
    (Ass.sum : (ℕ → Ass K X) →ₗ[K] Ass K X) = sumSeq (gradedPart K X) := by
  refine LinearMap.ext fun s => GradedCompletion.ext fun d => ?_
  rw [Ass.component_sum, GradedCompletion.component_sumSeq]

/-- The tangential automorphism of a tuple is the exponential of its tangential derivation. -/
theorem tanExp_eq_expOp {n : ℕ} (a : Fin n → Ass K (Fin n)) : tanExp a = expOp (tupleDer a) := by
  rw [tanExp, Ass.sum_eq_sumSeq]
  rfl

/-- A tangential derivation raises the degree of the completion of the free algebra. -/
theorem raisesDegree_tupleDer_completion {n : ℕ} (a : Fin n → Ass K (Fin n)) :
    GradedCompletion.RaisesDegree (tupleDer a) := fun _ _ hf =>
  tupleDer_mem_degreeGE_succ a hf

end Sum

section Eval

variable {k : Type*} [Field k] {ι : Type*} {A : Type*} [Ring A] [Algebra k A]
  {𝒜 : ℕ → Submodule k A} [SetLike.GradedMonoid 𝒜]

/-- The value of a word of length `d` at elements of degree one has degree `d`. -/
theorem lift_basisFreeMonoid_mem (x : ι → 𝒜 1) (w : FreeMonoid ι) :
    FreeAlgebra.lift k (fun i => (x i : A)) (basisFreeMonoid k ι w) ∈ 𝒜 w.length := by
  induction w using FreeMonoid.inductionOn' with
  | one =>
    rw [basisFreeMonoid_apply, map_one, map_one, FreeMonoid.length_one]
    exact SetLike.GradedOne.one_mem
  | of_mul i w ih =>
    rw [← basisFreeMonoid_mul, map_mul, basisFreeMonoid_apply k ι (FreeMonoid.of i),
      FreeMonoid.lift_eval_of, FreeAlgebra.lift_ι_apply, FreeMonoid.length_mul,
      FreeMonoid.length_of]
    exact SetLike.mul_mem_graded (x i).2 ih

/-- The value of a noncommutative polynomial that is homogeneous of degree `d` at elements of
degree one has degree `d`. -/
theorem lift_mem_of_mem_gradedPart (x : ι → 𝒜 1) {d : ℕ} {p : FreeAlgebra k ι}
    (hp : p ∈ gradedPart k ι d) : FreeAlgebra.lift k (fun i => (x i : A)) p ∈ 𝒜 d := by
  rw [gradedPart_eq_span_basis] at hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨w, hw, rfl⟩ := hp
    have hw : w.length = d := hw
    exact hw ▸ lift_basisFreeMonoid_mem x w
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add p q _ _ hp hq =>
    rw [map_add]
    exact Submodule.add_mem _ hp hq
  | smul r p _ hp =>
    rw [map_smul]
    exact Submodule.smul_mem _ r hp

/-- The evaluation of the noncommutative formal series in the letters `ι` at a family `x` of
elements of degree one of a graded algebra: the algebra map to the graded completion that
replaces, in every term, each letter `i` by `x i`. -/
noncomputable def Ass.evalGen (x : ι → 𝒜 1) : Ass k ι →ₐ[k] GradedCompletion 𝒜 :=
  GradedCompletion.map (FreeAlgebra.lift k fun i => (x i : A)) fun _ _ hp =>
    lift_mem_of_mem_gradedPart x hp

/-- The term of degree `d` of the value of a series is the value of its term of degree `d`. -/
theorem Ass.component_evalGen (x : ι → 𝒜 1) (d : ℕ) (f : Ass k ι) :
    component 𝒜 d (Ass.evalGen x f) =
      FreeAlgebra.lift k (fun i => (x i : A)) (component (gradedPart k ι) d f) :=
  GradedCompletion.component_map _ _ d f

/-- The value of the variable `i` is the element `x i`, in degree one. -/
theorem Ass.evalGen_gen (x : ι → 𝒜 1) (i : ι) :
    Ass.evalGen x (Ass.gen i) = GradedCompletion.ofHomogeneous 𝒜 1 (x i) := by
  refine GradedCompletion.ext fun d => ?_
  rw [Ass.component_evalGen, GradedCompletion.component_ofHomogeneous,
    GradedCompletion.component_apply, Ass.coe_gen, PowerSeries.coeff_monomial]
  split_ifs
  · rw [FreeAlgebra.lift_ι_apply]
  · rw [map_zero]

/-- The evaluation does not lower the starting degree. -/
theorem Ass.evalGen_mem_degreeGE (x : ι → 𝒜 1) {f : Ass k ι} {n : ℕ}
    (hf : f ∈ degreeGE (gradedPart k ι) n) : Ass.evalGen x f ∈ degreeGE 𝒜 n := by
  rw [GradedCompletion.mem_degreeGE] at hf ⊢
  intro d hd
  rw [Ass.component_evalGen, hf d hd, map_zero]

/-- The evaluation commutes with the exponential. -/
theorem Ass.evalGen_exp [CharZero k] (x : ι → 𝒜 1) (f : Ass k ι) :
    Ass.evalGen x (exp f) = exp (Ass.evalGen x f) :=
  GradedCompletion.map_exp _ _ f

/-- Two linear maps from the noncommutative formal series to a graded completion that do not
lower the starting degree and agree on the polynomials are equal. -/
theorem Ass.linearMap_ext_of_lift_gen_of_filtered {T T' : Ass k ι →ₗ[k] GradedCompletion 𝒜}
    (hT : ∀ n, ∀ f ∈ degreeGE (gradedPart k ι) n, T f ∈ degreeGE 𝒜 n)
    (hT' : ∀ n, ∀ f ∈ degreeGE (gradedPart k ι) n, T' f ∈ degreeGE 𝒜 n)
    (h : ∀ p, T (FreeAlgebra.lift k (Ass.gen : ι → Ass k ι) p) =
      T' (FreeAlgebra.lift k (Ass.gen : ι → Ass k ι) p)) : T = T' := by
  refine LinearMap.ext fun f => GradedCompletion.eq_of_forall_sub_mem_degreeGE fun N => ?_
  obtain ⟨p, hp⟩ := Ass.exists_sub_lift_gen_mem_degreeGE f N
  have h1 := Submodule.sub_mem _ (hT N _ hp) (hT' N _ hp)
  rw [map_sub, map_sub, h p] at h1
  simpa using h1

/-- A linear map from the series to a graded completion that does not lower the starting degree
commutes with the values of power series in one variable at series without constant term. -/
theorem Ass.apply_evalSeries_eq_sumSeq {W : Ass k ι →ₗ[k] GradedCompletion 𝒜}
    (hW : ∀ n, ∀ f ∈ degreeGE (gradedPart k ι) n, W f ∈ degreeGE 𝒜 n) (a : PowerSeries k)
    {f : Ass k ι} (hf : Ass.coeff [] f = 0) :
    W (Ass.evalSeries a f) = sumSeq 𝒜 fun m => PowerSeries.coeff m a • W (f ^ m) := by
  rw [Ass.evalSeries, Ass.sum_eq_sumSeq, GradedCompletion.map_sumSeq hW
    (fun m => Submodule.smul_mem _ _ (Ass.pow_mem_degreeGE hf m))]
  congr 1
  funext m
  rw [map_smul]

end Eval

section Transport

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A]
  {𝒜 : ℕ → Submodule k A} [SetLike.GradedMonoid 𝒜] {n : ℕ}

/-- A derivation `D` of a graded completion that raises the degree and acts on the elements
`x i` of degree one as the tangential derivation of a tuple `u` acts on the variables, acts on
the value of every series `f` at `x` as the tangential derivation:
`D (f(x)) = (u f)(x)`. -/
theorem apply_evalGen_eq_evalGen_tupleDer (x : Fin n → 𝒜 1) (u : Fin n → Ass k (Fin n))
    {D : Module.End k (GradedCompletion 𝒜)} (hD : ∀ a b, D (a * b) = D a * b + a * D b)
    (hDr : GradedCompletion.RaisesDegree D)
    (hDx : ∀ i, D (Ass.evalGen x (Ass.gen i)) =
      Ass.evalGen x (Ass.gen i * u i - u i * Ass.gen i)) (f : Ass k (Fin n)) :
    D (Ass.evalGen x f) = Ass.evalGen x (tupleDer u f) := by
  have hD1 : D 1 = 0 := by
    have h := hD 1 1
    simp only [mul_one, one_mul] at h
    exact left_eq_add.mp h
  have key : D ∘ₗ (Ass.evalGen x).toLinearMap = (Ass.evalGen x).toLinearMap ∘ₗ tupleDer u := by
    refine Ass.linearMap_ext_of_lift_gen_of_filtered (fun m f hf => ?_) (fun m f hf => ?_)
      fun p => ?_
    · exact GradedCompletion.degreeGE_antitone 𝒜 (Nat.le_succ m)
        (hDr m _ (Ass.evalGen_mem_degreeGE x hf))
    · exact Ass.evalGen_mem_degreeGE x (tupleDer_mem_degreeGE u hf)
    · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
      induction p using FreeAlgebra.induction with
      | grade0 r =>
        rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, hD1,
          smul_zero, Algebra.algebraMap_eq_smul_one, map_smul, tupleDer_one, smul_zero, map_zero]
      | grade1 i => rw [FreeAlgebra.lift_ι_apply, hDx, tupleDer_gen]
      | mul p q hp hq =>
        rw [map_mul, map_mul, hD, hp, hq, tupleDer_mul, map_add, map_mul, map_mul, add_comm]
      | add p q hp hq => rw [map_add, map_add, map_add, map_add, map_add, hp, hq]
  exact LinearMap.congr_fun key f

variable [CharZero k]

/-- **The Kashiwara–Vergne equations in a complete graded algebra with traces.** Let `x₀, x₁`
be elements of degree one of a graded algebra, `u` a pair of noncommutative series with
`exp u (x₀ + x₁) = ch(x₀, x₁)` whose Jacobian cocycle is the class of
`a(x₀) + a(x₁) - a(ch(x₀, x₁))` for a power series `a` without constant term. Let `D` be a
derivation of the completion that raises the degree and acts on `x₀, x₁` as the tangential
derivation of `u`, let `W` be a central trace on the series that does not lower the starting
degree and intertwines the tangential derivation of `u` with `D`, and let
`c = W (∑ x_i ∂_i u_i)`. Then
`exp (D + c ·) (exp (W a(x₀ + x₁)) * exp (x₀ + x₁)) =
  exp (W a(x₀)) * exp (W a(x₁)) * (exp x₀ * exp x₁)`. -/
theorem expOp_add_mulLeft_kernel {x : Fin 2 → 𝒜 1} {u : Fin 2 → Ass k (Fin 2)}
    {a : PowerSeries k}
    (h1 : tanExp u (Ass.gen 0 + Ass.gen 1) = ch (Ass.gen 0) (Ass.gen 1))
    (ha : PowerSeries.constantCoeff a = 0)
    (h2 : jac u = tr.mk (Ass.evalSeries a (Ass.gen 0) + Ass.evalSeries a (Ass.gen 1) -
      Ass.evalSeries a (ch (Ass.gen 0) (Ass.gen 1))))
    {D : Module.End k (GradedCompletion 𝒜)} (hD : ∀ f g, D (f * g) = D f * g + f * D g)
    (hDr : GradedCompletion.RaisesDegree D)
    (hDx : ∀ i, D (Ass.evalGen x (Ass.gen i)) =
      Ass.evalGen x (Ass.gen i * u i - u i * Ass.gen i))
    {W : Ass k (Fin 2) →ₗ[k] GradedCompletion 𝒜} (hW1 : W 1 = 0)
    (hWc : ∀ f g, W (f * g) = W (g * f))
    (hWf : ∀ n, ∀ f ∈ degreeGE (gradedPart k (Fin 2)) n, W f ∈ degreeGE 𝒜 n)
    (hWz : ∀ f y, Commute (W f) y) (hWD : ∀ f, D (W f) = W (tupleDer u f))
    {c : GradedCompletion 𝒜} (hc : c = W (∑ i, Ass.gen i * Ass.partialDeriv i (u i))) :
    expOp (D + LinearMap.mulLeft k c)
        (exp (W (Ass.evalSeries a (Ass.gen 0 + Ass.gen 1))) *
          exp (Ass.evalGen x (Ass.gen 0) + Ass.evalGen x (Ass.gen 1))) =
      exp (W (Ass.evalSeries a (Ass.gen 0))) * exp (W (Ass.evalSeries a (Ass.gen 1))) *
        (exp (Ass.evalGen x (Ass.gen 0)) * exp (Ass.evalGen x (Ass.gen 1))) := by
  have hur := raisesDegree_tupleDer_completion u
  -- the derivation and its exponential on the values of series and on the traces
  have hDev : ∀ f, D (Ass.evalGen x f) = Ass.evalGen x (tupleDer u f) :=
    apply_evalGen_eq_evalGen_tupleDer x u hD hDr hDx
  have hEev : ∀ f, expOp D (Ass.evalGen x f) = Ass.evalGen x (tanExp u f) := fun f => by
    rw [tanExp_eq_expOp]
    exact (GradedCompletion.map_expOp (T := (Ass.evalGen x).toLinearMap)
      (fun _ _ hf => Ass.evalGen_mem_degreeGE x hf) hur (fun f => (hDev f).symm) f).symm
  have hEW : ∀ f, expOp D (W f) = W (tanExp u f) := fun f => by
    rw [tanExp_eq_expOp]
    exact (GradedCompletion.map_expOp hWf hur (fun f => (hWD f).symm) f).symm
  have hDpow : ∀ (m : ℕ) (f : Ass k (Fin 2)), (D ^ m) (W f) = W ((tupleDer u ^ m) f) := by
    intro m
    induction m with
    | zero => intro f; rfl
    | succ m ih =>
      intro f
      rw [pow_succ', Module.End.mul_apply, ih, hWD, pow_succ', Module.End.mul_apply]
  -- the element `c` and its iterated derivatives
  have hg : ∑ i, Ass.gen i * Ass.partialDeriv i (u i) ∈ degreeGE (gradedPart k (Fin 2)) 1 :=
    Submodule.sum_mem _ fun i _ => Ass.mul_mem_degreeGE_left (Ass.gen_mem_degreeGE_one i) _
  have hc1 : c ∈ degreeGE 𝒜 1 := hc ▸ hWf 1 _ hg
  have hcomm : ∀ i j, Commute ((D ^ i) c) ((D ^ j) c) := fun i j => by
    rw [hc, hDpow]
    exact hWz _ _
  -- the Jacobian cocycle
  have hJ : sumSeq 𝒜 (fun m => ((m + 1).factorial : k)⁻¹ • (D ^ m) c) =
      W (Ass.evalSeries a (Ass.gen 0)) + W (Ass.evalSeries a (Ass.gen 1)) -
        W (Ass.evalSeries a (ch (Ass.gen 0) (Ass.gen 1))) := by
    have e1 : sumSeq 𝒜 (fun m => ((m + 1).factorial : k)⁻¹ • (D ^ m) c) =
        W (Ass.sum fun m => ((m + 1).factorial : k)⁻¹ •
          (tupleDer u ^ m) (∑ i, Ass.gen i * Ass.partialDeriv i (u i))) := by
      rw [Ass.sum_eq_sumSeq, GradedCompletion.map_sumSeq hWf
        (fun m => Submodule.smul_mem _ _ (hur.pow_apply_mem_self m _))]
      congr 1
      funext m
      rw [map_smul, hc, hDpow]
    rw [e1, ← map_add, ← map_sub]
    exact tr.apply_eq_of_mk_eq W hW1 hWc h2
  -- constant terms
  have hx01 : Ass.coeff [] (Ass.gen 0 + Ass.gen 1 : Ass k (Fin 2)) = 0 := by
    simp [Ass.coeff_gen]
  have hS0 : ∀ f, component 𝒜 0 (W (Ass.evalSeries a f)) = 0 := fun f => by
    have h : Ass.evalSeries a f ∈ degreeGE (gradedPart k (Fin 2)) 1 := by
      rw [Ass.mem_degreeGE_one_iff, Ass.coeff_evalSeries]
      simp [ha]
    exact GradedCompletion.mem_degreeGE.mp (hWf 1 _ h) 0 Nat.one_pos
  have hev0 : ∀ f : Ass k (Fin 2), Ass.coeff [] f = 0 →
      component 𝒜 0 (Ass.evalGen x f) = 0 := fun f hf =>
    GradedCompletion.mem_degreeGE.mp
      (Ass.evalGen_mem_degreeGE x (Ass.mem_degreeGE_one_iff.mpr hf)) 0 Nat.one_pos
  -- the exponential of `D` on the kernel
  have hT : tanExp u (Ass.evalSeries a (Ass.gen 0 + Ass.gen 1)) =
      Ass.evalSeries a (ch (Ass.gen 0) (Ass.gen 1)) := by
    have hF := isFilteredAlgHom_tanExp u
    rw [← h1, Ass.evalSeries, Ass.evalSeries, Ass.sum_eq_sumSeq,
      GradedCompletion.map_sumSeq hF.2.2
        (fun m => Submodule.smul_mem _ _ (Ass.pow_mem_degreeGE hx01 m))]
    congr 1
    funext m
    rw [map_smul, hF.map_pow]
  have step : expOp D (exp (W (Ass.evalSeries a (Ass.gen 0 + Ass.gen 1))) *
      exp (Ass.evalGen x (Ass.gen 0) + Ass.evalGen x (Ass.gen 1))) =
      exp (W (Ass.evalSeries a (ch (Ass.gen 0) (Ass.gen 1)))) *
        (exp (Ass.evalGen x (Ass.gen 0)) * exp (Ass.evalGen x (Ass.gen 1))) := by
    rw [GradedCompletion.expOp_mul hD hDr, GradedCompletion.expOp_exp hD hDr (hS0 _), hEW, hT,
      ← map_add, GradedCompletion.expOp_exp hD hDr (hev0 _ hx01), hEev, h1, ← Ass.evalGen_exp,
      exp_ch, map_mul, Ass.evalGen_exp, Ass.evalGen_exp]
  have h0 : component 𝒜 0 (W (Ass.evalSeries a (Ass.gen 0)) + W (Ass.evalSeries a (Ass.gen 1)) -
      W (Ass.evalSeries a (ch (Ass.gen 0) (Ass.gen 1)))) = 0 := by
    rw [map_sub, map_add, hS0, hS0, hS0, add_zero, sub_zero]
  rw [GradedCompletion.expOp_add_mulLeft hD hDr hc1 hcomm, hJ, step, ← mul_assoc,
    ← GradedCompletion.exp_add h0 (hS0 _) (hWz _ _).symm, sub_add_cancel,
    GradedCompletion.exp_add (hS0 _) (hS0 _) (hWz _ _)]

/-- **The Kashiwara–Vergne equations with the modified Bernoulli numbers.** In the situation
of `KV.expOp_add_mulLeft_kernel`, suppose that the even coefficients of the power series `a`,
from degree two on, are the modified Bernoulli numbers `b_m`, that `a` has no terms of degree
`0` and `1`, and that the trace `W` kills the odd powers of `x₀`, of `x₁` and of `x₀ + x₁`.
Then the identity holds with the series `∑ b_m W (f ^ m)` in place of `W a(f)`:
`exp (D + c ·) (exp (∑ b_m W ((x₀ + x₁) ^ m)) * exp (x₀ + x₁)) =
  exp (∑ b_m W (x₀ ^ m)) * exp (∑ b_m W (x₁ ^ m)) * (exp x₀ * exp x₁)`. -/
theorem expOp_add_mulLeft_kernel_modifiedBernoulli {x : Fin 2 → 𝒜 1}
    {u : Fin 2 → Ass k (Fin 2)} {a : PowerSeries k}
    (h1 : tanExp u (Ass.gen 0 + Ass.gen 1) = ch (Ass.gen 0) (Ass.gen 1))
    (ha : PowerSeries.X ^ 2 ∣ a)
    (h2 : jac u = tr.mk (Ass.evalSeries a (Ass.gen 0) + Ass.evalSeries a (Ass.gen 1) -
      Ass.evalSeries a (ch (Ass.gen 0) (Ass.gen 1))))
    (hb : ∀ m, Even m → 2 ≤ m → PowerSeries.coeff m a = algebraMap ℚ k (modifiedBernoulli m))
    {D : Module.End k (GradedCompletion 𝒜)} (hD : ∀ f g, D (f * g) = D f * g + f * D g)
    (hDr : GradedCompletion.RaisesDegree D)
    (hDx : ∀ i, D (Ass.evalGen x (Ass.gen i)) =
      Ass.evalGen x (Ass.gen i * u i - u i * Ass.gen i))
    {W : Ass k (Fin 2) →ₗ[k] GradedCompletion 𝒜} (hW1 : W 1 = 0)
    (hWc : ∀ f g, W (f * g) = W (g * f))
    (hWf : ∀ n, ∀ f ∈ degreeGE (gradedPart k (Fin 2)) n, W f ∈ degreeGE 𝒜 n)
    (hWz : ∀ f y, Commute (W f) y) (hWD : ∀ f, D (W f) = W (tupleDer u f))
    (hodd : ∀ m, Odd m → W (Ass.gen 0 ^ m) = 0 ∧ W (Ass.gen 1 ^ m) = 0 ∧
      W ((Ass.gen 0 + Ass.gen 1) ^ m) = 0)
    {c : GradedCompletion 𝒜} (hc : c = W (∑ i, Ass.gen i * Ass.partialDeriv i (u i))) :
    expOp (D + LinearMap.mulLeft k c)
        (exp (sumSeq 𝒜 fun m => algebraMap ℚ k (modifiedBernoulli m) •
            W ((Ass.gen 0 + Ass.gen 1) ^ m)) *
          exp (Ass.evalGen x (Ass.gen 0) + Ass.evalGen x (Ass.gen 1))) =
      exp (sumSeq 𝒜 fun m => algebraMap ℚ k (modifiedBernoulli m) • W (Ass.gen 0 ^ m)) *
        exp (sumSeq 𝒜 fun m => algebraMap ℚ k (modifiedBernoulli m) • W (Ass.gen 1 ^ m)) *
        (exp (Ass.evalGen x (Ass.gen 0)) * exp (Ass.evalGen x (Ass.gen 1))) := by
  have ha0 : ∀ m < 2, PowerSeries.coeff m a = 0 := PowerSeries.X_pow_dvd_iff.mp ha
  have key : ∀ f : Ass k (Fin 2), Ass.coeff [] f = 0 → (∀ m, Odd m → W (f ^ m) = 0) →
      W (Ass.evalSeries a f) =
        sumSeq 𝒜 fun m => algebraMap ℚ k (modifiedBernoulli m) • W (f ^ m) := by
    intro f hf hodd'
    rw [Ass.apply_evalSeries_eq_sumSeq hWf a hf]
    congr 1
    funext m
    rcases Nat.even_or_odd m with hm | hm
    · rcases Nat.lt_or_ge m 2 with h | h
      · obtain rfl : m = 0 := by
          rcases hm with ⟨j, rfl⟩
          omega
        rw [ha0 0 h, modifiedBernoulli_zero, map_zero]
      · rw [hb m hm h]
    · rw [hodd' m hm, smul_zero, smul_zero]
  have hx0 : Ass.coeff [] (Ass.gen 0 : Ass k (Fin 2)) = 0 := by simp [Ass.coeff_gen]
  have hx1 : Ass.coeff [] (Ass.gen 1 : Ass k (Fin 2)) = 0 := by simp [Ass.coeff_gen]
  have hx01 : Ass.coeff [] (Ass.gen 0 + Ass.gen 1 : Ass k (Fin 2)) = 0 := by
    rw [map_add, hx0, hx1, add_zero]
  rw [← key _ hx0 fun m hm => (hodd m hm).1, ← key _ hx1 fun m hm => (hodd m hm).2.1,
    ← key _ hx01 fun m hm => (hodd m hm).2.2]
  exact expOp_add_mulLeft_kernel h1
    (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact ha0 0 Nat.zero_lt_two)
    h2 hD hDr hDx hW1 hWc hWf hWz hWD hc

end Transport

end KV
