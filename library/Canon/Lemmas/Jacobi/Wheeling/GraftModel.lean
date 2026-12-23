import Canon.Lemmas.RingTheory.GradedCompletionShift
import Canon.Lemmas.Jacobi.Wheeling.KVTransport
import Canon.Lemmas.Jacobi.Wheeling.KVSolution
import Canon.Lemmas.KashiwaraVergne.Dynkin
import Canon.Lemmas.KashiwaraVergne.PolyTangential
import Canon.Lemmas.LieSuper.Duflo.TangentialDivergence

/-!
# Graft models of the Kashiwara–Vergne calculus

The diagrammatic form of the Kashiwara–Vergne identity, isolated from the diagrams: a *graft
model* is the finite list of operations and identities on a graded algebra from which the
identity of the two kernels of the wheeling theorem follows by pure algebra.

## Main definitions

* `KV.combSum`: the combination of combs attached to a noncommutative polynomial in two letters.
* `KV.GraftModel`: a graded algebra with a pair of elements of degree one, trees and combs,
  graftings, divergences and a map of wheels, a trace on the noncommutative polynomials.
* `KV.GraftModel.wheelSeries`: the series `∑ b_m wh (f ^ m)` of a series `f`, with the modified
  Bernoulli numbers as coefficients.

## Main statements

* `KV.component_tupleDer`: the terms of the tangential derivation of a tuple of series, through
  the tangential derivations of the terms of the tuple.
* `KV.apply_combSum_eq`: a linear map on trees that is known on combs is known on the
  combination of combs of every homogeneous Lie polynomial (Dynkin–Specht–Wever).
* `KV.GraftModel.graftOp_evalGen_gen`, `KV.GraftModel.graftOp_wheelMap`,
  `KV.GraftModel.dv_treeOf`: the grafting operator of a pair of Lie series acts as its tangential
  derivation, commutes with the map of wheels, and has the wheels of `x_i ∂_i` as divergence.
* `KV.GraftModel.component_kernel_sub_mem`: the terms of
  `Ω(x₀) Ω(x₁) exp X₀ exp X₁ - Ω(x₀ + x₁) exp (X₀ + X₁)` lie in every submodule that
  contains the elements `graft i g a + dv i g * a`.
-/

open GradedCompletion (degreeGE component sumSeq expOp exp shiftOp mapL ofHomogeneous)
open FreeAlgebra (gradedPart basisFreeMonoid basisFreeMonoid_apply basisFreeMonoid_mul
  gradedPart_eq_span_basis)

namespace KV

attribute [local instance] LieRing.ofAssociativeRing

section Components

variable {K : Type*} [Field K] {X : Type*}

/-- The term of degree `e` of `∂_k f`, for a series `f`, is `∂_k` of the term of degree
`e + 1` of `f`. -/
theorem Ass.component_partialDeriv [DecidableEq X] (k : X) (f : Ass K X) (e : ℕ) :
    component (gradedPart K X) e (Ass.partialDeriv k f) =
      polyPartialDeriv K k (component (gradedPart K X) (e + 1) f) := by
  rw [Ass.partialDeriv, Ass.component_mkLinear]
  exact FreeAlgebra.homogeneousComponent_of_mem
    (polyPartialDeriv_mem_gradedPart k (Ass.component_mem (e + 1) f))

/-- The term of degree `d + 1` of `x_k f` is `x_k` times the term of degree `d` of `f`. -/
theorem Ass.component_gen_mul (k : X) (f : Ass K X) (d : ℕ) :
    component (gradedPart K X) (d + 1) (Ass.gen k * f) =
      FreeAlgebra.ι K k * component (gradedPart K X) d f := by
  rw [Ass.component_mul, Finset.sum_eq_single (1, d)]
  · rw [GradedCompletion.component_apply, Ass.coe_gen, PowerSeries.coeff_monomial_same]
  · intro p hp hne
    have hp' := Finset.mem_antidiagonal.mp hp
    have h1 : p.1 ≠ 1 := by
      intro h
      exact hne (Prod.ext h (by simp only; omega))
    rw [GradedCompletion.component_apply, Ass.coe_gen, PowerSeries.coeff_monomial, if_neg h1,
      zero_mul]
  · intro h
    exact absurd (Finset.mem_antidiagonal.mpr (add_comm 1 d)) h

/-- The term of degree `d + 1` of `f x_k` is the term of degree `d` of `f` times `x_k`. -/
theorem Ass.component_mul_gen (k : X) (f : Ass K X) (d : ℕ) :
    component (gradedPart K X) (d + 1) (f * Ass.gen k) =
      component (gradedPart K X) d f * FreeAlgebra.ι K k := by
  rw [Ass.component_mul, Finset.sum_eq_single (d, 1)]
  · rw [GradedCompletion.component_apply (d := 1), Ass.coe_gen, PowerSeries.coeff_monomial_same]
  · intro p hp hne
    have hp' := Finset.mem_antidiagonal.mp hp
    have h1 : p.2 ≠ 1 := by
      intro h
      exact hne (Prod.ext (by simp only; omega) h)
    rw [GradedCompletion.component_apply (d := p.2), Ass.coe_gen, PowerSeries.coeff_monomial,
      if_neg h1, mul_zero]
  · intro h
    exact absurd (Finset.mem_antidiagonal.mpr (rfl : d + 1 = d + 1)) h

/-- The term of degree `0` of `x_k f` vanishes. -/
theorem Ass.component_zero_gen_mul (k : X) (f : Ass K X) :
    component (gradedPart K X) 0 (Ass.gen k * f) = 0 :=
  GradedCompletion.mem_degreeGE.mp
    (Ass.mul_mem_degreeGE_left (Ass.gen_mem_degreeGE_one k) f) 0 Nat.one_pos

/-- The term of degree `0` of `f x_k` vanishes. -/
theorem Ass.component_zero_mul_gen (k : X) (f : Ass K X) :
    component (gradedPart K X) 0 (f * Ass.gen k) = 0 :=
  GradedCompletion.mem_degreeGE.mp
    (Ass.mul_mem_degreeGE_right f (Ass.gen_mem_degreeGE_one k)) 0 Nat.one_pos

end Components

section Bridge

variable {K : Type*} [Field K] {n : ℕ}

/-- The evaluation of the series at the letters themselves is the identity. -/
theorem Ass.evalGen_ι (f : Ass K (Fin n)) :
    Ass.evalGen (𝒜 := gradedPart K (Fin n))
      (fun i => ⟨FreeAlgebra.ι K i, FreeAlgebra.ι_mem_gradedPart_one i⟩) f = f := by
  refine GradedCompletion.ext fun d => ?_
  rw [Ass.component_evalGen]
  have hid : FreeAlgebra.lift K (FreeAlgebra.ι K (X := Fin n)) = AlgHom.id K _ := by
    apply FreeAlgebra.hom_ext
    funext i
    simp
  exact AlgHom.congr_fun hid _

/-- The terms of the tangential derivation of a tuple `u` of series: the term of degree `d` of
`u f` is the sum, over `i + j = d`, of the tangential derivation of the terms of degree `i` of
`u`, applied to the term of degree `j` of `f`. -/
theorem component_tupleDer (u : Fin n → Ass K (Fin n)) (f : Ass K (Fin n)) (d : ℕ) :
    component (gradedPart K (Fin n)) d (tupleDer u f) =
      ∑ p ∈ Finset.antidiagonal d,
        polyTupleDer (fun i => component (gradedPart K (Fin n)) p.1 (u i))
          (component (gradedPart K (Fin n)) p.2 f) := by
  have hE : ∀ i j, ∀ a ∈ gradedPart K (Fin n) j,
      polyTupleDer (fun l => component (gradedPart K (Fin n)) i (u l)) a ∈
        gradedPart K (Fin n) (i + j) :=
    fun i j a ha => polyTupleDer_mem_gradedPart (fun l => Ass.component_mem i (u l)) ha
  have key := apply_evalGen_eq_evalGen_tupleDer (𝒜 := gradedPart K (Fin n))
    (fun i => ⟨FreeAlgebra.ι K i, FreeAlgebra.ι_mem_gradedPart_one i⟩) u
    (D := shiftOp (fun m => polyTupleDer fun l => component (gradedPart K (Fin n)) m (u l)) hE)
    (GradedCompletion.shiftOp_mul hE fun i p q a _ b _ => polyTupleDer_mul _ a b)
    (GradedCompletion.raisesDegree_shiftOp hE fun j a _ => by
      rw [polyTupleDer_eq_zero_of_mem_gradedPart_zero fun l => Ass.component_mem 0 (u l),
        LinearMap.zero_apply])
    (fun i => by
      rw [Ass.evalGen_gen, Ass.evalGen_ι]
      refine GradedCompletion.ext fun d => ?_
      rw [GradedCompletion.component_shiftOp_ofHomogeneous, map_sub]
      cases d with
      | zero =>
        rw [if_neg (by omega), Ass.component_zero_gen_mul, Ass.component_zero_mul_gen, sub_zero]
      | succ e =>
        rw [if_pos (by omega), Nat.add_sub_cancel, polyTupleDer_ι, Ass.component_gen_mul,
          Ass.component_mul_gen])
    f
  rw [Ass.evalGen_ι, Ass.evalGen_ι] at key
  rw [← key, GradedCompletion.component_shiftOp]

end Bridge

section Dynkin

variable {k : Type*} [Field k] {T M : Type*} [AddCommGroup T] [Module k T]
  [AddCommGroup M] [Module k M]

/-- The combination of combs attached to a noncommutative polynomial in two letters and a
degree `d`: `1 / d` times the sum over the words `v` of length `d` of the coefficient of `v`
times the comb of `v`. For a homogeneous Lie polynomial of degree `d` and the combs
`[⋯[[x_{v₁}, x_{v₂}], x_{v₃}], ⋯, x_{v_d}]` of the free algebra this is the polynomial itself,
by the theorem of Dynkin, Specht and Wever. -/
noncomputable def combSum (comb : List (Fin 2) → T) (d : ℕ) : FreeAlgebra k (Fin 2) →ₗ[k] T :=
  (d : k)⁻¹ • ∑ v : Fin d → Fin 2,
    ((basisFreeMonoid k (Fin 2)).coord (FreeMonoid.ofList (List.ofFn v))).smulRight
      (comb (List.ofFn v))

/-- The combination of combs of degree zero vanishes. -/
theorem combSum_zero (comb : List (Fin 2) → T) : combSum (k := k) comb 0 = 0 := by
  rw [combSum, Nat.cast_zero, inv_zero, zero_smul]

/-- The combination of combs attached to a polynomial lies in every submodule that contains
the combs of the words of length `d`. -/
theorem combSum_mem (comb : List (Fin 2) → T) {d : ℕ} {S : Submodule k T}
    (h : ∀ v : List (Fin 2), v.length = d → comb v ∈ S) (q : FreeAlgebra k (Fin 2)) :
    combSum comb d q ∈ S := by
  rw [combSum, LinearMap.smul_apply, LinearMap.sum_apply]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun v _ => ?_)
  rw [LinearMap.smulRight_apply]
  exact Submodule.smul_mem _ _ (h _ (List.length_ofFn))

/-- **Transfer from combs to Lie polynomials.** A linear map `Ψ` on trees whose value at the
comb of every nonempty word `v` is the value of a linear map `θ` at the iterated commutator of
the letters of `v` takes, at the combination of combs of a homogeneous Lie polynomial `q` of
degree `d`, the value `θ q`. -/
theorem apply_combSum_eq [CharZero k] {comb : List (Fin 2) → T} (Ψ : T →ₗ[k] M)
    (θ : FreeAlgebra k (Fin 2) →ₗ[k] M)
    (h : ∀ v : List (Fin 2), v ≠ [] → Ψ (comb v) = θ (commWord (FreeAlgebra.ι k) v)) {d : ℕ}
    {q : FreeAlgebra k (Fin 2)}
    (hq : q ∈ LieSubalgebra.lieSpan k (FreeAlgebra k (Fin 2)) (Set.range (FreeAlgebra.ι k)))
    (hd : q ∈ gradedPart k (Fin 2) d) : Ψ (combSum comb d q) = θ q := by
  have h1 := lift_eq_sum_commWord (FreeAlgebra.ι k) hq hd
  have hid : FreeAlgebra.lift k (FreeAlgebra.ι k (X := Fin 2)) = AlgHom.id k _ := by
    apply FreeAlgebra.hom_ext
    funext i
    simp
  rw [hid, AlgHom.id_apply] at h1
  rcases Nat.eq_zero_or_pos d with rfl | hpos
  · rw [h1, combSum_zero, Nat.cast_zero, inv_zero, zero_smul, LinearMap.zero_apply, map_zero,
      map_zero]
  · conv_rhs => rw [h1]
    rw [combSum, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    have hv : List.ofFn v ≠ [] := by
      intro h0
      have h2 := congrArg List.length h0
      rw [List.length_ofFn, List.length_nil] at h2
      omega
    rw [LinearMap.smulRight_apply, map_smul, map_smul, h _ hv, Module.Basis.coord_apply]

end Dynkin

section Model

variable (k : Type*) [Field k] {A : Type*} [Ring A] [Algebra k A]
  (𝒜 : ℕ → Submodule k A) [SetLike.GradedMonoid 𝒜] (T : Type*) [AddCommGroup T] [Module k T]

/-- A graft model of the Kashiwara–Vergne calculus in a graded algebra `A` with pieces `𝒜`:
the finite data from which the diagrammatic Kashiwara–Vergne identity is derived.

* `x 0, x 1` are two elements of degree one, at which noncommutative polynomials in two letters
  are evaluated (for Jacobi diagrams: the struts from the two colours to a strand).
* `tree d` is a space of trees of degree `d` in a module `T`, and `comb v` is the comb of a
  word `v` in the two letters, the tree of `[⋯[[x_{v₁}, x_{v₂}], x_{v₃}], ⋯, x_{v_d}]`.
* `graft i g` is the grafting of a tree `g` at the letter `i`, a derivation of `A` that raises
  the degree by the degree of `g` and acts on `x j` as the tangential derivation of the comb
  acts on the variables; `dv i g` is the divergence of `g` at the letter `i`.
* `wh` is a map of wheels: a central trace on the noncommutative polynomials that keeps the
  degree, intertwines the tangential derivation of a comb with its grafting, and whose value at
  `x_i ∂_i` of the polynomial of a comb is the divergence of the comb. -/
structure GraftModel where
  /-- The two elements of degree one at which series are evaluated. -/
  x : Fin 2 → 𝒜 1
  /-- The trees of degree `d`. -/
  tree : ℕ → Submodule k T
  /-- The comb of a word: the tree of the iterated commutator of its letters. -/
  comb : List (Fin 2) → T
  /-- The grafting of a tree at the letter `i`. -/
  graft : Fin 2 → T →ₗ[k] A →ₗ[k] A
  /-- The divergence of a tree at the letter `i`. -/
  dv : Fin 2 → T →ₗ[k] A
  /-- The map of wheels, on noncommutative polynomials. -/
  wh : FreeAlgebra k (Fin 2) →ₗ[k] A
  comb_mem : ∀ v : List (Fin 2), v ≠ [] → comb v ∈ tree v.length
  graft_mem : ∀ (i : Fin 2) (p q : ℕ), ∀ g ∈ tree p, ∀ a ∈ 𝒜 q, graft i g a ∈ 𝒜 (p + q)
  graft_mul : ∀ (i : Fin 2) (p q q' : ℕ), ∀ g ∈ tree p, ∀ a ∈ 𝒜 q, ∀ b ∈ 𝒜 q',
    graft i g (a * b) = graft i g a * b + a * graft i g b
  graft_comb_x : ∀ (i j : Fin 2) (v : List (Fin 2)), v ≠ [] →
    graft i (comb v) (x j) = if i = j then (x j : A) * commWord (fun l => (x l : A)) v -
      commWord (fun l => (x l : A)) v * (x j : A) else 0
  wh_mem : ∀ d, ∀ p ∈ gradedPart k (Fin 2) d, wh p ∈ 𝒜 d
  wh_one : wh 1 = 0
  wh_comm : ∀ p q : FreeAlgebra k (Fin 2), wh (p * q) = wh (q * p)
  wh_central : ∀ (p : FreeAlgebra k (Fin 2)) (b : A), Commute (wh p) b
  graft_wh : ∀ (i : Fin 2) (v : List (Fin 2)), v ≠ [] → ∀ a : FreeAlgebra k (Fin 2),
    graft i (comb v) (wh a) =
      wh (polyTupleDer (Pi.single i (commWord (FreeAlgebra.ι k) v)) a)
  dv_comb : ∀ (i : Fin 2) (v : List (Fin 2)), v ≠ [] →
    dv i (comb v) =
      wh (FreeAlgebra.ι k i * polyPartialDeriv k i (commWord (FreeAlgebra.ι k) v))

end Model

namespace GraftModel

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A]
  {𝒜 : ℕ → Submodule k A} {T : Type*} [AddCommGroup T] [Module k T] (M : GraftModel k 𝒜 T)

/-- The tree of degree `m` of a series `u`: the combination of combs of its term of degree
`m`. -/
noncomputable def treeOf (u : Ass k (Fin 2)) (m : ℕ) : T :=
  combSum M.comb m (component (gradedPart k (Fin 2)) m u)

/-- The tree of degree `m` of a series is a tree of degree `m`. -/
theorem treeOf_mem (u : Ass k (Fin 2)) (m : ℕ) : M.treeOf u m ∈ M.tree m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [treeOf, combSum_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  · refine combSum_mem M.comb (fun v hv => ?_) _
    have hv' : v ≠ [] := by
      rintro rfl
      rw [List.length_nil] at hv
      omega
    exact hv ▸ M.comb_mem v hv'

/-- The grafting of the trees of degree `m` of a pair of series: a linear map that raises the
degree by `m`. -/
noncomputable def graftMap (u : Fin 2 → Ass k (Fin 2)) (m : ℕ) : A →ₗ[k] A :=
  ∑ i, M.graft i (M.treeOf (u i) m)

/-- The grafting of the trees of degree `m` raises the degree by `m`. -/
theorem graftMap_mem (u : Fin 2 → Ass k (Fin 2)) (m j : ℕ) (a : A) (ha : a ∈ 𝒜 j) :
    M.graftMap u m a ∈ 𝒜 (m + j) := by
  rw [graftMap, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun i _ => M.graft_mem i m j _ (M.treeOf_mem (u i) m) a ha

variable [SetLike.GradedMonoid 𝒜]

/-- The grafting of the trees of a pair of series, as an operator on the completion. -/
noncomputable def graftOp (u : Fin 2 → Ass k (Fin 2)) : Module.End k (GradedCompletion 𝒜) :=
  shiftOp (M.graftMap u) (M.graftMap_mem u)

/-- The grafting operator is a derivation of the completion. -/
theorem graftOp_mul (u : Fin 2 → Ass k (Fin 2)) (f g : GradedCompletion 𝒜) :
    M.graftOp u (f * g) = M.graftOp u f * g + f * M.graftOp u g := by
  refine GradedCompletion.shiftOp_mul (M.graftMap_mem u) (fun m p q a ha b hb => ?_) f g
  simp only [graftMap, LinearMap.sum_apply, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => M.graft_mul i m p q _ (M.treeOf_mem (u i) m) a ha b hb

/-- The grafting operator raises the degree. -/
theorem raisesDegree_graftOp (u : Fin 2 → Ass k (Fin 2)) :
    GradedCompletion.RaisesDegree (M.graftOp u) := by
  refine GradedCompletion.raisesDegree_shiftOp (M.graftMap_mem u) fun j a _ => ?_
  simp [graftMap, treeOf, combSum_zero]

/-- The map of wheels on the noncommutative series, term by term: a linear map from the series
to the completion. -/
noncomputable def wheelMap : Ass k (Fin 2) →ₗ[k] GradedCompletion 𝒜 :=
  mapL M.wh M.wh_mem

/-- The term of degree `d` of the wheels of a series: the wheels of its term of degree `d`. -/
theorem component_wheelMap (f : Ass k (Fin 2)) (d : ℕ) :
    component 𝒜 d (M.wheelMap f) = M.wh (component (gradedPart k (Fin 2)) d f) :=
  GradedCompletion.component_mapL _ _ d f

/-- The wheels of the series `1` vanish. -/
theorem wheelMap_one : M.wheelMap 1 = 0 := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_wheelMap, GradedCompletion.component_one, map_zero]
  split_ifs
  · exact M.wh_one
  · rw [map_zero]

/-- The map of wheels is a trace. -/
theorem wheelMap_mul_comm (f g : Ass k (Fin 2)) : M.wheelMap (f * g) = M.wheelMap (g * f) := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_wheelMap, component_wheelMap, GradedCompletion.component_mul,
    GradedCompletion.component_mul, map_sum, map_sum, ← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.sum_congr rfl fun p _ => M.wh_comm _ _

/-- The map of wheels does not lower the starting degree. -/
theorem wheelMap_mem_degreeGE {n : ℕ} {f : Ass k (Fin 2)}
    (hf : f ∈ degreeGE (gradedPart k (Fin 2)) n) : M.wheelMap f ∈ degreeGE 𝒜 n := by
  rw [GradedCompletion.mem_degreeGE] at hf ⊢
  intro d hd
  rw [component_wheelMap, hf d hd, map_zero]

/-- The wheels are central in the completion. -/
theorem commute_wheelMap (f : Ass k (Fin 2)) (y : GradedCompletion 𝒜) :
    Commute (M.wheelMap f) y := by
  refine GradedCompletion.ext fun d => ?_
  rw [GradedCompletion.component_mul, GradedCompletion.component_mul,
    ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Prod.fst_swap, Prod.snd_swap, component_wheelMap]
  exact (M.wh_central _ _).eq

omit [SetLike.GradedMonoid 𝒜] in
/-- The value of a homogeneous Lie polynomial at `x`, in terms of combs: grafting the
combination of combs of the polynomial at the letter `i` sends `x j` to the commutator of `x j`
with the value of the polynomial if `i = j`, and to zero otherwise. -/
theorem graft_combSum_x [CharZero k] (i j : Fin 2) {d : ℕ} {q : FreeAlgebra k (Fin 2)}
    (hq : q ∈ LieSubalgebra.lieSpan k (FreeAlgebra k (Fin 2)) (Set.range (FreeAlgebra.ι k)))
    (hd : q ∈ gradedPart k (Fin 2) d) :
    M.graft i (combSum M.comb d q) (M.x j) =
      if i = j then (M.x j : A) * FreeAlgebra.lift k (fun l => (M.x l : A)) q -
        FreeAlgebra.lift k (fun l => (M.x l : A)) q * (M.x j : A) else 0 := by
  have key := apply_combSum_eq (comb := M.comb) ((M.graft i).flip (M.x j))
    (if i = j then (LinearMap.mulLeft k (M.x j : A) - LinearMap.mulRight k (M.x j : A)) ∘ₗ
      (FreeAlgebra.lift k (fun l => (M.x l : A))).toLinearMap else 0)
    (fun v hv => by
      rw [LinearMap.flip_apply, M.graft_comb_x i j v hv]
      have e : FreeAlgebra.lift k (fun l => (M.x l : A)) (commWord (FreeAlgebra.ι k) v) =
          commWord (fun l => (M.x l : A)) v := by
        have h := LieSuper.Duflo.map_commWord (FreeAlgebra.lift k (fun l => (M.x l : A)))
          (FreeAlgebra.ι k) v
        simpa using h
      split_ifs
      · rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.sub_apply,
          LinearMap.mulLeft_apply, LinearMap.mulRight_apply, e]
      · rfl) hq hd
  rw [LinearMap.flip_apply] at key
  rw [key]
  split_ifs
  · rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.sub_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  · rfl

/-- The grafting operator of a pair `u` of Lie series acts on the values at `x` of the
variables as the tangential derivation of `u`. -/
theorem graftOp_evalGen_gen [CharZero k] {u : Fin 2 → Ass k (Fin 2)}
    (hu : ∀ i, u i ∈ lie k (Fin 2)) (j : Fin 2) :
    M.graftOp u (Ass.evalGen M.x (Ass.gen j)) =
      Ass.evalGen M.x (Ass.gen j * u j - u j * Ass.gen j) := by
  have hE : ∀ m, M.graftMap u m (M.x j) =
      (M.x j : A) *
          FreeAlgebra.lift k (fun l => (M.x l : A)) (component (gradedPart k (Fin 2)) m (u j)) -
        FreeAlgebra.lift k (fun l => (M.x l : A)) (component (gradedPart k (Fin 2)) m (u j)) *
          (M.x j : A) := by
    intro m
    rw [graftMap, LinearMap.sum_apply]
    simp only [treeOf]
    rw [Finset.sum_congr rfl fun i _ => M.graft_combSum_x i j
      (mem_lie_iff.mp (hu i) m) (Ass.component_mem m (u i)), Finset.sum_ite_eq' Finset.univ j,
      if_pos (Finset.mem_univ j)]
  refine GradedCompletion.ext fun d => ?_
  rw [Ass.evalGen_gen, graftOp, GradedCompletion.component_shiftOp_ofHomogeneous,
    Ass.component_evalGen, map_sub]
  cases d with
  | zero =>
    rw [if_neg (by omega), Ass.component_zero_gen_mul, Ass.component_zero_mul_gen, sub_zero,
      map_zero]
  | succ e =>
    rw [if_pos (by omega), Nat.add_sub_cancel, hE, Ass.component_gen_mul, Ass.component_mul_gen,
      map_sub, map_mul, map_mul, FreeAlgebra.lift_ι_apply]

omit [SetLike.GradedMonoid 𝒜] in
/-- Grafting the combination of combs of a homogeneous Lie polynomial `q` at the letter `i`
into the wheels of a polynomial `a` gives the wheels of the tangential derivation of `q` at the
letter `i`, applied to `a`. -/
theorem graft_combSum_wh [CharZero k] (i : Fin 2) {d : ℕ} {q : FreeAlgebra k (Fin 2)}
    (hq : q ∈ LieSubalgebra.lieSpan k (FreeAlgebra k (Fin 2)) (Set.range (FreeAlgebra.ι k)))
    (hd : q ∈ gradedPart k (Fin 2) d) (a : FreeAlgebra k (Fin 2)) :
    M.graft i (combSum M.comb d q) (M.wh a) = M.wh (polyTupleDer (Pi.single i q) a) := by
  have key := apply_combSum_eq (comb := M.comb) ((M.graft i).flip (M.wh a))
    (M.wh ∘ₗ (polyTupleDer (K := k) (X := Fin 2)).flip a ∘ₗ
      LinearMap.single k (fun _ : Fin 2 => FreeAlgebra k (Fin 2)) i)
    (fun v hv => by
      rw [LinearMap.flip_apply, M.graft_wh i v hv, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearMap.flip_apply, LinearMap.single_apply]) hq hd
  rw [LinearMap.flip_apply] at key
  rw [key, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.flip_apply,
    LinearMap.single_apply]

/-- The grafting operator of a pair `u` of Lie series intertwines the tangential derivation of
`u` with itself through the map of wheels. -/
theorem graftOp_wheelMap [CharZero k] {u : Fin 2 → Ass k (Fin 2)}
    (hu : ∀ i, u i ∈ lie k (Fin 2)) (f : Ass k (Fin 2)) :
    M.graftOp u (M.wheelMap f) = M.wheelMap (tupleDer u f) := by
  refine GradedCompletion.ext fun d => ?_
  rw [graftOp, GradedCompletion.component_shiftOp, component_wheelMap, component_tupleDer,
    map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [component_wheelMap, graftMap, LinearMap.sum_apply]
  simp only [treeOf]
  rw [Finset.sum_congr rfl fun i _ => M.graft_combSum_wh i (mem_lie_iff.mp (hu i) p.1)
    (Ass.component_mem p.1 (u i)) _, ← map_sum, ← LinearMap.sum_apply, ← map_sum,
    Finset.univ_sum_single]

/-- The divergence of the trees of a Lie series at the letter `i`: the wheels of the term of
`x_i ∂_i u`. -/
theorem dv_treeOf [CharZero k] (i : Fin 2) {u : Ass k (Fin 2)} (hu : u ∈ lie k (Fin 2))
    (m : ℕ) :
    M.dv i (M.treeOf u m) =
      component 𝒜 m (M.wheelMap (Ass.gen i * Ass.partialDeriv i u)) := by
  rw [component_wheelMap]
  cases m with
  | zero =>
    rw [treeOf, combSum_zero, LinearMap.zero_apply, map_zero, Ass.component_zero_gen_mul,
      map_zero]
  | succ e =>
    rw [Ass.component_gen_mul, Ass.component_partialDeriv, treeOf]
    exact apply_combSum_eq (comb := M.comb) (M.dv i)
      (M.wh ∘ₗ LinearMap.mulLeft k (FreeAlgebra.ι k i) ∘ₗ polyPartialDeriv k i)
      (fun v hv => by
        rw [M.dv_comb i v hv, LinearMap.comp_apply, LinearMap.comp_apply,
          LinearMap.mulLeft_apply])
      (mem_lie_iff.mp hu (e + 1)) (Ass.component_mem (e + 1) u)

/-- The terms of the values of the operator `D + c ·`, for the grafting operator `D` of a pair
of Lie series and the wheels `c` of its divergence, lie in every submodule that contains the
elements `graft i g a + dv i g * a`. -/
theorem component_graftOp_add_mulLeft_mem [CharZero k] {L : Submodule k A}
    (hL : ∀ (i : Fin 2) (p q : ℕ), ∀ g ∈ M.tree p, ∀ a ∈ 𝒜 q, M.graft i g a + M.dv i g * a ∈ L)
    {u : Fin 2 → Ass k (Fin 2)} (hu : ∀ i, u i ∈ lie k (Fin 2)) (h : GradedCompletion 𝒜)
    (d : ℕ) :
    component 𝒜 d ((M.graftOp u + LinearMap.mulLeft k
      (M.wheelMap (∑ i, Ass.gen i * Ass.partialDeriv i (u i)))) h) ∈ L := by
  rw [LinearMap.add_apply, LinearMap.mulLeft_apply, map_add, graftOp,
    GradedCompletion.component_shiftOp, GradedCompletion.component_mul, ← Finset.sum_add_distrib]
  refine Submodule.sum_mem _ fun p _ => ?_
  rw [map_sum, map_sum, Finset.sum_mul, graftMap, LinearMap.sum_apply, ← Finset.sum_add_distrib]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [← M.dv_treeOf i (hu i)]
  exact hL i p.1 p.2 _ (M.treeOf_mem (u i) p.1) _ (GradedCompletion.component_mem p.2 h)

/-- The wheels of the `m`-th power of a polynomial `p` of degree one, viewed as a series:
their only term is `wh (p ^ m)`, in degree `m`. -/
theorem component_wheelMap_pow {p : FreeAlgebra k (Fin 2)} (hp : p ∈ gradedPart k (Fin 2) 1)
    (m d : ℕ) :
    component 𝒜 d (M.wheelMap (FreeAlgebra.lift k (Ass.gen : Fin 2 → Ass k (Fin 2)) p ^ m)) =
      if d = m then M.wh (p ^ m) else 0 := by
  have h1 : p ^ m ∈ gradedPart k (Fin 2) m := by
    have h := SetLike.pow_mem_graded m hp
    rwa [smul_eq_mul, mul_one] at h
  rw [component_wheelMap, ← map_pow, Ass.component_lift_gen_of_mem h1]
  split_ifs
  · rfl
  · rw [map_zero]

/-- The wheels of the `m`-th power of a polynomial `p` of degree one, viewed as a series,
vanish when `wh (p ^ m)` does. -/
theorem wheelMap_pow_eq_zero {p : FreeAlgebra k (Fin 2)} (hp : p ∈ gradedPart k (Fin 2) 1)
    {m : ℕ} (h : M.wh (p ^ m) = 0) :
    M.wheelMap (FreeAlgebra.lift k (Ass.gen : Fin 2 → Ass k (Fin 2)) p ^ m) = 0 := by
  refine GradedCompletion.ext fun d => ?_
  rw [M.component_wheelMap_pow hp, map_zero]
  split_ifs
  · exact h
  · rfl

/-- The series of wheels `∑ b_m wh (f ^ m)` of a series `f` without constant term, with the
modified Bernoulli numbers `b_m` as coefficients. -/
noncomputable def wheelSeries [CharZero k] (f : Ass k (Fin 2)) : GradedCompletion 𝒜 :=
  sumSeq 𝒜 fun m => algebraMap ℚ k (modifiedBernoulli m) • M.wheelMap (f ^ m)

/-- The term of degree `m` of the series of wheels of a polynomial `p` of degree one, viewed as
a series, is `b_m wh (p ^ m)`. -/
theorem component_wheelSeries [CharZero k] {p : FreeAlgebra k (Fin 2)}
    (hp : p ∈ gradedPart k (Fin 2) 1) (m : ℕ) :
    component 𝒜 m (M.wheelSeries (FreeAlgebra.lift k (Ass.gen : Fin 2 → Ass k (Fin 2)) p)) =
      algebraMap ℚ k (modifiedBernoulli m) • M.wh (p ^ m) := by
  rw [wheelSeries, GradedCompletion.component_sumSeq, Finset.sum_eq_single m]
  · rw [map_smul, M.component_wheelMap_pow hp, if_pos rfl]
  · intro j _ hj
    rw [map_smul, M.component_wheelMap_pow hp, if_neg (Ne.symm hj), smul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) h

/-- The series of wheels of a series is central in the completion. -/
theorem commute_wheelSeries [CharZero k] (f : Ass k (Fin 2)) (y : GradedCompletion 𝒜) :
    Commute (M.wheelSeries f) y := by
  have hc : ∀ (e : ℕ) (b : A), Commute (component 𝒜 e (M.wheelSeries f)) b := fun e b => by
    rw [wheelSeries, GradedCompletion.component_sumSeq]
    refine Commute.sum_left _ _ _ fun j _ => ?_
    rw [map_smul, component_wheelMap]
    exact (M.wh_central _ b).smul_left _
  refine GradedCompletion.ext fun d => ?_
  rw [GradedCompletion.component_mul, GradedCompletion.component_mul,
    ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Prod.fst_swap, Prod.snd_swap]
  exact (hc _ _).eq

/-- The series of wheels of a series has no term of degree zero. -/
theorem component_zero_wheelSeries [CharZero k] (f : Ass k (Fin 2)) :
    component 𝒜 0 (M.wheelSeries f) = 0 := by
  rw [wheelSeries, GradedCompletion.component_sumSeq, Finset.sum_range_one, pow_zero,
    M.wheelMap_one, smul_zero, map_zero]

/-- **The Kashiwara–Vergne identity of a graft model.** Let `L` be a submodule of the algebra
that contains the elements `graft i g a + dv i g * a` for all trees `g` and all homogeneous
`a`, and suppose that the wheels of the odd powers of the letters `x₀`, `x₁` and of `x₀ + x₁`
vanish. Write `X_i` for `x i` in the completion and `Ω(f)` for the exponential of the series of
wheels `∑ b_m wh (f ^ m)` with the modified Bernoulli numbers as coefficients. Then every term
of `Ω(x₀) * Ω(x₁) * (exp X₀ * exp X₁) - Ω(x₀ + x₁) * exp (X₀ + X₁)` lies in `L`. -/
theorem component_kernel_sub_mem [CharZero k] {L : Submodule k A}
    (hL : ∀ (i : Fin 2) (p q : ℕ), ∀ g ∈ M.tree p, ∀ a ∈ 𝒜 q, M.graft i g a + M.dv i g * a ∈ L)
    (hodd : ∀ m, Odd m → M.wh (FreeAlgebra.ι k 0 ^ m) = 0 ∧ M.wh (FreeAlgebra.ι k 1 ^ m) = 0 ∧
      M.wh ((FreeAlgebra.ι k 0 + FreeAlgebra.ι k 1) ^ m) = 0) (d : ℕ) :
    component 𝒜 d (exp (M.wheelSeries (Ass.gen 0)) * exp (M.wheelSeries (Ass.gen 1)) *
        (exp (ofHomogeneous 𝒜 1 (M.x 0)) * exp (ofHomogeneous 𝒜 1 (M.x 1)))) -
      component 𝒜 d (exp (M.wheelSeries (Ass.gen 0 + Ass.gen 1)) *
        exp (ofHomogeneous 𝒜 1 (M.x 0) + ofHomogeneous 𝒜 1 (M.x 1))) ∈ L := by
  obtain ⟨u, a, h1, ⟨ha, h2⟩, hb⟩ := exists_solution_modifiedBernoulli k
  have hu : ∀ i, (u : Fin 2 → Ass k (Fin 2)) i ∈ lie k (Fin 2) := by
    intro i
    have h := u.2
    unfold tder at h
    rw [Submodule.mem_iInf] at h
    exact (h i).1
  have hι : ∀ i : Fin 2, FreeAlgebra.ι k i ∈ gradedPart k (Fin 2) 1 :=
    FreeAlgebra.ι_mem_gradedPart_one
  have hg : ∀ i : Fin 2, (Ass.gen i : Ass k (Fin 2)) =
      FreeAlgebra.lift k (Ass.gen : Fin 2 → Ass k (Fin 2)) (FreeAlgebra.ι k i) := fun i =>
    (FreeAlgebra.lift_ι_apply _ _).symm
  have hg01 : (Ass.gen 0 + Ass.gen 1 : Ass k (Fin 2)) =
      FreeAlgebra.lift k (Ass.gen : Fin 2 → Ass k (Fin 2))
        (FreeAlgebra.ι k 0 + FreeAlgebra.ι k 1) := by
    rw [map_add, ← hg, ← hg]
  have key := expOp_add_mulLeft_kernel_modifiedBernoulli (x := M.x) h1 ha h2 hb
    (M.graftOp_mul u) (M.raisesDegree_graftOp u) (M.graftOp_evalGen_gen hu)
    M.wheelMap_one M.wheelMap_mul_comm (fun _ _ hf => M.wheelMap_mem_degreeGE hf)
    M.commute_wheelMap (M.graftOp_wheelMap hu)
    (fun m hm => ⟨hg 0 ▸ M.wheelMap_pow_eq_zero (hι 0) (hodd m hm).1,
      hg 1 ▸ M.wheelMap_pow_eq_zero (hι 1) (hodd m hm).2.1,
      hg01 ▸ M.wheelMap_pow_eq_zero (Submodule.add_mem _ (hι 0) (hι 1)) (hodd m hm).2.2⟩) rfl
  rw [Ass.evalGen_gen, Ass.evalGen_gen] at key
  change _ = exp (M.wheelSeries (Ass.gen 0)) * exp (M.wheelSeries (Ass.gen 1)) * _ at key
  rw [← key]
  exact GradedCompletion.component_expOp_sub_mem (M.component_graftOp_add_mulLeft_mem hL hu) _ d

/-- The Kashiwara–Vergne identity of a graft model, for the product of the two kernels: every
term of `(Ω(x₀) * exp X₀) * (Ω(x₁) * exp X₁) - Ω(x₀ + x₁) * exp (X₀ + X₁)` lies in `L`. -/
theorem component_kernel_mul_kernel_sub_mem [CharZero k] {L : Submodule k A}
    (hL : ∀ (i : Fin 2) (p q : ℕ), ∀ g ∈ M.tree p, ∀ a ∈ 𝒜 q, M.graft i g a + M.dv i g * a ∈ L)
    (hodd : ∀ m, Odd m → M.wh (FreeAlgebra.ι k 0 ^ m) = 0 ∧ M.wh (FreeAlgebra.ι k 1 ^ m) = 0 ∧
      M.wh ((FreeAlgebra.ι k 0 + FreeAlgebra.ι k 1) ^ m) = 0) (d : ℕ) :
    component 𝒜 d (exp (M.wheelSeries (Ass.gen 0)) * exp (ofHomogeneous 𝒜 1 (M.x 0)) *
        (exp (M.wheelSeries (Ass.gen 1)) * exp (ofHomogeneous 𝒜 1 (M.x 1)))) -
      component 𝒜 d (exp (M.wheelSeries (Ass.gen 0 + Ass.gen 1)) *
        exp (ofHomogeneous 𝒜 1 (M.x 0) + ofHomogeneous 𝒜 1 (M.x 1))) ∈ L := by
  have h0 : component 𝒜 0 (ofHomogeneous 𝒜 1 (M.x 0)) = 0 := by
    rw [GradedCompletion.component_ofHomogeneous, if_neg (by omega)]
  have hc : Commute (exp (ofHomogeneous 𝒜 1 (M.x 0))) (exp (M.wheelSeries (Ass.gen 1))) :=
    GradedCompletion.commute_exp h0 (M.component_zero_wheelSeries _)
      (M.commute_wheelSeries _ _).symm
  have e : exp (M.wheelSeries (Ass.gen 0)) * exp (ofHomogeneous 𝒜 1 (M.x 0)) *
        (exp (M.wheelSeries (Ass.gen 1)) * exp (ofHomogeneous 𝒜 1 (M.x 1))) =
      exp (M.wheelSeries (Ass.gen 0)) * exp (M.wheelSeries (Ass.gen 1)) *
        (exp (ofHomogeneous 𝒜 1 (M.x 0)) * exp (ofHomogeneous 𝒜 1 (M.x 1))) := by
    rw [mul_assoc, ← mul_assoc (exp (ofHomogeneous 𝒜 1 (M.x 0))), hc.eq, mul_assoc, mul_assoc]
  rw [e]
  exact M.component_kernel_sub_mem hL hodd d

end GraftModel

end KV
