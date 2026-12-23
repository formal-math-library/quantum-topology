import Canon.Lemmas.Soergel.DemazureRelations
import Canon.Lemmas.KLR.NilIdempotent
import Canon.Lemmas.KLR.TensorProductAlgebra
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Strands of one label as operators on polynomials

For `𝔰𝔩₂` crossings of black strands are divided differences and dots are variables. Red strands
only cut the row of black strands, and a black strand that crosses one gets dots, either on its way
to the left or on its way to the right. When the variables of `m` neighbouring strands go to zero, a
strand that crosses them with `m` dots gives the straight strand, with a sign on its way to the
left.

## Main definitions

* `FurtherTheory.Webster.polRep`: the diagrams of black strands on polynomials.
* `FurtherTheory.Webster.cutRep`: those of `T̃^λ`, as matrices over the cuts by the red strands.
* `FurtherTheory.Webster.boxEval`: the value at zero of `m` neighbouring variables.

## Main results

* `FurtherTheory.Webster.eval_chainLeft`, `FurtherTheory.Webster.eval_chainRight`: a strand that
  crosses `m` others whose variables go to zero.
* `FurtherTheory.Webster.eval_polRep_of_cross`: the same below any diagram of the others.
-/

universe v

namespace FurtherTheory.Webster

open KLR MvPolynomial Soergel
open KLRAlgebra (Seq lo hi)

/-- The cuts of a row of black strands by the red strands. -/
abbrev Cut (r : ℕ) (ν : Multiset (Fin 1)) : Type := Fin r →o Fin (Multiset.card ν + 1)

/-- There are finitely many cuts. -/
noncomputable abbrev cutFintype {r : ℕ} {ν : Multiset (Fin 1)} : Fintype (Cut r ν) :=
  Fintype.ofInjective (fun κ : Cut r ν => (κ : Fin r → _)) DFunLike.coe_injective

attribute [local instance] cutFintype

section Operators

variable (k : Type v) [CommRing k]

/-- The operators on the polynomials in variables `X 0, X 1, …`. -/
abbrev PolOp : Type v := Module.End k (MvPolynomial ℕ k)

/-- The dot of the strand `b`: the product with `X b`. -/
noncomputable def polDot (b : ℕ) : PolOp k := LinearMap.mulLeft k (X b)

/-- The crossing of the strands `b`, `b + 1`: the divided difference. -/
noncomputable def polCross (b : ℕ) : PolOp k := demazure b (b + 1)

/-- Dots commute. -/
theorem polDot_comm (a b : ℕ) : polDot k a * polDot k b = polDot k b * polDot k a :=
  LinearMap.ext fun f => by
    show X a * (X b * f) = X b * (X a * f)
    ring

/-- A power of a dot is the product with the power of its variable. -/
theorem polDot_pow_apply (b n : ℕ) (f : MvPolynomial ℕ k) :
    (polDot k b ^ n) f = X b ^ n * f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ', mul_assoc]
    rfl

/-- Two strands that cross twice vanish. -/
theorem polCross_sq (a : ℕ) : polCross k a * polCross k a = 0 :=
  LinearMap.ext fun f => demazure_demazure (Nat.ne_of_lt a.lt_succ_self) f

/-- Distant crossings commute. -/
theorem polCross_comm {a b : ℕ} (h : a + 1 < b) :
    polCross k a * polCross k b = polCross k b * polCross k a :=
  LinearMap.ext fun f => demazure_comm_of_disjoint (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) f

/-- A crossing commutes with the dots of other strands. -/
theorem polCross_mul_polDot {a b : ℕ} (h1 : b ≠ a) (h2 : b ≠ a + 1) :
    polCross k a * polDot k b = polDot k b * polCross k a :=
  LinearMap.ext fun f => demazure_invariant_mul (by omega)
    (by rw [rename_X, Equiv.swap_apply_of_ne_of_ne h1 h2]) f

/-- A dot passes a crossing, from the left strand to the right one. -/
theorem polCross_mul_polDot_lo (a : ℕ) :
    polCross k a * polDot k a = polDot k (a + 1) * polCross k a + 1 :=
  LinearMap.ext fun f => by
    show demazure a (a + 1) (X a * f) = X (a + 1) * demazure a (a + 1) f + f
    rw [demazure_mul (by omega), demazure_X_left (by omega), rename_X, Equiv.swap_apply_left,
      one_mul, add_comm]

/-- A dot passes a crossing, from the right strand to the left one. -/
theorem polCross_mul_polDot_hi (a : ℕ) :
    polCross k a * polDot k (a + 1) + 1 = polDot k a * polCross k a :=
  LinearMap.ext fun f => by
    show demazure a (a + 1) (X (a + 1) * f) + f = X a * demazure a (a + 1) f
    rw [demazure_mul (by omega), demazure_X_right (by omega), rename_X, Equiv.swap_apply_right]
    ring

/-- The braid relation. -/
theorem polCross_braid (a : ℕ) : polCross k a * polCross k (a + 1) * polCross k a =
    polCross k (a + 1) * polCross k a * polCross k (a + 1) :=
  LinearMap.ext fun f => demazure_braid (by omega) (by omega) (by omega) f

variable {k} (Q : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k) {g : Multiset (Fin 1)}

/-- The strands of one label as operators on the variables from `p` on. -/
noncomputable def polRep (p : ℕ) : KLRAlgebra Q g →ₐ[k] PolOp k :=
  KLRAlgebra.liftNil Q (fun _ _ _ _ => Subsingleton.elim _ _) (fun a => polDot k (p + a))
    (fun a => polCross k (p + a)) (fun _ _ => polDot_comm k _ _) (fun _ => polCross_sq k _)
    (fun _ _ h => polCross_comm k (by omega))
    (fun a b h1 h2 => polCross_mul_polDot k
      (fun h => h1 (Fin.ext (by simpa using h)))
      (fun h => h2 (Fin.ext (by simp; omega))))
    (fun a => polCross_mul_polDot_lo k _) (fun a => polCross_mul_polDot_hi k _)
    (fun a b h => by
      rw [h]
      exact polCross_braid k _)

/-- The straight diagram is the identity. -/
theorem polRep_idem (p : ℕ) (s : Seq g) : polRep Q p (KLRAlgebra.idem Q s) = 1 :=
  KLRAlgebra.liftNil_idem ..

/-- The value of a dot. -/
theorem polRep_dot (p : ℕ) (a : Fin (Multiset.card g)) (s : Seq g) :
    polRep Q p (KLRAlgebra.dot Q a s) = polDot k (p + a) :=
  KLRAlgebra.liftNil_dot ..

/-- The value of a crossing. -/
theorem polRep_cross (p : ℕ) (a : Fin (Multiset.card g - 1)) (s : Seq g) :
    polRep Q p (KLRAlgebra.cross Q a s) = polCross k (p + a) :=
  KLRAlgebra.liftNil_cross ..

end Operators

section Twist

variable {k : Type v} [CommRing k]

/-- If elements of an algebra are, up to an injective element, the values of generators that
satisfy relations, they satisfy them too. -/
theorem freeLift_eq_of_intertwines {X : Type*} {A : Type*} [Semiring A] [Algebra k A] {P : A}
    (hP : ∀ a b, P * a = P * b → a = b) {f f' : X → A} (h : ∀ x, P * f x = f' x * P)
    {p q : FreeAlgebra k X} (hpq : FreeAlgebra.lift k f' p = FreeAlgebra.lift k f' q) :
    FreeAlgebra.lift k f p = FreeAlgebra.lift k f q := by
  have key : ∀ p : FreeAlgebra k X,
      P * FreeAlgebra.lift k f p = FreeAlgebra.lift k f' p * P := fun p => by
    induction p using FreeAlgebra.induction with
    | grade0 c => rw [AlgHom.commutes, AlgHom.commutes, Algebra.commutes]
    | grade1 x => rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, h]
    | mul a b ha hb => rw [map_mul, map_mul, ← mul_assoc, ha, mul_assoc, hb, mul_assoc]
    | add a b ha hb => rw [map_add, map_add, mul_add, add_mul, ha, hb]
  exact hP _ _ (by rw [key, key, hpq])

variable (k) {r : ℕ} (lam : Fin r → Fin 1 → ℕ) (ν : Multiset (Fin 1)) (m₀ : Fin r → Prop)
  [DecidablePred m₀]

/-- The generators of `T̃^λ` as matrices of operators on polynomials. A black strand that crosses
a red strand to the right gets dots, for the red strands in `m₀` one that crosses it to the left. -/
noncomputable def cutGen : StendhalAlgebra.Gen lam ν → Matrix (Cut r ν) (Cut r ν) (PolOp k) :=
  StendhalAlgebra.genMap (fun s => Matrix.single s.kappa s.kappa 1)
    (fun a s => Matrix.single s.kappa s.kappa (polDot k a))
    (fun a s _ => Matrix.single s.kappa s.kappa (polCross k a))
    (fun m s t _ => Matrix.single t.kappa s.kappa
      (polDot k (s.kappa m) ^ if m₀ m then lam m 0 else 0))
    (fun m s t _ => Matrix.single s.kappa t.kappa
      (polDot k (s.kappa m) ^ if m₀ m then 0 else lam m 0))

end Twist

section TwistRel

variable {k : Type v} [Field k] {r : ℕ} {lam : Fin r → Fin 1 → ℕ} {ν : Multiset (Fin 1)}
  (m₀ : Fin r → Prop) [DecidablePred m₀]

variable (k lam) in
/-- The dots by which the matrices of `cutGen` differ from those with all dots on crossings to the
right: those on all strands that stand on the right of a red strand in `m₀`. -/
noncomputable def cutDots (κ : Cut r ν) : MvPolynomial ℕ k :=
  ∏ m, ∏ a ∈ Finset.Ico (κ m : ℕ) (Multiset.card ν), X a ^ if m₀ m then lam m 0 else 0

/-- These dots are a monomial, so not zero. -/
theorem cutDots_ne_zero (κ : Cut r ν) : cutDots k lam m₀ κ ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ => Finset.prod_ne_zero_iff.2 fun _ _ =>
    pow_ne_zero _ (X_ne_zero _)

/-- They are symmetric in two neighbouring strands. -/
theorem rename_cutDots {s : StendhalTriple lam ν} {b : Fin (Multiset.card ν - 1)}
    (h : s.Adjacent b) : rename (Equiv.swap (b : ℕ) (b + 1)) (cutDots k lam m₀ s.kappa) =
      cutDots k lam m₀ s.kappa := by
  have hb := b.isLt
  rw [cutDots, map_prod]
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [map_prod]
  refine Finset.prod_equiv (Equiv.swap (b : ℕ) (b + 1)) (fun a => ?_) fun a _ => by
    rw [map_pow, rename_X]
  have : (s.kappa m : ℕ) ≠ b + 1 := h m
  rw [Finset.mem_Ico, Finset.mem_Ico]
  rcases eq_or_ne a b with rfl | h1
  · rw [Equiv.swap_apply_left]
    omega
  rcases eq_or_ne a (b + 1) with rfl | h2
  · rw [Equiv.swap_apply_right]
    omega
  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- They change in a step by the dots of the strand that crosses. -/
theorem cutDots_step {s t : StendhalTriple lam ν} {m : Fin r} (h : s.Step m t) :
    cutDots k lam m₀ s.kappa =
      X (s.kappa m : ℕ) ^ (if m₀ m then lam m 0 else 0) * cutDots k lam m₀ t.kappa := by
  have h1 := h.kappa_eq
  have h2 := (t.kappa m).isLt
  rw [cutDots, cutDots, ← Finset.mul_prod_erase _ _ (Finset.mem_univ m),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ m), ← mul_assoc]
  congr 1
  · rw [h1, Finset.prod_eq_prod_Ico_succ_bot (by omega)]
  · refine Finset.prod_congr rfl fun m' hm' => ?_
    rw [h.kappa_eq_of_ne (Finset.ne_of_mem_erase hm')]

end TwistRel

section TwistRep

variable {k : Type v} [Field k] (Q : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k) {r : ℕ}
  (lam : Fin r → Fin 1 → ℕ) {ν : Multiset (Fin 1)} (m₀ : Fin r → Prop) [DecidablePred m₀]

/-- The product of a diagonal matrix and one with a single entry. -/
theorem diagonal_mul_single {n A : Type*} [Fintype n] [DecidableEq n] [Semiring A] (d : n → A)
    (i j : n) (c : A) :
    Matrix.diagonal d * Matrix.single i j c = Matrix.single i j (d i * c) := by
  ext a b
  rw [Matrix.diagonal_mul, Matrix.single_apply, Matrix.single_apply]
  split_ifs with h
  · rw [h.1]
  · rw [mul_zero]

/-- The product of a matrix with a single entry and a diagonal one. -/
theorem single_mul_diagonal {n A : Type*} [Fintype n] [DecidableEq n] [Semiring A] (d : n → A)
    (i j : n) (c : A) :
    Matrix.single i j c * Matrix.diagonal d = Matrix.single i j (c * d j) := by
  ext a b
  rw [Matrix.mul_diagonal, Matrix.single_apply, Matrix.single_apply]
  split_ifs with h
  · rw [h.2]
  · rw [zero_mul]

/-- The matrices of `cutGen` satisfy the relations of `T̃^λ`. -/
theorem cutGen_rel {p q : FreeAlgebra k (StendhalAlgebra.Gen lam ν)}
    (h : StendhalAlgebra.Rel Q lam ν p q) :
    FreeAlgebra.lift k (cutGen k lam ν m₀) p = FreeAlgebra.lift k (cutGen k lam ν m₀) q := by
  let D : Cut r ν → PolOp k := fun κ => LinearMap.mulLeft k (cutDots k lam m₀ κ)
  refine freeLift_eq_of_intertwines (P := Matrix.diagonal D) (fun a b hab => ?_) (fun x => ?_)
    (StendhalAlgebra.klrGen_rel lam (Q := Q)
      (ρ := (Matrix.scalarAlgHom (Cut r ν) k).comp (polRep Q 0))
      (u := fun κ κ' => Matrix.single κ κ' 1)
      (fun a b c => by rw [Matrix.single_mul_single_same, one_mul])
      (fun a b b' c h => Matrix.single_mul_single_of_ne _ _ _ _ h _)
      (by rw [finsum_eq_sum_of_fintype]; exact Matrix.sum_single_one)
      (fun a b x => by
        rw [AlgHom.comp_apply, Matrix.scalarAlgHom_apply, Matrix.scalar_apply,
          diagonal_mul_single, single_mul_diagonal, one_mul, mul_one]) h)
  · refine Matrix.ext fun i j => LinearMap.ext fun f => ?_
    have h1 := congrFun (congrArg (fun M : Matrix _ _ (PolOp k) => ⇑(M i j)) hab) f
    simp only [Matrix.diagonal_mul] at h1
    exact mul_left_cancel₀ (cutDots_ne_zero (k := k) m₀ i) h1
  · have hs : ∀ y : PolOp k, Matrix.scalarAlgHom (Cut r ν) k y = Matrix.diagonal fun _ => y :=
      fun y => rfl
    rcases x with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
    · show _ * Matrix.single s.kappa s.kappa 1 = Matrix.single s.kappa s.kappa 1 *
        Matrix.scalarAlgHom (Cut r ν) k (polRep Q 0 (KLRAlgebra.idem Q s.seq)) * _
      rw [hs, polRep_idem, diagonal_mul_single, single_mul_diagonal, single_mul_diagonal]
      simp
    · show _ * Matrix.single s.kappa s.kappa (polDot k a) = Matrix.single s.kappa s.kappa 1 *
        Matrix.scalarAlgHom (Cut r ν) k (polRep Q 0 (KLRAlgebra.dot Q a s.seq)) * _
      rw [hs, polRep_dot, diagonal_mul_single, single_mul_diagonal, single_mul_diagonal, zero_add,
        one_mul]
      congr 1
      exact LinearMap.ext fun f => mul_left_comm _ _ f
    · show _ * Matrix.single s.kappa s.kappa (polCross k a) = Matrix.single s.kappa s.kappa 1 *
        Matrix.scalarAlgHom (Cut r ν) k (polRep Q 0 (KLRAlgebra.cross Q a s.seq)) * _
      rw [hs, polRep_cross, diagonal_mul_single, single_mul_diagonal, single_mul_diagonal, zero_add,
        one_mul]
      congr 1
      exact LinearMap.ext fun f =>
        (demazure_invariant_mul (by omega) (rename_cutDots m₀ h) f).symm
    · show _ * Matrix.single t.kappa s.kappa _ = Matrix.single t.kappa s.kappa 1 *
        Matrix.scalarAlgHom (Cut r ν) k (polRep Q 0 (KLRAlgebra.idem Q s.seq)) * _
      rw [hs, polRep_idem, diagonal_mul_single, single_mul_diagonal, single_mul_diagonal, one_mul,
        one_mul]
      congr 1
      refine LinearMap.ext fun f => ?_
      show cutDots k lam m₀ t.kappa * (polDot k _ ^ _) f = cutDots k lam m₀ s.kappa * f
      rw [polDot_pow_apply, cutDots_step m₀ h]
      ring
    · show _ * Matrix.single s.kappa t.kappa _ = Matrix.single s.kappa t.kappa 1 *
        Matrix.scalarAlgHom (Cut r ν) k (polRep Q 0 (KLRAlgebra.dot Q h.strand s.seq ^
          lam m (s.seq h.strand) * KLRAlgebra.idem Q s.seq)) * _
      rw [hs, map_mul, map_pow, polRep_idem, polRep_dot, diagonal_mul_single, single_mul_diagonal,
        single_mul_diagonal, one_mul, mul_one, zero_add, StendhalTriple.Step.strand_val,
        Subsingleton.elim (s.seq h.strand) 0]
      congr 1
      refine LinearMap.ext fun f => ?_
      show cutDots k lam m₀ s.kappa * (polDot k _ ^ _) f =
        (polDot k _ ^ _) (cutDots k lam m₀ t.kappa * f)
      rw [polDot_pow_apply, polDot_pow_apply, cutDots_step m₀ h]
      split_ifs
      · ring
      · ring

end TwistRep

section NilHecke

variable {k : Type v} [CommRing k] (Q : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k)
  {g : Multiset (Fin 1)}

/-- With one label there is one arrangement of a dot. -/
theorem dotSum_eq (a : Fin (Multiset.card g)) (s : Seq g) :
    KLRAlgebra.dotSum Q a = KLRAlgebra.dot Q a s := by
  rw [← KLRAlgebra.dotSum_mul_idem, KLRAlgebra.idem_eq_one_of_forall_eq Q
    (fun _ _ _ _ => Subsingleton.elim _ _), mul_one]

/-- With one label there is one arrangement of a crossing. -/
theorem crossSum_eq (a : Fin (Multiset.card g - 1)) (s : Seq g) :
    KLRAlgebra.crossSum Q a = KLRAlgebra.cross Q a s := by
  rw [← KLRAlgebra.crossSum_mul_idem, KLRAlgebra.idem_eq_one_of_forall_eq Q
    (fun _ _ _ _ => Subsingleton.elim _ _), mul_one]

/-- For strands of one label every diagram is a combination of diagrams with a dot at the top and
of diagrams without dots. -/
theorem eq_top_of_dot_mem {U : Submodule k (KLRAlgebra Q g)}
    (hD : ∀ i a, KLRAlgebra.dotSum Q i * a ∈ U)
    (hN : ∀ a ∈ Algebra.adjoin k (Set.range (KLRAlgebra.crossSum Q (ν := g))), a ∈ U) : U = ⊤ := by
  have hcol : ∀ x ∈ g, ∀ y ∈ g, x = y := fun _ _ _ _ => Subsingleton.elim _ _
  set T := Set.range (KLRAlgebra.crossSum Q (ν := g))
  let V : Submodule k (KLRAlgebra Q g) :=
    Submodule.span k {x | ∃ i a, x = KLRAlgebra.dotSum Q i * a} ⊔
      Subalgebra.toSubmodule (Algebra.adjoin k T)
  have hVU : V ≤ U := sup_le (Submodule.span_le.2 (by rintro _ ⟨i, a, rfl⟩; exact hD i a)) hN
  have hDV : ∀ i a, KLRAlgebra.dotSum Q i * a ∈ V := fun i a =>
    Submodule.mem_sup_left (Submodule.subset_span ⟨i, a, rfl⟩)
  have hNV : ∀ a ∈ Algebra.adjoin k T, a ∈ V := fun a ha => Submodule.mem_sup_right ha
  have hright : ∀ b, (∀ n ∈ Submonoid.closure T, n * b ∈ V) → ∀ v ∈ V, v * b ∈ V := by
    intro b hb v hv
    rw [show V = Submodule.span k ({x | ∃ i a, x = KLRAlgebra.dotSum Q i * a} ∪
      (Submonoid.closure T : Set _)) by rw [Submodule.span_union, ← Algebra.adjoin_eq_span]] at hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, a, rfl⟩ | hx := hx
      · rw [mul_assoc]
        exact hDV _ _
      · exact hb x hx
    | zero => rw [zero_mul]; exact V.zero_mem
    | add x y _ _ hx hy => rw [add_mul]; exact V.add_mem hx hy
    | smul c x _ hx => rw [smul_mul_assoc]; exact V.smul_mem c hx
  have hcross : ∀ j, ∀ v ∈ V, v * KLRAlgebra.crossSum Q j ∈ V := fun j =>
    hright _ fun n hn => hNV _ (Subalgebra.mul_mem _ (Algebra.adjoin_eq_span k T ▸
      Submodule.subset_span hn : n ∈ Subalgebra.toSubmodule (Algebra.adjoin k T))
      (Algebra.subset_adjoin ⟨j, rfl⟩))
  have hdot : ∀ i, ∀ n ∈ Submonoid.closure T, n * KLRAlgebra.dotSum Q i ∈ V := by
    intro i n hn
    induction hn using Submonoid.closure_induction_right generalizing i with
    | one => rw [one_mul, ← mul_one (KLRAlgebra.dotSum Q i)]; exact hDV _ _
    | mul_right n hn c hc ih =>
      obtain ⟨j, rfl⟩ := hc
      have hnV : n ∈ V := Submodule.mem_sup_right
        (Algebra.adjoin_eq_span k T ▸ Submodule.subset_span hn)
      rw [mul_assoc]
      by_cases h1 : i = lo j
      · subst h1
        rw [KLRAlgebra.crossSum_mul_dotSum_lo_of_forall_eq Q hcol, mul_add, ← mul_assoc, mul_one]
        exact V.add_mem (hcross _ _ (ih _)) hnV
      by_cases h2 : i = hi j
      · subst h2
        have h3 : KLRAlgebra.crossSum Q j * KLRAlgebra.dotSum Q (hi j) =
            KLRAlgebra.dotSum Q (lo j) * KLRAlgebra.crossSum Q j - 1 := by
          rw [KLRAlgebra.dotSum_mul_crossSum_lo_of_forall_eq Q hcol, add_sub_cancel_right]
        rw [h3, mul_sub, ← mul_assoc, mul_one]
        exact V.sub_mem (hcross _ _ (ih _)) hnV
      · rw [KLRAlgebra.crossSum_mul_dotSum_far Q h1 h2, ← mul_assoc]
        exact hcross _ _ (ih _)
  let S : Subalgebra k (KLRAlgebra Q g) :=
    { carrier := {a | ∀ v ∈ V, v * a ∈ V}
      mul_mem' := fun {a b} ha hb v hv => by rw [← mul_assoc]; exact hb _ (ha v hv)
      add_mem' := fun {a b} ha hb v hv => by rw [mul_add]; exact V.add_mem (ha v hv) (hb v hv)
      algebraMap_mem' := fun c v hv => by
        rw [← Algebra.commutes, ← Algebra.smul_def]
        exact V.smul_mem c hv }
  refine top_unique (le_trans (fun a _ => ?_) hVU)
  have ha : a ∈ S := by
    refine KLRAlgebra.mem_of_generators Q S (fun s => ?_) (fun i s => ?_) (fun j s => ?_) a
    · rw [KLRAlgebra.idem_eq_one_of_forall_eq Q hcol]
      exact S.one_mem
    · rw [← dotSum_eq]
      exact hright _ (hdot i)
    · rw [← crossSum_eq]
      exact hcross j
  have h1 := ha 1 (hNV 1 (Subalgebra.one_mem _))
  rwa [one_mul] at h1

end NilHecke

section Evaluation

variable {k : Type v} [CommRing k] {A : Type*} [CommRing A] [Algebra k A]

/-- The polynomials that are symmetric in the variables `X p, …, X (p + m - 1)`. -/
def IsSymmAt (p m : ℕ) (c : MvPolynomial ℕ k) : Prop :=
  ∀ i, i + 1 < m → rename (Equiv.swap (p + i) (p + i + 1)) c = c

/-- A high power of one of `m` variables goes to zero when all of them do, also below operators
that are linear over the polynomials symmetric in them. -/
theorem eval_pow_eq_zero (φ : MvPolynomial ℕ k →ₐ[k] A) {p m : ℕ}
    (hφ : ∀ i < m, φ (X (p + i)) = 0) {D : PolOp k}
    (hD : ∀ c, IsSymmAt p m c → ∀ h, D (c * h) = c * D h) {i : ℕ} (hi : i < m)
    (h : MvPolynomial ℕ k) : φ (D (X (p + i) ^ m * h)) = 0 := by
  let F : Polynomial (MvPolynomial ℕ k) :=
    ∏ i ∈ Finset.range m, (Polynomial.X - Polynomial.C (X (p + i)))
  have hmonic : F.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  have : Nontrivial k := (algebraMap k A).domain_nontrivial
  have hdeg : F.natDegree = m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
    simp
  have hsymm : ∀ r, IsSymmAt p m (F.coeff r) := fun r i hi => by
    have h1 : F.map (rename (Equiv.swap (p + i) (p + i + 1)) :
        MvPolynomial ℕ k →ₐ[k] MvPolynomial ℕ k).toRingHom = F := by
      rw [Polynomial.map_prod]
      refine Finset.prod_equiv (Equiv.swap i (i + 1)) (fun a => ?_) fun a _ => ?_
      · rw [Finset.mem_range, Finset.mem_range]
        rcases eq_or_ne a i with rfl | h1
        · rw [Equiv.swap_apply_left]
          omega
        rcases eq_or_ne a (i + 1) with rfl | h2
        · rw [Equiv.swap_apply_right]
          omega
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      · rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
        refine congrArg (fun x => Polynomial.X - Polynomial.C x) ((rename_X _ _).trans ?_)
        refine congrArg X ?_
        rcases eq_or_ne a i with rfl | h1
        · rw [Equiv.swap_apply_left, Equiv.swap_apply_left, add_assoc]
        rcases eq_or_ne a (i + 1) with rfl | h2
        · rw [Equiv.swap_apply_right, ← add_assoc, Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne (by omega)
            (by omega)]
    have h2 := congrArg (fun P => Polynomial.coeff P r) h1
    rwa [Polynomial.coeff_map] at h2
  have hzero : ∀ r < m, φ (F.coeff r) = 0 := fun r hr => by
    have h1 : F.map φ.toRingHom = Polynomial.X ^ m := by
      rw [Polynomial.map_prod, Finset.prod_congr rfl fun i hi => show _ = Polynomial.X by
        rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
        exact (congrArg (fun x => Polynomial.X - Polynomial.C x)
          (hφ i (Finset.mem_range.1 hi))).trans (by rw [Polynomial.C_0, sub_zero]),
        Finset.prod_const, Finset.card_range]
    have h2 := congrArg (fun P => Polynomial.coeff P r) h1
    simp only [Polynomial.coeff_map, Polynomial.coeff_X_pow, if_neg hr.ne] at h2
    exact h2
  have hroot : F.eval (X (p + i)) = 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_range.2 hi) (by simp)
  rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ] at hroot
  have hlead : F.coeff m = 1 := by rw [← hdeg]; exact hmonic
  rw [hlead, one_mul] at hroot
  rw [eq_neg_of_add_eq_zero_right hroot, neg_mul, map_neg, map_neg, Finset.sum_mul, map_sum,
    map_sum, Finset.sum_eq_zero fun r hr => ?_, neg_zero]
  rw [mul_assoc, hD _ (hsymm r), map_mul, hzero r (Finset.mem_range.1 hr), zero_mul]

end Evaluation

section Chain

variable (k : Type v) [CommRing k]

/-- The strand `p + m` crosses the `m` strands on its left. -/
noncomputable def chainLeft (p m : ℕ) : PolOp k :=
  ((List.range m).map fun i => polCross k (p + i)).prod

/-- The strand `p` crosses the `m` strands on its right. -/
noncomputable def chainRight (p m : ℕ) : PolOp k :=
  ((List.range m).reverse.map fun i => polCross k (p + i)).prod

/-- The last crossing of the strand is that with the first of the others. -/
theorem chainLeft_succ (p m : ℕ) :
    chainLeft k p (m + 1) = polCross k p * chainLeft k (p + 1) m := by
  rw [chainLeft, chainLeft, List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map]
  congr 2
  exact List.map_congr_left fun i _ =>
    congrArg (polCross k) (by simp only [Nat.succ_eq_add_one]; omega)

/-- The last crossing of the strand is that with the last of the others. -/
theorem chainRight_succ (p m : ℕ) :
    chainRight k p (m + 1) = polCross k (p + m) * chainRight k p m := by
  rw [chainRight, chainRight, List.range_succ, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.map_cons, List.prod_cons]

variable {k}

/-- The divided difference of `m` neighbouring variables is linear over the polynomials symmetric
in them. -/
theorem polCross_mul_of_isSymmAt {p m i : ℕ} (hi : i + 1 < m) {c : MvPolynomial ℕ k}
    (hc : IsSymmAt p m c) (h : MvPolynomial ℕ k) :
    polCross k (p + i) (c * h) = c * polCross k (p + i) h :=
  demazure_invariant_mul (by omega) (hc i hi) h

/-- A strand that crosses `m` others to its left is linear over the polynomials symmetric in all
of them. -/
theorem chainLeft_mul_of_isSymmAt {p m : ℕ} {c : MvPolynomial ℕ k}
    (hc : IsSymmAt p (m + 1) c) (h : MvPolynomial ℕ k) :
    chainLeft k p m (c * h) = c * chainLeft k p m h := by
  have key : ∀ l : List ℕ, (∀ i ∈ l, i < m) → ∀ h,
      (l.map fun i => polCross k (p + i)).prod (c * h) =
        c * (l.map fun i => polCross k (p + i)).prod h := fun l hl => by
    induction l with
    | nil => exact fun h => rfl
    | cons a l ih =>
      intro h
      rw [List.map_cons, List.prod_cons, Module.End.mul_apply, Module.End.mul_apply,
        ih (fun i hi => hl i (List.mem_cons_of_mem _ hi)),
        polCross_mul_of_isSymmAt (Nat.succ_lt_succ (hl a List.mem_cons_self)) hc]
  exact key _ (fun i hi => List.mem_range.1 hi) h

/-- A strand that crosses `m` others to its right is linear over the polynomials symmetric in all
of them. -/
theorem chainRight_mul_of_isSymmAt {p m : ℕ} {c : MvPolynomial ℕ k}
    (hc : IsSymmAt p (m + 1) c) (h : MvPolynomial ℕ k) :
    chainRight k p m (c * h) = c * chainRight k p m h := by
  have key : ∀ l : List ℕ, (∀ i ∈ l, i < m) → ∀ h,
      (l.map fun i => polCross k (p + i)).prod (c * h) =
        c * (l.map fun i => polCross k (p + i)).prod h := fun l hl => by
    induction l with
    | nil => exact fun h => rfl
    | cons a l ih =>
      intro h
      rw [List.map_cons, List.prod_cons, Module.End.mul_apply, Module.End.mul_apply,
        ih (fun i hi => hl i (List.mem_cons_of_mem _ hi)),
        polCross_mul_of_isSymmAt (Nat.succ_lt_succ (hl a List.mem_cons_self)) hc]
  exact key _ (fun i hi => List.mem_range.1 (List.mem_reverse.1 hi)) h

variable {A : Type*} [CommRing A] [Algebra k A]

/-- The value of a strand that crosses `m` strands to its left, when their variables go to zero. -/
theorem eval_chainLeft (m : ℕ) : ∀ {p : ℕ} {φ ψ : MvPolynomial ℕ k →ₐ[k] A} {y : A}
    (_ : ∀ a b, y * a = y * b → a = b) (_ : φ (X p) = y) (_ : ∀ i < m, φ (X (p + 1 + i)) = 0)
    (_ : ∀ i < m, ψ (X (p + i)) = 0) (_ : ψ (X (p + m)) = y)
    (_ : ∀ b, b < p ∨ p + m < b → φ (X b) = ψ (X b)) (h : MvPolynomial ℕ k),
    φ (chainLeft k p m (X (p + m) ^ m * h)) = (-1) ^ m * ψ h := by
  induction m with
  | zero =>
    intro p φ ψ y _ h1 _ _ h2 h3 h
    rw [pow_zero, one_mul, pow_zero, one_mul]
    refine congrArg (fun f : MvPolynomial ℕ k →ₐ[k] A => f h) (MvPolynomial.algHom_ext fun b => ?_)
    rcases lt_trichotomy b p with hb | rfl | hb
    · exact h3 b (Or.inl hb)
    · exact h1.trans h2.symm
    · exact h3 b (Or.inr hb)
  | succ m ih =>
    intro p φ ψ y hy h1 h2 h3 h4 h5 h
    rw [chainLeft_succ, Module.End.mul_apply]
    set G := chainLeft k (p + 1) m (X (p + (m + 1)) ^ (m + 1) * h) with hG
    let s : MvPolynomial ℕ k →ₐ[k] MvPolynomial ℕ k := rename (Equiv.swap p (p + 1))
    have e1 := congrArg φ (demazure_spec p (p + 1) G)
    have e2 : φ G = 0 := by
      have := eval_pow_eq_zero φ (p := p + 1) (m := m + 1) h2 (D := chainLeft k (p + 1) m)
        (fun c hc => chainLeft_mul_of_isSymmAt hc) (i := m) m.lt_succ_self h
      rwa [show p + 1 + m = p + (m + 1) by omega] at this
    have hs : ∀ b, φ.comp s (X b) = φ (X (Equiv.swap p (p + 1) b)) := fun b => by
      rw [AlgHom.comp_apply, rename_X]
    have e3 : φ (s G) = (-1) ^ m * (y * ψ h) := by
      have := ih (p := p + 1) (φ := φ.comp s) (ψ := ψ) hy
        (by rw [hs, Equiv.swap_apply_right, h1])
        (fun i hi => by
          rw [hs, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
          exact (congrArg (fun b => φ (X b)) (by omega)).trans (h2 (i + 1) (by omega)))
        (fun i hi => (congrArg (fun b => ψ (X b)) (by omega)).trans (h3 (i + 1) (by omega)))
        (by rw [← h4]; exact congrArg (fun b => ψ (X b)) (by omega))
        (fun b hb => by
          rw [hs]
          rcases lt_trichotomy b p with hb' | rfl | hb'
          · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
            exact h5 b (Or.inl hb')
          · rw [Equiv.swap_apply_left]
            exact (h2 0 m.succ_pos).trans (h3 0 m.succ_pos).symm
          · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
            exact h5 b (Or.inr (by omega)))
        (X (p + (m + 1)) * h)
      rw [map_mul ψ, h4, ← mul_assoc, show p + 1 + m = p + (m + 1) by omega, ← pow_succ] at this
      exact this
    have e4 : φ (X (p + 1)) = 0 := h2 0 m.succ_pos
    refine hy _ _ ?_
    rw [map_mul, map_sub, map_sub, h1, e4, sub_zero, e2, zero_sub] at e1
    refine e1.trans ((congrArg Neg.neg e3).trans ?_)
    ring

/-- The value of a strand that crosses `m` strands to its right, when their variables go to
zero. -/
theorem eval_chainRight (m : ℕ) : ∀ {p : ℕ} {φ ψ : MvPolynomial ℕ k →ₐ[k] A} {y : A}
    (_ : ∀ a b, y * a = y * b → a = b) (_ : φ (X (p + m)) = y) (_ : ∀ i < m, φ (X (p + i)) = 0)
    (_ : ∀ i < m, ψ (X (p + 1 + i)) = 0) (_ : ψ (X p) = y)
    (_ : ∀ b, b < p ∨ p + m < b → φ (X b) = ψ (X b)) (h : MvPolynomial ℕ k),
    φ (chainRight k p m (X p ^ m * h)) = ψ h := by
  induction m with
  | zero =>
    intro p φ ψ y _ h1 _ _ h2 h3 h
    rw [pow_zero, one_mul]
    refine congrArg (fun f : MvPolynomial ℕ k →ₐ[k] A => f h) (MvPolynomial.algHom_ext fun b => ?_)
    rcases lt_trichotomy b p with hb | rfl | hb
    · exact h3 b (Or.inl hb)
    · exact h1.trans h2.symm
    · exact h3 b (Or.inr hb)
  | succ m ih =>
    intro p φ ψ y hy h1 h2 h3 h4 h5 h
    rw [chainRight_succ, Module.End.mul_apply]
    set G := chainRight k p m (X p ^ (m + 1) * h) with hG
    let s : MvPolynomial ℕ k →ₐ[k] MvPolynomial ℕ k := rename (Equiv.swap (p + m) (p + m + 1))
    have e1 := congrArg φ (demazure_spec (p + m) (p + m + 1) G)
    have e2 : φ G = 0 := eval_pow_eq_zero φ (p := p) (m := m + 1) h2 (D := chainRight k p m)
        (fun c hc => chainRight_mul_of_isSymmAt hc) (i := 0) m.succ_pos h
    have hs : ∀ b, φ.comp s (X b) = φ (X (Equiv.swap (p + m) (p + m + 1) b)) := fun b => by
      rw [AlgHom.comp_apply, rename_X]
    have e3 : φ (s G) = y * ψ h := by
      have := ih (p := p) (φ := φ.comp s) (ψ := ψ) hy
        (by rw [hs, Equiv.swap_apply_left, ← h1]; exact congrArg (fun b => φ (X b)) (by omega))
        (fun i hi => by
          rw [hs, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
          exact h2 i (by omega))
        (fun i hi => h3 i (by omega)) h4
        (fun b hb => by
          rw [hs]
          rcases lt_trichotomy b (p + m + 1) with hb' | rfl | hb'
          · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
            exact h5 b (by omega)
          · rw [Equiv.swap_apply_right]
            refine (h2 m m.lt_succ_self).trans ((h3 m m.lt_succ_self).symm.trans ?_)
            exact congrArg (fun b => ψ (X b)) (by omega)
          · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
            exact h5 b (Or.inr (by omega)))
        (X p * h)
      rw [map_mul ψ, h4, ← mul_assoc, ← pow_succ] at this
      exact this
    have e4 : φ (X (p + m + 1)) = y := h1
    have e5 : φ (X (p + m)) = 0 := h2 m m.lt_succ_self
    refine hy _ _ ?_
    rw [map_mul, map_sub, map_sub, e4, e5, zero_sub, e2, zero_sub, neg_mul, neg_inj] at e1
    exact e1.trans e3

end Chain

section ChainCross

variable (k : Type v) [CommRing k]

/-- A crossing on the left of the strands that a strand crosses commutes with it. -/
theorem commute_polCross_chainLeft {q p : ℕ} (h : q + 1 < p) (m : ℕ) :
    Commute (polCross k q) (chainLeft k p m) :=
  Commute.list_prod_right _ _ fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact polCross_comm k (by omega)

/-- A crossing on the right of the strands that a strand crosses commutes with it. -/
theorem commute_polCross_chainRight {q p m : ℕ} (h : p + m < q) :
    Commute (polCross k q) (chainRight k p m) :=
  Commute.list_prod_right _ _ fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    have := List.mem_range.1 (List.mem_reverse.1 hi)
    exact (polCross_comm k (by omega)).symm

/-- The braid relation before and after a chain that commutes with one of the crossings. -/
theorem mul_braid_eq {A : Type*} [Semigroup A] {a b c : A} (h : a * b * a = b * a * b)
    (hc : a * c = c * a) : b * (a * (b * c)) = a * (b * c) * a := by
  rw [← mul_assoc, ← mul_assoc, ← h, mul_assoc, hc]
  simp only [mul_assoc]

/-- Crossings of the other strands pass a strand that crosses them to its left. -/
theorem polCross_mul_chainLeft {m : ℕ} : ∀ {p i : ℕ} (_ : i + 1 < m),
    polCross k (p + 1 + i) * chainLeft k p m = chainLeft k p m * polCross k (p + i) := by
  induction m with
  | zero => exact fun h => absurd h (Nat.not_lt_zero _)
  | succ m ih =>
    intro p i hi
    rw [chainLeft_succ]
    rcases i with _ | i
    · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [chainLeft_succ]
      exact mul_braid_eq (polCross_braid k p) (commute_polCross_chainLeft k (by omega) m).eq
    · rw [show p + 1 + (i + 1) = p + 1 + 1 + i by omega, ← mul_assoc,
        ← polCross_comm k (by omega : p + 1 < p + 1 + 1 + i), mul_assoc, ih (by omega), mul_assoc,
        show p + (i + 1) = p + 1 + i by omega]

/-- Crossings of the other strands pass a strand that crosses them to its right. -/
theorem polCross_mul_chainRight {m : ℕ} : ∀ {p i : ℕ} (_ : i + 1 < m),
    polCross k (p + i) * chainRight k p m = chainRight k p m * polCross k (p + 1 + i) := by
  induction m with
  | zero => exact fun h => absurd h (Nat.not_lt_zero _)
  | succ m ih =>
    intro p i hi
    rw [chainRight_succ]
    rcases Nat.lt_or_ge (i + 1) m with h | h
    · rw [← mul_assoc, polCross_comm k (by omega : p + i + 1 < p + m), mul_assoc, ih h, mul_assoc]
    · obtain rfl : m = i + 1 := by omega
      rw [chainRight_succ, show p + 1 + i = p + (i + 1) by omega]
      exact mul_braid_eq (polCross_braid k (p + i)).symm
        (commute_polCross_chainRight k (by omega)).eq

end ChainCross

section Strands

variable {k : Type v} [CommRing k] (Q : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k)
  {g : Multiset (Fin 1)}

/-- The value of a dot in all arrangements. -/
theorem polRep_dotSum (p : ℕ) (a : Fin (Multiset.card g)) :
    polRep Q p (KLRAlgebra.dotSum Q a) = polDot k (p + a) := by
  obtain ⟨s⟩ := KLRAlgebra.Seq.nonempty g
  rw [dotSum_eq Q a s, polRep_dot]

/-- The value of a crossing in all arrangements. -/
theorem polRep_crossSum (p : ℕ) (a : Fin (Multiset.card g - 1)) :
    polRep Q p (KLRAlgebra.crossSum Q a) = polCross k (p + a) := by
  obtain ⟨s⟩ := KLRAlgebra.Seq.nonempty g
  rw [crossSum_eq Q a s, polRep_cross]

/-- An operator that commutes with the dots and crossings of `m` strands commutes with all their
diagrams. -/
theorem commute_polRep {p : ℕ} {D : PolOp k}
    (h1 : ∀ i < Multiset.card g, Commute D (polDot k (p + i)))
    (h2 : ∀ i, i + 1 < Multiset.card g → Commute D (polCross k (p + i))) (a : KLRAlgebra Q g) :
    Commute D (polRep Q p a) := by
  have ha : a ∈ (Subalgebra.centralizer k {D}).comap (polRep Q p) := by
    refine KLRAlgebra.mem_of_generators Q _ (fun s => ?_) (fun i s => ?_) (fun j s => ?_) a <;>
      rw [Subalgebra.mem_comap, Subalgebra.mem_centralizer_iff] <;> rintro _ rfl
    · rw [polRep_idem, mul_one, one_mul]
    · rw [polRep_dot]
      exact h1 i i.isLt
    · rw [polRep_cross]
      exact h2 j (by have := j.isLt; omega)
  exact (Subalgebra.mem_centralizer_iff k).1 ha D rfl

/-- The diagrams of `m` strands are linear over the polynomials symmetric in their variables. -/
theorem polRep_mul_of_isSymmAt {p : ℕ} (a : KLRAlgebra Q g) {c : MvPolynomial ℕ k}
    (hc : IsSymmAt p (Multiset.card g) c) (h : MvPolynomial ℕ k) :
    polRep Q p a (c * h) = c * polRep Q p a h :=
  (LinearMap.congr_fun (commute_polRep Q (D := LinearMap.mulLeft k c)
    (fun _ _ => LinearMap.ext fun f => mul_left_comm _ _ f)
    (fun _ hi => LinearMap.ext fun f => (polCross_mul_of_isSymmAt hi hc f).symm) a).eq h).symm

variable {A : Type*} [CommRing A] [Algebra k A] {p q : ℕ} {φ ψ : MvPolynomial ℕ k →ₐ[k] A}

/-- If an operator moves the crossings of `m` strands from one place to another and scales the
value at zero of the polynomials there, it does so below any diagram of the strands. -/
theorem eval_polRep_of_cross {T : PolOp k} {c : A} (h1 : ∀ i < Multiset.card g, φ (X (p + i)) = 0)
    (h2 : ∀ i < Multiset.card g, ψ (X (q + i)) = 0)
    (h3 : ∀ i, i + 1 < Multiset.card g → polCross k (p + i) * T = T * polCross k (q + i))
    (h4 : ∀ h, φ (T h) = c * ψ h) (a : KLRAlgebra Q g) (h : MvPolynomial ℕ k) :
    φ (polRep Q p a (T h)) = c * ψ (polRep Q q a h) := by
  let U : Submodule k (KLRAlgebra Q g) :=
    { carrier := {a | ∀ h, φ (polRep Q p a (T h)) = c * ψ (polRep Q q a h)}
      add_mem' := fun {a b} ha hb h => by
        rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, map_add, ha, hb,
          mul_add]
      zero_mem' := fun h => by simp
      smul_mem' := fun r a ha h => by
        rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul, ha,
          mul_smul_comm] }
  have hU : U = ⊤ := by
    refine eq_top_of_dot_mem Q (fun i a h => ?_) fun a ha => ?_
    · rw [map_mul, map_mul, polRep_dotSum, polRep_dotSum]
      show φ (X (p + i) * _) = c * ψ (X (q + i) * _)
      rw [map_mul, map_mul, h1 i i.isLt, h2 i i.isLt, zero_mul, zero_mul, mul_zero]
    · have key : polRep Q p a * T = T * polRep Q q a := by
        induction ha using Algebra.adjoin_induction with
        | mem x hx =>
          obtain ⟨j, rfl⟩ := hx
          rw [polRep_crossSum, polRep_crossSum]
          exact h3 j (by have := j.isLt; omega)
        | algebraMap r =>
          rw [AlgHom.commutes, AlgHom.commutes]
          exact Algebra.commutes r T
        | add x y _ _ hx hy => rw [map_add, map_add, add_mul, mul_add, hx, hy]
        | mul x y _ _ hx hy => rw [map_mul, map_mul, mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
      exact fun h => (congrArg φ (LinearMap.congr_fun key h)).trans (h4 _)
  exact (hU.ge Submodule.mem_top : a ∈ U) h

end Strands

section CutRep

variable {k : Type v} [Field k] (Q : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k) {r : ℕ}
  (lam : Fin r → Fin 1 → ℕ) {ν : Multiset (Fin 1)} (m₀ : Fin r → Prop) [DecidablePred m₀]

/-- The representation of `T̃^λ` on polynomials in which the red strands in `m₀` give dots to the
black strands that cross them to the left and the others to those that cross to the right. -/
noncomputable def cutRep :
    StendhalAlgebra Q lam ν →ₐ[k] Matrix (Cut r ν) (Cut r ν) (PolOp k) :=
  StendhalAlgebra.lift Q lam (cutGen k lam ν m₀) fun _ _ => cutGen_rel Q lam m₀

/-- The value of a straight diagram. -/
theorem cutRep_idem (s : StendhalTriple lam ν) :
    cutRep Q lam m₀ (StendhalAlgebra.idem Q lam s) = Matrix.single s.kappa s.kappa 1 :=
  StendhalAlgebra.lift_idem Q lam _ _ s

/-- The value of a dot on a black strand. -/
theorem cutRep_dot (a : Fin (Multiset.card ν)) (s : StendhalTriple lam ν) :
    cutRep Q lam m₀ (StendhalAlgebra.dot Q lam a s) =
      Matrix.single s.kappa s.kappa (polDot k a) :=
  StendhalAlgebra.lift_dot Q lam _ _ a s

/-- The value of a crossing of black strands. -/
theorem cutRep_cross (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν)
    (h : s.Adjacent a) : cutRep Q lam m₀ (StendhalAlgebra.cross Q lam a s h) =
      Matrix.single s.kappa s.kappa (polCross k a) :=
  StendhalAlgebra.lift_cross Q lam _ _ a s h

/-- The value of a black strand that crosses a red one to the left. -/
theorem cutRep_up {m : Fin r} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    cutRep Q lam m₀ (StendhalAlgebra.up Q lam h) = Matrix.single t.kappa s.kappa
      (polDot k (s.kappa m) ^ if m₀ m then lam m 0 else 0) :=
  StendhalAlgebra.lift_up Q lam _ _ h

/-- The value of a black strand that crosses a red one to the right. -/
theorem cutRep_down {m : Fin r} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    cutRep Q lam m₀ (StendhalAlgebra.down Q lam h) = Matrix.single s.kappa t.kappa
      (polDot k (s.kappa m) ^ if m₀ m then 0 else lam m 0) :=
  StendhalAlgebra.lift_down Q lam _ _ h

end CutRep

section BoxEval

variable (k : Type v) [CommRing k]

/-- The value at zero of the `m` variables from `X p` on, the others moving up. -/
noncomputable def boxEval (p m : ℕ) : MvPolynomial ℕ k →ₐ[k] MvPolynomial ℕ k :=
  aeval fun b => if b < p then X b else if b < p + m then 0 else X (b - m)

variable {k}

/-- The variables before the box stay. -/
theorem boxEval_X_lt {p m b : ℕ} (h : b < p) : boxEval k p m (X b) = X b := by
  rw [boxEval, aeval_X, if_pos h]

/-- The variables of the box go to zero. -/
theorem boxEval_X_add {p m i : ℕ} (h : i < m) : boxEval k p m (X (p + i)) = 0 := by
  rw [boxEval, aeval_X, if_neg (by omega), if_pos (by omega)]

/-- The variables after the box move up. -/
theorem boxEval_X_le {p m b : ℕ} (h : p + m ≤ b) : boxEval k p m (X b) = X (b - m) := by
  rw [boxEval, aeval_X, if_neg (by omega), if_neg (by omega)]

end BoxEval

end FurtherTheory.Webster
