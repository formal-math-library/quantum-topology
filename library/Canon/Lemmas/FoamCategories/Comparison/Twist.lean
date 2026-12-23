/-
Twists of Koszul factorizations.
-/
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Twists of Koszul factorizations

A Koszul factorization with rows indexed by `ι` is the operator `∑ x, f x • γ x`, where `γ` gives
for `inl i` the exterior multiplication and for `inr i` the contraction by the generator `i`, and
`f` lists the left and the right entries.  A twist by two generators `x`, `y` that are not dual to
each other and a scalar `c` is the automorphism `1 + c • γ x γ y`; it changes `f` by adding
`c * f ȳ` at `x` and subtracting `c * f x̄` at `y`.  Row operations and the change of the left
entries by Koszul syzygies are of this form.

* `FoamCat.KoszulTwist`: the data of a twist; `act` and `op` are its action on entries and on
  modules.
* `FoamCat.IsCliffordSystem.exists_equiv`: entries related by twists give isomorphic operators,
  by an isomorphism that commutes with all maps that commute with the generators.
* `FoamCat.TwistsTo`: entries related by homogeneous twists.
-/

namespace FoamCat

/-- The data of a twist: two generators, neither equal nor dual, and a scalar. -/
structure KoszulTwist (P ι : Type*) where
  /-- The first generator. -/
  fst : ι ⊕ ι
  /-- The second generator. -/
  snd : ι ⊕ ι
  /-- The scalar. -/
  coef : P
  /-- The generators differ. -/
  ne : snd ≠ fst
  /-- The generators are not dual to each other. -/
  ne_swap : snd ≠ fst.swap

namespace KoszulTwist

variable {P Q ι κ : Type*}

/-- A twist with its scalar mapped. -/
@[simps]
def map (φ : P → Q) (t : KoszulTwist P ι) : KoszulTwist Q ι :=
  ⟨t.fst, t.snd, φ t.coef, t.ne, t.ne_swap⟩

/-- A twist of some of the rows. -/
@[simps]
def embed (e : ι ↪ κ) (t : KoszulTwist P ι) : KoszulTwist P κ :=
  ⟨t.fst.map e e, t.snd.map e e, t.coef,
    fun h => t.ne (Sum.map_injective.2 ⟨e.injective, e.injective⟩ h),
    fun h => t.ne_swap (Sum.map_injective.2 ⟨e.injective, e.injective⟩
      (h.trans (Sum.rec (fun _ => rfl) (fun _ => rfl) t.fst)))⟩

/-- The inverse twist. -/
@[simps]
def neg [Neg P] (t : KoszulTwist P ι) : KoszulTwist P ι :=
  ⟨t.fst, t.snd, -t.coef, t.ne, t.ne_swap⟩

variable [CommRing P] [CommRing Q] [DecidableEq ι] [DecidableEq κ]

/-- The action of a twist on the entries. -/
def act (t : KoszulTwist P ι) (f : ι ⊕ ι → P) : ι ⊕ ι → P :=
  f + Pi.single t.fst (t.coef * f t.snd.swap) - Pi.single t.snd (t.coef * f t.fst.swap)

/-- The entries read by a twist are not changed by it. -/
theorem act_apply_swap (t : KoszulTwist P ι) (f : ι ⊕ ι → P) :
    t.act f t.fst.swap = f t.fst.swap ∧ t.act f t.snd.swap = f t.snd.swap := by
  have h : ∀ z : ι ⊕ ι, z.swap ≠ z := fun z => by rcases z with i | i <;> simp
  have h' : t.snd.swap ≠ t.fst := fun e => t.ne_swap (by rw [← e, Sum.swap_swap])
  simp [act, h t.fst, h t.snd, Ne.symm t.ne_swap, h']

/-- The inverse twist undoes a twist. -/
theorem act_neg_act (t : KoszulTwist P ι) (f : ι ⊕ ι → P) : t.neg.act (t.act f) = f := by
  obtain ⟨h₁, h₂⟩ := t.act_apply_swap f
  rw [act, neg_fst, neg_snd, neg_coef, h₁, h₂, act, neg_mul, neg_mul, Pi.single_neg, Pi.single_neg]
  abel

/-- The action commutes with ring homomorphisms. -/
theorem act_map (φ : P →+* Q) (t : KoszulTwist P ι) (f : ι ⊕ ι → P) :
    (t.map φ).act (φ ∘ f) = φ ∘ t.act f := by
  funext z
  simp only [act, map_fst, map_snd, map_coef, Function.comp_apply, Pi.add_apply, Pi.sub_apply,
    Pi.single_apply, map_add, map_sub, map_mul, apply_ite φ, map_zero]

/-- A twist of some of the rows acts on them alone. -/
theorem act_embed (e : ι ↪ κ) (t : KoszulTwist P ι) (f : κ ⊕ κ → P) :
    (t.embed e).act f ∘ Sum.map e e = t.act (f ∘ Sum.map e e) ∧
      ∀ z, z ∉ Set.range (Sum.map e e) → (t.embed e).act f z = f z := by
  have hinj : Function.Injective (Sum.map e e) := Sum.map_injective.2 ⟨e.injective, e.injective⟩
  refine ⟨funext fun z => ?_, fun z hz => ?_⟩
  · have hs : ∀ u : ι ⊕ ι, (u.map e e).swap = u.swap.map e e := fun u => by cases u <;> rfl
    simp only [act, embed_fst, embed_snd, embed_coef, Function.comp_apply, Pi.add_apply,
      Pi.sub_apply, Pi.single_apply, hinj.eq_iff, hs]
  · simp only [act, embed_fst, embed_snd, Pi.add_apply, Pi.sub_apply]
    rw [Pi.single_eq_of_ne (fun h => hz ⟨_, h.symm⟩),
      Pi.single_eq_of_ne (fun h => hz ⟨_, h.symm⟩), add_zero, sub_zero]

/-- A twist keeps the potential. -/
theorem sum_mul_act [Fintype ι] (t : KoszulTwist P ι) (f : ι ⊕ ι → P) :
    ∑ i, t.act f (Sum.inl i) * t.act f (Sum.inr i) = ∑ i, f (Sum.inl i) * f (Sum.inr i) := by
  obtain ⟨x, y, c, hne, hns⟩ := t
  rcases x with i | i <;> rcases y with j | j <;>
    simp only [Sum.swap_inl, Sum.swap_inr, ne_eq, Sum.inl.injEq, Sum.inr.injEq] at hne hns <;>
    simp [act, Pi.single_apply, add_mul, sub_mul, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ite_mul, mul_ite, hns, Ne.symm hns] <;>
    ring

/-- The entries after a sequence of twists. -/
def actList (L : List (KoszulTwist P ι)) (f : ι ⊕ ι → P) : ι ⊕ ι → P :=
  L.foldl (fun g t => t.act g) f

variable {M N : Type*} [AddCommGroup M] [Module P M] [AddCommGroup N] [Module Q N]

/-- The automorphism of a twist. -/
def op (γ : ι ⊕ ι → Module.End P M) (t : KoszulTwist P ι) : Module.End P M :=
  1 + t.coef • (γ t.fst * γ t.snd)

/-- The automorphism of a sequence of twists. -/
def opList (γ : ι ⊕ ι → Module.End P M) : List (KoszulTwist P ι) → Module.End P M
  | [] => 1
  | t :: L => opList γ L * t.op γ

omit [DecidableEq ι] in
/-- Twists commute with maps that commute with the generators up to a sign. -/
theorem op_intertwine {γ : ι ⊕ ι → Module.End P M} {γ' : ι ⊕ ι → Module.End Q N} (φ : P → Q)
    (F : M →+ N) (ε : ℤˣ) (hF : ∀ x m, F (γ x m) = (ε : ℤ) • γ' x (F m))
    (hs : ∀ (p : P) m, F (p • m) = φ p • F m) (t : KoszulTwist P ι) (m : M) :
    F (t.op γ m) = (t.map φ).op γ' (F m) := by
  simp only [op, LinearMap.add_apply, Module.End.one_apply, LinearMap.smul_apply,
    Module.End.mul_apply, map_add, hs, hF, map_zsmul, smul_smul, map_fst, map_snd, map_coef,
    show (ε : ℤ) * ε = 1 by rcases Int.units_eq_one_or ε with rfl | rfl <;> rfl, one_smul]

omit [DecidableEq ι] in
/-- Sequences of twists commute with maps that commute with the generators up to a sign. -/
theorem opList_intertwine {γ : ι ⊕ ι → Module.End P M} {γ' : ι ⊕ ι → Module.End Q N} (φ : P → Q)
    (F : M →+ N) (ε : ℤˣ) (hF : ∀ x m, F (γ x m) = (ε : ℤ) • γ' x (F m))
    (hs : ∀ (p : P) m, F (p • m) = φ p • F m) :
    ∀ (L : List (KoszulTwist P ι)) (m : M),
      F (opList γ L m) = opList γ' (L.map (map φ)) (F m)
  | [], _ => rfl
  | t :: L, m => by
    rw [opList, Module.End.mul_apply, opList_intertwine φ F ε hF hs L,
      op_intertwine φ F ε hF hs, List.map_cons, opList, Module.End.mul_apply]

end KoszulTwist

/-- Operators that satisfy the relations of exterior multiplications and contractions. -/
structure IsCliffordSystem {P ι M : Type*} [CommRing P] [DecidableEq ι] [AddCommGroup M]
    [Module P M] (γ : ι ⊕ ι → Module.End P M) : Prop where
  /-- Dual generators anticommute to one, all others to zero. -/
  anticomm : ∀ x y, γ x * γ y + γ y * γ x = if y = x.swap then 1 else 0
  /-- Generators square to zero. -/
  sq : ∀ x, γ x * γ x = 0

namespace IsCliffordSystem

variable {P ι M : Type*} [CommRing P] [DecidableEq ι] [AddCommGroup M] [Module P M]
  {γ : ι ⊕ ι → Module.End P M}

/-- The product of two generators that are not dual squares to zero. -/
theorem mul_sq (hγ : IsCliffordSystem γ) {x y : ι ⊕ ι} (h : y ≠ x.swap) :
    γ x * γ y * (γ x * γ y) = 0 := by
  have e : γ y * γ x = -(γ x * γ y) :=
    eq_neg_of_add_eq_zero_right (by rw [hγ.anticomm, if_neg h])
  rw [mul_assoc, ← mul_assoc (γ y), e, neg_mul, mul_neg, mul_assoc (γ x) (γ y), hγ.sq, mul_zero,
    mul_zero, neg_zero]

/-- Inverse twists give inverse automorphisms. -/
theorem op_mul_op_neg (hγ : IsCliffordSystem γ) (t : KoszulTwist P ι) :
    t.op γ * t.neg.op γ = 1 ∧ t.neg.op γ * t.op γ = 1 := by
  have key : ∀ c c' : P, c + c' = 0 → (1 + c • (γ t.fst * γ t.snd)) *
      (1 + c' • (γ t.fst * γ t.snd)) = 1 := fun c c' h => by
    rw [add_mul, one_mul, smul_mul_assoc, mul_add, mul_one, mul_smul_comm,
      hγ.mul_sq t.ne_swap, smul_zero, add_zero, add_assoc, ← add_smul, add_comm c' c, h, zero_smul,
      add_zero]
  exact ⟨key _ _ (add_neg_cancel _), key _ _ (neg_add_cancel _)⟩

/-- A twist carries the operator of the entries to that of the changed entries. -/
theorem op_mul_sum [Fintype ι] (hγ : IsCliffordSystem γ) (t : KoszulTwist P ι)
    (f : ι ⊕ ι → P) :
    t.op γ * ∑ z, f z • γ z = (∑ z, t.act f z • γ z) * t.op γ := by
  set x := t.fst
  set y := t.snd
  set u := γ x * γ y with hu
  have hxy : γ y * γ x = -(γ x * γ y) :=
    eq_neg_of_add_eq_zero_right (by rw [hγ.anticomm, if_neg t.ne_swap])
  have hact : ∑ z, t.act f z • γ z = ∑ z, f z • γ z + (t.coef * f y.swap) • γ x -
      (t.coef * f x.swap) • γ y := by
    simp [KoszulTwist.act, add_smul, sub_smul, Finset.sum_add_distrib, Pi.single_apply,
      ite_smul, x, y]
  have hz : ∀ z, u * γ z = γ z * u + (if z = y.swap then γ x else 0) -
      if z = x.swap then γ y else 0 := fun z => by
    have e₁ : γ y * γ z = (if z = y.swap then 1 else 0) - γ z * γ y :=
      eq_sub_of_add_eq (hγ.anticomm y z)
    have e₂ : γ x * γ z = (if z = x.swap then 1 else 0) - γ z * γ x :=
      eq_sub_of_add_eq (hγ.anticomm x z)
    rw [hu, mul_assoc, e₁, mul_sub, ← mul_assoc (γ x) (γ z), e₂, sub_mul, mul_assoc (γ z),
      mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
    abel
  have hcomm : u * ∑ z, f z • γ z = (∑ z, f z • γ z) * u + f y.swap • γ x - f x.swap • γ y := by
    rw [Finset.mul_sum, Finset.sum_mul]
    simp only [mul_smul_comm, hz, smul_sub, smul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, smul_mul_assoc, smul_ite, smul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  have hx0 : γ x * u = 0 := by rw [hu, ← mul_assoc, hγ.sq, zero_mul]
  have hy0 : γ y * u = 0 := by rw [hu, ← mul_assoc, hxy, neg_mul, mul_assoc, hγ.sq, mul_zero,
    neg_zero]
  rw [hact, show t.op γ = 1 + t.coef • u from rfl]
  simp only [add_mul, mul_add, sub_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hcomm,
    hx0, hy0, smul_zero, add_zero, sub_zero, smul_add, smul_sub, smul_smul]
  abel

/-- A sequence of twists carries the operator of the entries to that of the changed entries. -/
theorem opList_mul_sum [Fintype ι] (hγ : IsCliffordSystem γ) :
    ∀ (L : List (KoszulTwist P ι)) (f : ι ⊕ ι → P), KoszulTwist.opList γ L * ∑ z, f z • γ z =
      (∑ z, KoszulTwist.actList L f z • γ z) * KoszulTwist.opList γ L
  | [], f => by simp [KoszulTwist.opList, KoszulTwist.actList]
  | t :: L, f => by
    rw [KoszulTwist.opList, mul_assoc, hγ.op_mul_sum, ← mul_assoc,
      hγ.opList_mul_sum L (t.act f), mul_assoc]
    rfl

/-- The automorphism of a sequence of twists is invertible. -/
theorem isUnit_opList (hγ : IsCliffordSystem γ) :
    ∀ L : List (KoszulTwist P ι), IsUnit (KoszulTwist.opList γ L)
  | [] => isUnit_one
  | t :: L => (hγ.isUnit_opList L).mul
    ⟨⟨t.op γ, t.neg.op γ, (hγ.op_mul_op_neg t).1, (hγ.op_mul_op_neg t).2⟩, rfl⟩

/-- Entries related by twists give isomorphic operators, also after adding an operator that
anticommutes with the generators, by the isomorphism of the twists. -/
theorem exists_equiv [Fintype ι] (hγ : IsCliffordSystem γ) (L : List (KoszulTwist P ι))
    (f : ι ⊕ ι → P) (D : Module.End P M) (hD : ∀ x m, D (γ x m) = -γ x (D m)) :
    ∃ e : M ≃ₗ[P] M, (∀ m, e m = KoszulTwist.opList γ L m) ∧ ∀ m,
      e ((∑ z, f z • γ z + D) m) = (∑ z, KoszulTwist.actList L f z • γ z + D) (e m) := by
  refine ⟨.ofBijective (KoszulTwist.opList γ L)
    ((Module.End.isUnit_iff _).1 (hγ.isUnit_opList L)),
    fun _ => rfl, fun m => ?_⟩
  have h := LinearMap.congr_fun (hγ.opList_mul_sum L f) m
  have hc := KoszulTwist.opList_intertwine (γ := γ) (γ' := γ) id D.toAddMonoidHom (-1)
    (fun x m => by simp [hD]) (fun p m => D.map_smul p m) L m
  rw [show KoszulTwist.map (ι := ι) (id : P → P) = id from rfl, List.map_id] at hc
  change KoszulTwist.opList γ L _ = _
  rw [LinearMap.add_apply, map_add, LinearMap.add_apply]
  exact congrArg₂ (· + ·) h hc.symm

end IsCliffordSystem

open MvPolynomial

variable {σ k ι : Type*} [CommRing k] [DecidableEq ι]

/-- The degree of the entry at a generator, for right entries of degrees `d` and a potential of
degree `D`. -/
def entryDegree (D : ℤ) (d : ι → ℤ) : ι ⊕ ι → ℤ := Sum.elim (fun i => D - d i) d

omit [DecidableEq ι] in
/-- The degrees of dual entries add up to that of the potential. -/
theorem entryDegree_swap (D : ℤ) (d : ι → ℤ) (x : ι ⊕ ι) :
    entryDegree D d x.swap = D - entryDegree D d x := by
  rcases x with i | i <;> simp [entryDegree]

/-- A twist is homogeneous when it keeps the degrees of the entries. -/
def KoszulTwist.IsHomogeneous (w : σ → ℤ) (deg : ι ⊕ ι → ℤ) (D : ℤ)
    (t : KoszulTwist (MvPolynomial σ k) ι) : Prop :=
  IsWeightedHomogeneous w t.coef (deg t.fst + deg t.snd - D)

/-- The entries `g` arise from `f` by homogeneous twists. -/
def TwistsTo (w : σ → ℤ) (D : ℤ) (d : ι → ℤ) (f g : ι ⊕ ι → MvPolynomial σ k) : Prop :=
  ∃ L : List (KoszulTwist (MvPolynomial σ k) ι),
    (∀ t ∈ L, t.IsHomogeneous w (entryDegree D d) D) ∧ KoszulTwist.actList L f = g

variable {w : σ → ℤ} {D : ℤ} {d : ι → ℤ} {f g h : ι ⊕ ι → MvPolynomial σ k}

/-- Entries are related to themselves. -/
theorem TwistsTo.refl (f : ι ⊕ ι → MvPolynomial σ k) : TwistsTo w D d f f :=
  ⟨[], by simp, rfl⟩

/-- Twists compose. -/
theorem TwistsTo.trans (h₁ : TwistsTo w D d f g) (h₂ : TwistsTo w D d g h) :
    TwistsTo w D d f h := by
  obtain ⟨L, hL, rfl⟩ := h₁
  obtain ⟨L', hL', rfl⟩ := h₂
  exact ⟨L ++ L', fun t ht => (List.mem_append.1 ht).elim (hL t) (hL' t),
    List.foldl_append ..⟩

/-- A single homogeneous twist. -/
theorem TwistsTo.single (t : KoszulTwist (MvPolynomial σ k) ι)
    (ht : t.IsHomogeneous w (entryDegree D d) D) (f : ι ⊕ ι → MvPolynomial σ k) :
    TwistsTo w D d f (t.act f) :=
  ⟨[t], by simpa using ht, rfl⟩

/-- Twists can be undone. -/
theorem TwistsTo.symm (h₁ : TwistsTo w D d f g) : TwistsTo w D d g f := by
  obtain ⟨L, hL, rfl⟩ := h₁
  induction L generalizing f with
  | nil => exact .refl f
  | cons t L ih =>
    refine (ih fun s hs => hL s (List.mem_cons_of_mem t hs)).trans ?_
    have e := TwistsTo.single (w := w) (D := D) (d := d) t.neg
      (hL t List.mem_cons_self).neg (t.act f)
    rwa [t.act_neg_act] at e

/-- Homogeneous twists keep homogeneous entries so. -/
theorem TwistsTo.isWeightedHomogeneous (h₁ : TwistsTo w D d f g)
    (hf : ∀ x, IsWeightedHomogeneous w (f x) (entryDegree D d x)) (x : ι ⊕ ι) :
    IsWeightedHomogeneous w (g x) (entryDegree D d x) := by
  obtain ⟨L, hL, rfl⟩ := h₁
  induction L generalizing f with
  | nil => exact hf x
  | cons t L ih =>
    refine ih (fun z => ?_) fun s hs => hL s (List.mem_cons_of_mem t hs)
    have ht : IsWeightedHomogeneous w t.coef _ := hL t List.mem_cons_self
    have hS : ∀ u q, (z = u → IsWeightedHomogeneous w q (entryDegree D d z)) →
        IsWeightedHomogeneous w (Pi.single (M := fun _ => MvPolynomial σ k) u q z)
          (entryDegree D d z) := fun u q hq => by
      by_cases e : z = u
      · subst e
        simpa using hq rfl
      · rw [Pi.single_eq_of_ne e]
        exact isWeightedHomogeneous_zero k w _
    refine IsWeightedHomogeneous.sub ((hf z).add (hS _ _ ?_)) (hS _ _ ?_) <;> rintro rfl
    · convert ht.mul (hf t.snd.swap) using 1
      rw [entryDegree_swap]
      ring
    · convert ht.mul (hf t.fst.swap) using 1
      rw [entryDegree_swap]
      ring

/-- Twists keep the potential. -/
theorem TwistsTo.sum_mul_eq [Fintype ι] (h₁ : TwistsTo w D d f g) :
    ∑ i, f (Sum.inl i) * f (Sum.inr i) = ∑ i, g (Sum.inl i) * g (Sum.inr i) := by
  obtain ⟨L, -, rfl⟩ := h₁
  induction L generalizing f with
  | nil => rfl
  | cons t L ih => exact (t.sum_mul_act f).symm.trans ih

/-- Twists are carried along homogeneous ring homomorphisms. -/
theorem TwistsTo.map {τ : Type*} {w' : τ → ℤ} (φ : MvPolynomial σ k →+* MvPolynomial τ k)
    (hφ : ∀ p j, IsWeightedHomogeneous w p j → IsWeightedHomogeneous w' (φ p) j)
    (h₁ : TwistsTo w D d f g) : TwistsTo w' D d (φ ∘ f) (φ ∘ g) := by
  obtain ⟨L, hL, rfl⟩ := h₁
  refine ⟨L.map (KoszulTwist.map φ), fun t ht => ?_, ?_⟩
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
    exact hφ _ _ (hL s hs)
  · clear hL
    induction L generalizing f with
    | nil => rfl
    | cons t L ih =>
      change KoszulTwist.actList (L.map _) ((t.map φ).act (φ ∘ f)) = _
      rw [t.act_map]
      exact ih

/-- Twists of some of the rows are twists of all of them, the others staying as they are. -/
theorem TwistsTo.embed {κ : Type*} [DecidableEq κ] {d' : κ → ℤ} (e : ι ↪ κ)
    (hd : ∀ i, d' (e i) = d i) {f' g' : κ ⊕ κ → MvPolynomial σ k} (hf : f' ∘ Sum.map e e = f)
    (hg : g' ∘ Sum.map e e = g) (hfix : ∀ z, z ∉ Set.range (Sum.map e e) → f' z = g' z)
    (h₁ : TwistsTo w D d f g) : TwistsTo w D d' f' g' := by
  obtain ⟨L, hL, rfl⟩ := h₁
  have hdeg : ∀ x, entryDegree D d' (x.map e e) = entryDegree D d x := by
    rintro (i | i) <;> simp [entryDegree, hd]
  induction L generalizing f f' with
  | nil =>
    have heq : f' = g' := funext fun z => by
      by_cases hz : z ∈ Set.range (Sum.map e e)
      · obtain ⟨u, rfl⟩ := hz
        exact (congrFun hf u).trans (congrFun hg u).symm
      · exact hfix z hz
    rw [heq]
    exact .refl g'
  | cons t L ih =>
    obtain ⟨h₂, h₃⟩ := t.act_embed e f'
    refine (TwistsTo.single (t.embed e) ?_ f').trans
      (ih (f := t.act f) (h₂.trans (by rw [hf])) (fun z hz => (h₃ z hz).trans (hfix z hz))
        (fun s hs => hL s (List.mem_cons_of_mem t hs)) hg)
    have ht := hL t List.mem_cons_self
    simp only [KoszulTwist.IsHomogeneous, KoszulTwist.embed_fst, KoszulTwist.embed_snd,
      KoszulTwist.embed_coef, hdeg] at ht ⊢
    exact ht

end FoamCat
