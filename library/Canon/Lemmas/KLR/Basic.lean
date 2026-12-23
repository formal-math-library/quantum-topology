import Canon.KLR.Algebra
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Algebra.Algebra.NonUnitalHom
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Lemmas on Khovanov–Lauda–Rouquier algebras

This file collects the basic theory of `KLRAlgebra Q ν` used by the definitions built on it:

* the defining relations as equations between the generators, the universal property
  `KLRAlgebra.lift` and extensionality of homomorphisms;
* permutations of sequences (`Seq.swap`) and their braid relations;
* the relations for the sums `x_a = ∑_i x_{a,i}`, `τ_a = ∑_i τ_{a,i}` (`dotSum`, `crossSum`) of
  Rouquier's presentation;
* homomorphisms out of `KLRAlgebra Q ν` that need not preserve the unit (`liftCut`), and the
  images of generators under subdiagram embeddings;
* the grading: for a homogeneous `Q` the submodules `grading c Q ν d` form a graded algebra;
* the identification `KLRAlgebra.congr` of `R(ν)` with `R(μ)` for `ν = μ`;
* the relations read backwards, in the opposite algebra (`flip_rel`);
* the case of one colour, where the relations are those of the nilHecke ring (`liftNil`).
-/

section PartBasic

/-!
## Basic lemmas on Khovanov–Lauda–Rouquier algebras

The defining relations of `KLRAlgebra Q ν` as lemmas about the generators `idem`, `dot`,
`cross`, finiteness of `Seq ν`, and the universal property (`KLRAlgebra.lift`,
`KLRAlgebra.hom_ext`).
-/

universe u v w

open Finset

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k]

section Eval

variable {A : Type*} {B : Type*} [Semiring A] [Algebra k A] [Semiring B] [Algebra k B]

/-- Algebra homomorphisms commute with `evalTwo`. -/
theorem map_evalTwo (f : A →ₐ[k] B) (p : MvPolynomial (Fin 2) k) (e x y : A) :
    f (evalTwo p e x y) = evalTwo p (f e) (f x) (f y) := by
  simp [evalTwo, map_sum, map_smul]

/-- Algebra homomorphisms commute with `divDiff`. -/
theorem map_divDiff (f : A →ₐ[k] B) (p : MvPolynomial (Fin 2) k) (e x y z : A) :
    f (divDiff p e x y z) = divDiff p (f e) (f x) (f y) (f z) := by
  simp [divDiff, map_sum, map_smul]

end Eval

section Seq

variable {ν : Multiset I}

/-- Every entry of a sequence of content `ν` belongs to `ν`. -/
theorem Seq.mem (i : Seq ν) (a : Fin (Multiset.card ν)) : i a ∈ ν := by
  have h := i.2
  have : i.1 a ∈ (univ : Finset (Fin (Multiset.card ν))).val.map i.1 :=
    Multiset.mem_map_of_mem _ (Finset.mem_univ a)
  rwa [h] at this

@[ext]
theorem Seq.ext {i j : Seq ν} (h : ∀ a, i a = j a) : i = j :=
  Subtype.ext (funext h)

/-- There are finitely many sequences of a given content. -/
instance Seq.finite : Finite (Seq ν) := by
  have : Finite {x // x ∈ ν} := by
    classical
    exact Finite.of_injective (fun x : {x // x ∈ ν} => (⟨x.1, Multiset.mem_toFinset.2 x.2⟩ :
      {x // x ∈ ν.toFinset})) (fun x y h => Subtype.ext (by simpa using congrArg Subtype.val h))
  exact Finite.of_injective
    (fun (i : Seq ν) (a : Fin (Multiset.card ν)) => (⟨i a, i.mem a⟩ : {x // x ∈ ν}))
    (fun i j h => Seq.ext fun a => by simpa using congrArg Subtype.val (congrFun h a))

@[simp]
theorem Seq.swap_apply (a : Fin (Multiset.card ν - 1)) (i : Seq ν) (b : Fin (Multiset.card ν)) :
    i.swap a b = i (Equiv.swap (lo a) (hi a) b) := rfl

@[simp]
theorem Seq.swap_swap (a : Fin (Multiset.card ν - 1)) (i : Seq ν) : (i.swap a).swap a = i := by
  ext b
  simp

@[simp]
theorem Seq.swap_apply_lo (a : Fin (Multiset.card ν - 1)) (i : Seq ν) :
    i.swap a (lo a) = i (hi a) := by
  rw [Seq.swap_apply, Equiv.swap_apply_left]

@[simp]
theorem Seq.swap_apply_hi (a : Fin (Multiset.card ν - 1)) (i : Seq ν) :
    i.swap a (hi a) = i (lo a) := by
  rw [Seq.swap_apply, Equiv.swap_apply_right]

theorem Seq.swap_apply_of_ne {a : Fin (Multiset.card ν - 1)} (i : Seq ν)
    {b : Fin (Multiset.card ν)} (h1 : b ≠ lo a) (h2 : b ≠ hi a) : i.swap a b = i b := by
  rw [Seq.swap_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem Seq.swap_eq_self {a : Fin (Multiset.card ν - 1)} {i : Seq ν} (h : i (lo a) = i (hi a)) :
    i.swap a = i := by
  ext b
  rw [Seq.swap_apply]
  by_cases h1 : b = lo a
  · subst h1; rw [Equiv.swap_apply_left]; exact h.symm
  by_cases h2 : b = hi a
  · subst h2; rw [Equiv.swap_apply_right]; exact h
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem lo_ne_hi {n : ℕ} (a : Fin (n - 1)) : lo a ≠ hi a := by
  intro h
  have := congrArg Fin.val h
  simp [lo, hi] at this

@[simp] theorem lo_val {n : ℕ} (a : Fin (n - 1)) : (lo a).1 = a.1 := rfl

@[simp] theorem hi_val {n : ℕ} (a : Fin (n - 1)) : (hi a).1 = a.1 + 1 := rfl

end Seq

variable (Q : I → I → MvPolynomial (Fin 2) k) {ν : Multiset I}

/-- A defining relation holds in `KLRAlgebra Q ν`. -/
theorem mk_rel {p q : FreeAlgebra k (Gen ν)} (h : Rel Q ν p q) : mk Q p = mk Q q :=
  RingQuot.mkAlgHom_rel k h

theorem mk_surjective : Function.Surjective (mk Q : FreeAlgebra k (Gen ν) → KLRAlgebra Q ν) :=
  RingQuot.mkAlgHom_surjective k _

@[simp] theorem mk_idemF (i : Seq ν) : mk Q (idemF i) = idem Q i := rfl

@[simp] theorem mk_dotF (a : Fin (Multiset.card ν)) (i : Seq ν) : mk Q (dotF a i) = dot Q a i :=
  rfl

@[simp] theorem mk_crossF (a : Fin (Multiset.card ν - 1)) (i : Seq ν) :
    mk Q (crossF a i) = cross Q a i := rfl

/-- `1_i` is an idempotent. -/
@[simp]
theorem idem_mul_idem (i : Seq ν) : idem Q i * idem Q i = idem Q i := by
  have := mk_rel Q (Or.inl ⟨i, rfl, rfl⟩ : Rel Q ν (idemF i * idemF i) (idemF i))
  simpa using this

/-- The idempotents `1_i` are orthogonal. -/
theorem idem_mul_idem_of_ne {i j : Seq ν} (h : i ≠ j) : idem Q i * idem Q j = 0 := by
  have := mk_rel Q (Or.inr (Or.inl ⟨i, j, h, rfl, rfl⟩) : Rel Q ν (idemF i * idemF j) 0)
  simpa using this

/-- The idempotents `1_i` add up to `1` (as a finite sum over the type `Seq ν`). -/
theorem finsum_idem : ∑ᶠ i : Seq ν, idem Q i = 1 := by
  have := mk_rel Q (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)) :
    Rel Q ν (∑ᶠ i : Seq ν, idemF i) (1 : FreeAlgebra k (Gen ν)))
  rw [map_one] at this
  rw [← this]
  exact ((AddMonoidHomClass.toAddMonoidHom (mk Q)).map_finsum (Set.toFinite _)).symm

/-- The idempotents `1_i` add up to `1`. -/
theorem sum_idem [Fintype (Seq ν)] : ∑ i : Seq ν, idem Q i = 1 := by
  rw [← finsum_eq_sum_of_fintype]
  exact finsum_idem Q

theorem idem_mul_dot_mul_idem (a : Fin (Multiset.card ν)) (i : Seq ν) :
    idem Q i * dot Q a i * idem Q i = dot Q a i := by
  have := mk_rel Q (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, i, rfl, rfl⟩))) :
    Rel Q ν (idemF i * dotF a i * idemF i) (dotF a i))
  simpa using this

@[simp]
theorem idem_mul_dot (a : Fin (Multiset.card ν)) (i : Seq ν) :
    idem Q i * dot Q a i = dot Q a i := by
  conv_lhs => rw [← idem_mul_dot_mul_idem Q a i]
  rw [← mul_assoc, ← mul_assoc, idem_mul_idem, idem_mul_dot_mul_idem]

@[simp]
theorem dot_mul_idem (a : Fin (Multiset.card ν)) (i : Seq ν) :
    dot Q a i * idem Q i = dot Q a i := by
  conv_lhs => rw [← idem_mul_dot_mul_idem Q a i]
  rw [mul_assoc, mul_assoc, idem_mul_idem, ← mul_assoc, idem_mul_dot_mul_idem]

theorem idem_mul_cross_mul_idem (a : Fin (Multiset.card ν - 1)) (i : Seq ν) :
    idem Q (i.swap a) * cross Q a i * idem Q i = cross Q a i := by
  have := mk_rel Q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, i, rfl, rfl⟩)))) :
    Rel Q ν (idemF (i.swap a) * crossF a i * idemF i) (crossF a i))
  simpa using this

@[simp]
theorem idem_mul_cross (a : Fin (Multiset.card ν - 1)) (i : Seq ν) :
    idem Q (i.swap a) * cross Q a i = cross Q a i := by
  conv_lhs => rw [← idem_mul_cross_mul_idem Q a i]
  rw [← mul_assoc, ← mul_assoc, idem_mul_idem, idem_mul_cross_mul_idem]

@[simp]
theorem cross_mul_idem (a : Fin (Multiset.card ν - 1)) (i : Seq ν) :
    cross Q a i * idem Q i = cross Q a i := by
  conv_lhs => rw [← idem_mul_cross_mul_idem Q a i]
  rw [mul_assoc, mul_assoc, idem_mul_idem, ← mul_assoc, idem_mul_cross_mul_idem]

/-- Dots on the same diagram commute. -/
theorem dot_mul_dot_comm (a b : Fin (Multiset.card ν)) (i : Seq ν) :
    dot Q a i * dot Q b i = dot Q b i * dot Q a i := by
  have := mk_rel Q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, i, rfl, rfl⟩))))) :
    Rel Q ν (dotF a i * dotF b i) (dotF b i * dotF a i))
  simpa using this

/-- A double crossing of two strands of the same colour is zero. -/
theorem cross_mul_cross_of_eq {a : Fin (Multiset.card ν - 1)} {i : Seq ν}
    (h : i (lo a) = i (hi a)) : cross Q a (i.swap a) * cross Q a i = 0 := by
  have := mk_rel Q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨a, i, h, rfl, rfl⟩)))))) : Rel Q ν (crossF a (i.swap a) * crossF a i) 0)
  simpa using this

/-- A double crossing of two strands of different colours `i_a`, `i_{a+1}` is
`Q_{i_a, i_{a+1}}(x_a, x_{a+1})`. -/
theorem cross_mul_cross_of_ne {a : Fin (Multiset.card ν - 1)} {i : Seq ν}
    (h : i (lo a) ≠ i (hi a)) : cross Q a (i.swap a) * cross Q a i =
      evalTwo (Q (i (lo a)) (i (hi a))) (idem Q i) (dot Q (lo a) i) (dot Q (hi a) i) := by
  have := mk_rel Q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨a, i, h, rfl, rfl⟩))))))) : Rel Q ν (crossF a (i.swap a) * crossF a i) _)
  simpa [map_evalTwo] using this

/-- Distant crossings commute. -/
theorem cross_mul_cross_far {a b : Fin (Multiset.card ν - 1)} (i : Seq ν) (h : a.1 + 1 < b.1) :
    cross Q a (i.swap b) * cross Q b i = cross Q b (i.swap a) * cross Q a i := by
  have := mk_rel Q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨a, b, i, h, rfl, rfl⟩)))))))) : Rel Q ν (crossF a (i.swap b) * crossF b i) _)
  simpa using this

/-- A dot on a strand away from a crossing slides through it. -/
theorem cross_mul_dot_far {a : Fin (Multiset.card ν - 1)} {b : Fin (Multiset.card ν)}
    (i : Seq ν) (h1 : b ≠ lo a) (h2 : b ≠ hi a) :
    cross Q a i * dot Q b i = dot Q b (i.swap a) * cross Q a i := by
  have := mk_rel Q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl ⟨a, b, i, h1, h2, rfl, rfl⟩))))))))) : Rel Q ν (crossF a i * dotF b i) _)
  simpa using this

/-- A dot slides through a crossing of strands of different colours (from the left strand). -/
theorem cross_mul_dot_lo_of_ne {a : Fin (Multiset.card ν - 1)} {i : Seq ν}
    (h : i (lo a) ≠ i (hi a)) :
    cross Q a i * dot Q (lo a) i = dot Q (hi a) (i.swap a) * cross Q a i := by
  have := mk_rel Q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inl ⟨a, i, h, rfl, rfl⟩)))))))))) : Rel Q ν (crossF a i * dotF (lo a) i) _)
  simpa using this

/-- A dot slides through a crossing of strands of different colours (from the right strand). -/
theorem cross_mul_dot_hi_of_ne {a : Fin (Multiset.card ν - 1)} {i : Seq ν}
    (h : i (lo a) ≠ i (hi a)) :
    cross Q a i * dot Q (hi a) i = dot Q (lo a) (i.swap a) * cross Q a i := by
  have := mk_rel Q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inl ⟨a, i, h, rfl, rfl⟩))))))))))) :
    Rel Q ν (crossF a i * dotF (hi a) i) _)
  simpa using this

/-- The nilHecke relation `τ x_a = x_{a+1} τ + 1` on strands of the same colour. -/
theorem cross_mul_dot_lo_of_eq {a : Fin (Multiset.card ν - 1)} {i : Seq ν}
    (h : i (lo a) = i (hi a)) :
    cross Q a i * dot Q (lo a) i = dot Q (hi a) i * cross Q a i + idem Q i := by
  have := mk_rel Q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, i, h, rfl, rfl⟩)))))))))))) :
    Rel Q ν (crossF a i * dotF (lo a) i) _)
  simpa using this

/-- The nilHecke relation `τ x_{a+1} + 1 = x_a τ` on strands of the same colour. -/
theorem cross_mul_dot_hi_of_eq {a : Fin (Multiset.card ν - 1)} {i : Seq ν}
    (h : i (lo a) = i (hi a)) :
    cross Q a i * dot Q (hi a) i + idem Q i = dot Q (lo a) i * cross Q a i := by
  have := mk_rel Q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, i, h, rfl, rfl⟩))))))))))))) :
    Rel Q ν (crossF a i * dotF (hi a) i + idemF i) _)
  simpa using this

/-- The braid relation, in the cases where it holds without a correction term. -/
theorem braid {a b : Fin (Multiset.card ν - 1)} (i : Seq ν) (hab : b.1 = a.1 + 1)
    (h : ¬ (i (lo a) = i (hi b) ∧ i (lo a) ≠ i (hi a))) :
    cross Q a ((i.swap a).swap b) * cross Q b (i.swap a) * cross Q a i =
      cross Q b ((i.swap b).swap a) * cross Q a (i.swap b) * cross Q b i := by
  have := mk_rel Q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, i, hab, h, rfl, rfl⟩)))))))))))))) :
    Rel Q ν (crossF a ((i.swap a).swap b) * crossF b (i.swap a) * crossF a i) _)
  simpa using this

/-- The braid relation for strands coloured `i_a = i_{a+2} ≠ i_{a+1}`, with its correction
term. -/
theorem braid_of_eq {a b : Fin (Multiset.card ν - 1)} {i : Seq ν} (hab : b.1 = a.1 + 1)
    (h1 : i (lo a) = i (hi b)) (h2 : i (lo a) ≠ i (hi a)) :
    cross Q a ((i.swap a).swap b) * cross Q b (i.swap a) * cross Q a i =
      cross Q b ((i.swap b).swap a) * cross Q a (i.swap b) * cross Q b i +
        divDiff (Q (i (lo a)) (i (hi a))) (idem Q i) (dot Q (lo a) i) (dot Q (hi a) i)
          (dot Q (hi b) i) := by
  have := mk_rel Q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, i, hab, h1, h2, rfl, rfl⟩))))))))))))))
    : Rel Q ν (crossF a ((i.swap a).swap b) * crossF b (i.swap a) * crossF a i) _)
  simpa [map_divDiff] using this

section Lift

variable {A : Type w} [Semiring A] [Algebra k A]

/-- The universal property of `KLRAlgebra Q ν`: a family of elements of a `k`-algebra `A`
indexed by the generators and satisfying the defining relations gives an algebra homomorphism
`KLRAlgebra Q ν →ₐ[k] A`. -/
noncomputable def lift (g : Gen ν → A)
    (h : ∀ ⦃p q : FreeAlgebra k (Gen ν)⦄, Rel Q ν p q →
      FreeAlgebra.lift k g p = FreeAlgebra.lift k g q) : KLRAlgebra Q ν →ₐ[k] A :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k g, h⟩

@[simp]
theorem lift_mk (g : Gen ν → A) (h) (p : FreeAlgebra k (Gen ν)) :
    lift Q g h (mk Q p) = FreeAlgebra.lift k g p :=
  RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _

@[simp]
theorem lift_idem (g : Gen ν → A) (h) (i : Seq ν) : lift Q g h (idem Q i) = g (Sum.inl i) := by
  simp [idem, idemF]

@[simp]
theorem lift_dot (g : Gen ν → A) (h) (a : Fin (Multiset.card ν)) (i : Seq ν) :
    lift Q g h (dot Q a i) = g (Sum.inr (Sum.inl (a, i))) := by
  simp [dot, dotF]

@[simp]
theorem lift_cross (g : Gen ν → A) (h) (a : Fin (Multiset.card ν - 1)) (i : Seq ν) :
    lift Q g h (cross Q a i) = g (Sum.inr (Sum.inr (a, i))) := by
  simp [cross, crossF]

/-- Two algebra homomorphisms out of `KLRAlgebra Q ν` that agree on the generators are equal. -/
theorem hom_ext {f g : KLRAlgebra Q ν →ₐ[k] A} (h1 : ∀ i, f (idem Q i) = g (idem Q i))
    (h2 : ∀ a i, f (dot Q a i) = g (dot Q a i)) (h3 : ∀ a i, f (cross Q a i) = g (cross Q a i)) :
    f = g := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext x
  rcases x with i | ⟨a, i⟩ | ⟨a, i⟩
  · exact h1 i
  · exact h2 a i
  · exact h3 a i

end Lift

end KLRAlgebra

end PartBasic

section PartSeq

/-!
## Lemmas on sequences of a given content

Counting entries of a sequence in `KLRAlgebra.Seq ν`, sequences of pairwise different entries,
and the braid relations for the transpositions `Seq.swap`.
-/

universe u

open Finset

namespace KLRAlgebra

namespace Seq

variable {I : Type u} {ν : Multiset I}

/-- Each `x : I` occurs in a sequence of content `ν` as many times as in `ν`. -/
theorem card_filter_eq_count [DecidableEq I] (s : Seq ν) (x : I) :
    #{a | s a = x} = ν.count x := by
  have h := Multiset.count_map s.1 (univ : Finset (Fin (Multiset.card ν))).val x
  rw [s.2] at h
  rw [h, Finset.card_def, Finset.filter_val]
  congr 1
  exact Multiset.filter_congr fun a _ => eq_comm

/-- A sequence whose content has no repeated elements has pairwise different entries. -/
theorem injective_of_nodup (h : ν.Nodup) (s : Seq ν) : Function.Injective s := by
  have h2 : ((univ : Finset (Fin (Multiset.card ν))).val.map s.1).Nodup := by rw [s.2]; exact h
  intro a b hab
  exact Multiset.inj_on_of_nodup_map h2 a (Finset.mem_univ a) b (Finset.mem_univ b) hab

/-- The transpositions `s_a`, `s_b` of sequences commute for `a + 1 < b`. -/
theorem swap_swap_far {a b : Fin (Multiset.card ν - 1)} (h : a.1 + 1 < b.1) (s : Seq ν) :
    (s.swap b).swap a = (s.swap a).swap b := by
  have hd : Equiv.Perm.Disjoint (Equiv.swap (lo a) (hi a)) (Equiv.swap (lo b) (hi b)) := by
    apply Equiv.Perm.disjoint_swap_swap
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, Fin.ext_iff, lo_val, hi_val, not_false_eq_true]
    omega
  ext c
  have := congrArg (fun σ : Equiv.Perm (Fin (Multiset.card ν)) => s (σ c)) hd.commute.eq
  simpa [Equiv.Perm.mul_apply] using this.symm

/-- For `b = a + 1`, the sequence `s_a s_b s_a (i)` is `i` with the entries at `a`, `a + 2`
exchanged. -/
theorem swap_swap_swap_apply {a b : Fin (Multiset.card ν - 1)} (h : b.1 = a.1 + 1) (s : Seq ν)
    (c : Fin (Multiset.card ν)) :
    ((s.swap a).swap b).swap a c = s (Equiv.swap (lo a) (hi b) c) := by
  have hb : lo b = hi a := Fin.ext (by simp [h])
  have h2 : lo a ≠ hi b := fun h' => by
    have := congrArg Fin.val h'
    simp only [lo_val, hi_val] at this
    omega
  have h3 : hi a ≠ hi b := fun h' => by
    have := congrArg Fin.val h'
    simp only [hi_val] at this
    omega
  have e1 : Equiv.swap (lo a) (hi a) * Equiv.swap (lo b) (hi b) * Equiv.swap (lo a) (hi a) =
      Equiv.swap (lo a) (hi b) := by
    rw [hb, Equiv.swap_comm (lo a) (hi a), Equiv.swap_comm (hi a) (hi b),
      Equiv.swap_mul_swap_mul_swap h3.symm h2.symm]
  have := congrArg (fun σ : Equiv.Perm (Fin (Multiset.card ν)) => s (σ c)) e1
  simpa [Equiv.Perm.mul_apply] using this

/-- For `b = a + 1`, the sequence `s_b s_a s_b (i)` is `i` with the entries at `a`, `a + 2`
exchanged. -/
theorem swap_swap_swap_apply' {a b : Fin (Multiset.card ν - 1)} (h : b.1 = a.1 + 1) (s : Seq ν)
    (c : Fin (Multiset.card ν)) :
    ((s.swap b).swap a).swap b c = s (Equiv.swap (lo a) (hi b) c) := by
  have hb : lo b = hi a := Fin.ext (by simp [h])
  have h1 : lo a ≠ hi a := lo_ne_hi a
  have h2 : lo a ≠ hi b := fun h' => by
    have := congrArg Fin.val h'
    simp only [lo_val, hi_val] at this
    omega
  have e2 : Equiv.swap (lo b) (hi b) * Equiv.swap (lo a) (hi a) * Equiv.swap (lo b) (hi b) =
      Equiv.swap (lo a) (hi b) := by
    rw [hb, Equiv.swap_mul_swap_mul_swap h1 h2, Equiv.swap_comm]
  have := congrArg (fun σ : Equiv.Perm (Fin (Multiset.card ν)) => s (σ c)) e2
  simpa [Equiv.Perm.mul_apply] using this

/-- The braid relation `s_a s_b s_a = s_b s_a s_b` for the transpositions of sequences,
`b = a + 1`. -/
theorem swap_braid {a b : Fin (Multiset.card ν - 1)} (h : b.1 = a.1 + 1) (s : Seq ν) :
    ((s.swap a).swap b).swap a = ((s.swap b).swap a).swap b := by
  ext c
  rw [swap_swap_swap_apply h, swap_swap_swap_apply' h]

/-- For `b = a + 1`, `s_a s_b s_a` fixes a sequence whose entries at `a`, `a + 2` agree. -/
theorem swap_swap_swap_eq_self {a b : Fin (Multiset.card ν - 1)} (h : b.1 = a.1 + 1) {s : Seq ν}
    (hs : s (lo a) = s (hi b)) : ((s.swap a).swap b).swap a = s := by
  ext c
  rw [swap_swap_swap_apply h]
  by_cases h1 : c = lo a
  · rw [h1, Equiv.swap_apply_left, hs]
  · by_cases h2 : c = hi b
    · rw [h2, Equiv.swap_apply_right, hs]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

end Seq

end KLRAlgebra

end PartSeq

section PartGlobal

/-!
## The relations of Khovanov–Lauda–Rouquier algebras for the sums of generators

`KLRAlgebra.dotSum Q a = ∑_i x_{a,i}` and `KLRAlgebra.crossSum Q a = ∑_i τ_{a,i}` are the
generators `x_a`, `τ_a` of Rouquier's presentation; this file states the defining relations for
them, cut by an idempotent `1_i` where the relation depends on the colours of `i`.
-/

universe u v w

open Finset

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k]

section Eval

variable {A : Type*} [Semiring A] [Algebra k A]

theorem evalTwo_eq_sum {p : MvPolynomial (Fin 2) k} {s : Finset (Fin 2 →₀ ℕ)}
    (h : p.support ⊆ s) (e x y : A) :
    evalTwo p e x y = ∑ m ∈ s, p.coeff m • (e * x ^ m 0 * y ^ m 1) := by
  unfold evalTwo
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff.1 hm, zero_smul]

theorem evalTwo_add (p q : MvPolynomial (Fin 2) k) (e x y : A) :
    evalTwo (p + q) e x y = evalTwo p e x y + evalTwo q e x y := by
  classical
  rw [evalTwo_eq_sum (p := p + q) (s := p.support ∪ q.support ∪ (p + q).support)
      Finset.subset_union_right,
    evalTwo_eq_sum (p := p) (s := p.support ∪ q.support ∪ (p + q).support)
      (Finset.subset_union_left.trans Finset.subset_union_left),
    evalTwo_eq_sum (p := q) (s := p.support ∪ q.support ∪ (p + q).support)
      (Finset.subset_union_right.trans Finset.subset_union_left),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ => by rw [MvPolynomial.coeff_add, add_smul]

theorem evalTwo_monomial (m : Fin 2 →₀ ℕ) (c : k) (e x y : A) :
    evalTwo (MvPolynomial.monomial m c) e x y = c • (e * x ^ m 0 * y ^ m 1) := by
  classical
  rw [evalTwo_eq_sum (s := {m}) MvPolynomial.support_monomial_subset, Finset.sum_singleton,
    MvPolynomial.coeff_monomial, if_pos rfl]

@[simp]
theorem evalTwo_zero (e x y : A) : evalTwo (0 : MvPolynomial (Fin 2) k) e x y = 0 := by
  simp [evalTwo]

@[simp]
theorem evalTwo_one (e x y : A) : evalTwo (1 : MvPolynomial (Fin 2) k) e x y = e := by
  have := evalTwo_monomial (k := k) 0 1 e x y
  simpa using this

@[simp]
theorem evalTwo_X_zero (e x y : A) :
    evalTwo (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) e x y = e * x := by
  have := evalTwo_monomial (k := k) (Finsupp.single 0 1) 1 e x y
  simpa [MvPolynomial.X] using this

@[simp]
theorem evalTwo_X_one (e x y : A) :
    evalTwo (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) e x y = e * y := by
  have := evalTwo_monomial (k := k) (Finsupp.single 1 1) 1 e x y
  simpa [MvPolynomial.X] using this

theorem evalTwo_eq_mul (p : MvPolynomial (Fin 2) k) (e x y : A) :
    evalTwo p e x y = e * evalTwo p 1 x y := by
  simp only [evalTwo, Finset.mul_sum, mul_smul_comm, one_mul, mul_assoc]

theorem divDiff_eq_mul (p : MvPolynomial (Fin 2) k) (e x y z : A) :
    divDiff p e x y z = e * divDiff p 1 x y z := by
  simp only [divDiff, Finset.mul_sum, mul_smul_comm, one_mul, mul_assoc]

theorem evalTwo_sum {ι : Type*} (s : Finset ι) (p : MvPolynomial (Fin 2) k) (e : ι → A)
    (x y : A) : evalTwo p (∑ j ∈ s, e j) x y = ∑ j ∈ s, evalTwo p (e j) x y := by
  rw [evalTwo_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => (evalTwo_eq_mul p (e j) x y).symm

theorem divDiff_sum {ι : Type*} (s : Finset ι) (p : MvPolynomial (Fin 2) k) (e : ι → A)
    (x y z : A) : divDiff p (∑ j ∈ s, e j) x y z = ∑ j ∈ s, divDiff p (e j) x y z := by
  rw [divDiff_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => (divDiff_eq_mul p (e j) x y z).symm

theorem mul_cut_pow {e x : A} (he : e * e = e) (hx : x * e = e * x) (n : ℕ) :
    e * (x * e) ^ n = e * x ^ n := by
  have hc : ∀ m : ℕ, x ^ m * e = e * x ^ m :=
    fun m => (Commute.pow_left (show Commute x e from hx) m).eq
  induction n with
  | zero => simp
  | succ n ih =>
    calc e * (x * e) ^ (n + 1) = e * (x * e) ^ n * (x * e) := by rw [pow_succ, mul_assoc]
      _ = e * (x ^ (n + 1) * e) := by rw [ih, pow_succ, mul_assoc, mul_assoc]
      _ = e * x ^ (n + 1) := by rw [hc, ← mul_assoc, he]

/-- In `evalTwo p e x y` the arguments `x`, `y` may be cut by the idempotent `e`. -/
theorem evalTwo_cut (p : MvPolynomial (Fin 2) k) {e x y : A} (he : e * e = e)
    (hx : x * e = e * x) (hy : y * e = e * y) :
    evalTwo p e (x * e) (y * e) = evalTwo p e x y := by
  have hc : ∀ m : ℕ, x ^ m * e = e * x ^ m :=
    fun m => (Commute.pow_left (show Commute x e from hx) m).eq
  unfold evalTwo
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_cut_pow he hx, ← hc, mul_assoc, mul_cut_pow he hy, ← mul_assoc]

/-- In `divDiff p e x y z` the arguments `x`, `y`, `z` may be cut by the idempotent `e`. -/
theorem divDiff_cut (p : MvPolynomial (Fin 2) k) {e x y z : A} (he : e * e = e)
    (hx : x * e = e * x) (hy : y * e = e * y) (hz : z * e = e * z) :
    divDiff p e (x * e) (y * e) (z * e) = divDiff p e x y z := by
  have hc : ∀ m : ℕ, x ^ m * e = e * x ^ m :=
    fun m => (Commute.pow_left (show Commute x e from hx) m).eq
  have hd : ∀ m : ℕ, z ^ m * e = e * z ^ m :=
    fun m => (Commute.pow_left (show Commute z e from hz) m).eq
  unfold divDiff
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_cut_pow he hx, ← hc, mul_assoc (x ^ j), mul_cut_pow he hz, mul_assoc (x ^ j), ← hd,
    mul_assoc (z ^ _), mul_cut_pow he hy, ← mul_assoc (z ^ _), hd, ← mul_assoc, ← mul_assoc, hc]

end Eval

variable (Q : I → I → MvPolynomial (Fin 2) k) {ν : Multiset I}

noncomputable instance Seq.fintype : Fintype (Seq ν) := Fintype.ofFinite _

/-- The sum `x_a = ∑_i x_{a,i}` of the dots on the `a`-th strand. -/
noncomputable def dotSum (a : Fin (Multiset.card ν)) : KLRAlgebra Q ν := ∑ i : Seq ν, dot Q a i

/-- The sum `τ_a = ∑_i τ_{a,i}` of the crossings of the strands `a`, `a + 1`. -/
noncomputable def crossSum (a : Fin (Multiset.card ν - 1)) : KLRAlgebra Q ν :=
  ∑ i : Seq ν, cross Q a i

theorem dot_mul_idem_of_ne (a : Fin (Multiset.card ν)) {i j : Seq ν} (h : i ≠ j) :
    dot Q a i * idem Q j = 0 := by
  rw [← dot_mul_idem Q a i, mul_assoc, idem_mul_idem_of_ne Q h, mul_zero]

theorem idem_mul_dot_of_ne (a : Fin (Multiset.card ν)) {i j : Seq ν} (h : j ≠ i) :
    idem Q j * dot Q a i = 0 := by
  rw [← idem_mul_dot Q a i, ← mul_assoc, idem_mul_idem_of_ne Q h, zero_mul]

theorem cross_mul_idem_of_ne (a : Fin (Multiset.card ν - 1)) {i j : Seq ν} (h : i ≠ j) :
    cross Q a i * idem Q j = 0 := by
  rw [← cross_mul_idem Q a i, mul_assoc, idem_mul_idem_of_ne Q h, mul_zero]

theorem idem_mul_cross_of_ne (a : Fin (Multiset.card ν - 1)) {i j : Seq ν} (h : j ≠ i.swap a) :
    idem Q j * cross Q a i = 0 := by
  rw [← idem_mul_cross Q a i, ← mul_assoc, idem_mul_idem_of_ne Q h, zero_mul]

@[simp]
theorem dotSum_mul_idem (a : Fin (Multiset.card ν)) (i : Seq ν) :
    dotSum Q a * idem Q i = dot Q a i := by
  classical
  rw [dotSum, Finset.sum_mul, Finset.sum_eq_single i]
  · exact dot_mul_idem Q a i
  · intro j _ hj; exact dot_mul_idem_of_ne Q a hj
  · intro h; exact absurd (Finset.mem_univ i) h

@[simp]
theorem idem_mul_dotSum (a : Fin (Multiset.card ν)) (i : Seq ν) :
    idem Q i * dotSum Q a = dot Q a i := by
  classical
  rw [dotSum, Finset.mul_sum, Finset.sum_eq_single i]
  · exact idem_mul_dot Q a i
  · intro j _ hj; exact idem_mul_dot_of_ne Q a hj.symm
  · intro h; exact absurd (Finset.mem_univ i) h

@[simp]
theorem crossSum_mul_idem (a : Fin (Multiset.card ν - 1)) (i : Seq ν) :
    crossSum Q a * idem Q i = cross Q a i := by
  classical
  rw [crossSum, Finset.sum_mul, Finset.sum_eq_single i]
  · exact cross_mul_idem Q a i
  · intro j _ hj; exact cross_mul_idem_of_ne Q a hj
  · intro h; exact absurd (Finset.mem_univ i) h

theorem idem_mul_crossSum (a : Fin (Multiset.card ν - 1)) (i : Seq ν) :
    idem Q i * crossSum Q a = cross Q a (i.swap a) := by
  classical
  rw [crossSum, Finset.mul_sum, Finset.sum_eq_single (i.swap a)]
  · have := idem_mul_cross Q a (i.swap a)
    rwa [Seq.swap_swap] at this
  · intro j _ hj
    refine idem_mul_cross_of_ne Q a fun h => hj ?_
    rw [h, Seq.swap_swap]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The idempotents commute with the dots: `x_a 1_i = 1_i x_a`. -/
theorem dotSum_mul_idem_comm (a : Fin (Multiset.card ν)) (i : Seq ν) :
    dotSum Q a * idem Q i = idem Q i * dotSum Q a := by
  rw [dotSum_mul_idem, idem_mul_dotSum]

/-- `τ_a 1_i = 1_{s_a i} τ_a`. -/
theorem crossSum_mul_idem_comm (a : Fin (Multiset.card ν - 1)) (i : Seq ν) :
    crossSum Q a * idem Q i = idem Q (i.swap a) * crossSum Q a := by
  rw [crossSum_mul_idem, idem_mul_crossSum, Seq.swap_swap]

/-- Two elements are equal if they agree after multiplication by every `1_i` on the right. -/
theorem eq_of_mul_idem {x y : KLRAlgebra Q ν} (h : ∀ i, x * idem Q i = y * idem Q i) : x = y := by
  rw [← mul_one x, ← mul_one y, ← sum_idem Q, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => h i

/-- The dots commute: `x_a x_b = x_b x_a`. -/
theorem dotSum_comm (a b : Fin (Multiset.card ν)) :
    dotSum Q a * dotSum Q b = dotSum Q b * dotSum Q a := by
  refine eq_of_mul_idem Q fun i => ?_
  rw [mul_assoc, mul_assoc, dotSum_mul_idem, dotSum_mul_idem, ← idem_mul_dot Q b i,
    ← idem_mul_dot Q a i, ← mul_assoc, ← mul_assoc, dotSum_mul_idem, dotSum_mul_idem,
    dot_mul_dot_comm]

/-- `τ_a τ_a 1_i = τ_{a, s_a i} τ_{a,i}`. -/
theorem crossSum_mul_crossSum_mul_idem (a b : Fin (Multiset.card ν - 1)) (i : Seq ν) :
    crossSum Q a * crossSum Q b * idem Q i = cross Q a (i.swap b) * cross Q b i := by
  rw [mul_assoc, crossSum_mul_idem, ← crossSum_mul_idem Q a (i.swap b), mul_assoc, idem_mul_cross]

theorem crossSum_mul_dotSum_mul_idem (a : Fin (Multiset.card ν - 1)) (b : Fin (Multiset.card ν))
    (i : Seq ν) : crossSum Q a * dotSum Q b * idem Q i = cross Q a i * dot Q b i := by
  rw [mul_assoc, dotSum_mul_idem, ← crossSum_mul_idem Q a i, mul_assoc, idem_mul_dot]

theorem dotSum_mul_crossSum_mul_idem (a : Fin (Multiset.card ν - 1)) (b : Fin (Multiset.card ν))
    (i : Seq ν) :
    dotSum Q b * crossSum Q a * idem Q i = dot Q b (i.swap a) * cross Q a i := by
  rw [mul_assoc, crossSum_mul_idem, ← dotSum_mul_idem Q b (i.swap a), mul_assoc, idem_mul_cross]

/-- `τ_a² 1_i = 0` when the strands `a`, `a + 1` of `i` have the same colour. -/
theorem crossSum_sq_mul_idem_of_eq {a : Fin (Multiset.card ν - 1)} {i : Seq ν}
    (h : i (lo a) = i (hi a)) : crossSum Q a * crossSum Q a * idem Q i = 0 := by
  rw [crossSum_mul_crossSum_mul_idem, cross_mul_cross_of_eq Q h]

/-- `τ_a² 1_i = Q_{i_a, i_{a+1}}(x_a, x_{a+1}) 1_i` when the strands `a`, `a + 1` of `i` have
different colours. -/
theorem crossSum_sq_mul_idem_of_ne {a : Fin (Multiset.card ν - 1)} {i : Seq ν}
    (h : i (lo a) ≠ i (hi a)) : crossSum Q a * crossSum Q a * idem Q i =
      evalTwo (Q (i (lo a)) (i (hi a))) (idem Q i) (dotSum Q (lo a)) (dotSum Q (hi a)) := by
  rw [crossSum_mul_crossSum_mul_idem, cross_mul_cross_of_ne Q h,
    ← evalTwo_cut _ (idem_mul_idem Q i) (dotSum_mul_idem_comm Q _ i) (dotSum_mul_idem_comm Q _ i),
    dotSum_mul_idem, dotSum_mul_idem]

/-- Distant crossings commute: `τ_a τ_b = τ_b τ_a` for `a + 1 < b`. -/
theorem crossSum_comm_far {a b : Fin (Multiset.card ν - 1)} (h : a.1 + 1 < b.1) :
    crossSum Q a * crossSum Q b = crossSum Q b * crossSum Q a := by
  refine eq_of_mul_idem Q fun i => ?_
  rw [crossSum_mul_crossSum_mul_idem, crossSum_mul_crossSum_mul_idem, cross_mul_cross_far Q i h]

/-- `τ_a x_b = x_b τ_a` for `b ≠ a, a + 1`. -/
theorem crossSum_mul_dotSum_far {a : Fin (Multiset.card ν - 1)} {b : Fin (Multiset.card ν)}
    (h1 : b ≠ lo a) (h2 : b ≠ hi a) : crossSum Q a * dotSum Q b = dotSum Q b * crossSum Q a := by
  refine eq_of_mul_idem Q fun i => ?_
  rw [crossSum_mul_dotSum_mul_idem, dotSum_mul_crossSum_mul_idem, cross_mul_dot_far Q i h1 h2]

theorem crossSum_mul_dotSum_lo_of_ne {a : Fin (Multiset.card ν - 1)} {i : Seq ν}
    (h : i (lo a) ≠ i (hi a)) : crossSum Q a * dotSum Q (lo a) * idem Q i =
      dotSum Q (hi a) * crossSum Q a * idem Q i := by
  rw [crossSum_mul_dotSum_mul_idem, dotSum_mul_crossSum_mul_idem, cross_mul_dot_lo_of_ne Q h]

theorem crossSum_mul_dotSum_hi_of_ne {a : Fin (Multiset.card ν - 1)} {i : Seq ν}
    (h : i (lo a) ≠ i (hi a)) : crossSum Q a * dotSum Q (hi a) * idem Q i =
      dotSum Q (lo a) * crossSum Q a * idem Q i := by
  rw [crossSum_mul_dotSum_mul_idem, dotSum_mul_crossSum_mul_idem, cross_mul_dot_hi_of_ne Q h]

/-- The nilHecke relation `(τ_a x_a - x_{a+1} τ_a) 1_i = 1_i` for strands of the same colour. -/
theorem crossSum_mul_dotSum_lo_of_eq {a : Fin (Multiset.card ν - 1)} {i : Seq ν}
    (h : i (lo a) = i (hi a)) : crossSum Q a * dotSum Q (lo a) * idem Q i =
      dotSum Q (hi a) * crossSum Q a * idem Q i + idem Q i := by
  rw [crossSum_mul_dotSum_mul_idem, dotSum_mul_crossSum_mul_idem, cross_mul_dot_lo_of_eq Q h,
    Seq.swap_eq_self h]

/-- The nilHecke relation `(x_a τ_a - τ_a x_{a+1}) 1_i = 1_i` for strands of the same colour. -/
theorem crossSum_mul_dotSum_hi_of_eq {a : Fin (Multiset.card ν - 1)} {i : Seq ν}
    (h : i (lo a) = i (hi a)) : crossSum Q a * dotSum Q (hi a) * idem Q i + idem Q i =
      dotSum Q (lo a) * crossSum Q a * idem Q i := by
  rw [crossSum_mul_dotSum_mul_idem, dotSum_mul_crossSum_mul_idem, cross_mul_dot_hi_of_eq Q h,
    Seq.swap_eq_self h]

theorem crossSum_mul_crossSum_mul_crossSum_mul_idem (a b c : Fin (Multiset.card ν - 1))
    (i : Seq ν) : crossSum Q a * crossSum Q b * crossSum Q c * idem Q i =
      cross Q a ((i.swap c).swap b) * cross Q b (i.swap c) * cross Q c i := by
  rw [mul_assoc, crossSum_mul_idem, ← crossSum_mul_crossSum_mul_idem, mul_assoc (crossSum Q a * _),
    idem_mul_cross]

/-- The braid relation `τ_a τ_{a+1} τ_a 1_i = τ_{a+1} τ_a τ_{a+1} 1_i` unless
`i_a = i_{a+2} ≠ i_{a+1}`. -/
theorem crossSum_braid {a b : Fin (Multiset.card ν - 1)} (i : Seq ν) (hab : b.1 = a.1 + 1)
    (h : ¬ (i (lo a) = i (hi b) ∧ i (lo a) ≠ i (hi a))) :
    crossSum Q a * crossSum Q b * crossSum Q a * idem Q i =
      crossSum Q b * crossSum Q a * crossSum Q b * idem Q i := by
  rw [crossSum_mul_crossSum_mul_crossSum_mul_idem, crossSum_mul_crossSum_mul_crossSum_mul_idem,
    braid Q i hab h]

/-- The braid relation for `i_a = i_{a+2} ≠ i_{a+1}`, with its correction term. -/
theorem crossSum_braid_of_eq {a b : Fin (Multiset.card ν - 1)} {i : Seq ν} (hab : b.1 = a.1 + 1)
    (h1 : i (lo a) = i (hi b)) (h2 : i (lo a) ≠ i (hi a)) :
    crossSum Q a * crossSum Q b * crossSum Q a * idem Q i =
      crossSum Q b * crossSum Q a * crossSum Q b * idem Q i +
        divDiff (Q (i (lo a)) (i (hi a))) (idem Q i) (dotSum Q (lo a)) (dotSum Q (hi a))
          (dotSum Q (hi b)) := by
  rw [crossSum_mul_crossSum_mul_crossSum_mul_idem, crossSum_mul_crossSum_mul_crossSum_mul_idem,
    braid_of_eq Q hab h1 h2,
    ← divDiff_cut _ (idem_mul_idem Q i) (dotSum_mul_idem_comm Q _ i) (dotSum_mul_idem_comm Q _ i)
      (dotSum_mul_idem_comm Q _ i),
    dotSum_mul_idem, dotSum_mul_idem, dotSum_mul_idem]

end KLRAlgebra

end PartGlobal

section PartLift

/-!
## Homomorphisms out of Khovanov–Lauda–Rouquier algebras from Rouquier's generators

A family of orthogonal idempotents `E i`, elements `X a` and `T a` of an algebra that satisfies
the relations of `x_a`, `τ_a` cut by the `E i` gives the images `E i`, `X a * E i`, `T a * E i`
of the generators of `KLRAlgebra Q ν` (`KLRAlgebra.genMap_rel`). If the `E i` add up to an
idempotent `ε` rather than to `1`, the homomorphism is not unital (`KLRAlgebra.liftCut`).
-/

universe u v w

open Finset

namespace KLRAlgebra

section NonUnital

variable {k : Type*} [CommSemiring k] {A : Type*} [Semiring A] [Algebra k A]
  {B : Type*} [NonUnitalNonAssocSemiring B] [Module k B] (r : A → A → Prop)

theorem quotLift_aux (f : A →ₙₐ[k] B) (h : ∀ ⦃x y⦄, r x y → f x = f y) ⦃a b : A⦄
    (hab : RingQuot.Rel r a b) : f a = f b := by
  induction hab with
  | of hxy => exact h hxy
  | add_left _ ih => rw [map_add, map_add, ih]
  | mul_left _ ih => rw [map_mul, map_mul, ih]
  | mul_right _ ih => rw [map_mul, map_mul, ih]

/-- A non-unital algebra homomorphism out of `A` that identifies related elements, as a map on
`RingQuot r`. -/
def quotLiftFun (f : A →ₙₐ[k] B) (h : ∀ ⦃x y⦄, r x y → f x = f y) (x : RingQuot r) : B :=
  Quot.lift f (fun _ _ hab => quotLift_aux r f h hab) x.toQuot

theorem quotLiftFun_mk (f : A →ₙₐ[k] B) (h : ∀ ⦃x y⦄, r x y → f x = f y) (a : A) :
    quotLiftFun r f h (RingQuot.mkAlgHom k r a) = f a := by
  have : RingQuot.mkAlgHom k r a = RingQuot.mkRingHom r a := by
    rw [← RingQuot.mkAlgHom_coe k r]; rfl
  rw [this, RingQuot.mkRingHom_def]
  rfl

/-- A non-unital algebra homomorphism out of `A` that identifies related elements descends to
`RingQuot r`. -/
def quotLift (f : A →ₙₐ[k] B) (h : ∀ ⦃x y⦄, r x y → f x = f y) : RingQuot r →ₙₐ[k] B where
  toFun := quotLiftFun r f h
  map_smul' c x := by
    obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective k r x
    rw [← map_smul, quotLiftFun_mk, quotLiftFun_mk, map_smul]
    rfl
  map_zero' := by
    rw [← map_zero (RingQuot.mkAlgHom k r), quotLiftFun_mk, map_zero]
  map_add' x y := by
    obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective k r x
    obtain ⟨b, rfl⟩ := RingQuot.mkAlgHom_surjective k r y
    rw [← map_add, quotLiftFun_mk, quotLiftFun_mk, quotLiftFun_mk, map_add]
  map_mul' x y := by
    obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective k r x
    obtain ⟨b, rfl⟩ := RingQuot.mkAlgHom_surjective k r y
    rw [← map_mul, quotLiftFun_mk, quotLiftFun_mk, quotLiftFun_mk, map_mul]

@[simp]
theorem quotLift_mk (f : A →ₙₐ[k] B) (h : ∀ ⦃x y⦄, r x y → f x = f y) (a : A) :
    quotLift r f h (RingQuot.mkAlgHom k r a) = f a :=
  quotLiftFun_mk r f h a

end NonUnital

section Cut

variable {k : Type*} [CommSemiring k] {X : Type*} {B : Type*} [Semiring B] [Algebra k B]

theorem freeLift_comm (g : X → B) (ε : B) (hg : ∀ y, g y * ε = ε * g y) (p : FreeAlgebra k X) :
    FreeAlgebra.lift k g p * ε = ε * FreeAlgebra.lift k g p := by
  induction p using FreeAlgebra.induction with
  | grade0 c => rw [AlgHom.commutes]; exact (Algebra.commutes c ε)
  | grade1 y => rw [FreeAlgebra.lift_ι_apply]; exact hg y
  | mul p q hp hq => rw [map_mul, mul_assoc, hq, ← mul_assoc, hp, mul_assoc]
  | add p q hp hq => rw [map_add, add_mul, mul_add, hp, hq]

/-- The map `p ↦ F(p) ε` on a free algebra, for the homomorphism `F` given on the generators by
`g` and an idempotent `ε` that commutes with the values of `g`: a non-unital homomorphism. -/
def freeCut (g : X → B) (ε : B) (hε : ε * ε = ε) (hg : ∀ y, g y * ε = ε * g y) :
    FreeAlgebra k X →ₙₐ[k] B where
  toFun p := FreeAlgebra.lift k g p * ε
  map_smul' c p := by simp
  map_zero' := by simp
  map_add' p q := by simp [add_mul]
  map_mul' p q := by
    rw [map_mul, mul_assoc (FreeAlgebra.lift k g p) ε, ← mul_assoc ε, ← freeLift_comm g ε hg q,
      mul_assoc (FreeAlgebra.lift k g q), hε, mul_assoc]

@[simp]
theorem freeCut_apply (g : X → B) (ε : B) (hε : ε * ε = ε) (hg : ∀ y, g y * ε = ε * g y)
    (p : FreeAlgebra k X) : freeCut g ε hε hg p = FreeAlgebra.lift k g p * ε := rfl

end Cut

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  {ν : Multiset I} {A : Type w} [Semiring A] [Algebra k A]

/-- The non-unital homomorphism `KLRAlgebra Q ν →ₙₐ[k] A` that sends the class of a word `p` in
the generators to `F(p) ε`, where `F` is given on the generators by `g` and `ε` is an idempotent
commuting with the values of `g`; the defining relations have to hold after multiplication
by `ε`. -/
noncomputable def liftCut (g : Gen ν → A) (ε : A) (hε : ε * ε = ε) (hg : ∀ y, g y * ε = ε * g y)
    (h : ∀ ⦃p q : FreeAlgebra k (Gen ν)⦄, Rel Q ν p q →
      FreeAlgebra.lift k g p * ε = FreeAlgebra.lift k g q * ε) : KLRAlgebra Q ν →ₙₐ[k] A :=
  quotLift (Rel Q ν) (freeCut g ε hε hg) h

@[simp]
theorem liftCut_mk (g : Gen ν → A) (ε : A) (hε hg h) (p : FreeAlgebra k (Gen ν)) :
    liftCut Q g ε hε hg h (mk Q p) = FreeAlgebra.lift k g p * ε :=
  quotLift_mk (Rel Q ν) (freeCut g ε hε hg) h p

theorem liftCut_idem (g : Gen ν → A) (ε : A) (hε hg h) (i : Seq ν) :
    liftCut Q g ε hε hg h (idem Q i) = g (Sum.inl i) * ε := by
  simp [idem, idemF]

theorem liftCut_dot (g : Gen ν → A) (ε : A) (hε hg h) (a : Fin (Multiset.card ν)) (i : Seq ν) :
    liftCut Q g ε hε hg h (dot Q a i) = g (Sum.inr (Sum.inl (a, i))) * ε := by
  simp [dot, dotF]

theorem liftCut_cross (g : Gen ν → A) (ε : A) (hε hg h) (a : Fin (Multiset.card ν - 1))
    (i : Seq ν) : liftCut Q g ε hε hg h (cross Q a i) = g (Sum.inr (Sum.inr (a, i))) * ε := by
  simp [cross, crossF]

theorem liftCut_one (g : Gen ν → A) (ε : A) (hε hg h) :
    liftCut Q g ε hε hg h 1 = ε := by
  rw [← map_one (mk Q), liftCut_mk, map_one, one_mul]

/-- The images `E i`, `X a * E i`, `T a * E i` of the generators `1_i`, `x_{a,i}`, `τ_{a,i}`
for a family of idempotents `E` and elements `X a`, `T a` of an algebra. -/
def genMap (E : Seq ν → A) (X : Fin (Multiset.card ν) → A) (T : Fin (Multiset.card ν - 1) → A) :
    Gen ν → A
  | Sum.inl i => E i
  | Sum.inr (Sum.inl (a, i)) => X a * E i
  | Sum.inr (Sum.inr (a, i)) => T a * E i

theorem sum_mul_sum_of_orthogonal (E : Seq ν → A) (hE : ∀ i, E i * E i = E i)
    (hE' : ∀ i j, i ≠ j → E i * E j = 0) : (∑ i, E i) * ∑ i, E i = ∑ i, E i := by
  classical
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single i (fun j _ hj => hE' i j hj.symm)
    (fun h => absurd (Finset.mem_univ i) h), hE]

/-- Orthogonal idempotents `E i` and elements `X a`, `T a` of an algebra that satisfy the
relations of the sums `x_a`, `τ_a` of generators, cut by the `E i`, give images
`E i`, `X a * E i`, `T a * E i` of the generators which satisfy the defining relations of
`KLRAlgebra Q ν` after multiplication by `ε = ∑ E i`. -/
theorem genMap_rel (E : Seq ν → A) (X : Fin (Multiset.card ν) → A)
    (T : Fin (Multiset.card ν - 1) → A) (ε : A)
    (hE : ∀ i, E i * E i = E i) (hE' : ∀ i j, i ≠ j → E i * E j = 0) (hε : ∑ i, E i = ε)
    (hX : ∀ a i, X a * E i = E i * X a) (hT : ∀ a i, T a * E i = E (i.swap a) * T a)
    (hXX : ∀ a b i, X a * X b * E i = X b * X a * E i)
    (hTT0 : ∀ a i, i (lo a) = i (hi a) → T a * T a * E i = 0)
    (hTTQ : ∀ a i, i (lo a) ≠ i (hi a) →
      T a * T a * E i = evalTwo (Q (i (lo a)) (i (hi a))) (E i) (X (lo a)) (X (hi a)))
    (hTTf : ∀ a b i, a.1 + 1 < b.1 → T a * T b * E i = T b * T a * E i)
    (hTXf : ∀ a b i, b ≠ lo a → b ≠ hi a → T a * X b * E i = X b * T a * E i)
    (hTXlo : ∀ a i, i (lo a) ≠ i (hi a) → T a * X (lo a) * E i = X (hi a) * T a * E i)
    (hTXhi : ∀ a i, i (lo a) ≠ i (hi a) → T a * X (hi a) * E i = X (lo a) * T a * E i)
    (hNlo : ∀ a i, i (lo a) = i (hi a) → T a * X (lo a) * E i = X (hi a) * T a * E i + E i)
    (hNhi : ∀ a i, i (lo a) = i (hi a) → T a * X (hi a) * E i + E i = X (lo a) * T a * E i)
    (hB : ∀ a b i, b.1 = a.1 + 1 → ¬ (i (lo a) = i (hi b) ∧ i (lo a) ≠ i (hi a)) →
      T a * T b * T a * E i = T b * T a * T b * E i)
    (hBQ : ∀ a b i, b.1 = a.1 + 1 → i (lo a) = i (hi b) → i (lo a) ≠ i (hi a) →
      T a * T b * T a * E i = T b * T a * T b * E i +
        divDiff (Q (i (lo a)) (i (hi a))) (E i) (X (lo a)) (X (hi a)) (X (hi b)))
    ⦃p q : FreeAlgebra k (Gen ν)⦄ (h : Rel Q ν p q) :
    FreeAlgebra.lift k (genMap E X T) p * ε = FreeAlgebra.lift k (genMap E X T) q * ε := by
  have Fi : ∀ i, FreeAlgebra.lift k (genMap E X T) (idemF i) = E i :=
    fun i => by simp [idemF, genMap]
  have Fd : ∀ a i, FreeAlgebra.lift k (genMap E X T) (dotF a i) = X a * E i :=
    fun a i => by simp [dotF, genMap]
  have Fc : ∀ a i, FreeAlgebra.lift k (genMap E X T) (crossF a i) = T a * E i :=
    fun a i => by simp [crossF, genMap]
  have cT : ∀ (y : A) b i, y * E (i.swap b) * (T b * E i) = y * T b * E i := fun y b i => by
    rw [mul_assoc y, ← mul_assoc (E _), ← hT, mul_assoc (T b), hE, mul_assoc]
  have cX : ∀ (y : A) b i, y * E i * (X b * E i) = y * X b * E i := fun y b i => by
    rw [mul_assoc y, ← mul_assoc (E _), ← hX, mul_assoc (X b), hE, mul_assoc]
  rcases h with ⟨i, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, i, rfl, rfl⟩ |
    ⟨a, i, rfl, rfl⟩ | ⟨a, b, i, rfl, rfl⟩ | ⟨a, i, h, rfl, rfl⟩ | ⟨a, i, h, rfl, rfl⟩ |
    ⟨a, b, i, h, rfl, rfl⟩ | ⟨a, b, i, h1, h2, rfl, rfl⟩ | ⟨a, i, h, rfl, rfl⟩ |
    ⟨a, i, h, rfl, rfl⟩ | ⟨a, i, h, rfl, rfl⟩ | ⟨a, i, h, rfl, rfl⟩ |
    ⟨a, b, i, hab, h, rfl, rfl⟩ | ⟨a, b, i, hab, h1, h2, rfl, rfl⟩
  · simp only [map_mul, Fi]
    rw [hE]
  · simp only [map_mul, map_zero, Fi]
    rw [hE' i j hij]
  · have h1 : FreeAlgebra.lift k (genMap E X T) (∑ᶠ i : Seq ν, idemF i) = ε := by
      rw [finsum_eq_sum_of_fintype, map_sum]
      simp only [Fi]
      exact hε
    rw [h1, map_one, one_mul, ← hε, sum_mul_sum_of_orthogonal E hE hE']
  · refine congrArg (· * ε) ?_
    simp only [map_mul, Fi, Fd]
    rw [← mul_assoc, ← hX, mul_assoc (X a), hE, mul_assoc, hE]
  · refine congrArg (· * ε) ?_
    simp only [map_mul, Fi, Fc]
    rw [← mul_assoc, ← hT, mul_assoc (T a), hE, mul_assoc, hE]
  · simp only [map_mul, Fd]
    rw [cX, cX, hXX]
  · simp only [map_mul, map_zero, Fc]
    rw [cT, hTT0 a i h]
  · simp only [map_mul, map_evalTwo, Fc, Fd, Fi]
    rw [cT, hTTQ a i h, evalTwo_cut _ (hE i) (hX _ i) (hX _ i)]
  · simp only [map_mul, Fc]
    rw [cT, cT, hTTf a b i h]
  · simp only [map_mul, Fc, Fd]
    rw [cX, cT, hTXf a b i h1 h2]
  · simp only [map_mul, Fc, Fd]
    rw [cX, cT, hTXlo a i h]
  · simp only [map_mul, Fc, Fd]
    rw [cX, cT, hTXhi a i h]
  · have hs := cT (X (hi a)) a i
    rw [Seq.swap_eq_self h] at hs
    simp only [map_mul, map_add, Fc, Fd, Fi]
    rw [cX, hs, hNlo a i h]
  · have hs := cT (X (lo a)) a i
    rw [Seq.swap_eq_self h] at hs
    simp only [map_mul, map_add, Fc, Fd, Fi]
    rw [cX, hs, hNhi a i h]
  · simp only [map_mul, Fc]
    rw [cT, cT, cT, cT, hB a b i hab h]
  · simp only [map_mul, map_add, map_divDiff, Fc, Fd, Fi]
    rw [cT, cT, cT, cT, hBQ a b i hab h1 h2, divDiff_cut _ (hE i) (hX _ i) (hX _ i) (hX _ i)]

/-- Two non-unital homomorphisms out of `KLRAlgebra Q ν` that agree on the generators are
equal. -/
theorem nonUnitalAlgHom_ext {B : Type*} [NonUnitalNonAssocSemiring B] [Module k B]
    {f g : KLRAlgebra Q ν →ₙₐ[k] B} (h1 : ∀ i, f (idem Q i) = g (idem Q i))
    (h2 : ∀ a i, f (dot Q a i) = g (dot Q a i)) (h3 : ∀ a i, f (cross Q a i) = g (cross Q a i)) :
    f = g := by
  refine NonUnitalAlgHom.ext fun x => ?_
  obtain ⟨p, rfl⟩ := mk_surjective Q x
  induction p using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, map_smul, ← sum_idem Q,
      map_sum, map_sum]
    simp only [h1]
  | grade1 y =>
    rcases y with i | ⟨a, i⟩ | ⟨a, i⟩
    · exact h1 i
    · exact h2 a i
    · exact h3 a i
  | mul p q hp hq => rw [map_mul, map_mul, map_mul, hp, hq]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]

theorem genMap_comm (E : Seq ν → A) (X : Fin (Multiset.card ν) → A)
    (T : Fin (Multiset.card ν - 1) → A) (ε : A)
    (hE : ∀ i, E i * E i = E i) (hE' : ∀ i j, i ≠ j → E i * E j = 0) (hε : ∑ i, E i = ε)
    (hX : ∀ a i, X a * E i = E i * X a) (hT : ∀ a i, T a * E i = E (i.swap a) * T a)
    (y : Gen ν) : genMap E X T y * ε = ε * genMap E X T y := by
  classical
  have h1 : ∀ i, E i * ε = E i := fun i => by
    rw [← hε, Finset.mul_sum, Finset.sum_eq_single i (fun j _ hj => hE' i j hj.symm)
      (fun h => absurd (Finset.mem_univ i) h), hE]
  have h2 : ∀ i, ε * E i = E i := fun i => by
    rw [← hε, Finset.sum_mul, Finset.sum_eq_single i (fun j _ hj => hE' j i hj)
      (fun h => absurd (Finset.mem_univ i) h), hE]
  rcases y with i | ⟨a, i⟩ | ⟨a, i⟩
  · simp only [genMap]; rw [h1, h2]
  · simp only [genMap]; rw [mul_assoc, h1, hX, ← mul_assoc, h2]
  · simp only [genMap]; rw [mul_assoc, h1, hT, ← mul_assoc, h2]

theorem genMap_mul_sum (E : Seq ν → A) (X : Fin (Multiset.card ν) → A)
    (T : Fin (Multiset.card ν - 1) → A) (hE : ∀ i, E i * E i = E i)
    (hE' : ∀ i j, i ≠ j → E i * E j = 0) (y : Gen ν) :
    genMap E X T y * ∑ i, E i = genMap E X T y := by
  classical
  have h1 : ∀ i, E i * ∑ i, E i = E i := fun i => by
    rw [Finset.mul_sum, Finset.sum_eq_single i (fun j _ hj => hE' i j hj.symm)
      (fun h => absurd (Finset.mem_univ i) h), hE]
  rcases y with i | ⟨a, i⟩ | ⟨a, i⟩
  · simp only [genMap]; rw [h1]
  · simp only [genMap]; rw [mul_assoc, h1]
  · simp only [genMap]; rw [mul_assoc, h1]

end KLRAlgebra

end PartLift

section PartSubDiagram

/-!
## Diagrams with additional vertical strands

Let `s i j` be a family of sequences of content `μ`, indexed by the sequences `i` of content `ν`
and a finite set of parameters `j`, in which the entries of `i` occupy the positions `φ a`
(a block of consecutive positions). Then the sums `∑_j 1_{s i j}`, the dots `x_{φ a}` and the
crossings `τ_{ψ a}` of `R(μ)` satisfy the defining relations of `R(ν)`, up to the fact that the
idempotents add up to `∑_{i,j} 1_{s i j}` (`KLRAlgebra.subDiagram_rel`).
-/

universe u v w

open Finset

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

section SubDiagram

variable {ν μ : Multiset I} {J : Type w} [Fintype J]
  (s : Seq ν → J → Seq μ) (φ : Fin (Multiset.card ν) → Fin (Multiset.card μ))
  (ψ : Fin (Multiset.card ν - 1) → Fin (Multiset.card μ - 1))

theorem sum_idem_mul_idem_self (hs : ∀ i j i' j', s i j = s i' j' → i = i' ∧ j = j')
    (i : Seq ν) (j : J) : (∑ j', idem Q (s i j')) * idem Q (s i j) = idem Q (s i j) := by
  classical
  rw [Finset.sum_mul, Finset.sum_eq_single j]
  · exact idem_mul_idem Q _
  · intro j' _ hj'
    exact idem_mul_idem_of_ne Q fun h => hj' (hs _ _ _ _ h).2
  · intro h; exact absurd (Finset.mem_univ j) h

theorem sum_idem_mul_idem_ne (hs : ∀ i j i' j', s i j = s i' j' → i = i' ∧ j = j')
    {i i' : Seq ν} (h : i' ≠ i) (j : J) : (∑ j', idem Q (s i' j')) * idem Q (s i j) = 0 := by
  rw [Finset.sum_mul]
  exact Finset.sum_eq_zero fun j' _ => idem_mul_idem_of_ne Q fun h' => h (hs _ _ _ _ h').1

/-- The images of the generators of `R(ν)` in `R(μ)` for a family `s` of sequences containing
the sequences of content `ν` at the positions `φ`, `ψ`. -/
noncomputable def subGen : Gen ν → KLRAlgebra Q μ :=
  genMap (fun i => ∑ j, idem Q (s i j)) (fun a => dotSum Q (φ a)) (fun a => crossSum Q (ψ a))

variable (hs : ∀ i j i' j', s i j = s i' j' → i = i' ∧ j = j') (hφ : Function.Injective φ)
  (hlo : ∀ a, lo (ψ a) = φ (lo a)) (hhi : ∀ a, hi (ψ a) = φ (hi a))
  (hψ : ∀ a b : Fin (Multiset.card ν - 1), (ψ b).1 + a.1 = (ψ a).1 + b.1)
  (hsφ : ∀ i j a, s i j (φ a) = i a) (hsψ : ∀ i j a, (s i j).swap (ψ a) = s (i.swap a) j)

include hs in
theorem subDiagram_idem (i : Seq ν) :
    (∑ j, idem Q (s i j)) * ∑ j, idem Q (s i j) = ∑ j, idem Q (s i j) := by
  conv_lhs => rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => sum_idem_mul_idem_self Q s hs i j

include hs in
theorem subDiagram_orthogonal (i i' : Seq ν) (h : i ≠ i') :
    (∑ j, idem Q (s i j)) * ∑ j, idem Q (s i' j) = 0 := by
  rw [Finset.mul_sum]
  exact Finset.sum_eq_zero fun j _ => sum_idem_mul_idem_ne Q s hs h j

theorem subDiagram_dot_comm (a : Fin (Multiset.card ν)) (i : Seq ν) :
    dotSum Q (φ a) * ∑ j, idem Q (s i j) = (∑ j, idem Q (s i j)) * dotSum Q (φ a) := by
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => dotSum_mul_idem_comm Q _ _

include hsψ in
theorem subDiagram_cross_comm (a : Fin (Multiset.card ν - 1)) (i : Seq ν) :
    crossSum Q (ψ a) * ∑ j, idem Q (s i j) = (∑ j, idem Q (s (i.swap a) j)) * crossSum Q (ψ a) := by
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [crossSum_mul_idem_comm, hsψ]

include hs hφ hlo hhi hψ hsφ hsψ in
/-- The defining relations of `R(ν)` hold for the images `subGen` of its generators in `R(μ)`,
after multiplication by the sum of the idempotents `1_{s i j}`. -/
theorem subDiagram_rel ⦃p q : FreeAlgebra k (Gen ν)⦄ (h : Rel Q ν p q) :
    FreeAlgebra.lift k (subGen Q s φ ψ) p * (∑ i, ∑ j, idem Q (s i j)) =
      FreeAlgebra.lift k (subGen Q s φ ψ) q * (∑ i, ∑ j, idem Q (s i j)) := by
  have col : ∀ (i : Seq ν) (j : J) (a : Fin (Multiset.card ν - 1)),
      s i j (lo (ψ a)) = i (lo a) ∧ s i j (hi (ψ a)) = i (hi a) := fun i j a => by
    rw [hlo, hhi, hsφ, hsφ]; exact ⟨rfl, rfl⟩
  refine genMap_rel Q _ _ _ _ (subDiagram_idem Q s hs) (subDiagram_orthogonal Q s hs) rfl
    (subDiagram_dot_comm Q s φ) (subDiagram_cross_comm Q s ψ hsψ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    h
  · intro a b i
    rw [dotSum_comm]
  · intro a i h
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun j _ => crossSum_sq_mul_idem_of_eq Q ?_
    rw [(col i j a).1, (col i j a).2]; exact h
  · intro a i h
    rw [Finset.mul_sum, evalTwo_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := crossSum_sq_mul_idem_of_ne Q (a := ψ a) (i := s i j)
      (by rw [(col i j a).1, (col i j a).2]; exact h)
    rw [(col i j a).1, (col i j a).2, hlo, hhi] at this
    exact this
  · intro a b i h
    rw [crossSum_comm_far Q (by have := hψ a b; omega)]
  · intro a b i h1 h2
    rw [crossSum_mul_dotSum_far Q (by rw [hlo]; exact fun h => h1 (hφ h))
      (by rw [hhi]; exact fun h => h2 (hφ h))]
  · intro a i h
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := crossSum_mul_dotSum_lo_of_ne Q (a := ψ a) (i := s i j)
      (by rw [(col i j a).1, (col i j a).2]; exact h)
    rw [hlo, hhi] at this
    exact this
  · intro a i h
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := crossSum_mul_dotSum_hi_of_ne Q (a := ψ a) (i := s i j)
      (by rw [(col i j a).1, (col i j a).2]; exact h)
    rw [hlo, hhi] at this
    exact this
  · intro a i h
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := crossSum_mul_dotSum_lo_of_eq Q (a := ψ a) (i := s i j)
      (by rw [(col i j a).1, (col i j a).2]; exact h)
    rw [hlo, hhi] at this
    exact this
  · intro a i h
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := crossSum_mul_dotSum_hi_of_eq Q (a := ψ a) (i := s i j)
      (by rw [(col i j a).1, (col i j a).2]; exact h)
    rw [hlo, hhi] at this
    exact this
  · intro a b i hab h
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine crossSum_braid Q (s i j) (by have := hψ a b; omega) ?_
    rw [(col i j a).1, (col i j a).2, (col i j b).2]; exact h
  · intro a b i hab h1 h2
    rw [Finset.mul_sum, Finset.mul_sum, divDiff_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := crossSum_braid_of_eq Q (a := ψ a) (b := ψ b) (i := s i j)
      (by have := hψ a b; omega) (by rw [(col i j a).1, (col i j b).2]; exact h1)
      (by rw [(col i j a).1, (col i j a).2]; exact h2)
    rw [(col i j a).1, (col i j a).2, hlo, hhi, hhi] at this
    exact this

include hs hsψ in
theorem subDiagram_comm (y : Gen ν) :
    subGen Q s φ ψ y * (∑ i, ∑ j, idem Q (s i j)) =
      (∑ i, ∑ j, idem Q (s i j)) * subGen Q s φ ψ y :=
  genMap_comm _ _ _ _ (subDiagram_idem Q s hs) (subDiagram_orthogonal Q s hs) rfl
    (subDiagram_dot_comm Q s φ) (subDiagram_cross_comm Q s ψ hsψ) y

include hs in
theorem subGen_mul_sum (y : Gen ν) :
    subGen Q s φ ψ y * (∑ i, ∑ j, idem Q (s i j)) = subGen Q s φ ψ y :=
  genMap_mul_sum _ _ _ (subDiagram_idem Q s hs) (subDiagram_orthogonal Q s hs) y

end SubDiagram

end KLRAlgebra

end PartSubDiagram

section PartGrading

/-!
## The grading of Khovanov–Lauda–Rouquier algebras

For a homogeneous matrix `Q` (`KLRAlgebra.IsHomogeneous c Q`) the submodules
`KLRAlgebra.grading c Q ν d` make `KLRAlgebra Q ν` a `ℤ`-graded algebra
(`KLRAlgebra.gradedAlgebra`). The decomposition map is obtained from the universal property:
each generator is sent to itself placed in its degree, and the defining relations are checked
to be homogeneous.
-/

universe u v

open Finset DirectSum

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (ν : Multiset I)

/-- The image of a generator in `KLRAlgebra Q ν`. -/
noncomputable def gen (g : Gen ν) : KLRAlgebra Q ν := mk Q (FreeAlgebra.ι k g)

theorem mem_grading_of_list (l : List (Gen ν)) :
    (l.map (gen Q ν)).prod ∈ grading c Q ν (l.map (genDegree c)).sum :=
  Submodule.subset_span ⟨l, rfl, rfl⟩

theorem mem_grading_gen (g : Gen ν) : gen Q ν g ∈ grading c Q ν (genDegree c g) := by
  simpa using mem_grading_of_list c Q ν [g]

theorem one_mem_grading : (1 : KLRAlgebra Q ν) ∈ grading c Q ν 0 := by
  simpa using mem_grading_of_list c Q ν []

theorem mul_mem_grading {d e : ℤ} {x y : KLRAlgebra Q ν} (hx : x ∈ grading c Q ν d)
    (hy : y ∈ grading c Q ν e) : x * y ∈ grading c Q ν (d + e) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [grading, grading, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨l, hl, rfl⟩, _, ⟨l', hl', rfl⟩, rfl⟩
  exact ⟨l ++ l', by simp [hl, hl'], by simp⟩

instance gradedMonoid : SetLike.GradedMonoid (grading c Q ν) where
  one_mem := one_mem_grading c Q ν
  mul_mem _ _ _ _ hx hy := mul_mem_grading c Q ν hx hy

theorem idem_mem_grading (i : Seq ν) : idem Q i ∈ grading c Q ν 0 :=
  mem_grading_gen c Q ν (Sum.inl i)

theorem dot_mem_grading (a : Fin (Multiset.card ν)) (i : Seq ν) :
    dot Q a i ∈ grading c Q ν (c (i a) (i a)) :=
  mem_grading_gen c Q ν (Sum.inr (Sum.inl (a, i)))

theorem cross_mem_grading (a : Fin (Multiset.card ν - 1)) (i : Seq ν) :
    cross Q a i ∈ grading c Q ν (-c (i (lo a)) (i (hi a))) :=
  mem_grading_gen c Q ν (Sum.inr (Sum.inr (a, i)))

open Classical in
/-- `homPart d x` is `x` placed in degree `d` of the direct sum of the graded pieces, when `x`
is homogeneous of degree `d` (and `0` otherwise). -/
noncomputable def homPart (d : ℤ) (x : KLRAlgebra Q ν) : ⨁ n, grading c Q ν n :=
  if h : x ∈ grading c Q ν d then DirectSum.of (fun n => grading c Q ν n) d ⟨x, h⟩ else 0

variable {c Q ν}

theorem homPart_of_mem {d : ℤ} {x : KLRAlgebra Q ν} (h : x ∈ grading c Q ν d) :
    homPart c Q ν d x = DirectSum.of (fun n => grading c Q ν n) d ⟨x, h⟩ := dif_pos h

theorem homPart_zero (d : ℤ) : homPart c Q ν d 0 = 0 := by
  rw [homPart_of_mem (Submodule.zero_mem _)]
  exact (DirectSum.of (fun n => grading c Q ν n) d).map_zero

theorem homPart_one : homPart c Q ν 0 1 = 1 := by
  rw [homPart_of_mem (one_mem_grading c Q ν)]
  rfl

theorem homPart_add {d : ℤ} {x y : KLRAlgebra Q ν} (hx : x ∈ grading c Q ν d)
    (hy : y ∈ grading c Q ν d) :
    homPart c Q ν d (x + y) = homPart c Q ν d x + homPart c Q ν d y := by
  rw [homPart_of_mem hx, homPart_of_mem hy, homPart_of_mem (Submodule.add_mem _ hx hy),
    ← map_add]
  rfl

theorem homPart_smul {d : ℤ} (r : k) {x : KLRAlgebra Q ν} (hx : x ∈ grading c Q ν d) :
    homPart c Q ν d (r • x) = r • homPart c Q ν d x := by
  rw [homPart_of_mem hx, homPart_of_mem (Submodule.smul_mem _ r hx), ← DirectSum.of_smul]
  rfl

theorem homPart_mul {d e : ℤ} {x y : KLRAlgebra Q ν} (hx : x ∈ grading c Q ν d)
    (hy : y ∈ grading c Q ν e) :
    homPart c Q ν (d + e) (x * y) = homPart c Q ν d x * homPart c Q ν e y := by
  rw [homPart_of_mem hx, homPart_of_mem hy, homPart_of_mem (mul_mem_grading c Q ν hx hy),
    DirectSum.of_mul_of]
  rfl

theorem coe_homPart {d : ℤ} {x : KLRAlgebra Q ν} (hx : x ∈ grading c Q ν d) :
    DirectSum.coeAlgHom (grading c Q ν) (homPart c Q ν d x) = x := by
  rw [homPart_of_mem hx]
  simp

variable (c Q ν)

/-- The image of a generator in the direct sum of the graded pieces. -/
noncomputable def genHom (g : Gen ν) : ⨁ n, grading c Q ν n :=
  homPart c Q ν (genDegree c g) (gen Q ν g)

/-- `IsHom c Q d p`: the element `p` of the free algebra is homogeneous of degree `d`, in the
sense that its image in `KLRAlgebra Q ν` lies in degree `d` and the lift of `genHom` sends `p`
to that image placed in degree `d`. -/
def IsHom (d : ℤ) (p : FreeAlgebra k (Gen ν)) : Prop :=
  mk Q p ∈ grading c Q ν d ∧
    FreeAlgebra.lift k (genHom c Q ν) p = homPart c Q ν d (mk Q p)

variable {c Q ν}

theorem isHom_ι (g : Gen ν) : IsHom c Q ν (genDegree c g) (FreeAlgebra.ι k g) :=
  ⟨mem_grading_gen c Q ν g, by rw [FreeAlgebra.lift_ι_apply]; rfl⟩

theorem isHom_one : IsHom c Q ν 0 1 :=
  ⟨by rw [map_one]; exact one_mem_grading c Q ν, by rw [map_one, map_one, homPart_one]⟩

theorem isHom_zero (d : ℤ) : IsHom c Q ν d 0 :=
  ⟨by rw [map_zero]; exact Submodule.zero_mem _, by rw [map_zero, map_zero, homPart_zero]⟩

theorem IsHom.mul {d e : ℤ} {p q : FreeAlgebra k (Gen ν)} (hp : IsHom c Q ν d p)
    (hq : IsHom c Q ν e q) : IsHom c Q ν (d + e) (p * q) :=
  ⟨by rw [map_mul]; exact mul_mem_grading c Q ν hp.1 hq.1,
    by rw [map_mul, map_mul, hp.2, hq.2, homPart_mul hp.1 hq.1]⟩

theorem IsHom.add {d : ℤ} {p q : FreeAlgebra k (Gen ν)} (hp : IsHom c Q ν d p)
    (hq : IsHom c Q ν d q) : IsHom c Q ν d (p + q) :=
  ⟨by rw [map_add]; exact Submodule.add_mem _ hp.1 hq.1,
    by rw [map_add, map_add, hp.2, hq.2, homPart_add hp.1 hq.1]⟩

theorem IsHom.smul {d : ℤ} (r : k) {p : FreeAlgebra k (Gen ν)} (hp : IsHom c Q ν d p) :
    IsHom c Q ν d (r • p) :=
  ⟨by rw [map_smul]; exact Submodule.smul_mem _ r hp.1,
    by rw [map_smul, map_smul, hp.2, homPart_smul r hp.1]⟩

theorem IsHom.congr {d e : ℤ} {p : FreeAlgebra k (Gen ν)} (hp : IsHom c Q ν d p) (h : d = e) :
    IsHom c Q ν e p := h ▸ hp

theorem IsHom.pow {d : ℤ} {p : FreeAlgebra k (Gen ν)} (hp : IsHom c Q ν d p) (n : ℕ) :
    IsHom c Q ν (n * d) (p ^ n) := by
  induction n with
  | zero => simpa using isHom_one
  | succ n ih =>
    rw [pow_succ]
    exact (ih.mul hp).congr (by push_cast; ring)

theorem IsHom.sum {ι : Type*} {d : ℤ} (s : Finset ι) {f : ι → FreeAlgebra k (Gen ν)}
    (h : ∀ x ∈ s, IsHom c Q ν d (f x)) : IsHom c Q ν d (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHom_zero d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

theorem IsHom.lift_eq {d e : ℤ} {p q : FreeAlgebra k (Gen ν)} (hp : IsHom c Q ν d p)
    (hq : IsHom c Q ν e q) (hd : d = e) (h : mk Q p = mk Q q) :
    FreeAlgebra.lift k (genHom c Q ν) p = FreeAlgebra.lift k (genHom c Q ν) q := by
  rw [hp.2, hq.2, hd, h]

theorem isHom_idemF (i : Seq ν) : IsHom c Q ν 0 (idemF i) := isHom_ι (Sum.inl i)

theorem isHom_dotF (a : Fin (Multiset.card ν)) (i : Seq ν) :
    IsHom c Q ν (c (i a) (i a)) (dotF a i) := isHom_ι (Sum.inr (Sum.inl (a, i)))

theorem isHom_crossF (a : Fin (Multiset.card ν - 1)) (i : Seq ν) :
    IsHom c Q ν (-c (i (lo a)) (i (hi a))) (crossF a i) := isHom_ι (Sum.inr (Sum.inr (a, i)))


section Relations

variable (hQ : IsHomogeneous c Q)

include hQ in
theorem isHom_evalTwo {i j : I} (hij : i ≠ j) {e x y : FreeAlgebra k (Gen ν)}
    (he : IsHom c Q ν 0 e) (hx : IsHom c Q ν (c i i) x) (hy : IsHom c Q ν (c j j) y) :
    IsHom c Q ν (-(c i j + c j i)) (evalTwo (Q i j) e x y) := by
  refine IsHom.sum _ fun m hm => IsHom.smul _ ?_
  exact ((he.mul (hx.pow (m 0))).mul (hy.pow (m 1))).congr (by rw [zero_add]; exact hQ i j hij m hm)

include hQ in
theorem isHom_divDiff {i j : I} (hij : i ≠ j) {e x y z : FreeAlgebra k (Gen ν)}
    (he : IsHom c Q ν 0 e) (hx : IsHom c Q ν (c i i) x) (hy : IsHom c Q ν (c j j) y)
    (hz : IsHom c Q ν (c i i) z) :
    IsHom c Q ν (-(c i j + c j i) - c i i) (divDiff (Q i j) e x y z) := by
  refine IsHom.sum _ fun m hm => IsHom.smul _ (IsHom.sum _ fun l hl => ?_)
  refine (((he.mul (hx.pow l)).mul (hz.pow (m 0 - 1 - l))).mul (hy.pow (m 1))).congr ?_
  have h := hQ i j hij m hm
  have hl' : l < m 0 := Finset.mem_range.1 hl
  have : ((m 0 - 1 - l : ℕ) : ℤ) = (m 0 : ℤ) - 1 - l := by omega
  rw [this, ← h]
  ring

include hQ in
/-- The defining relations hold for the images `genHom` of the generators in the direct sum
of the graded pieces, when `Q` is homogeneous. -/
theorem lift_genHom_rel {p q : FreeAlgebra k (Gen ν)} (h : Rel Q ν p q) :
    FreeAlgebra.lift k (genHom c Q ν) p = FreeAlgebra.lift k (genHom c Q ν) q := by
  have hmk := mk_rel Q h
  rcases h with ⟨i, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, i, rfl, rfl⟩ |
    ⟨a, i, rfl, rfl⟩ | ⟨a, b, i, rfl, rfl⟩ | ⟨a, i, h, rfl, rfl⟩ | ⟨a, i, h, rfl, rfl⟩ |
    ⟨a, b, i, hab, rfl, rfl⟩ | ⟨a, b, i, h1, h2, rfl, rfl⟩ | ⟨a, i, h, rfl, rfl⟩ |
    ⟨a, i, h, rfl, rfl⟩ | ⟨a, i, h, rfl, rfl⟩ | ⟨a, i, h, rfl, rfl⟩ |
    ⟨a, b, i, hab, h, rfl, rfl⟩ | ⟨a, b, i, hab, h1, h2, rfl, rfl⟩
  · exact ((isHom_idemF i).mul (isHom_idemF i)).lift_eq (isHom_idemF i) (by simp) hmk
  · exact ((isHom_idemF i).mul (isHom_idemF j)).lift_eq (isHom_zero _) rfl hmk
  · classical
    have : Fintype (Seq ν) := Fintype.ofFinite _
    rw [finsum_eq_sum_of_fintype] at hmk ⊢
    exact (IsHom.sum _ fun i _ => isHom_idemF i).lift_eq isHom_one rfl hmk
  · exact (((isHom_idemF i).mul (isHom_dotF a i)).mul (isHom_idemF i)).lift_eq (isHom_dotF a i)
      (by simp) hmk
  · exact (((isHom_idemF _).mul (isHom_crossF a i)).mul (isHom_idemF i)).lift_eq
      (isHom_crossF a i) (by simp) hmk
  · exact ((isHom_dotF a i).mul (isHom_dotF b i)).lift_eq ((isHom_dotF b i).mul (isHom_dotF a i))
      (add_comm _ _) hmk
  · exact ((isHom_crossF a _).mul (isHom_crossF a i)).lift_eq (isHom_zero _) rfl hmk
  · exact ((isHom_crossF a _).mul (isHom_crossF a i)).lift_eq
      (isHom_evalTwo hQ h (isHom_idemF i) (isHom_dotF _ i) (isHom_dotF _ i))
      (by simp only [Seq.swap_apply_lo, Seq.swap_apply_hi]; ring) hmk
  · have e1 : lo a ≠ lo b := fun h => by have := congrArg Fin.val h; simp at this; omega
    have e2 : lo a ≠ hi b := fun h => by have := congrArg Fin.val h; simp at this; omega
    have e3 : hi a ≠ lo b := fun h => by have := congrArg Fin.val h; simp at this; omega
    have e4 : hi a ≠ hi b := fun h => by have := congrArg Fin.val h; simp at this; omega
    exact ((isHom_crossF a _).mul (isHom_crossF b i)).lift_eq
      ((isHom_crossF b _).mul (isHom_crossF a i))
      (by rw [Seq.swap_apply_of_ne i e1 e2, Seq.swap_apply_of_ne i e3 e4,
        Seq.swap_apply_of_ne i e1.symm e3.symm, Seq.swap_apply_of_ne i e2.symm e4.symm]; ring)
      hmk
  · exact ((isHom_crossF a i).mul (isHom_dotF b i)).lift_eq
      ((isHom_dotF b _).mul (isHom_crossF a i))
      (by rw [Seq.swap_apply_of_ne i h1 h2]; ring) hmk
  · exact ((isHom_crossF a i).mul (isHom_dotF _ i)).lift_eq
      ((isHom_dotF _ _).mul (isHom_crossF a i))
      (by rw [Seq.swap_apply_hi]; ring) hmk
  · exact ((isHom_crossF a i).mul (isHom_dotF _ i)).lift_eq
      ((isHom_dotF _ _).mul (isHom_crossF a i))
      (by rw [Seq.swap_apply_lo]; ring) hmk
  · exact ((isHom_crossF a i).mul (isHom_dotF _ i)).lift_eq
      ((((isHom_dotF _ i).mul (isHom_crossF a i)).congr (by rw [h]; ring)).add (isHom_idemF i))
      (by rw [h]; ring) hmk
  · exact ((((isHom_crossF a i).mul (isHom_dotF _ i)).congr (by rw [h]; ring)).add
      (isHom_idemF i)).lift_eq ((isHom_dotF _ i).mul (isHom_crossF a i)) (by rw [h]; ring) hmk
  · have e0 : lo b = hi a := Fin.ext (by simp [hab])
    have e1 : lo a ≠ hi b := fun h => by have := congrArg Fin.val h; simp at this; omega
    have e2 : hi a ≠ hi b := fun h => by have := congrArg Fin.val h; simp at this; omega
    have e3 : lo a ≠ hi a := lo_ne_hi a
    exact (((isHom_crossF a _).mul (isHom_crossF b _)).mul (isHom_crossF a i)).lift_eq
      (((isHom_crossF b _).mul (isHom_crossF a _)).mul (isHom_crossF b i))
      (by
        rw [e0]
        simp only [Seq.swap_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, e0,
          Equiv.swap_apply_of_ne_of_ne e1.symm e2.symm, Equiv.swap_apply_of_ne_of_ne e3 e1]
        ring) hmk
  · have e0 : lo b = hi a := Fin.ext (by simp [hab])
    have e1 : lo a ≠ hi b := fun h => by have := congrArg Fin.val h; simp at this; omega
    have e2 : hi a ≠ hi b := fun h => by have := congrArg Fin.val h; simp at this; omega
    have e3 : lo a ≠ hi a := lo_ne_hi a
    exact (((isHom_crossF a _).mul (isHom_crossF b _)).mul (isHom_crossF a i)).lift_eq
      ((((isHom_crossF b _).mul (isHom_crossF a _)).mul (isHom_crossF b i)).add
        ((isHom_divDiff hQ h2 (isHom_idemF i) (isHom_dotF _ i) (isHom_dotF _ i)
          ((isHom_dotF _ i).congr (by rw [h1]))).congr (by
            rw [e0]
            simp only [Seq.swap_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, e0,
              Equiv.swap_apply_of_ne_of_ne e1.symm e2.symm, Equiv.swap_apply_of_ne_of_ne e3 e1]
            rw [← h1]
            ring)))
      (by
        rw [e0]
        simp only [Seq.swap_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, e0,
          Equiv.swap_apply_of_ne_of_ne e1.symm e2.symm, Equiv.swap_apply_of_ne_of_ne e3 e1]
        ring) hmk

end Relations


section Graded

variable (hQ : IsHomogeneous c Q)

/-- The decomposition of `KLRAlgebra Q ν` into its graded pieces, as an algebra homomorphism to
their direct sum, for homogeneous `Q`. -/
noncomputable def decomposeHom : KLRAlgebra Q ν →ₐ[k] ⨁ n, grading c Q ν n :=
  lift Q (genHom c Q ν) fun _ _ h => lift_genHom_rel hQ h

theorem decomposeHom_mk {d : ℤ} {p : FreeAlgebra k (Gen ν)} (hp : IsHom c Q ν d p) :
    decomposeHom hQ (mk Q p) = homPart c Q ν d (mk Q p) := by
  rw [decomposeHom, lift_mk, hp.2]

theorem isHom_list (l : List (Gen ν)) :
    IsHom c Q ν (l.map (genDegree c)).sum (l.map (FreeAlgebra.ι k)).prod := by
  induction l with
  | nil => simpa using isHom_one
  | cons g l ih => simpa using (isHom_ι g).mul ih

theorem decomposeHom_of_mem {d : ℤ} {y : KLRAlgebra Q ν} (hy : y ∈ grading c Q ν d) :
    decomposeHom hQ y = homPart c Q ν d y := by
  induction hy using Submodule.span_induction with
  | mem y h =>
    obtain ⟨l, rfl, rfl⟩ := h
    have h1 : (l.map fun g => mk Q (FreeAlgebra.ι k g)).prod =
        mk Q (l.map (FreeAlgebra.ι k)).prod := by
      rw [map_list_prod, List.map_map]; rfl
    rw [h1]
    exact decomposeHom_mk hQ (isHom_list l)
  | zero => rw [map_zero, homPart_zero]
  | add x y hx hy ihx ihy => rw [map_add, ihx, ihy, homPart_add hx hy]
  | smul r x hx ih => rw [map_smul, ih, homPart_smul r hx]

/-- For homogeneous `Q` (every monomial `u^r v^s` of `Q i j`, `i ≠ j`, satisfies
`r (i · i) + s (j · j) = -(i · j + j · i)`), the submodules `grading c Q ν d` make
`KLRAlgebra Q ν` a `ℤ`-graded algebra. -/
@[reducible]
noncomputable def gradedAlgebra : GradedAlgebra (grading c Q ν) :=
  GradedAlgebra.ofAlgHom (grading c Q ν) (decomposeHom hQ)
    (by
      apply hom_ext Q
      · intro i
        simp only [AlgHom.comp_apply, AlgHom.id_apply]
        exact (congrArg _ (decomposeHom_mk hQ (isHom_idemF i))).trans
          (coe_homPart (isHom_idemF i).1)
      · intro a i
        simp only [AlgHom.comp_apply, AlgHom.id_apply]
        exact (congrArg _ (decomposeHom_mk hQ (isHom_dotF a i))).trans
          (coe_homPart (isHom_dotF a i).1)
      · intro a i
        simp only [AlgHom.comp_apply, AlgHom.id_apply]
        exact (congrArg _ (decomposeHom_mk hQ (isHom_crossF a i))).trans
          (coe_homPart (isHom_crossF a i).1))
    (fun d x => by rw [decomposeHom_of_mem hQ x.2, homPart_of_mem x.2])

end Graded

end KLRAlgebra

end PartGrading

section PartCongr

/-!
## Khovanov–Lauda–Rouquier algebras of equal contents

For `ν = μ` the algebras `R(ν)` and `R(μ)` are the same; `KLRAlgebra.congr` is the
identification, which is needed to compare `R((ν + ν') + ν'')` with `R(ν + (ν' + ν''))`.
-/

universe u v

namespace KLRAlgebra

variable {I : Type u} {ν μ : Multiset I}

/-- A sequence of content `ν`, regarded as a sequence of content `μ = ν`. -/
def Seq.cast (h : ν = μ) (i : Seq ν) : Seq μ :=
  ⟨fun c => i.1 (Fin.cast (congrArg Multiset.card h.symm) c), by subst h; exact i.2⟩

@[simp]
theorem Seq.cast_rfl (i : Seq ν) : i.cast rfl = i := rfl

theorem Seq.cast_apply (h : ν = μ) (i : Seq ν) (c : Fin (Multiset.card μ)) :
    i.cast h c = i (Fin.cast (congrArg Multiset.card h.symm) c) := rfl

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

/-- The identification of `R(ν)` with `R(μ)` for `ν = μ`. -/
noncomputable def congr (h : ν = μ) : KLRAlgebra Q ν ≃ₐ[k] KLRAlgebra Q μ :=
  h ▸ AlgEquiv.refl

@[simp]
theorem congr_rfl : congr Q (rfl : ν = ν) = AlgEquiv.refl := rfl

@[simp]
theorem congr_idem (h : ν = μ) (i : Seq ν) : congr Q h (idem Q i) = idem Q (i.cast h) := by
  subst h; rfl

@[simp]
theorem congr_dot (h : ν = μ) (a : Fin (Multiset.card ν)) (i : Seq ν) :
    congr Q h (dot Q a i) = dot Q (Fin.cast (congrArg Multiset.card h) a) (i.cast h) := by
  subst h; rfl

@[simp]
theorem congr_cross (h : ν = μ) (a : Fin (Multiset.card ν - 1)) (i : Seq ν) :
    congr Q h (cross Q a i) =
      cross Q (Fin.cast (congrArg (fun ν => Multiset.card ν - 1) h) a) (i.cast h) := by
  subst h; rfl

theorem congr_congr {μ' : Multiset I} (h : ν = μ) (h' : μ = μ') (x : KLRAlgebra Q ν) :
    congr Q h' (congr Q h x) = congr Q (h.trans h') x := by
  subst h; subst h'; rfl

theorem congr_symm_apply (h : ν = μ) (x : KLRAlgebra Q μ) :
    (congr Q h).symm x = congr Q h.symm x := by
  subst h; rfl

/-- The identification of `R(ν)` with `R(μ)` for `ν = μ` preserves degrees. -/
theorem congr_mem_grading (c : I → I → ℤ) (h : ν = μ) {d : ℤ} {x : KLRAlgebra Q ν}
    (hx : x ∈ grading c Q ν d) : congr Q h x ∈ grading c Q μ d := by
  subst h; exact hx

end KLRAlgebra

end PartCongr

section PartFlipRel

/-!
## The relations of Khovanov–Lauda–Rouquier algebras read backwards

The defining relations of `KLRAlgebra Q ν` are symmetric under reversal of the order of
multiplication, if `τ_{a,i}` is exchanged with `τ_{a,s_a(i)}`: the elements `1_i`, `x_a`, `τ_a`
of the opposite algebra satisfy them (`KLRAlgebra.flip_rel`). This is what makes the flip of
diagrams about a horizontal axis an antiautomorphism.
-/

universe u v

open MulOpposite

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k]

section Eval

variable {A : Type*} [Semiring A] [Algebra k A]

/-- `evalTwo` in the opposite algebra, for commuting arguments. -/
theorem evalTwo_op (p : MvPolynomial (Fin 2) k) {e x y : A} (hex : Commute e x)
    (hey : Commute e y) (hxy : Commute x y) :
    evalTwo p (op e) (op x) (op y) = op (evalTwo p e x y) := by
  unfold evalTwo
  rw [Finset.op_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  change _ = op (p.coeff m • (e * x ^ m 0 * y ^ m 1))
  rw [op_smul, ← op_pow, ← op_pow, ← op_mul, ← op_mul, ← (hex.pow_right _).eq]
  exact congrArg (fun t => p.coeff m • op t)
    (((hey.pow_right _).symm.mul_right (hxy.pow_pow _ _).symm).eq)

/-- `divDiff` in the opposite algebra, for commuting arguments. -/
theorem divDiff_op (p : MvPolynomial (Fin 2) k) {e x y z : A} (hex : Commute e x)
    (hey : Commute e y) (hez : Commute e z) (hxy : Commute x y) (hxz : Commute x z)
    (hzy : Commute z y) :
    divDiff p (op e) (op x) (op y) (op z) = op (divDiff p e x y z) := by
  unfold divDiff
  rw [Finset.op_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [op_smul]
  congr 1
  rw [Finset.op_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = op (e * x ^ j * z ^ (m 0 - 1 - j) * y ^ m 1)
  rw [← op_pow, ← op_pow, ← op_pow, ← op_mul, ← op_mul, ← op_mul, ← (hex.pow_right _).eq]
  have h1 : Commute (z ^ (m 0 - 1 - j)) (e * x ^ j) :=
    (hez.pow_right _).symm.mul_right (hxz.pow_pow _ _).symm
  have h2 : Commute (y ^ m 1) (e * x ^ j * z ^ (m 0 - 1 - j)) :=
    ((hey.pow_right _).symm.mul_right (hxy.pow_pow _ _).symm).mul_right (hzy.pow_pow _ _).symm
  rw [h1.eq, h2.eq]

end Eval

variable (Q : I → I → MvPolynomial (Fin 2) k) {ν : Multiset I}

/-- `1_i τ_a = τ_a 1_{s_a i}`. -/
theorem idem_mul_crossSum_comm (a : Fin (Multiset.card ν - 1)) (i : Seq ν) :
    idem Q i * crossSum Q a = crossSum Q a * idem Q (i.swap a) := by
  rw [crossSum_mul_idem_comm, Seq.swap_swap]

theorem idem_mul_dotSum_mul_crossSum (a : Fin (Multiset.card ν - 1)) (b : Fin (Multiset.card ν))
    (i : Seq ν) :
    idem Q i * (dotSum Q b * crossSum Q a) = dotSum Q b * crossSum Q a * idem Q (i.swap a) := by
  rw [← mul_assoc, ← dotSum_mul_idem_comm, mul_assoc, idem_mul_crossSum_comm, mul_assoc]

theorem idem_mul_crossSum_mul_dotSum (a : Fin (Multiset.card ν - 1)) (b : Fin (Multiset.card ν))
    (i : Seq ν) :
    idem Q i * (crossSum Q a * dotSum Q b) = crossSum Q a * dotSum Q b * idem Q (i.swap a) := by
  rw [← mul_assoc, idem_mul_crossSum_comm, mul_assoc, ← dotSum_mul_idem_comm, mul_assoc]

theorem idem_mul_crossSum_mul_crossSum (a b : Fin (Multiset.card ν - 1)) (i : Seq ν) :
    idem Q i * (crossSum Q a * crossSum Q b) =
      crossSum Q a * crossSum Q b * idem Q ((i.swap a).swap b) := by
  rw [← mul_assoc, idem_mul_crossSum_comm, mul_assoc, idem_mul_crossSum_comm, mul_assoc]

theorem idem_mul_crossSum_mul_crossSum_mul_crossSum (a b c : Fin (Multiset.card ν - 1))
    (i : Seq ν) :
    idem Q i * (crossSum Q a * (crossSum Q b * crossSum Q c)) =
      crossSum Q a * crossSum Q b * crossSum Q c * idem Q (((i.swap a).swap b).swap c) := by
  rw [← mul_assoc, idem_mul_crossSum_comm, mul_assoc, idem_mul_crossSum_mul_crossSum,
    mul_assoc, mul_assoc, mul_assoc]

/-- The elements `1_i`, `x_a`, `τ_a` of the opposite algebra of `KLRAlgebra Q ν` satisfy the
defining relations of `KLRAlgebra Q ν`. -/
theorem flip_rel ⦃p q : FreeAlgebra k (Gen ν)⦄ (h : Rel Q ν p q) :
    FreeAlgebra.lift k (genMap (fun i => op (idem Q i)) (fun a => op (dotSum Q a))
      (fun a => op (crossSum Q a))) p =
    FreeAlgebra.lift k (genMap (fun i => op (idem Q i)) (fun a => op (dotSum Q a))
      (fun a => op (crossSum Q a))) q := by
  have hcd : ∀ (a : Fin (Multiset.card ν)) (i : Seq ν), Commute (idem Q i) (dotSum Q a) :=
    fun a i => (dotSum_mul_idem_comm Q a i).symm
  have hdd : ∀ a b : Fin (Multiset.card ν), Commute (dotSum Q a) (dotSum Q b) :=
    fun a b => dotSum_comm Q a b
  have key := genMap_rel Q (A := (KLRAlgebra Q ν)ᵐᵒᵖ) (fun i => op (idem Q i))
    (fun a => op (dotSum Q a)) (fun a => op (crossSum Q a)) 1
    (fun i => by rw [← op_mul, idem_mul_idem])
    (fun i j hij => by rw [← op_mul, idem_mul_idem_of_ne Q hij.symm, op_zero])
    (by rw [← Finset.op_sum, sum_idem, op_one])
    (fun a i => by rw [← op_mul, ← op_mul, dotSum_mul_idem_comm])
    (fun a i => by rw [← op_mul, ← op_mul, idem_mul_crossSum_comm])
    (fun a b i => by rw [← op_mul, ← op_mul, ← op_mul, ← op_mul, dotSum_comm])
    (fun a i hlh => by
      rw [← op_mul, ← op_mul, idem_mul_crossSum_mul_crossSum, Seq.swap_swap,
        crossSum_sq_mul_idem_of_eq Q hlh, op_zero])
    (fun a i hlh => by
      rw [← op_mul, ← op_mul, idem_mul_crossSum_mul_crossSum, Seq.swap_swap,
        crossSum_sq_mul_idem_of_ne Q hlh, evalTwo_op _ (hcd _ i) (hcd _ i) (hdd _ _)])
    (fun a b i hab => by rw [← op_mul, ← op_mul, ← op_mul, ← op_mul, crossSum_comm_far Q hab])
    (fun a b i h1 h2 => by
      rw [← op_mul, ← op_mul, ← op_mul, ← op_mul, crossSum_mul_dotSum_far Q h1 h2])
    (fun a i hlh => by
      have hi' : (i.swap a) (lo a) ≠ (i.swap a) (hi a) := by
        rw [Seq.swap_apply_lo, Seq.swap_apply_hi]; exact hlh.symm
      rw [← op_mul, ← op_mul, ← op_mul, ← op_mul, idem_mul_dotSum_mul_crossSum,
        idem_mul_crossSum_mul_dotSum, crossSum_mul_dotSum_hi_of_ne Q hi'])
    (fun a i hlh => by
      have hi' : (i.swap a) (lo a) ≠ (i.swap a) (hi a) := by
        rw [Seq.swap_apply_lo, Seq.swap_apply_hi]; exact hlh.symm
      rw [← op_mul, ← op_mul, ← op_mul, ← op_mul, idem_mul_dotSum_mul_crossSum,
        idem_mul_crossSum_mul_dotSum, crossSum_mul_dotSum_lo_of_ne Q hi'])
    (fun a i hlh => by
      rw [← op_mul, ← op_mul, ← op_mul, ← op_mul, ← op_add, idem_mul_dotSum_mul_crossSum,
        idem_mul_crossSum_mul_dotSum, Seq.swap_eq_self hlh, crossSum_mul_dotSum_hi_of_eq Q hlh])
    (fun a i hlh => by
      rw [← op_mul, ← op_mul, ← op_mul, ← op_mul, ← op_add, idem_mul_dotSum_mul_crossSum,
        idem_mul_crossSum_mul_dotSum, Seq.swap_eq_self hlh, crossSum_mul_dotSum_lo_of_eq Q hlh])
    (fun a b i hab hlh => by
      have h2 : lo a ≠ hi b := fun h' => by
        have := congrArg Fin.val h'
        simp only [lo_val, hi_val] at this
        omega
      have h3 : hi a ≠ hi b := fun h' => by
        have := congrArg Fin.val h'
        simp only [hi_val] at this
        omega
      have hj : ¬ ((((i.swap a).swap b).swap a) (lo a) = (((i.swap a).swap b).swap a) (hi b) ∧
          (((i.swap a).swap b).swap a) (lo a) ≠ (((i.swap a).swap b).swap a) (hi a)) := by
        rw [Seq.swap_swap_swap_apply hab, Seq.swap_swap_swap_apply hab,
          Seq.swap_swap_swap_apply hab, Equiv.swap_apply_left, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne (lo_ne_hi a).symm h3]
        rintro ⟨h4, h5⟩
        exact hlh ⟨h4.symm, fun h6 => h5 (h4.trans h6)⟩
      rw [← op_mul, ← op_mul, ← op_mul, ← op_mul, ← op_mul, ← op_mul,
        idem_mul_crossSum_mul_crossSum_mul_crossSum, idem_mul_crossSum_mul_crossSum_mul_crossSum,
        ← Seq.swap_braid hab, crossSum_braid Q _ hab hj])
    (fun a b i hab h1 h2 => by
      rw [← op_mul, ← op_mul, ← op_mul, ← op_mul, ← op_mul, ← op_mul,
        idem_mul_crossSum_mul_crossSum_mul_crossSum, idem_mul_crossSum_mul_crossSum_mul_crossSum,
        ← Seq.swap_braid hab, Seq.swap_swap_swap_eq_self hab h1,
        crossSum_braid_of_eq Q hab h1 h2, op_add,
        divDiff_op _ (hcd _ i) (hcd _ i) (hcd _ i) (hdd _ _) (hdd _ _) (hdd _ _)])
    h
  simpa using key

end KLRAlgebra

end PartFlipRel

section PartNilHecke

/-!
## Khovanov–Lauda–Rouquier algebras of one colour

If all elements of `ν` are equal to one `i : I`, there is exactly one sequence of content `ν`,
and a homomorphism out of `KLRAlgebra Q ν` is given by elements `X a`, `T a` that satisfy the
relations of the nilHecke ring (`KLRAlgebra.liftNil`).
-/

universe u v w

open Finset

namespace KLRAlgebra

variable {I : Type u}

/-- There is a sequence of every content. -/
theorem Seq.nonempty (ν : Multiset I) : Nonempty (Seq ν) := by
  refine ⟨⟨fun a => ν.toList.get (Fin.cast (Multiset.length_toList ν).symm a), ?_⟩⟩
  have h : (fun a : Fin (Multiset.card ν) =>
      ν.toList.get (Fin.cast (Multiset.length_toList ν).symm a)) =
      ν.toList.get ∘ (finCongr (Multiset.length_toList ν).symm) := rfl
  rw [h, ← Multiset.map_map, Multiset.map_univ_val_equiv, Fin.univ_val_map, List.ofFn_get,
    Multiset.coe_toList]

theorem Seq.subsingleton_of_forall_eq {ν : Multiset I} (h : ∀ x ∈ ν, ∀ y ∈ ν, x = y) :
    Subsingleton (Seq ν) :=
  ⟨fun s t => Seq.ext fun a => h _ (s.mem a) _ (t.mem a)⟩

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {ν : Multiset I}

/-- If all strands have the same colour, the only idempotent `1_s` is the unit. -/
theorem idem_eq_one_of_forall_eq (h : ∀ x ∈ ν, ∀ y ∈ ν, x = y) (s : Seq ν) : idem Q s = 1 := by
  have := Seq.subsingleton_of_forall_eq h
  rw [← sum_idem Q, Fintype.sum_subsingleton _ s]

section Lift

variable {A : Type w} [Semiring A] [Algebra k A]

/-- Elements `X a`, `T a` of an algebra that satisfy the relations of the nilHecke ring give
images of the generators of `KLRAlgebra Q ν` which satisfy its defining relations, when all
strands have the same colour. -/
theorem genMap_rel_nil (h : ∀ x ∈ ν, ∀ y ∈ ν, x = y) (X : Fin (Multiset.card ν) → A)
    (T : Fin (Multiset.card ν - 1) → A) (hXX : ∀ a b, X a * X b = X b * X a)
    (hTT : ∀ a, T a * T a = 0) (hTTf : ∀ a b : Fin (Multiset.card ν - 1), a.1 + 1 < b.1 →
      T a * T b = T b * T a)
    (hTXf : ∀ a b, b ≠ lo a → b ≠ hi a → T a * X b = X b * T a)
    (hNlo : ∀ a, T a * X (lo a) = X (hi a) * T a + 1)
    (hNhi : ∀ a, T a * X (hi a) + 1 = X (lo a) * T a)
    (hB : ∀ a b : Fin (Multiset.card ν - 1), b.1 = a.1 + 1 → T a * T b * T a = T b * T a * T b)
    ⦃p q : FreeAlgebra k (Gen ν)⦄ (hpq : Rel Q ν p q) :
    FreeAlgebra.lift k (genMap (fun _ : Seq ν => (1 : A)) X T) p =
      FreeAlgebra.lift k (genMap (fun _ : Seq ν => (1 : A)) X T) q := by
  have := Seq.subsingleton_of_forall_eq h
  obtain ⟨s⟩ := Seq.nonempty ν
  have col : ∀ (t : Seq ν) (a b : Fin (Multiset.card ν)), t a = t b := fun t a b =>
    h _ (t.mem a) _ (t.mem b)
  have := genMap_rel Q (fun _ : Seq ν => (1 : A)) X T 1 (fun _ => one_mul 1)
    (fun t t' htt' => absurd (Subsingleton.elim t t') htt')
    (by rw [Fintype.sum_subsingleton _ s]) (fun _ _ => by rw [mul_one, one_mul])
    (fun _ _ => by rw [mul_one, one_mul]) (fun a b _ => by rw [hXX])
    (fun a _ _ => by rw [hTT, zero_mul]) (fun a t ht => absurd (col t _ _) ht)
    (fun a b _ hab => by rw [hTTf a b hab]) (fun a b _ h1 h2 => by rw [hTXf a b h1 h2])
    (fun a t ht => absurd (col t _ _) ht) (fun a t ht => absurd (col t _ _) ht)
    (fun a _ _ => by rw [mul_one, mul_one, hNlo]) (fun a _ _ => by rw [mul_one, mul_one, hNhi])
    (fun a b _ hab _ => by rw [hB a b hab]) (fun a b t _ _ ht => absurd (col t _ _) ht) hpq
  simpa using this

/-- The homomorphism out of `KLRAlgebra Q ν`, all strands of the same colour, given by elements
`X a`, `T a` that satisfy the relations of the nilHecke ring. -/
noncomputable def liftNil (h : ∀ x ∈ ν, ∀ y ∈ ν, x = y) (X : Fin (Multiset.card ν) → A)
    (T : Fin (Multiset.card ν - 1) → A) (hXX : ∀ a b, X a * X b = X b * X a)
    (hTT : ∀ a, T a * T a = 0) (hTTf : ∀ a b : Fin (Multiset.card ν - 1), a.1 + 1 < b.1 →
      T a * T b = T b * T a)
    (hTXf : ∀ a b, b ≠ lo a → b ≠ hi a → T a * X b = X b * T a)
    (hNlo : ∀ a, T a * X (lo a) = X (hi a) * T a + 1)
    (hNhi : ∀ a, T a * X (hi a) + 1 = X (lo a) * T a)
    (hB : ∀ a b : Fin (Multiset.card ν - 1), b.1 = a.1 + 1 → T a * T b * T a = T b * T a * T b) :
    KLRAlgebra Q ν →ₐ[k] A :=
  lift Q (genMap (fun _ : Seq ν => (1 : A)) X T)
    (genMap_rel_nil Q h X T hXX hTT hTTf hTXf hNlo hNhi hB)

variable (h : ∀ x ∈ ν, ∀ y ∈ ν, x = y) (X : Fin (Multiset.card ν) → A)
  (T : Fin (Multiset.card ν - 1) → A) (hXX : ∀ a b, X a * X b = X b * X a)
  (hTT : ∀ a, T a * T a = 0)
  (hTTf : ∀ a b : Fin (Multiset.card ν - 1), a.1 + 1 < b.1 → T a * T b = T b * T a)
  (hTXf : ∀ a b, b ≠ lo a → b ≠ hi a → T a * X b = X b * T a)
  (hNlo : ∀ a, T a * X (lo a) = X (hi a) * T a + 1)
  (hNhi : ∀ a, T a * X (hi a) + 1 = X (lo a) * T a)
  (hB : ∀ a b : Fin (Multiset.card ν - 1), b.1 = a.1 + 1 → T a * T b * T a = T b * T a * T b)

@[simp]
theorem liftNil_idem (s : Seq ν) :
    liftNil Q h X T hXX hTT hTTf hTXf hNlo hNhi hB (idem Q s) = 1 := by
  simp [liftNil, genMap]

@[simp]
theorem liftNil_dot (a : Fin (Multiset.card ν)) (s : Seq ν) :
    liftNil Q h X T hXX hTT hTTf hTXf hNlo hNhi hB (dot Q a s) = X a := by
  simp [liftNil, genMap]

@[simp]
theorem liftNil_cross (a : Fin (Multiset.card ν - 1)) (s : Seq ν) :
    liftNil Q h X T hXX hTT hTTf hTXf hNlo hNhi hB (cross Q a s) = T a := by
  simp [liftNil, genMap]

end Lift

/-- A subalgebra that contains the generators is everything. -/
theorem mem_of_generators (S : Subalgebra k (KLRAlgebra Q ν)) (h1 : ∀ s, idem Q s ∈ S)
    (h2 : ∀ a s, dot Q a s ∈ S) (h3 : ∀ a s, cross Q a s ∈ S) (x : KLRAlgebra Q ν) : x ∈ S := by
  obtain ⟨p, rfl⟩ := mk_surjective Q x
  induction p using FreeAlgebra.induction with
  | grade0 c => rw [AlgHom.commutes]; exact S.algebraMap_mem c
  | grade1 g =>
    rcases g with s | ⟨a, s⟩ | ⟨a, s⟩
    · exact h1 s
    · exact h2 a s
    · exact h3 a s
  | mul p q hp hq => rw [map_mul]; exact S.mul_mem hp hq
  | add p q hp hq => rw [map_add]; exact S.add_mem hp hq

end KLRAlgebra

end PartNilHecke
