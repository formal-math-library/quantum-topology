import Mathlib.Algebra.Algebra.Subalgebra.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Elements that commute up to scalars

Let finitely many elements of an algebra commute with each other and with the elements of a group
up to given scalars.  The ordered monomials in them, times the elements of the group, span the
subalgebra that they generate.  When these are linearly independent, the subalgebra is given by
the relations: it maps to every algebra with elements that commute up to the same scalars.

## Main definitions

* `FurtherTheorems.PointedHopf.IsSkewCommuting`: the relations.
* `FurtherTheorems.PointedHopf.skewMonomial`: the ordered monomials.

## Main statements

* `FurtherTheorems.PointedHopf.IsSkewCommuting.exists_hom`: the maps out of the subalgebra.
-/

noncomputable section

namespace FurtherTheorems.PointedHopf

variable {k Γ E : Type*} [CommRing k] [Monoid Γ] [Ring E] [Algebra k E] {m : ℕ}

/-- The elements `z r` commute with each other and with the elements `K a` up to scalars. -/
structure IsSkewCommuting (c : Fin m → Fin m → k) (η : Fin m → Γ → k) (K : Γ →* E)
    (z : Fin m → E) : Prop where
  /-- The elements of the group. -/
  group_mul : ∀ a r, K a * z r = η r a • (z r * K a)
  /-- The elements themselves. -/
  mul_mul : ∀ r s, z r * z s = c r s • (z s * z r)

/-- The ordered monomial with the given exponents, times an element of the group. -/
def skewMonomial (K : Γ →* E) (z : Fin m → E) (p : (Fin m → ℕ) × Γ) : E :=
  (List.ofFn fun r => z r ^ p.1 r).prod * K p.2

/-- An element that commutes with others up to scalars commutes so with their powers. -/
theorem exists_pow_mul {x y : E} {c : k} (h : x * y = c • (y * x)) (n : ℕ) :
    x ^ n * y = c ^ n • (y * x ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, h, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc, smul_smul,
      mul_assoc, ← pow_succ']

/-- An ordered monomial times one of the elements is a multiple of an ordered monomial. -/
theorem exists_prod_mul {m : ℕ} {z : Fin m → E} {c : Fin m → Fin m → k}
    (h : ∀ r s, z r * z s = c r s • (z s * z r)) (α : Fin m → ℕ) (s : Fin m) :
    ∃ b : k, (List.ofFn fun r => z r ^ α r).prod * z s =
      b • (List.ofFn fun r => z r ^ (α + Pi.single s 1 : Fin m → ℕ) r).prod := by
  induction m with
  | zero => exact s.elim0
  | succ m ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    refine Fin.cases ?_ (fun s => ?_) s
    · have hmove : ∀ {n : ℕ} (f : Fin n → Fin (m + 1)) (e : Fin n → ℕ), ∃ b : k,
          (List.ofFn fun r => z (f r) ^ e r).prod * z 0 =
            b • (z 0 * (List.ofFn fun r => z (f r) ^ e r).prod) := by
        intro n
        induction n with
        | zero => exact fun f e => ⟨1, by simp⟩
        | succ n ihn =>
          intro f e
          obtain ⟨b, hb⟩ := ihn (fun r => f r.succ) fun r => e r.succ
          refine ⟨b * c (f 0) 0 ^ e 0, ?_⟩
          rw [List.ofFn_succ, List.prod_cons, mul_assoc, hb, mul_smul_comm, ← mul_assoc,
            exists_pow_mul (h (f 0) 0), smul_mul_assoc, smul_smul, mul_assoc]
      obtain ⟨b, hb⟩ := hmove Fin.succ fun r => α r.succ
      refine ⟨b, ?_⟩
      rw [mul_assoc, hb, mul_smul_comm, ← mul_assoc, ← pow_succ]
      simp
    · obtain ⟨b, hb⟩ := ih (z := fun r => z r.succ) (fun r s => h r.succ s.succ)
        (fun r => α r.succ) s
      refine ⟨b, ?_⟩
      rw [mul_assoc, hb, mul_smul_comm]
      have es : ∀ r : Fin m, (Pi.single s.succ 1 : Fin (m + 1) → ℕ) r.succ =
          (Pi.single s 1 : Fin m → ℕ) r := fun r => by
        by_cases hr : r = s
        · subst hr
          simp
        · rw [Pi.single_eq_of_ne hr, Pi.single_eq_of_ne fun e => hr (Fin.succ_injective _ e)]
      simp [es]

namespace IsSkewCommuting

variable {c : Fin m → Fin m → k} {η : Fin m → Γ → k} {K : Γ →* E} {z : Fin m → E}

/-- The ordered monomials times the elements of the group span the subalgebra generated. -/
theorem adjoin_le_span (h : IsSkewCommuting c η K z) :
    Subalgebra.toSubmodule (Algebra.adjoin k (Set.range K ∪ Set.range z)) ≤
      Submodule.span k (Set.range (skewMonomial K z)) := by
  set S := Submodule.span k (Set.range (skewMonomial K z)) with hS
  have hgen : ∀ y ∈ Set.range K ∪ Set.range z, ∀ s ∈ S, s * y ∈ S := by
    intro y hy s hs
    induction hs using Submodule.span_induction with
    | zero => rw [zero_mul]; exact zero_mem _
    | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
    | smul r a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha
    | mem s hs =>
      obtain ⟨⟨α, a⟩, rfl⟩ := hs
      obtain ⟨b, rfl⟩ | ⟨r, rfl⟩ := hy
      · refine Submodule.subset_span ⟨(α, a * b), ?_⟩
        simp only [skewMonomial, map_mul, mul_assoc]
      · obtain ⟨b, hb⟩ := exists_prod_mul h.mul_mul α r
        rw [skewMonomial, mul_assoc, h.group_mul, mul_smul_comm, ← mul_assoc, hb,
          smul_mul_assoc, smul_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(α + Pi.single r 1, a), rfl⟩)
  have hone : (1 : E) ∈ S := Submodule.subset_span ⟨(0, 1), by
    rw [skewMonomial, map_one, mul_one]
    exact List.prod_eq_one fun x hx => by obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hx; simp⟩
  intro x hx
  suffices H : ∀ s ∈ S, s * x ∈ S by simpa using H 1 hone
  induction hx using Algebra.adjoin_induction with
  | mem y hy => exact hgen y hy
  | algebraMap r =>
    intro s hs
    rw [← Algebra.commutes, ← Algebra.smul_def]
    exact Submodule.smul_mem _ r hs
  | add a b _ _ ha hb => intro s hs; rw [mul_add]; exact add_mem (ha s hs) (hb s hs)
  | mul a b _ _ ha hb => intro s hs; rw [← mul_assoc]; exact hb _ (ha s hs)

/-- **The subalgebra is given by the relations.**  When the ordered monomials times the elements
of the group are linearly independent, the subalgebra that they generate maps to every algebra
with elements that commute up to the same scalars. -/
theorem exists_hom (h : IsSkewCommuting c η K z) (hli : LinearIndependent k (skewMonomial K z))
    {E' : Type*} [Ring E'] [Algebra k E'] {K' : Γ →* E'} {z' : Fin m → E'}
    (h' : IsSkewCommuting c η K' z') :
    ∃ f : Algebra.adjoin k (Set.range K ∪ Set.range z) →ₐ[k] E',
      (∀ a, f ⟨K a, Algebra.subset_adjoin (Or.inl ⟨a, rfl⟩)⟩ = K' a) ∧
        ∀ r, f ⟨z r, Algebra.subset_adjoin (Or.inr ⟨r, rfl⟩)⟩ = z' r := by
  let L := Algebra.adjoin k (Set.range (K.prod K') ∪ Set.range fun r => (z r, z' r))
  have hL : IsSkewCommuting c η (K.prod K') fun r => (z r, z' r) :=
    ⟨fun a r => Prod.ext (h.group_mul a r) (h'.group_mul a r),
      fun r s => Prod.ext (h.mul_mul r s) (h'.mul_mul r s)⟩
  have hmono : ∀ p, (skewMonomial (K.prod K') (fun r => (z r, z' r)) p).1 =
      skewMonomial K z p := fun p => by
    have e : ∀ l : List (E × E'), l.prod.1 = (l.map Prod.fst).prod := fun l =>
      map_list_prod (MonoidHom.fst E E') l
    simp [skewMonomial, e, List.map_ofFn, Function.comp_def]
  let π : L →ₐ[k] E := (AlgHom.fst k E E').comp L.val
  have hπ : Function.Injective π := by
    refine (injective_iff_map_eq_zero π).2 fun x hx => Subtype.ext ?_
    obtain ⟨b, hb⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 (hL.adjoin_le_span x.2)
    have h0 : b = 0 := by
      refine linearIndependent_iff.1 hli b ?_
      rw [Finsupp.linearCombination_apply]
      refine Eq.trans ?_ hx
      change _ = (x : E × E').1
      rw [← hb, Finsupp.sum, Finsupp.sum, Prod.fst_sum]
      exact Finset.sum_congr rfl fun p _ => by rw [Prod.smul_fst, hmono]
    rw [← hb, h0, Finsupp.sum_zero_index]
    rfl
  have hrange : Algebra.adjoin k (Set.range K ∪ Set.range z) ≤ π.range := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨a, rfl⟩ | ⟨r, rfl⟩)
    · exact ⟨⟨(K a, K' a), Algebra.subset_adjoin (Or.inl ⟨a, rfl⟩)⟩, rfl⟩
    · exact ⟨⟨(z r, z' r), Algebra.subset_adjoin (Or.inr ⟨r, rfl⟩)⟩, rfl⟩
  let e := AlgEquiv.ofInjective π hπ
  let g : π.range →ₐ[k] E' := ((AlgHom.snd k E E').comp L.val).comp e.symm
  have hg : ∀ x : L, g (e x) = (x : E × E').2 := fun x => by simp [g]
  refine ⟨g.comp (Subalgebra.inclusion hrange), fun a => ?_, fun r => ?_⟩
  · exact hg ⟨(K a, K' a), Algebra.subset_adjoin (Or.inl ⟨a, rfl⟩)⟩
  · exact hg ⟨(z r, z' r), Algebra.subset_adjoin (Or.inr ⟨r, rfl⟩)⟩

end IsSkewCommuting

end FurtherTheorems.PointedHopf

end
