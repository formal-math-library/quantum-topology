/-
Subalgebras of the endomorphism algebras of the tensor powers that contain the path idempotents
of a Pieri system.
-/
import Canon.Lemmas.KazhdanWenzl.PieriPath

/-!
# Generating the endomorphism algebras of the tensor powers of a Pieri system

Let `P` be a Pieri system for an object `X`. The endomorphism algebra of the `m`-th tensor
power is spanned by the matrix units `P.proj m i p ≫ P.incl m i q` of the pairs of paths `p`,
`q` to one label `i` of level `m`.

* `KazhdanWenzl.PieriSystem.eq_sum_coeff_smul_proj_comp_incl`: the expansion of an
  endomorphism in the matrix units; `KazhdanWenzl.PieriSystem.proj_comp_incl_comp`: their
  products.
* `KazhdanWenzl.PieriSystem.subalgebra_eq_top_of_proj_comp_incl_mem`: a subalgebra that
  contains all matrix units is everything.
* `KazhdanWenzl.PieriSystem.subalgebra_eq_top`: a family of subalgebras `R m` of the
  endomorphism algebras of the tensor powers is everything as soon as `f ▷ X` is in `R (m + 1)`
  for `f` in `R m`, the idempotents `P.proj m i p ≫ P.incl m i p` of the paths are in `R m`, and
  for two different predecessors `i`, `i'` of a label `j` some element of `R (m + 1)` has a
  nonzero component between a path to `j` through `i` and a path to `j` through `i'`.
  In the application `R m` is the image of the Hecke algebra on `m` strands and the element is
  the last generator.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory

universe v u

namespace PieriSystem

variable {I : ℕ → Type} [∀ m, Fintype (I m)] {edge : ∀ m, I m → I (m + 1) → Prop}
  {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] {X : C} (P : PieriSystem k X I edge)

/-- An endomorphism of a tensor power is the combination of the matrix units of the pairs of
paths to one label, with the scalars of its components as coefficients. -/
theorem eq_sum_coeff_smul_proj_comp_incl {m : ℕ} (f : lpow X m ⟶ lpow X m) :
    f = ∑ i : I m, ∑ p : P.Path m i, ∑ q : P.Path m i,
      P.coeff (P.incl m i p ≫ f ≫ P.proj m i q) • (P.proj m i p ≫ P.incl m i q) := by
  refine P.hom_ext_incl fun i p => P.hom_ext_proj fun i' q => ?_
  simp only [Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul, Linear.smul_comp,
    Category.assoc]
  by_cases hi : i = i'
  · subst hi
    rw [Finset.sum_eq_single i, Finset.sum_eq_single p, Finset.sum_eq_single q]
    · rw [incl_proj_self, Category.comp_id, ← Category.assoc, incl_proj_self]
      exact (P.coeff_smul_id _).symm
    · intro q' _ hq'
      rw [P.incl_proj_of_ne hq', Limits.comp_zero, Limits.comp_zero, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ q) h
    · intro p' _ hp'
      refine Finset.sum_eq_zero fun q' _ => ?_
      rw [← Category.assoc (P.incl m i p), P.incl_proj_of_ne (Ne.symm hp'), Limits.zero_comp,
        smul_zero]
    · intro h
      exact absurd (Finset.mem_univ p) h
    · intro i'' _ hi''
      refine Finset.sum_eq_zero fun p' _ => Finset.sum_eq_zero fun q' _ => ?_
      rw [← Category.assoc (P.incl m i p), P.incl_proj_of_label_ne (Ne.symm hi''),
        Limits.zero_comp, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  · rw [P.hom_eq_zero hi (P.incl m i p ≫ f ≫ P.proj m i' q)]
    refine (Finset.sum_eq_zero fun i'' _ => Finset.sum_eq_zero fun p' _ =>
      Finset.sum_eq_zero fun q' _ => ?_).symm
    by_cases h1 : i = i''
    · subst h1
      rw [P.incl_proj_of_label_ne hi, Limits.comp_zero, Limits.comp_zero, smul_zero]
    · rw [← Category.assoc (P.incl m i p), P.incl_proj_of_label_ne h1, Limits.zero_comp,
        smul_zero]

/-- The product of the matrix units of the paths `p`, `q` and of the paths `q`, `r` to one label
is the matrix unit of `p`, `r`. -/
theorem proj_comp_incl_comp {m : ℕ} {i : I m} (p q r : P.Path m i) :
    (P.proj m i p ≫ P.incl m i q) ≫ P.proj m i q ≫ P.incl m i r =
      P.proj m i p ≫ P.incl m i r := by
  rw [Category.assoc, ← Category.assoc (P.incl m i q), incl_proj_self, Category.id_comp]

/-- A subalgebra of the endomorphism algebra of a tensor power that contains the matrix units
of all pairs of paths to one label is everything. -/
theorem subalgebra_eq_top_of_proj_comp_incl_mem {m : ℕ} (R : Subalgebra k (End (lpow X m)))
    (h : ∀ (i : I m) (p q : P.Path m i), (P.proj m i p ≫ P.incl m i q : End (lpow X m)) ∈ R) :
    R = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  rw [P.eq_sum_coeff_smul_proj_comp_incl f]
  exact Subalgebra.sum_mem R fun i _ => Subalgebra.sum_mem R fun p _ =>
    Subalgebra.sum_mem R fun q _ => Subalgebra.smul_mem R (h i p q) _

/-- **Subalgebras that contain the path idempotents and connect the predecessors.** Let `R m`
be subalgebras of the endomorphism algebras of the tensor powers of the object of a Pieri
system such that: `f ▷ X` is in `R (m + 1)` for every `f` in `R m`; the idempotents
`P.proj m i p ≫ P.incl m i p` of all paths are in `R m`; and for two different predecessors
`i`, `i'` of a label `j` of level `m + 1` there are a path `p` to `i`, a path `q` to `i'` and an
element `x` of `R (m + 1)` whose component from the copy of the object of `j` along `p` to its
copy along `q` is not zero. Then every `R m` is the whole endomorphism algebra. -/
theorem subalgebra_eq_top (R : ∀ m, Subalgebra k (End (lpow X m)))
    (hι : ∀ (m : ℕ) (f : lpow X m ⟶ lpow X m), (f : End (lpow X m)) ∈ R m →
      (f ▷ X : End (lpow X (m + 1))) ∈ R (m + 1))
    (hidem : ∀ (m : ℕ) (i : I m) (p : P.Path m i),
      (P.proj m i p ≫ P.incl m i p : End (lpow X m)) ∈ R m)
    (hswap : ∀ (m : ℕ) (j : I (m + 1)) (i i' : {i : I m // edge m i j}), i ≠ i' →
      ∃ (p : P.Path m i.1) (q : P.Path m i'.1) (x : lpow X (m + 1) ⟶ lpow X (m + 1)),
        (x : End (lpow X (m + 1))) ∈ R (m + 1) ∧
          P.incl (m + 1) j ⟨i, p⟩ ≫ x ≫ P.proj (m + 1) j ⟨i', q⟩ ≠ 0) (m : ℕ) :
    R m = ⊤ := by
  refine P.subalgebra_eq_top_of_proj_comp_incl_mem (R m) ?_
  induction m with
  | zero =>
    intro i p q
    have hpq : p = q := Subsingleton.elim p q
    rw [← hpq]
    exact hidem 0 i p
  | succ m ih =>
    -- matrix units of two paths through the same predecessor
    have hsame : ∀ (j : I (m + 1)) (i : {i : I m // edge m i j}) (p q : P.Path m i.1),
        (P.proj (m + 1) j ⟨i, p⟩ ≫ P.incl (m + 1) j ⟨i, q⟩ : End (lpow X (m + 1))) ∈
          R (m + 1) := by
      intro j i p q
      have e1 : P.proj (m + 1) j ⟨i, p⟩ ≫ P.incl (m + 1) j ⟨i, q⟩ =
          (P.proj (m + 1) j ⟨i, p⟩ ≫ P.incl (m + 1) j ⟨i, p⟩) ≫
            (P.proj m i.1 p ≫ P.incl m i.1 q) ▷ X := by
        simp only [incl_succ, proj_succ, Category.assoc]
        rw [← comp_whiskerRight, ← Category.assoc (P.incl m i.1 p), incl_proj_self,
          Category.id_comp]
      rw [e1]
      exact (R (m + 1)).mul_mem (hι m _ (ih i.1 p q)) (hidem (m + 1) j ⟨i, p⟩)
    intro j p' q'
    obtain ⟨i, p⟩ := p'
    obtain ⟨i', q⟩ := q'
    by_cases hi : i = i'
    · subst hi
      exact hsame j i p q
    · obtain ⟨p₀, q₀, x, hx, hne⟩ := hswap m j i i' hi
      have hc : P.coeff (P.incl (m + 1) j ⟨i, p₀⟩ ≫ x ≫ P.proj (m + 1) j ⟨i', q₀⟩) ≠ 0 := by
        intro h0
        apply hne
        rw [← P.coeff_smul_id (P.incl (m + 1) j ⟨i, p₀⟩ ≫ x ≫ P.proj (m + 1) j ⟨i', q₀⟩), h0,
          zero_smul]
      -- the matrix unit of the two chosen paths
      have hmid : (P.proj (m + 1) j ⟨i, p₀⟩ ≫ P.incl (m + 1) j ⟨i', q₀⟩ :
          End (lpow X (m + 1))) ∈ R (m + 1) := by
        have e2 : P.proj (m + 1) j ⟨i, p₀⟩ ≫ P.incl (m + 1) j ⟨i', q₀⟩ =
            (P.coeff (P.incl (m + 1) j ⟨i, p₀⟩ ≫ x ≫ P.proj (m + 1) j ⟨i', q₀⟩))⁻¹ •
              ((P.proj (m + 1) j ⟨i, p₀⟩ ≫ P.incl (m + 1) j ⟨i, p₀⟩) ≫ x ≫
                (P.proj (m + 1) j ⟨i', q₀⟩ ≫ P.incl (m + 1) j ⟨i', q₀⟩)) := by
          have e3 : (P.proj (m + 1) j ⟨i, p₀⟩ ≫ P.incl (m + 1) j ⟨i, p₀⟩) ≫ x ≫
              (P.proj (m + 1) j ⟨i', q₀⟩ ≫ P.incl (m + 1) j ⟨i', q₀⟩) =
              P.proj (m + 1) j ⟨i, p₀⟩ ≫
                (P.incl (m + 1) j ⟨i, p₀⟩ ≫ x ≫ P.proj (m + 1) j ⟨i', q₀⟩) ≫
                  P.incl (m + 1) j ⟨i', q₀⟩ := by
            simp only [Category.assoc]
          rw [e3, ← P.coeff_smul_id (P.incl (m + 1) j ⟨i, p₀⟩ ≫ x ≫ P.proj (m + 1) j ⟨i', q₀⟩),
            Linear.smul_comp, Linear.comp_smul, Category.id_comp, coeff_smul, smul_smul,
            inv_mul_cancel₀ hc, one_smul]
        rw [e2]
        refine (R (m + 1)).smul_mem ?_ _
        exact (R (m + 1)).mul_mem ((R (m + 1)).mul_mem (hidem (m + 1) j ⟨i', q₀⟩) hx)
          (hidem (m + 1) j ⟨i, p₀⟩)
      have e4 : P.proj (m + 1) j ⟨i, p⟩ ≫ P.incl (m + 1) j ⟨i', q⟩ =
          (P.proj (m + 1) j ⟨i, p⟩ ≫ P.incl (m + 1) j ⟨i, p₀⟩) ≫
            (P.proj (m + 1) j ⟨i, p₀⟩ ≫ P.incl (m + 1) j ⟨i', q₀⟩) ≫
              (P.proj (m + 1) j ⟨i', q₀⟩ ≫ P.incl (m + 1) j ⟨i', q⟩) :=
        ((congrArg (fun g => (P.proj (m + 1) j ⟨i, p⟩ ≫ P.incl (m + 1) j ⟨i, p₀⟩) ≫ g)
          (P.proj_comp_incl_comp (m := m + 1) (i := j) ⟨i, p₀⟩ ⟨i', q₀⟩ ⟨i', q⟩)).trans
            (P.proj_comp_incl_comp (m := m + 1) (i := j) ⟨i, p⟩ ⟨i, p₀⟩ ⟨i', q⟩)).symm
      rw [e4]
      exact (R (m + 1)).mul_mem ((R (m + 1)).mul_mem (hsame j i' q₀ q) hmid) (hsame j i p p₀)

end PieriSystem

end KazhdanWenzl
