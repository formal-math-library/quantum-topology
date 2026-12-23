import Canon.Lemmas.Homology.PageComputation

/-!
# Shifting the index of a filtration, and direct sums over a subfamily of indices

The terms of the spectral sequence of a filtered complex whose filtrations are reindexed by a
shift are the terms of the original one at the shifted index. A direct sum whose terms vanish
outside the image of an injective map of index types is the direct sum over the source of the
map.

* `FilteredComplex.nonempty_page_shift_equiv`: the terms `E_r^p` for shifted filtrations.
* `DirectSum.nonempty_linearEquiv_comap`: a direct sum supported on the image of an injection.
-/

namespace Submodule

variable {R : Type*} [Ring R] {V : Type*} [AddCommGroup V] [Module R V]

/-- Equal submodules have the same quotients by equal submodules. -/
theorem nonempty_quotient_submoduleOf_equiv_of_eq {Z Z' B B' : Submodule R V} (hZ : Z = Z')
    (hB : B = B') : Nonempty ((↥Z ⧸ B.submoduleOf Z) ≃ₗ[R] (↥Z' ⧸ B'.submoduleOf Z')) := by
  subst hZ hB
  exact ⟨LinearEquiv.refl _ _⟩

end Submodule

namespace FilteredComplex

variable {R : Type*} [Ring R]
variable {A B C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]

/-- The submodule `Z_r^p` for filtrations reindexed by a shift. -/
theorem cycles_shift (d : B →ₗ[R] C) (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C)
    (s r p : ℤ) :
    cycles d (fun q => FB (q + s)) (fun q => FC (q + s)) r p = cycles d FB FC r (p + s) := by
  rw [cycles, cycles, show p + r + s = p + s + r by ring]

/-- The denominator of `E_r^p` for filtrations reindexed by a shift. -/
theorem boundaries_shift (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C) (FA : ℤ → Submodule R A)
    (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C) (s r p : ℤ) :
    boundaries dIn dOut (fun q => FA (q + s)) (fun q => FB (q + s)) (fun q => FC (q + s)) r p =
      boundaries dIn dOut FA FB FC r (p + s) := by
  rw [boundaries, boundaries, cycles_shift, cycles_shift, show p + 1 + s = p + s + 1 by ring,
    show p - r + 1 + s = p + s - r + 1 by ring]

/-- The term `E_r^p` for filtrations reindexed by a shift `s` is the term `E_r^(p + s)`. -/
theorem nonempty_page_shift_equiv (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C) (FA : ℤ → Submodule R A)
    (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C) (s r p : ℤ) :
    Nonempty (page dIn dOut (fun q => FA (q + s)) (fun q => FB (q + s)) (fun q => FC (q + s)) r p
      ≃ₗ[R] page dIn dOut FA FB FC r (p + s)) :=
  Submodule.nonempty_quotient_submoduleOf_equiv_of_eq (cycles_shift dOut FB FC s r p)
    (boundaries_shift dIn dOut FA FB FC s r p)

end FilteredComplex

namespace DirectSum

variable {R : Type*} [Semiring R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- A direct sum whose terms vanish outside the image of an injective map of the index types is
linearly equivalent to the direct sum, over the source of the map, of the terms at the
images. -/
theorem nonempty_linearEquiv_comap (A : ι → Type*) [∀ i, AddCommMonoid (A i)]
    [∀ i, Module R (A i)] (f : κ → ι) (hf : Function.Injective f)
    (h : ∀ i, i ∉ Set.range f → Subsingleton (A i)) :
    Nonempty ((⨁ i, A i) ≃ₗ[R] ⨁ k, A (f k)) := by
  let L : (⨁ i, A i) →ₗ[R] ⨁ k, A (f k) :=
    { toFun := DFinsupp.comapDomain f hf
      map_add' := DFinsupp.comapDomain_add f hf
      map_smul' := fun c x => DFinsupp.comapDomain_smul f hf c x }
  have hL : ∀ (x : ⨁ i, A i) (k : κ), L x k = x (f k) := fun x k =>
    DFinsupp.comapDomain_apply f hf x k
  refine ⟨LinearEquiv.ofBijective L ⟨?_, ?_⟩⟩
  · intro x y hxy
    refine DFinsupp.ext fun i => ?_
    by_cases hi : i ∈ Set.range f
    · obtain ⟨k, rfl⟩ := hi
      rw [← hL, ← hL, hxy]
    · have := h i hi
      exact Subsingleton.elim _ _
  · intro y
    induction y using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero L⟩
    | of k v =>
      refine ⟨DirectSum.of A (f k) v, ?_⟩
      exact DFinsupp.comapDomain_single f hf k v
    | add y y' hy hy' =>
      obtain ⟨x, rfl⟩ := hy
      obtain ⟨x', rfl⟩ := hy'
      exact ⟨x + x', map_add L x x'⟩

end DirectSum
