import Canon.MonopoleFloer.FloerComplex
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Homology and cohomology of a finite complex over a principal ideal domain

A map of square zero of a finite free module over a principal ideal domain has a matrix with at
most one entry in each row and column.  So it is conjugate to its dual, and the homology of a
matrix of square zero is isomorphic to that of its transpose.

## Main results

* `FurtherTheory.exists_equiv_dualMap`: a map of square zero is conjugate to its dual.
* `FurtherTheory.nonempty_matrixHomology_transpose`: the homology of the transpose of a matrix.
-/

open Module MonopoleFloer

namespace FurtherTheory

variable {R : Type*} [CommRing R]

section Conjugate

variable {M M' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

/-- Conjugate maps have isomorphic homology. -/
theorem nonempty_homology_equiv {f : M →ₗ[R] M} {f' : M' →ₗ[R] M'} (e : M ≃ₗ[R] M')
    (h : ∀ x, e (f x) = f' (e x)) :
    Nonempty ((↥(LinearMap.ker f) ⧸ (LinearMap.range f).submoduleOf (LinearMap.ker f)) ≃ₗ[R]
      (↥(LinearMap.ker f') ⧸ (LinearMap.range f').submoduleOf (LinearMap.ker f'))) := by
  have hker : (LinearMap.ker f).map e.toLinearMap = LinearMap.ker f' := by
    ext x
    obtain ⟨x, rfl⟩ := e.surjective x
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, LinearMap.mem_ker,
      LinearMap.mem_ker, ← h, map_eq_zero_iff _ e.injective]
  refine ⟨Submodule.Quotient.equiv _ _
    ((e.submoduleMap _).trans (LinearEquiv.ofEq _ _ hker)) ?_⟩
  ext ⟨x, hx⟩
  rw [Submodule.mem_map_equiv]
  simp only [Submodule.submoduleOf, Submodule.mem_comap, LinearMap.mem_range]
  refine ⟨fun ⟨y, hy⟩ => ⟨e y, ?_⟩, fun ⟨y, hy⟩ => ⟨e.symm y, e.injective ?_⟩⟩
  · rw [← h, hy]
    exact e.apply_symm_apply x
  · rw [h, LinearEquiv.apply_symm_apply, hy]
    exact (e.apply_symm_apply x).symm

end Conjugate

section Dual

variable [IsDomain R] [IsPrincipalIdealRing R] {M : Type*} [AddCommGroup M] [Module R M]
  [Module.Free R M] [Module.Finite R M]

/-- A map of square zero has a basis in which each vector goes to zero or to a multiple of a basis
vector of its kernel, no two to multiples of the same one. -/
theorem exists_basis_of_sq_eq_zero {f : M →ₗ[R] M} (hf : ∀ x, f (f x) = 0) :
    ∃ (m n : ℕ) (b : Basis (Fin m ⊕ Fin n) R M) (g : Fin n ↪ Fin m) (a : Fin n → R),
      (∀ i, f (b (.inl i)) = 0) ∧ ∀ j, f (b (.inr j)) = a j • b (.inl (g j)) := by
  obtain ⟨m, n, bM, bN, g, a, hs⟩ := (LinearMap.range f).smithNormalFormOfLE
    (Module.Free.chooseBasis R M) (LinearMap.ker f) (by rintro _ ⟨x, rfl⟩; exact hf x)
  have hc : ∀ j, ∃ x, f x = (bN j : ↥(LinearMap.ker f)) := fun j => (bN j).2
  choose c hc using hc
  have hc' : ∀ j, f (c j) = a j • (bM (g j) : M) := fun j => by rw [hc, hs]; rfl
  have hker : ∀ i, f (bM i : M) = 0 := fun i => (bM i).2
  have hsum : ∀ y : Fin n → R, f (∑ j, y j • c j) = ((∑ j, y j • bN j :
      ↥((LinearMap.range f).comap (LinearMap.ker f).subtype)) : ↥(LinearMap.ker f)) := fun y => by
    simp [hc]
  let v : Fin m ⊕ Fin n → M := Sum.elim (fun i => (bM i : M)) c
  have hli : LinearIndependent R v := by
    rw [Fintype.linearIndependent_iff]
    intro y hy
    rw [Fintype.sum_sum_type] at hy
    have h1 : f (∑ j, y (.inr j) • c j) = 0 := by
      have := congrArg f hy
      simpa [v, hker] using this
    rw [hsum] at h1
    have h2 : ∀ j, y (.inr j) = 0 := by
      refine Fintype.linearIndependent_iff.1 bN.linearIndependent (fun j => y (.inr j)) ?_
      exact Subtype.ext (Subtype.ext h1)
    have h3 : ∀ i, y (.inl i) = 0 := by
      refine Fintype.linearIndependent_iff.1 bM.linearIndependent (fun i => y (.inl i)) ?_
      refine Subtype.ext ?_
      simpa [v, h2] using hy
    rintro (i | j)
    exacts [h3 i, h2 j]
  have hsp : ⊤ ≤ Submodule.span R (Set.range v) := by
    rintro x -
    have hx : f x ∈ LinearMap.ker f := hf x
    let z : ↥((LinearMap.range f).comap (LinearMap.ker f).subtype) := ⟨⟨f x, hx⟩, x, rfl⟩
    have hz : f (∑ j, bN.repr z j • c j) = f x := by
      rw [hsum, bN.sum_repr]
    have hd : x - ∑ j, bN.repr z j • c j ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker, map_sub, hz, sub_self]
    have hd' := congrArg Subtype.val (bM.sum_repr ⟨_, hd⟩)
    rw [← sub_add_cancel x (∑ j, bN.repr z j • c j)]
    refine add_mem ?_ (sum_mem fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨.inr j, rfl⟩))
    change _ = x - ∑ j, bN.repr z j • c j at hd'
    rw [← hd']
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl i, rfl⟩)
  refine ⟨m, n, Basis.mk hli hsp, g, a, fun i => ?_, fun j => ?_⟩
  · rw [Basis.mk_apply]
    exact hker i
  · rw [Basis.mk_apply, Basis.mk_apply]
    exact hc' j

/-- **A map of square zero is conjugate to its dual.** -/
theorem exists_equiv_dualMap {f : M →ₗ[R] M} (hf : ∀ x, f (f x) = 0) :
    ∃ e : Module.Dual R M ≃ₗ[R] M, ∀ x, e (f.dualMap x) = f (e x) := by
  classical
  obtain ⟨m, n, b, g, a, h1, h2⟩ := exists_basis_of_sq_eq_zero hf
  -- The permutation exchanges a basis vector outside the kernel with the one below its image.
  let s : Fin m ⊕ Fin n → Fin m ⊕ Fin n :=
    Sum.elim (fun i => if h : ∃ j, g j = i then .inr h.choose else .inl i) fun j => .inl (g j)
  have hsg : ∀ j, s (.inl (g j)) = .inr j := fun j => by
    have h : ∃ j', g j' = g j := ⟨j, rfl⟩
    change (if h : ∃ j', g j' = g j then Sum.inr h.choose else Sum.inl (g j)) = _
    rw [dif_pos h, g.injective h.choose_spec]
  have hsn : ∀ i, (¬ ∃ j, g j = i) → s (.inl i) = .inl i := fun i h => dif_neg h
  have hs : Function.Involutive s := by
    rintro (i | j)
    · by_cases h : ∃ j, g j = i
      · obtain ⟨j, rfl⟩ := h
        rw [hsg]
        rfl
      · rw [hsn i h, hsn i h]
    · exact hsg j
  refine ⟨b.dualBasis.equiv b hs.toPerm, fun x => ?_⟩
  refine LinearMap.congr_fun (f := (b.dualBasis.equiv b hs.toPerm).toLinearMap ∘ₗ f.dualMap)
    (g := f ∘ₗ (b.dualBasis.equiv b hs.toPerm).toLinearMap) (b.dualBasis.ext fun i => ?_) x
  have hd : ∀ φ : Module.Dual R M, φ = ∑ i, φ (b i) • b.dualBasis i := fun φ => by
    refine b.ext fun i => ?_
    simp
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Basis.equiv_apply]
  rw [hd (f.dualMap (b.dualBasis i)), map_sum]
  simp only [map_smul, Basis.equiv_apply, LinearMap.dualMap_apply, Fintype.sum_sum_type, h1, h2,
    map_zero, zero_smul, Finset.sum_const_zero, zero_add]
  rcases i with i | j
  · by_cases h : ∃ j, g j = i
    · obtain ⟨j, rfl⟩ := h
      rw [Finset.sum_eq_single j]
      · simp [hs.coe_toPerm, hsg, h2, show s (.inr j) = .inl (g j) from rfl]
      · intro j' _ hj
        simp [g.injective.ne hj]
      · simp
    · rw [hs.coe_toPerm, hsn i h, h1]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj : g j ≠ i := fun h' => h ⟨j, h'⟩
      simp [hj]
  · rw [hs.coe_toPerm, show s (.inr j) = .inl (g j) from rfl, h1]
    simp

end Dual

section Matrix

variable {G : Type*} [Finite G]

/-- The map of the transpose of a matrix is the dual of its map. -/
theorem exists_equiv_transpose (k : G → G → R) : ∃ e : (G →₀ R) ≃ₗ[R] Module.Dual R (G →₀ R),
    ∀ x, e (matrixEndomorphism (fun x y => k y x) x) = (matrixEndomorphism k).dualMap (e x) := by
  classical
  have := Fintype.ofFinite G
  let b : Basis G R (G →₀ R) := Finsupp.basisSingleOne
  have hs : ∀ (k : G → G → R) (x : G), matrixEndomorphism k (Finsupp.single x 1) =
      ∑ y, k x y • Finsupp.single y (1 : R) := fun k x => by
    simp [matrixEndomorphism, finsum_eq_sum_of_fintype]
  refine ⟨b.equiv b.dualBasis (Equiv.refl G), fun x => ?_⟩
  refine LinearMap.congr_fun
    (f := (b.equiv b.dualBasis (Equiv.refl G)).toLinearMap ∘ₗ matrixEndomorphism fun x y => k y x)
    (g := (matrixEndomorphism k).dualMap ∘ₗ (b.equiv b.dualBasis (Equiv.refl G)).toLinearMap)
    (b.ext fun x => b.ext fun y => ?_) x
  have hb : ∀ x, b x = Finsupp.single x 1 := fun x => rfl
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Basis.equiv_apply, LinearMap.dualMap_apply,
    Equiv.refl_apply]
  rw [hb x, hs, hb y, hs, map_sum, LinearMap.sum_apply, map_sum]
  simp only [map_smul, LinearMap.smul_apply, ← hb, Basis.equiv_apply, Equiv.refl_apply,
    Basis.dualBasis_apply_self]
  simp

/-- **Homology and cohomology.**  Over a principal ideal domain the homology of the transpose of a
finite matrix of square zero is isomorphic to the homology of the matrix. -/
theorem nonempty_matrixHomology_transpose [IsDomain R] [IsPrincipalIdealRing R] {k : G → G → R}
    (hk : ∀ x, matrixEndomorphism k (matrixEndomorphism k x) = 0) :
    Nonempty (matrixHomology (fun x y => k y x) ≃ₗ[R] matrixHomology k) := by
  obtain ⟨e, he⟩ := exists_equiv_transpose k
  obtain ⟨e', he'⟩ := exists_equiv_dualMap hk
  exact nonempty_homology_equiv (e.trans e') fun x => by
    rw [LinearEquiv.trans_apply, he, he', LinearEquiv.trans_apply]

end Matrix

end FurtherTheory
