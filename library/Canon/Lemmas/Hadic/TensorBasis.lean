/-
Coordinates in a topological basis, and the topological basis of a completed tensor product.
-/
import Canon.Hadic.Basic
import Canon.Lemmas.Hadic.Sum
import Canon.Lemmas.Hadic.Linear

/-!
# Coordinates in a topological basis and completed tensor products

Let `V` be a module over the power series ring `k⟦X⟧` with a topological basis `e`: every
element of `V` is the sum of a unique `0`-convergent combination `∑ aᵢ eᵢ`.  The coefficients
are linear in the element; this file names them and draws the first consequences: an element
is a multiple of `Xⁿ` exactly when all its coordinates are, and `V` has no `X`-torsion.

For two `k⟦X⟧`-algebras `A` and `B` with topological bases `e` and `f`, the elements
`e i ⊗̂ f j` form a topological basis of the completed tensor product `A ⊗̂ B`.  In particular
`A ⊗̂ B` has no `X`-torsion, and the statement can be iterated to completed tensor products of
several factors.

## Main results

* `Hadic.IsTopologicalBasis.coord`: the coordinates in a topological basis, a linear map.
* `Hadic.IsTopologicalBasis.exists_eq_X_pow_smul_iff`: divisibility by `Xⁿ` is read on the
  coordinates.
* `Hadic.IsTopologicalBasis.eq_zero_of_X_pow_smul_eq_zero`: there is no `X`-torsion.
* `Hadic.IsTopologicalBasis.tmul`: the topological basis `e i ⊗̂ f j` of `A ⊗̂ B`.
-/

open PowerSeries TensorProduct

namespace Hadic

namespace IsTopologicalBasis

variable {k : Type*} [CommRing k]

section Module

variable {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V] {ι : Type*} {e : ι → V}

/-- The family of coordinates of an element in a topological basis, as a plain function. -/
noncomputable def coordFun (he : IsTopologicalBasis k e) (x : V) : ι → k⟦X⟧ :=
  (he.existsUnique_coord x).exists.choose

/-- The coordinates of an element form a `0`-convergent family whose combination with the
basis has the element as its sum. -/
theorem coordFun_spec (he : IsTopologicalBasis k e) (x : V) :
    IsZeroConvergent k (he.coordFun x) ∧ HasSum k (fun i => he.coordFun x i • e i) x :=
  (he.existsUnique_coord x).exists.choose_spec

/-- A `0`-convergent family of coefficients whose combination with the basis has sum `x` is
the family of coordinates of `x`. -/
theorem coordFun_eq (he : IsTopologicalBasis k e) {x : V} {a : ι → k⟦X⟧}
    (ha : IsZeroConvergent k a) (hs : HasSum k (fun i => a i • e i) x) : he.coordFun x = a :=
  (he.existsUnique_coord x).unique (he.coordFun_spec x) ⟨ha, hs⟩

/-- The coordinates in a topological basis: the linear map sending an element of `V` to the
unique `0`-convergent family `a` with `x = ∑ aᵢ eᵢ`. -/
noncomputable def coord (he : IsTopologicalBasis k e) : V →ₗ[k⟦X⟧] (ι → k⟦X⟧) where
  toFun := he.coordFun
  map_add' x y := by
    refine he.coordFun_eq (((he.coordFun_spec x).1).add k (he.coordFun_spec y).1) ?_
    have h := ((he.coordFun_spec x).2).add k (he.coordFun_spec y).2
    have hfun : (fun i => (he.coordFun x + he.coordFun y) i • e i) =
        (fun i => he.coordFun x i • e i) + fun i => he.coordFun y i • e i := by
      funext i
      simp [add_smul]
    rw [hfun]
    exact h
  map_smul' r x := by
    refine he.coordFun_eq (((he.coordFun_spec x).1).smul k r) ?_
    have h := ((he.coordFun_spec x).2).smul k r
    have hfun : (fun i => (r • he.coordFun x) i • e i) =
        r • fun i => he.coordFun x i • e i := by
      funext i
      simp [mul_smul]
    rw [RingHom.id_apply, hfun]
    exact h

/-- The coordinates of an element form a `0`-convergent family. -/
theorem isZeroConvergent_coord (he : IsTopologicalBasis k e) (x : V) :
    IsZeroConvergent k (he.coord x) :=
  (he.coordFun_spec x).1

/-- Every element is the sum of the combination of the basis with its coordinates. -/
theorem hasSum_coord (he : IsTopologicalBasis k e) (x : V) :
    HasSum k (fun i => he.coord x i • e i) x :=
  (he.coordFun_spec x).2

/-- A `0`-convergent family of coefficients whose combination with the basis has sum `x` is
the family of coordinates of `x`. -/
theorem coord_eq (he : IsTopologicalBasis k e) {x : V} {a : ι → k⟦X⟧}
    (ha : IsZeroConvergent k a) (hs : HasSum k (fun i => a i • e i) x) : he.coord x = a :=
  he.coordFun_eq ha hs

/-- The coordinates of a member of the basis: `1` at its own index and `0` elsewhere. -/
theorem coord_basis [DecidableEq ι] (he : IsTopologicalBasis k e) (i : ι) :
    he.coord (e i) = Pi.single i 1 := by
  refine he.coord_eq (isZeroConvergent_of_eq_zero k {i} fun j hj => ?_) ?_
  · rw [Pi.single_eq_of_ne (by simpa using hj)]
  · have h := hasSum_of_eq_zero k {i} (x := fun j => (Pi.single i 1 : ι → k⟦X⟧) j • e j)
      fun j hj => by
        rw [Pi.single_eq_of_ne (by simpa using hj), zero_smul]
    simpa using h

/-- An element is determined by its coordinates. -/
theorem coord_injective (he : IsTopologicalBasis k e) : Function.Injective he.coord := by
  intro x y hxy
  have := he.isAdicComplete
  have hy := he.hasSum_coord y
  rw [← hxy] at hy
  exact (he.hasSum_coord x).unique k hy

/-- An element is a multiple of `Xⁿ` exactly when all its coordinates are. -/
theorem exists_eq_X_pow_smul_iff (he : IsTopologicalBasis k e) {n : ℕ} {x : V} :
    (∃ y : V, x = (X ^ n : k⟦X⟧) • y) ↔
      ∀ i, ∃ r : k⟦X⟧, he.coord x i = (X ^ n : k⟦X⟧) • r := by
  have := he.isAdicComplete
  constructor
  · rintro ⟨y, rfl⟩ i
    exact ⟨he.coord y i, by rw [map_smul, Pi.smul_apply]⟩
  · intro h
    choose r hr using h
    have hr' : he.coord x = (X ^ n : k⟦X⟧) • r := funext hr
    have hr0 : IsZeroConvergent k r := by
      refine isZeroConvergent_of_X_pow_smul k n ?_
      rw [← hr']
      exact he.isZeroConvergent_coord x
    obtain ⟨y, hy⟩ := (hr0.smul_right k e).exists_hasSum k
    refine ⟨y, (he.hasSum_coord x).unique k ?_⟩
    have h2 := hy.smul k (X ^ n : k⟦X⟧)
    have hfun : (fun i => he.coord x i • e i) = (X ^ n : k⟦X⟧) • fun i => r i • e i := by
      funext i
      rw [hr i, Pi.smul_apply, smul_assoc]
    rw [hfun]
    exact h2

/-- A module with a topological basis has no `X`-torsion. -/
theorem eq_zero_of_X_pow_smul_eq_zero (he : IsTopologicalBasis k e) {n : ℕ} {x : V}
    (h : (X ^ n : k⟦X⟧) • x = 0) : x = 0 := by
  refine he.coord_injective ?_
  rw [map_zero]
  funext i
  have h1 : he.coord ((X ^ n : k⟦X⟧) • x) i = 0 := by rw [h, map_zero, Pi.zero_apply]
  rw [map_smul, Pi.smul_apply, smul_eq_mul] at h1
  rw [Pi.zero_apply]
  refine X_pow_mul_cancel (k := n) ?_
  rw [h1, mul_zero]

end Module

section Tensor

variable {A B : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B] [Algebra k⟦X⟧ B] {ι κ : Type*}
  {e : ι → A} {f : κ → B}

/-- The coordinate forms on a completed tensor product `A ⊗̂ B` attached to topological bases
`e` of `A` and `f` of `B`: the form at `(i, j)` is the completed tensor product of the `i`-th
coordinate on `A` and the `j`-th coordinate on `B`. -/
noncomputable def tensorCoord (he : IsTopologicalBasis k e) (hf : IsTopologicalBasis k f)
    (p : ι × κ) : completedTensor k A B →ₗ[k⟦X⟧] k⟦X⟧ :=
  completedTensorForm k ((LinearMap.proj p.1).comp he.coord) ((LinearMap.proj p.2).comp hf.coord)

/-- The coordinate form at `(i, j)` sends `a ⊗̂ b` to the product of the `i`-th coordinate of
`a` and the `j`-th coordinate of `b`. -/
theorem tensorCoord_tmul (he : IsTopologicalBasis k e) (hf : IsTopologicalBasis k f)
    (p : ι × κ) (a : A) (b : B) :
    tensorCoord he hf p (Hadic.tmul k a b) = he.coord a p.1 * hf.coord b p.2 := by
  rw [tensorCoord, completedTensorForm_tmul]
  rfl

/-- The coordinate form at `p` takes the value `1` at the `p`-th element `e i ⊗̂ f j` and `0`
at the others. -/
theorem tensorCoord_tmul_self [DecidableEq ι] [DecidableEq κ] (he : IsTopologicalBasis k e)
    (hf : IsTopologicalBasis k f) (p q : ι × κ) :
    tensorCoord he hf p (Hadic.tmul k (e q.1) (f q.2)) = if q = p then 1 else 0 := by
  rw [tensorCoord_tmul, he.coord_basis, hf.coord_basis]
  by_cases h : q = p
  · subst h
    simp
  · rw [if_neg h]
    by_cases h1 : q.1 = p.1
    · have h2 : q.2 ≠ p.2 := fun h2 => h (Prod.ext h1 h2)
      rw [Pi.single_eq_of_ne (Ne.symm h2), mul_zero]
    · rw [Pi.single_eq_of_ne (Ne.symm h1), zero_mul]

/-- Modulo `Xⁿ`, the image in `A ⊗̂ B` of an element of `A ⊗ B` is a finite combination of the
`e i ⊗̂ f j` with its coordinates as coefficients, and the coordinates outside a finite set are
multiples of `Xⁿ`. -/
theorem exists_finset_toCompletion_sub (he : IsTopologicalBasis k e)
    (hf : IsTopologicalBasis k f) (s : A ⊗[k⟦X⟧] B) (n : ℕ) :
    ∃ F : Finset (ι × κ),
      (∀ p, p ∉ F → ∃ r : k⟦X⟧,
        tensorCoord he hf p (toCompletion k (A ⊗[k⟦X⟧] B) s) = (X ^ n : k⟦X⟧) • r) ∧
      ∀ G : Finset (ι × κ), F ⊆ G → ∃ y : completedTensor k A B,
        toCompletion k (A ⊗[k⟦X⟧] B) s -
          ∑ p ∈ G, tensorCoord he hf p (toCompletion k (A ⊗[k⟦X⟧] B) s) •
            Hadic.tmul k (e p.1) (f p.2) = (X ^ n : k⟦X⟧) • y := by
  classical
  induction s using TensorProduct.induction_on with
  | zero =>
    exact ⟨∅, fun p _ => ⟨0, by simp⟩, fun G _ => ⟨0, by simp⟩⟩
  | tmul a b =>
    obtain ⟨Fa, hFa⟩ := (isZeroConvergent_iff k).1 (he.isZeroConvergent_coord a) n
    obtain ⟨Fa', hFa'⟩ := he.hasSum_coord a n
    obtain ⟨Fb, hFb⟩ := (isZeroConvergent_iff k).1 (hf.isZeroConvergent_coord b) n
    obtain ⟨Fb', hFb'⟩ := hf.hasSum_coord b n
    obtain ⟨ya, hya⟩ := hFa' (Fa ∪ Fa') Finset.subset_union_right
    obtain ⟨yb, hyb⟩ := hFb' (Fb ∪ Fb') Finset.subset_union_right
    beta_reduce at hya hyb
    have hcoord : ∀ p : ι × κ, tensorCoord he hf p (toCompletion k (A ⊗[k⟦X⟧] B) (a ⊗ₜ b)) =
        he.coord a p.1 * hf.coord b p.2 := fun p => tensorCoord_tmul he hf p a b
    have hout : ∀ p : ι × κ, p ∉ (Fa ∪ Fa') ×ˢ (Fb ∪ Fb') → ∃ r : k⟦X⟧,
        tensorCoord he hf p (toCompletion k (A ⊗[k⟦X⟧] B) (a ⊗ₜ b)) = (X ^ n : k⟦X⟧) • r := by
      intro p hp
      rw [hcoord]
      by_cases h1 : p.1 ∈ Fa ∪ Fa'
      · have h2 : p.2 ∉ Fb := fun h2 =>
          hp (Finset.mem_product.2 ⟨h1, Finset.mem_union_left _ h2⟩)
        obtain ⟨r, hr⟩ := hFb p.2 h2
        exact ⟨he.coord a p.1 * r, by rw [hr, smul_eq_mul, smul_eq_mul]; ring⟩
      · have h2 : p.1 ∉ Fa := fun h2 => h1 (Finset.mem_union_left _ h2)
        obtain ⟨r, hr⟩ := hFa p.1 h2
        exact ⟨r * hf.coord b p.2, by rw [hr, smul_eq_mul, smul_eq_mul]; ring⟩
    refine ⟨(Fa ∪ Fa') ×ˢ (Fb ∪ Fb'), hout, fun G hG => ?_⟩
    -- the part of the sum over the product of the two finite sets
    have hprod : (a ⊗ₜ[k⟦X⟧] b : A ⊗[k⟦X⟧] B) -
        ∑ p ∈ (Fa ∪ Fa') ×ˢ (Fb ∪ Fb'),
          (he.coord a p.1 * hf.coord b p.2) • (e p.1 ⊗ₜ[k⟦X⟧] f p.2) =
        (X ^ n : k⟦X⟧) • (ya ⊗ₜ[k⟦X⟧] b +
          (∑ i ∈ Fa ∪ Fa', he.coord a i • e i) ⊗ₜ[k⟦X⟧] yb) := by
      have h1 : ∑ p ∈ (Fa ∪ Fa') ×ˢ (Fb ∪ Fb'),
          (he.coord a p.1 * hf.coord b p.2) • (e p.1 ⊗ₜ[k⟦X⟧] f p.2) =
          (∑ i ∈ Fa ∪ Fa', he.coord a i • e i) ⊗ₜ[k⟦X⟧]
            (∑ j ∈ Fb ∪ Fb', hf.coord b j • f j) := by
        rw [Finset.sum_product, TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [TensorProduct.smul_tmul_smul]
      rw [h1, smul_add, TensorProduct.smul_tmul', ← TensorProduct.tmul_smul, ← hya, ← hyb,
        TensorProduct.sub_tmul, TensorProduct.tmul_sub]
      abel
    -- the terms of the sum outside the product are multiples of `Xⁿ`
    have hrest : ∃ z : completedTensor k A B,
        ∑ p ∈ G \ ((Fa ∪ Fa') ×ˢ (Fb ∪ Fb')),
          tensorCoord he hf p (toCompletion k (A ⊗[k⟦X⟧] B) (a ⊗ₜ b)) •
            Hadic.tmul k (e p.1) (f p.2) = (X ^ n : k⟦X⟧) • z := by
      refine exists_sum_eq_smul k _ fun p hp => ?_
      obtain ⟨r, hr⟩ := hout p (Finset.mem_sdiff.1 hp).2
      exact ⟨r • Hadic.tmul k (e p.1) (f p.2), by rw [hr, smul_assoc]⟩
    obtain ⟨z, hz⟩ := hrest
    refine ⟨toCompletion k (A ⊗[k⟦X⟧] B) (ya ⊗ₜ[k⟦X⟧] b +
      (∑ i ∈ Fa ∪ Fa', he.coord a i • e i) ⊗ₜ[k⟦X⟧] yb) - z, ?_⟩
    rw [← Finset.sum_sdiff hG, hz, smul_sub, ← map_smul, ← hprod, map_sub, map_sum]
    have hterm : ∀ p ∈ (Fa ∪ Fa') ×ˢ (Fb ∪ Fb'),
        tensorCoord he hf p (toCompletion k (A ⊗[k⟦X⟧] B) (a ⊗ₜ b)) •
          Hadic.tmul k (e p.1) (f p.2) =
        toCompletion k (A ⊗[k⟦X⟧] B)
          ((he.coord a p.1 * hf.coord b p.2) • (e p.1 ⊗ₜ[k⟦X⟧] f p.2)) := fun p _ => by
      rw [hcoord, map_smul]
      rfl
    rw [Finset.sum_congr rfl hterm]
    abel
  | add s t hs ht =>
    obtain ⟨Fs, hFs, hGs⟩ := hs
    obtain ⟨Ft, hFt, hGt⟩ := ht
    refine ⟨Fs ∪ Ft, fun p hp => ?_, fun G hG => ?_⟩
    · obtain ⟨r, hr⟩ := hFs p fun h => hp (Finset.mem_union_left _ h)
      obtain ⟨r', hr'⟩ := hFt p fun h => hp (Finset.mem_union_right _ h)
      exact ⟨r + r', by rw [map_add, map_add, hr, hr', smul_add]⟩
    · obtain ⟨y, hy⟩ := hGs G (Finset.union_subset_left hG)
      obtain ⟨y', hy'⟩ := hGt G (Finset.union_subset_right hG)
      refine ⟨y + y', ?_⟩
      rw [smul_add, ← hy, ← hy']
      simp only [map_add, add_smul, Finset.sum_add_distrib]
      abel

/-- Every element of `A ⊗̂ B` is the sum of the combination of the elements `e i ⊗̂ f j` with
its coordinate forms as coefficients, a `0`-convergent family. -/
theorem tensorCoord_spec (he : IsTopologicalBasis k e) (hf : IsTopologicalBasis k f)
    (x : completedTensor k A B) :
    IsZeroConvergent k (fun p => tensorCoord he hf p x) ∧
      HasSum k (fun p : ι × κ => tensorCoord he hf p x • Hadic.tmul k (e p.1) (f p.2)) x := by
  constructor
  · refine (isZeroConvergent_iff k).2 fun n => ?_
    obtain ⟨s, y, rfl⟩ := exists_eq_toCompletion_add_smul k (A ⊗[k⟦X⟧] B) x n
    obtain ⟨F, hF, -⟩ := exists_finset_toCompletion_sub he hf s n
    refine ⟨F, fun p hp => ?_⟩
    obtain ⟨r, hr⟩ := hF p hp
    exact ⟨r + tensorCoord he hf p y, by rw [map_add, map_smul, hr, smul_add]⟩
  · intro n
    obtain ⟨s, y, rfl⟩ := exists_eq_toCompletion_add_smul k (A ⊗[k⟦X⟧] B) x n
    obtain ⟨F, -, hF⟩ := exists_finset_toCompletion_sub he hf s n
    refine ⟨F, fun G hG => ?_⟩
    obtain ⟨z, hz⟩ := hF G hG
    refine ⟨z + y - ∑ p ∈ G, tensorCoord he hf p y • Hadic.tmul k (e p.1) (f p.2), ?_⟩
    rw [smul_sub, smul_add, ← hz, Finset.smul_sum]
    simp only [map_add, map_smul, add_smul, Finset.sum_add_distrib, smul_assoc]
    abel

/-- **Topological basis of a completed tensor product.**  If `e` is a topological basis of
the `k⟦X⟧`-algebra `A` and `f` one of `B`, then the elements `e i ⊗̂ f j` form a topological
basis of the completed tensor product `A ⊗̂ B`; the coordinates are the forms `tensorCoord`. -/
theorem tmul (he : IsTopologicalBasis k e) (hf : IsTopologicalBasis k f) :
    IsTopologicalBasis k
      (fun p : ι × κ => (Hadic.tmul k (e p.1) (f p.2) : completedTensor k A B)) := by
  classical
  refine ⟨inferInstance, fun x => ⟨fun p => tensorCoord he hf p x, tensorCoord_spec he hf x, ?_⟩⟩
  rintro a ⟨-, hs⟩
  funext p
  have h1 := hs.map k (tensorCoord he hf p)
  have h2 := hasSum_of_eq_zero k {p}
    (x := fun q => tensorCoord he hf p (a q • Hadic.tmul k (e q.1) (f q.2)))
    fun q hq => by
      rw [map_smul, tensorCoord_tmul_self, if_neg (by simpa using hq), smul_zero]
  rw [Finset.sum_singleton, map_smul, tensorCoord_tmul_self, if_pos rfl, smul_eq_mul,
    mul_one] at h2
  exact h2.unique k h1

/-- The coordinates in the topological basis `e i ⊗̂ f j` of `A ⊗̂ B` are the values of the
coordinate forms `tensorCoord`. -/
theorem coord_tmul (he : IsTopologicalBasis k e) (hf : IsTopologicalBasis k f)
    (x : completedTensor k A B) (p : ι × κ) :
    (he.tmul hf).coord x p = tensorCoord he hf p x := by
  rw [(he.tmul hf).coord_eq (tensorCoord_spec he hf x).1 (tensorCoord_spec he hf x).2]

/-- An element of a completed tensor product `A ⊗̂ B` of algebras with topological bases is
zero when all its coordinate forms vanish. -/
theorem eq_zero_of_tensorCoord_eq_zero (he : IsTopologicalBasis k e)
    (hf : IsTopologicalBasis k f) {x : completedTensor k A B}
    (h : ∀ p, tensorCoord he hf p x = 0) : x = 0 := by
  refine (he.tmul hf).coord_injective ?_
  funext p
  rw [coord_tmul he hf, h, map_zero, Pi.zero_apply]

end Tensor

end IsTopologicalBasis

end Hadic
