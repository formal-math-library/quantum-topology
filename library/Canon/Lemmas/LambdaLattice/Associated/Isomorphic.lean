import Canon.Lemmas.LambdaLattice.Associated.Basic
import Canon.Lemmas.LambdaLattice.Family

/-!
# Uniqueness and invariance of the λ-lattice associated with `(C, M, X)`

Two λ-lattices associated with the same object, dual and solution of the conjugate equations are
isomorphic, and a λ-lattice isomorphic to an associated one is associated.

* `LambdaLattice.exists_starAlgEquiv_of_tower`: two star-algebras that are unions of images of
  one tower of algebras, by compatible injective homomorphisms, are isomorphic.
* `LambdaLattice.IsAssociated.isomorphic`: uniqueness of the associated λ-lattice.
* `LambdaLattice.IsAssociated.of_isomorphic`: invariance under isomorphism.
-/

universe v u

namespace LambdaLattice

section Tower

variable {𝔄 𝔅 : Type*} {E : ℕ → Type*} {inc : ∀ j, E j → E (j + 1)}

/-- Two families of maps out of a tower that are compatible with the maps of the tower: an
element of a level has, in every higher level, an element with the same two images. -/
theorem exists_map_eq_of_le {φ : ∀ j, E j → 𝔄} {φ' : ∀ j, E j → 𝔅}
    (hinc : ∀ j f, φ (j + 1) (inc j f) = φ j f) (hinc' : ∀ j f, φ' (j + 1) (inc j f) = φ' j f)
    {m n : ℕ} (hmn : m ≤ n) (f : E m) : ∃ g : E n, φ n g = φ m f ∧ φ' n g = φ' m f := by
  induction n, hmn using Nat.le_induction with
  | base => exact ⟨f, rfl, rfl⟩
  | succ n hmn ih =>
    obtain ⟨g, hg, hg'⟩ := ih
    exact ⟨inc n g, (hinc n g).trans hg, (hinc' n g).trans hg'⟩

/-- Two compatible families of maps out of a tower, the first one injective on each level, agree
on the pairs of elements that the first one identifies. -/
theorem map_eq_map_of_tower {φ : ∀ j, E j → 𝔄} {φ' : ∀ j, E j → 𝔅}
    (hinj : ∀ j, Function.Injective (φ j)) (hinc : ∀ j f, φ (j + 1) (inc j f) = φ j f)
    (hinc' : ∀ j f, φ' (j + 1) (inc j f) = φ' j f) {m n : ℕ} {f : E m} {g : E n}
    (h : φ m f = φ n g) : φ' m f = φ' n g := by
  have key : ∀ {m n : ℕ} {f : E m} {g : E n}, m ≤ n → φ m f = φ n g → φ' m f = φ' n g := by
    intro m n f g hmn h
    obtain ⟨g', hg, hg'⟩ := exists_map_eq_of_le hinc hinc' hmn f
    rw [← hg', hinj n (hg.trans h)]
  rcases le_total m n with hmn | hnm
  · exact key hmn h
  · exact (key hnm h.symm).symm

variable [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅]
  [∀ j, Ring (E j)] [∀ j, Algebra ℂ (E j)]

/-- Two star-algebras that are unions of the images of the levels of one tower of algebras, by
families of injective homomorphisms compatible with the maps of the tower and carrying an
operation `dag` of the levels to the star, are isomorphic, by an isomorphism that matches the
two families. -/
theorem exists_starAlgEquiv_of_tower (dag : ∀ j, E j → E j) (φ : ∀ j, E j →ₐ[ℂ] 𝔄)
    (φ' : ∀ j, E j →ₐ[ℂ] 𝔅) (hinj : ∀ j, Function.Injective (φ j))
    (hinj' : ∀ j, Function.Injective (φ' j)) (hinc : ∀ j f, φ (j + 1) (inc j f) = φ j f)
    (hinc' : ∀ j f, φ' (j + 1) (inc j f) = φ' j f)
    (hstar : ∀ j f, φ j (dag j f) = star (φ j f))
    (hstar' : ∀ j f, φ' j (dag j f) = star (φ' j f)) (hsurj : ∀ x, ∃ j f, φ j f = x)
    (hsurj' : ∀ y, ∃ j f, φ' j f = y) : ∃ Ψ : 𝔄 ≃⋆ₐ[ℂ] 𝔅, ∀ j f, Ψ (φ j f) = φ' j f := by
  classical
  choose lev el hel using hsurj
  choose lev' el' hel' using hsurj'
  have hΨ : ∀ j f, φ' (lev (φ j f)) (el (φ j f)) = φ' j f := fun j f =>
    map_eq_map_of_tower (φ := fun j => φ j) (φ' := fun j => φ' j) hinj hinc hinc' (hel (φ j f))
  have hΨ' : ∀ j f, φ (lev' (φ' j f)) (el' (φ' j f)) = φ j f := fun j f =>
    map_eq_map_of_tower (φ := fun j => φ' j) (φ' := fun j => φ j) hinj' hinc' hinc
      (hel' (φ' j f))
  have hpair : ∀ x y : 𝔄, ∃ (n : ℕ) (a b : E n), φ n a = x ∧ φ n b = y := by
    intro x y
    obtain ⟨a, ha, -⟩ := exists_map_eq_of_le (φ := fun j => φ j) (φ' := fun j => φ j) hinc hinc
      (le_max_left (lev x) (lev y)) (el x)
    obtain ⟨b, hb, -⟩ := exists_map_eq_of_le (φ := fun j => φ j) (φ' := fun j => φ j) hinc hinc
      (le_max_right (lev x) (lev y)) (el y)
    exact ⟨_, a, b, ha.trans (hel x), hb.trans (hel y)⟩
  refine ⟨{ toFun := fun x => φ' (lev x) (el x)
            invFun := fun y => φ (lev' y) (el' y)
            left_inv := fun x => ?_
            right_inv := fun y => ?_
            map_mul' := fun x y => ?_
            map_add' := fun x y => ?_
            map_star' := fun x => ?_
            map_smul' := fun c x => ?_ }, hΨ⟩
  · have h := hΨ' (lev x) (el x)
    rwa [hel x] at h
  · have h := hΨ (lev' y) (el' y)
    rwa [hel' y] at h
  · obtain ⟨n, a, b, rfl, rfl⟩ := hpair x y
    show φ' (lev (φ n a * φ n b)) (el (φ n a * φ n b)) =
      φ' (lev (φ n a)) (el (φ n a)) * φ' (lev (φ n b)) (el (φ n b))
    rw [← map_mul, hΨ, hΨ, hΨ, map_mul]
  · obtain ⟨n, a, b, rfl, rfl⟩ := hpair x y
    show φ' (lev (φ n a + φ n b)) (el (φ n a + φ n b)) =
      φ' (lev (φ n a)) (el (φ n a)) + φ' (lev (φ n b)) (el (φ n b))
    rw [← map_add, hΨ, hΨ, hΨ, map_add]
  · obtain ⟨j, f, rfl⟩ : ∃ j f, φ j f = x := ⟨_, _, hel x⟩
    show φ' (lev (star (φ j f))) (el (star (φ j f))) = star (φ' (lev (φ j f)) (el (φ j f)))
    rw [← hstar, hΨ, hΨ, hstar']
  · obtain ⟨j, f, rfl⟩ : ∃ j f, φ j f = x := ⟨_, _, hel x⟩
    show φ' (lev (c • φ j f)) (el (c • φ j f)) = c • φ' (lev (φ j f)) (el (φ j f))
    rw [← map_smul, hΨ, hΨ, map_smul]

end Tower

open TensorCat CategoryTheory MonoidalCategory MonoidalLeftAction DaggerCategory Module

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅} {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear ℂ C] [MonoidalCategory C] [DaggerCategory C] {M : Type u} [Category.{v} M]
  [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M] [DaggerCategory M] {X : M}
  {conj : M ⥤ C} [conj.LeftLinear C] {rbar : 𝟭 C ⟶ actionRight C X ⋙ conj}
  {r : 𝟭 M ⟶ conj ⋙ actionRight C X}

/-- Two λ-lattices associated with the same object, dual and solution have the same modulus: it
is the scalar `R̄† ∘ R̄` of the solution. -/
theorem IsAssociated.modulus_eq (h : L.IsAssociated X conj rbar r)
    (h' : L'.IsAssociated X conj rbar r) : L.modulus = L'.modulus := by
  have h0 := h.id_tensorUnit_ne_zero
  have h1 := h.1.2.2.2.2.2.2.1 (𝟙_ C)
  have h2 := h'.1.2.2.2.2.2.2.1 (𝟙_ C)
  by_contra hne
  have hne' : (L.modulus : ℂ) - (L'.modulus : ℂ) ≠ 0 :=
    sub_ne_zero.2 fun hc => hne (Complex.ofReal_injective hc)
  have h3 : ((L.modulus : ℂ) - (L'.modulus : ℂ)) • (𝟙 (𝟙_ C) : 𝟙_ C ⟶ 𝟙_ C) = 0 := by
    rw [sub_smul, ← h1, ← h2, sub_self]
  have h4 : (𝟙 (𝟙_ C) : 𝟙_ C ⟶ 𝟙_ C) =
      ((L.modulus : ℂ) - (L'.modulus : ℂ))⁻¹ •
        (((L.modulus : ℂ) - (L'.modulus : ℂ)) • (𝟙 (𝟙_ C) : 𝟙_ C ⟶ 𝟙_ C)) := by
    rw [smul_smul, inv_mul_cancel₀ hne', one_smul]
  rw [h3, smul_zero] at h4
  exact h0 h4

/-- Uniqueness: two λ-lattices associated with the same `X`, dual and solution are isomorphic.
Every element of `𝔄` lies in some `A 0 n`, hence in the range of `φ n`, and the isomorphism
sends `φ j f` to `φ' j f`; it is well defined by the injectivity of the `φ j` and the clause on
the inclusions (`exists_starAlgEquiv_of_tower`). It matches the algebras `A i j` and, the two
moduli being equal (`IsAssociated.modulus_eq`), the Jones projections, so that
`Family.ofStarAlgEquiv` and `Family.isomorphic` apply; the traces need not be compared, since
an isomorphism of this kind preserves them. -/
theorem IsAssociated.isomorphic (h : L.IsAssociated X conj rbar r)
    (h' : L'.IsAssociated X conj rbar r) : L.Isomorphic L' := by
  have hmod := h.modulus_eq h'
  obtain ⟨-, φ, hinj, hdag, hinc, halg, -, he⟩ := h
  obtain ⟨-, φ', hinj', hdag', hinc', halg', -, he'⟩ := h'
  have hsurj : ∀ x : 𝔄, ∃ j f, φ j f = x := fun x => by
    obtain ⟨n, hn⟩ := L.exists_mem_alg x
    have hx : x ∈ (L.alg 0 (0 + n) : Set 𝔄) :=
      L.alg_mono 0 n 0 (0 + n) le_rfl (Nat.zero_add n).ge hn
    rw [halg 0 n] at hx
    obtain ⟨g, -, hg⟩ := hx
    exact ⟨0 + n, g, hg⟩
  have hsurj' : ∀ y : 𝔅, ∃ j f, φ' j f = y := fun y => by
    obtain ⟨n, hn⟩ := L'.exists_mem_alg y
    have hy : y ∈ (L'.alg 0 (0 + n) : Set 𝔅) :=
      L'.alg_mono 0 n 0 (0 + n) le_rfl (Nat.zero_add n).ge hn
    rw [halg' 0 n] at hy
    obtain ⟨g, -, hg⟩ := hy
    exact ⟨0 + n, g, hg⟩
  obtain ⟨Ψ, hΨ⟩ := exists_starAlgEquiv_of_tower
    (inc := fun j (f : End (altObj C X conj j)) => (altFactor C X conj j).map f)
    (fun j (f : End (altObj C X conj j)) => dagger f) φ φ' hinj hinj' hinc hinc' hdag hdag'
    hsurj hsurj'
  refine (Family.ofStarAlgEquiv Ψ (fun i j x => ?_) fun j => ?_).isomorphic
  · rcases le_or_gt j i with hji | hij
    · rw [L.alg_eq_bot i j hji, L'.alg_eq_bot i j hji, StarSubalgebra.mem_bot,
        StarSubalgebra.mem_bot]
      constructor
      · rintro ⟨c, rfl⟩
        exact ⟨c, by rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          map_smul, map_one]⟩
      · rintro ⟨c, hc⟩
        refine ⟨c, Ψ.injective ?_⟩
        show Ψ (algebraMap ℂ 𝔄 c) = Ψ x
        rw [← hc, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul,
          map_one]
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hij.le
      have hA : ∀ y : 𝔄, y ∈ L.alg i (i + n) ↔ y ∈ φ (i + n) '' altTailEnd C X conj i n :=
        fun y => by rw [← halg i n]; rfl
      have hB : ∀ y : 𝔅, y ∈ L'.alg i (i + n) ↔ y ∈ φ' (i + n) '' altTailEnd C X conj i n :=
        fun y => by rw [← halg' i n]; rfl
      rw [hA, hB]
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact ⟨g, hg, (hΨ _ g).symm⟩
      · rintro ⟨g, hg, hgx⟩
        exact ⟨g, hg, Ψ.injective ((hΨ _ g).trans hgx)⟩
  · cases j with
    | zero => rw [L.e_zero, L'.e_zero, map_zero]
    | succ k =>
      rw [he k, he' k]
      exact (hΨ (k + 2) _).trans (congrArg (fun d : ℝ => φ' (k + 2) ((d : ℂ)⁻¹ •
        (dagger ((altCup rbar r k).app (altObj C X conj k)) ≫
          (altCup rbar r k).app (altObj C X conj k)))) hmod)

/-- Invariance: a λ-lattice isomorphic to one associated with `X`, a dual and a solution is
associated with them; the maps `φ j` are composed with the isomorphism, which preserves the
modulus. -/
theorem IsAssociated.of_isomorphic (h : L.IsAssociated X conj rbar r) (hi : L.Isomorphic L') :
    L'.IsAssociated X conj rbar r := by
  have hmod := hi.modulus_eq
  obtain ⟨hs, φ, hinj, hdag, hinc, halg, htr, he⟩ := h
  obtain ⟨ψ, hψ, hψe, hψtr⟩ := hi
  refine ⟨hmod ▸ hs, fun j => (ψ : 𝔄 →ₐ[ℂ] 𝔅).comp (φ j), fun j => ?_, fun j f => ?_,
    fun j f => ?_, fun i n => ?_, fun j f => ?_, fun j => ?_⟩
  · exact ψ.injective.comp (hinj j)
  · show ψ (φ j (dagger f)) = star (ψ (φ j f))
    rw [hdag, map_star]
  · show ψ (φ (j + 1) ((altFactor C X conj j).map f)) = ψ (φ j f)
    rw [hinc]
  · ext y
    constructor
    · intro hy
      have hy' : ψ.symm y ∈ (L.alg i (i + n) : Set 𝔄) :=
        (hψ i (i + n) (ψ.symm y)).2 (by rw [ψ.apply_symm_apply]; exact hy)
      rw [halg i n] at hy'
      obtain ⟨g, hg, hgy⟩ := hy'
      exact ⟨g, hg, by
        show ψ (φ (i + n) g) = y
        rw [hgy, ψ.apply_symm_apply]⟩
    · rintro ⟨g, hg, rfl⟩
      have hg' : φ (i + n) g ∈ (L.alg i (i + n) : Set 𝔄) := by
        rw [halg i n]
        exact ⟨g, hg, rfl⟩
      exact (hψ i (i + n) _).1 hg'
  · show altTrace rbar r j f = ((L'.modulus : ℂ) ^ j * L'.tr (ψ (φ j f))) • 𝟙 (𝟙_ C)
    rw [hψtr, ← hmod]
    exact htr j f
  · show L'.e (j + 1) = ψ (φ (j + 2) ((L'.modulus : ℂ)⁻¹ •
      (dagger ((altCup rbar r j).app (altObj C X conj j)) ≫
        (altCup rbar r j).app (altObj C X conj j))))
    rw [← hψe, he j]
    exact congrArg (fun d : ℝ => ψ (φ (j + 2) ((d : ℂ)⁻¹ •
      (dagger ((altCup rbar r j).app (altObj C X conj j)) ≫
        (altCup rbar r j).app (altObj C X conj j))))) hmod

end LambdaLattice
