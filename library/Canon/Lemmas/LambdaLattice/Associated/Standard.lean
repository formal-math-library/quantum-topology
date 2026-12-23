import Canon.LambdaLattice.Associated

/-!
# The λ-lattice associated with an object of a module category is standard

Let `L` be the λ-lattice associated with `(C, M, X)`, through the maps `φ j` from the
endomorphisms of the alternating products `X^(j)` to the union of `L`. The algebra `A i j` lies
in the image of `φ j`, and an element `φ j a` is also `φ l (a ⊗ 1)` for every `l ≥ j`, where `1`
is the identity of the last `l - j` factors. The algebra `A k l` consists of the elements
`φ l (1 ⊗ g)`, for `g` an endomorphism of the product of the last `l - k` factors. For `j ≤ k` the
endomorphisms `a ⊗ 1` and `1 ⊗ g` commute, by the naturality of `g`; so `A i j` commutes with
`A k l`: the lattice is standard.

## Main results

* `LambdaLattice.IsAssociated.isStandard`: a λ-lattice associated with `(C, M, X)` is standard.
-/

universe v u

namespace LambdaLattice

open TensorCat CategoryTheory MonoidalCategory MonoidalLeftAction DaggerCategory

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄} {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear ℂ C] [MonoidalCategory C] [DaggerCategory C] {M : Type u} [Category.{v} M]
  [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M] [DaggerCategory M] {X : M}
  {conj : M ⥤ C} [conj.LeftLinear C] {rbar : 𝟭 C ⟶ actionRight C X ⋙ conj}
  {r : 𝟭 M ⟶ conj ⋙ actionRight C X}

omit [StarRing 𝔄] [StarModule ℂ 𝔄] [DaggerCategory C] [DaggerCategory M] [conj.LeftLinear C] in
/-- If the maps `φ j` on the endomorphisms of the alternating products are compatible with
`f ↦ f ⊗ 1` for one more factor, they are compatible with `f ↦ f ⊗ 1` for `n` more factors:
`φ (k + n)` at the endomorphism `f ⊗ 1` of `X^(k + n)`, the image of `f` under the product of the
last `n` factors, is `φ k f`. -/
theorem apply_altTail_map {φ : ∀ j : ℕ, End (altObj C X conj j) →ₐ[ℂ] 𝔄}
    (hφ : ∀ j (f : End (altObj C X conj j)), φ (j + 1) ((altFactor C X conj j).map f) = φ j f)
    (k n : ℕ) (f : End (altObj C X conj k)) :
    φ (k + n) ((altTailIso C X conj k n).inv ≫ (altTail C X conj k n).map f ≫
      (altTailIso C X conj k n).hom) = φ k f := by
  induction n with
  | zero =>
    have h : (altTailIso C X conj k 0).inv ≫ (altTail C X conj k 0).map f ≫
        (altTailIso C X conj k 0).hom = f := by
      change 𝟙 _ ≫ f ≫ 𝟙 _ = f
      rw [Category.comp_id, Category.id_comp]
    exact congrArg (φ k) h
  | succ n ih =>
    have h : (altTailIso C X conj k (n + 1)).inv ≫ (altTail C X conj k (n + 1)).map f ≫
        (altTailIso C X conj k (n + 1)).hom =
          (altFactor C X conj (k + n)).map ((altTailIso C X conj k n).inv ≫
            (altTail C X conj k n).map f ≫ (altTailIso C X conj k n).hom) := by
      change (altFactor C X conj (k + n)).map (altTailIso C X conj k n).inv ≫
        (altFactor C X conj (k + n)).map ((altTail C X conj k n).map f) ≫
          (altFactor C X conj (k + n)).map (altTailIso C X conj k n).hom = _
      rw [Functor.map_comp, Functor.map_comp]
    exact (congrArg (φ (k + n + 1)) h).trans ((hφ (k + n) _).trans ih)

/-- A λ-lattice associated with `(C, M, X)` is standard: `A i j` commutes with `A k l` for
`i ≤ j ≤ k ≤ l`, since `f ⊗ 1` commutes with `1 ⊗ g`. An element of `A i j` is `φ j a`, hence
`φ l (a ⊗ 1)` by the clause on the inclusions, where `1` is the identity of the last `l - j`
factors; an element of `A k l` is `φ l (1 ⊗ g)`, the value at `X^(k)` of an endomorphism `η` of
the product of the last `l - k` factors; the two commute by the naturality of `η`. -/
theorem IsAssociated.isStandard (h : L.IsAssociated X conj rbar r) : L.IsStandard := by
  obtain ⟨-, φ, -, -, hincl, halg, -, -⟩ := h
  intro i j k l hjk hij hkl x hx y hy
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hij
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hkl
  have hx' : x ∈ (L.alg i (i + p) : Set 𝔄) := hx
  rw [halg i p] at hx'
  obtain ⟨a, -, rfl⟩ := hx'
  have hy' : y ∈ (L.alg (i + p + m) (i + p + m + n) : Set 𝔄) := hy
  rw [halg (i + p + m) n] at hy'
  obtain ⟨g, ⟨η, -, rfl⟩, rfl⟩ := hy'
  rw [← apply_altTail_map hincl (i + p) m a, ← apply_altTail_map hincl (i + p + m) n,
    ← map_mul, ← map_mul]
  congr 1
  rw [End.mul_def, End.mul_def]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← η.naturality_assoc]

end LambdaLattice
