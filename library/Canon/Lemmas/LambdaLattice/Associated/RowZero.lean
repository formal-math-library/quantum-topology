import Canon.LambdaLattice.Associated
import Canon.Lemmas.TensorCat.ModuleEndomorphism

/-!
# The zeroth row of the λ-lattice associated with a module category

For a λ-lattice `L` associated with `(C, M, X)` the algebra `A 0 j` is a copy of the whole
endomorphism algebra of the alternating product `X^(j)`
(`LambdaLattice.IsAssociated.nonempty_algEquiv_alg_zero`), so its dimension is that of
`End (X^(j))` (`LambdaLattice.IsAssociated.finrank_alg_zero`).

The algebra `A 0 j` is the image of the module endomorphisms of the tail functor
`altTail C X conj 0 j`, evaluated at the unit object. The module structure `altTailDelta` of a
tail functor is invertible, natural, associative and unital, because the module structures
`altFactorDelta` of its factors are: the associator of the action for `X` and the module
structure of `conj` for `X̄`. A tail functor that starts at `C`, acting on itself, is therefore a
module functor out of the regular module, and every endomorphism of its value at the unit
object extends to a module endomorphism (`TensorCat.exists_natTrans_app_unit_eq`).
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] {M : Type u} [Category.{v} M]
  [MonoidalLeftAction C M] (X : M) (conj : M ⥤ C) [conj.LeftLinear C]

/-- The module structure of each factor of the alternating product is invertible. -/
instance isIso_altFactorDelta : ∀ (n : ℕ) (c : C) (y : Side C M (altSide n)),
    IsIso (altFactorDelta C X conj n c y)
  | 0, c, y => inferInstanceAs (IsIso (αₗ c y X).hom)
  | 1, c, y => inferInstanceAs (IsIso (δₗ conj c y))
  | n + 2, c, y => isIso_altFactorDelta n c y

/-- The module structure of each factor of the alternating product is natural in the object of
`C` that acts. -/
theorem altFactorDelta_naturality_left : ∀ (n : ℕ) {c c' : C} (f : c ⟶ c')
    (y : Side C M (altSide n)),
    (altFactor C X conj n).map (f ⊵ₗ y) ≫ altFactorDelta C X conj n c' y =
      altFactorDelta C X conj n c y ≫ f ⊵ₗ (altFactor C X conj n).obj y
  | 0, c, c', f, y => by
    change (f ▷ y) ⊵ₗ X ≫ (αₗ c' y X).hom = (αₗ c y X).hom ≫ f ⊵ₗ (y ⊙ₗ X)
    rw [whiskerRight_actionHomLeft, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  | 1, _, _, f, y => δₗ_naturality_left conj f y
  | n + 2, _, _, f, y => altFactorDelta_naturality_left n f y

/-- The module structure of each factor of the alternating product is natural in the object
acted on. -/
theorem altFactorDelta_naturality_right : ∀ (n : ℕ) (c : C) {y y' : Side C M (altSide n)}
    (g : y ⟶ y'),
    (altFactor C X conj n).map (c ⊴ₗ g) ≫ altFactorDelta C X conj n c y' =
      altFactorDelta C X conj n c y ≫ c ⊴ₗ (altFactor C X conj n).map g
  | 0, c, y, y', g => by
    change (c ◁ g) ⊵ₗ X ≫ (αₗ c y' X).hom = (αₗ c y X).hom ≫ c ⊴ₗ (g ⊵ₗ X)
    rw [whiskerLeft_actionHomLeft, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  | 1, c, _, _, g => δₗ_naturality_right conj c g
  | n + 2, c, _, _, g => altFactorDelta_naturality_right n c g

/-- The module structure of each factor of the alternating product is associative. -/
theorem altFactorDelta_associativity : ∀ (n : ℕ) (c c' : C) (y : Side C M (altSide n)),
    altFactorDelta C X conj n (c ⊗ c') y ≫ (αₗ c c' ((altFactor C X conj n).obj y)).hom =
      (altFactor C X conj n).map (αₗ c c' y).hom ≫ altFactorDelta C X conj n c (c' ⊙ₗ y) ≫
        c ⊴ₗ altFactorDelta C X conj n c' y
  | 0, c, c', y => (associator_actionHom c c' y X).symm
  | 1, c, c', y => δₗ_associativity conj c c' y
  | n + 2, c, c', y => altFactorDelta_associativity n c c' y

/-- The module structure of each factor of the alternating product is unital. -/
theorem altFactorDelta_unitality : ∀ (n : ℕ) (y : Side C M (altSide n)),
    altFactorDelta C X conj n (𝟙_ C) y ≫ (λₗ ((altFactor C X conj n).obj y)).hom =
      (altFactor C X conj n).map (λₗ y).hom
  | 0, y => (leftUnitor_actionHom y X).symm
  | 1, y => δₗ_unitality_hom conj y
  | n + 2, y => altFactorDelta_unitality n y

variable (i : ℕ)

/-- The module structure of a tail of the alternating product is invertible. -/
instance isIso_altTailDelta (n : ℕ) (c : C) (y : Side C M (altSide i)) :
    IsIso (altTailDelta C X conj i n c y) := by
  induction n with
  | zero => exact inferInstanceAs (IsIso (𝟙 (c ⊙ₗ y)))
  | succ n ih =>
    change IsIso ((altFactor C X conj (i + n)).map (altTailDelta C X conj i n c y) ≫
      altFactorDelta C X conj (i + n) c ((altTail C X conj i n).obj y))
    infer_instance

/-- The module structure of a tail of the alternating product is natural in the object of `C`
that acts. -/
theorem altTailDelta_naturality_left (n : ℕ) {c c' : C} (f : c ⟶ c')
    (y : Side C M (altSide i)) :
    (altTail C X conj i n).map (f ⊵ₗ y) ≫ altTailDelta C X conj i n c' y =
      altTailDelta C X conj i n c y ≫ f ⊵ₗ (altTail C X conj i n).obj y := by
  induction n with
  | zero => exact (Category.comp_id (f ⊵ₗ y)).trans (Category.id_comp (f ⊵ₗ y)).symm
  | succ n ih =>
    change (altFactor C X conj (i + n)).map ((altTail C X conj i n).map (f ⊵ₗ y)) ≫
        (altFactor C X conj (i + n)).map (altTailDelta C X conj i n c' y) ≫
          altFactorDelta C X conj (i + n) c' ((altTail C X conj i n).obj y) =
      ((altFactor C X conj (i + n)).map (altTailDelta C X conj i n c y) ≫
          altFactorDelta C X conj (i + n) c ((altTail C X conj i n).obj y)) ≫
        f ⊵ₗ (altFactor C X conj (i + n)).obj ((altTail C X conj i n).obj y)
    rw [← Functor.map_comp_assoc, ih, Functor.map_comp_assoc, altFactorDelta_naturality_left,
      Category.assoc]

/-- The module structure of a tail of the alternating product is natural in the object acted
on. -/
theorem altTailDelta_naturality_right (n : ℕ) (c : C) {y y' : Side C M (altSide i)}
    (g : y ⟶ y') :
    (altTail C X conj i n).map (c ⊴ₗ g) ≫ altTailDelta C X conj i n c y' =
      altTailDelta C X conj i n c y ≫ c ⊴ₗ (altTail C X conj i n).map g := by
  induction n with
  | zero => exact (Category.comp_id (c ⊴ₗ g)).trans (Category.id_comp (c ⊴ₗ g)).symm
  | succ n ih =>
    change (altFactor C X conj (i + n)).map ((altTail C X conj i n).map (c ⊴ₗ g)) ≫
        (altFactor C X conj (i + n)).map (altTailDelta C X conj i n c y') ≫
          altFactorDelta C X conj (i + n) c ((altTail C X conj i n).obj y') =
      ((altFactor C X conj (i + n)).map (altTailDelta C X conj i n c y) ≫
          altFactorDelta C X conj (i + n) c ((altTail C X conj i n).obj y)) ≫
        c ⊴ₗ (altFactor C X conj (i + n)).map ((altTail C X conj i n).map g)
    rw [← Functor.map_comp_assoc, ih, Functor.map_comp_assoc, altFactorDelta_naturality_right,
      Category.assoc]

/-- The module structure of a tail of the alternating product is associative. -/
theorem altTailDelta_associativity (n : ℕ) (c c' : C) (y : Side C M (altSide i)) :
    altTailDelta C X conj i n (c ⊗ c') y ≫ (αₗ c c' ((altTail C X conj i n).obj y)).hom =
      (altTail C X conj i n).map (αₗ c c' y).hom ≫ altTailDelta C X conj i n c (c' ⊙ₗ y) ≫
        c ⊴ₗ altTailDelta C X conj i n c' y := by
  induction n with
  | zero =>
    change 𝟙 _ ≫ (αₗ c c' y).hom = (αₗ c c' y).hom ≫ 𝟙 _ ≫ c ⊴ₗ 𝟙 _
    rw [actionHomRight_id, Category.id_comp, Category.comp_id, Category.comp_id]
  | succ n ih =>
    change ((altFactor C X conj (i + n)).map (altTailDelta C X conj i n (c ⊗ c') y) ≫
          altFactorDelta C X conj (i + n) (c ⊗ c') ((altTail C X conj i n).obj y)) ≫
        (αₗ c c' ((altFactor C X conj (i + n)).obj ((altTail C X conj i n).obj y))).hom =
      (altFactor C X conj (i + n)).map ((altTail C X conj i n).map (αₗ c c' y).hom) ≫
        ((altFactor C X conj (i + n)).map (altTailDelta C X conj i n c (c' ⊙ₗ y)) ≫
          altFactorDelta C X conj (i + n) c ((altTail C X conj i n).obj (c' ⊙ₗ y))) ≫
        c ⊴ₗ ((altFactor C X conj (i + n)).map (altTailDelta C X conj i n c' y) ≫
          altFactorDelta C X conj (i + n) c' ((altTail C X conj i n).obj y))
    rw [Category.assoc, altFactorDelta_associativity, ← Functor.map_comp_assoc, ih,
      Functor.map_comp_assoc, Functor.map_comp_assoc,
      reassoc_of% (altFactorDelta_naturality_right C X conj (i + n) c
        (altTailDelta C X conj i n c' y)), actionHomRight_comp]
    simp only [Category.assoc]

/-- The module structure of a tail of the alternating product is unital. -/
theorem altTailDelta_unitality (n : ℕ) (y : Side C M (altSide i)) :
    altTailDelta C X conj i n (𝟙_ C) y ≫ (λₗ ((altTail C X conj i n).obj y)).hom =
      (altTail C X conj i n).map (λₗ y).hom := by
  induction n with
  | zero => exact Category.id_comp (λₗ y).hom
  | succ n ih =>
    change ((altFactor C X conj (i + n)).map (altTailDelta C X conj i n (𝟙_ C) y) ≫
          altFactorDelta C X conj (i + n) (𝟙_ C) ((altTail C X conj i n).obj y)) ≫
        (λₗ ((altFactor C X conj (i + n)).obj ((altTail C X conj i n).obj y))).hom =
      (altFactor C X conj (i + n)).map ((altTail C X conj i n).map (λₗ y).hom)
    rw [Category.assoc, altFactorDelta_unitality, ← Functor.map_comp, ih]

/-- Every endomorphism of the alternating product `X^(n)` is of the form `1 ⊗ f` for the tail
that starts at the unit object: the endomorphisms of the last `n` factors of `X^(0 + n)` are all
its endomorphisms. -/
theorem altTailEnd_zero (n : ℕ) : altTailEnd C X conj 0 n = Set.univ := by
  refine Set.eq_univ_of_forall fun g => ?_
  obtain ⟨η, hη, h1⟩ := exists_natTrans_app_unit_eq (altTail C X conj 0 n)
    (fun c y => altTailDelta C X conj 0 n c y)
    (fun f y => altTailDelta_naturality_left C X conj 0 n f y)
    (fun c _ _ g => altTailDelta_naturality_right C X conj 0 n c g)
    (fun c c' y => altTailDelta_associativity C X conj 0 n c c' y)
    (fun y => altTailDelta_unitality C X conj 0 n y)
    ((altTailIso C X conj 0 n).hom ≫ g ≫ (altTailIso C X conj 0 n).inv)
  have h1' : η.app (altObj C X conj 0) =
      (altTailIso C X conj 0 n).hom ≫ g ≫ (altTailIso C X conj 0 n).inv := h1
  refine ⟨η, hη, ?_⟩
  rw [h1', Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Iso.inv_hom_id_assoc]

end TensorCat

namespace LambdaLattice

open TensorCat CategoryTheory MonoidalCategory MonoidalLeftAction DaggerCategory Module

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄} {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear ℂ C] [MonoidalCategory C] [DaggerCategory C] {M : Type u} [Category.{v} M]
  [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M] [DaggerCategory M] {X : M}
  {conj : M ⥤ C} [conj.LeftLinear C] {rbar : 𝟭 C ⟶ actionRight C X ⋙ conj}
  {r : 𝟭 M ⟶ conj ⋙ actionRight C X}

/-- The zeroth row of a λ-lattice associated with `(C, M, X)` consists of the full
endomorphism algebras: `A 0 j` is a copy of the endomorphism algebra of `X^(j)`. -/
theorem IsAssociated.nonempty_algEquiv_alg_zero (h : L.IsAssociated X conj rbar r) (j : ℕ) :
    Nonempty (End (altObj C X conj j) ≃ₐ[ℂ] L.alg 0 j) := by
  obtain ⟨n, rfl⟩ : ∃ n, j = 0 + n := ⟨j, (Nat.zero_add j).symm⟩
  obtain ⟨-, φ, hinj, -, -, halg, -, -⟩ := h
  have hr : ∀ x, x ∈ L.alg 0 (0 + n) ↔ x ∈ Set.range (φ (0 + n)) := fun x => by
    have hx := halg 0 n
    rw [altTailEnd_zero, Set.image_univ] at hx
    exact Set.ext_iff.1 hx x
  exact ⟨AlgEquiv.ofBijective
    { toFun := fun f => ⟨φ (0 + n) f, (hr _).2 ⟨f, rfl⟩⟩
      map_one' := Subtype.ext (map_one (φ (0 + n)))
      map_mul' := fun f g => Subtype.ext (map_mul (φ (0 + n)) f g)
      map_zero' := Subtype.ext (map_zero (φ (0 + n)))
      map_add' := fun f g => Subtype.ext (map_add (φ (0 + n)) f g)
      commutes' := fun a => Subtype.ext ((φ (0 + n)).commutes a) }
    ⟨fun f g e => hinj _ (congrArg Subtype.val e), fun x => by
      obtain ⟨f, hf⟩ := (hr x).1 x.2
      exact ⟨f, Subtype.ext hf⟩⟩⟩

/-- `dim A 0 j` is the dimension of the endomorphism algebra of `X^(j)`. -/
theorem IsAssociated.finrank_alg_zero (h : L.IsAssociated X conj rbar r) (j : ℕ) :
    finrank ℂ (L.alg 0 j) = finrank ℂ (End (altObj C X conj j)) := by
  obtain ⟨e⟩ := h.nonempty_algEquiv_alg_zero j
  exact e.toLinearEquiv.finrank_eq.symm

end LambdaLattice
