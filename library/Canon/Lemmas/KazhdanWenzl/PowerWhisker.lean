/-
From an isomorphism of the categories of tensor powers that respects tensoring with the
generating object on the right, to one that respects it on both sides.
-/
import Canon.Lemmas.KazhdanWenzl.PowerIso
import Mathlib.Data.Nat.ModEq

/-!
# Tensoring on the left with the generating object

Let `X` be an object of a monoidal category and `ν : 𝟙 ⟶ X^n`, `ν' : X^n ⟶ 𝟙` morphisms with
`ν ≫ ν' = 𝟙` (in the application the determinant morphism and its retraction).

* `KazhdanWenzl.hom_induction`: every morphism between tensor powers whose exponents are
  congruent modulo `n` is a composite of endomorphisms of tensor powers and of the morphisms
  `ν ⊗ 𝟙 : X^m ⟶ X^(n+m)` and `ν' ⊗ 𝟙 : X^(n+m) ⟶ X^m`.
* `KazhdanWenzl.map_whiskerRight_of_endo`: a functor `G` between the full subcategories on
  the tensor powers of `X` and of `X'` that sends `ν ⊗ 𝟙`, `ν' ⊗ 𝟙` to their counterparts and
  respects `- ⊗ X` on endomorphisms respects `- ⊗ X` on all morphisms.
* `KazhdanWenzl.map_shiftL_of_endo`: if moreover `G` respects `X ⊗ -` on endomorphisms, it
  respects `X ⊗ -` on all morphisms, provided it matches the two endomorphisms
  `(X ⊗ ν') ≫ (ν ⊗ X)` and `(ν' ⊗ X) ≫ (X ⊗ ν)` of `X^(n+1)` with their counterparts.
* `KazhdanWenzl.PowerHom.ofFamilyHom`: the resulting `PowerHom`.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory

universe w v u v' u'

section Shift

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Composites of the morphisms `ν ⊗ 𝟙` and of the morphisms `ν' ⊗ 𝟙`, from `X^m` to
`X^(m + n j)` and back, with composite the identity: they exist within every class of
morphisms that contains the identities, the `ν ⊗ 𝟙`, the `ν' ⊗ 𝟙`, and is closed under
composition. -/
theorem exists_section_of_insL {X : C} {n : ℕ} (ν : 𝟙_ C ⟶ lpow X n) (ν' : lpow X n ⟶ 𝟙_ C)
    (hν : ν ≫ ν' = 𝟙 (𝟙_ C)) (P : ∀ {m m' : ℕ}, (lpow X m ⟶ lpow X m') → Prop)
    (comp : ∀ {m m' m'' : ℕ} (f : lpow X m ⟶ lpow X m') (g : lpow X m' ⟶ lpow X m''),
      P f → P g → P (f ≫ g))
    (endo : ∀ {m : ℕ} (a : lpow X m ⟶ lpow X m), P a) (ins : ∀ m, P (insL ν m))
    (del : ∀ m, P (delL ν' m)) (j m m' : ℕ) (h : m' = m + n * j) :
    ∃ (U : lpow X m ⟶ lpow X m') (V : lpow X m' ⟶ lpow X m), U ≫ V = 𝟙 (lpow X m) ∧ P U ∧ P V := by
  induction j generalizing m' with
  | zero =>
    obtain rfl : m' = m := by simpa using h
    exact ⟨𝟙 _, 𝟙 _, Category.comp_id _, endo _, endo _⟩
  | succ j ih =>
    obtain ⟨U, V, hUV, hU, hV⟩ := ih (m + n * j) rfl
    obtain rfl : m' = n + (m + n * j) := by rw [h, Nat.mul_succ]; omega
    refine ⟨U ≫ insL ν (m + n * j), delL ν' (m + n * j) ≫ V, ?_, comp _ _ hU (ins _),
      comp _ _ (del _) hV⟩
    rw [Category.assoc, reassoc_of% (insL_comp_delL ν ν' hν (m + n * j)), hUV]

/-- Induction principle for morphisms between tensor powers, when the unit object is a retract
of the `n`-th power through `ν` and `ν'`: a class of morphisms that is closed under
composition and contains the endomorphisms of the tensor powers, the morphisms `ν ⊗ 𝟙` and
`ν' ⊗ 𝟙`, and the morphisms between powers whose exponents are not congruent modulo `n`,
contains all morphisms between tensor powers. -/
theorem hom_induction {X : C} {n : ℕ} (ν : 𝟙_ C ⟶ lpow X n) (ν' : lpow X n ⟶ 𝟙_ C)
    (hν : ν ≫ ν' = 𝟙 (𝟙_ C)) (P : ∀ {m m' : ℕ}, (lpow X m ⟶ lpow X m') → Prop)
    (comp : ∀ {m m' m'' : ℕ} (f : lpow X m ⟶ lpow X m') (g : lpow X m' ⟶ lpow X m''),
      P f → P g → P (f ≫ g))
    (endo : ∀ {m : ℕ} (a : lpow X m ⟶ lpow X m), P a) (ins : ∀ m, P (insL ν m))
    (del : ∀ m, P (delL ν' m))
    (far : ∀ {m m' : ℕ} (f : lpow X m ⟶ lpow X m'), ¬ m ≡ m' [MOD n] → P f)
    {m m' : ℕ} (f : lpow X m ⟶ lpow X m') : P f := by
  by_cases hmm : m ≡ m' [MOD n]
  · rcases Nat.le_total m m' with hle | hle
    · obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hle).mp hmm
      obtain ⟨U, V, hUV, hU, hV⟩ := exists_section_of_insL ν ν' hν P comp endo ins del j m m'
        (by omega)
      have h1 : f = U ≫ V ≫ f := by rw [reassoc_of% hUV]
      rw [h1]
      exact comp _ _ hU (endo _)
    · obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hle).mp hmm.symm
      obtain ⟨U, V, hUV, hU, hV⟩ := exists_section_of_insL ν ν' hν P comp endo ins del j m' m
        (by omega)
      have h1 : f = (f ≫ U) ≫ V := by rw [Category.assoc, hUV, Category.comp_id]
      rw [h1]
      exact comp _ _ (endo _) hV
  · exact far f hmm

end Shift

section Iso

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] {C' : Type u'} [Category.{v'} C'] [Preadditive C']
  [Linear k C'] [MonoidalCategory C'] [MonoidalPreadditive C'] {X : C} {X' : C'} (G : FamilyHom k (lpow X) (lpow X')) {n : ℕ}
  {ν : 𝟙_ C ⟶ lpow X n} {ν' : lpow X n ⟶ 𝟙_ C} {μ : 𝟙_ C' ⟶ lpow X' n} {μ' : lpow X' n ⟶ 𝟙_ C'}

/-- A functor between the full subcategories on the tensor powers of `X` and of `X'`
respects tensoring with the generating object on the right when it does so on endomorphisms
and sends the morphisms `ν ⊗ 𝟙` and `ν' ⊗ 𝟙` to their counterparts. Here the unit object is a
retract of the `n`-th power of `X` through `ν` and `ν'`, and there are no nonzero morphisms
between powers of `X` whose exponents are not congruent modulo `n`. -/
theorem map_whiskerRight_of_endo (hν : ν ≫ ν' = 𝟙 (𝟙_ C))
    (far : ∀ {m m' : ℕ} (f : lpow X m ⟶ lpow X m'), ¬ m ≡ m' [MOD n] → f = 0)
    (hI : ∀ m, G.hom m (n + m) (insL ν m) = insL μ m)
    (hD : ∀ m, G.hom (n + m) m (delL ν' m) = delL μ' m)
    (hR : ∀ {m : ℕ} (a : lpow X m ⟶ lpow X m), G.hom (m + 1) (m + 1) (a ▷ X) = G.hom m m a ▷ X')
    {m m' : ℕ} (f : lpow X m ⟶ lpow X m') :
    G.hom (m + 1) (m' + 1) (f ▷ X) = G.hom m m' f ▷ X' := by
  refine hom_induction ν ν' hν
    (fun {m m'} f => G.hom (m + 1) (m' + 1) (f ▷ X) = G.hom m m' f ▷ X')
    ?_ (fun a => hR a) ?_ ?_ ?_ f
  · intro m m' m'' f g hf hg
    exact (congrArg (G.hom (m + 1) (m'' + 1)) (comp_whiskerRight f g X)).trans
      ((G.map_comp (m := m + 1) (n := m' + 1) (l := m'' + 1) _ _).trans
        ((congrArg₂ (· ≫ ·) hf hg).trans ((comp_whiskerRight _ _ X').symm.trans
          (congrArg (· ▷ X') (G.map_comp f g)).symm)))
  · intro m
    exact (congrArg (G.hom (m + 1) (n + m + 1)) (insL_succ ν m).symm).trans
      ((hI (m + 1)).trans ((insL_succ μ m).trans (congrArg (· ▷ X') (hI m)).symm))
  · intro m
    exact (congrArg (G.hom (n + m + 1) (m + 1)) (delL_succ ν' m).symm).trans
      ((hD (m + 1)).trans ((delL_succ μ' m).trans (congrArg (· ▷ X') (hD m)).symm))
  · intro m m' f hmm
    rw [far f hmm, MonoidalPreadditive.zero_whiskerRight, map_zero]
    exact ((congrArg (· ▷ X') (map_zero (G.hom m m'))).trans
      MonoidalPreadditive.zero_whiskerRight).symm

omit [MonoidalPreadditive C] [MonoidalPreadditive C'] in
/-- The endomorphisms `(ν' ⊗ 𝟙 ⊗ X) ≫ (X ⊗ ν ⊗ 𝟙)` of the powers `X^(n+m+1)` correspond, when
the one of `X^(n+1)` does and tensoring with `X` on the right is respected. -/
theorem map_delL_comp_shiftL_insL
    (hR : ∀ {m m' : ℕ} (f : lpow X m ⟶ lpow X m'),
      G.hom (m + 1) (m' + 1) (f ▷ X) = G.hom m m' f ▷ X')
    (h₂ : G.hom (n + 1) (n + 1) (ν' ▷ X ≫ shiftL (b := 0) (b' := n) ν) =
      μ' ▷ X' ≫ shiftL (b := 0) (b' := n) μ) (m : ℕ) :
    G.hom (n + m + 1) (n + m + 1) (delL ν' (m + 1) ≫ shiftL (insL ν m)) =
      delL μ' (m + 1) ≫ shiftL (insL μ m) := by
  induction m with
  | zero =>
    have e1 : delL ν' (0 + 1) ≫ shiftL (insL ν 0) = ν' ▷ X ≫ shiftL (b := 0) (b' := n) ν := by
      rw [delL_succ, delL_zero, insL_zero]
    have e2 : delL μ' (0 + 1) ≫ shiftL (insL μ 0) =
        μ' ▷ X' ≫ shiftL (b := 0) (b' := n) μ := by
      rw [delL_succ, delL_zero, insL_zero]
    exact (congrArg (G.hom (n + 1) (n + 1)) e1).trans (h₂.trans e2.symm)
  | succ m ih =>
    have e1 : delL ν' (m + 1 + 1) ≫ shiftL (insL ν (m + 1)) =
        (delL ν' (m + 1) ≫ shiftL (insL ν m)) ▷ X := by
      rw [delL_succ, insL_succ, shiftL_whiskerRight, comp_whiskerRight]
    have e2 : delL μ' (m + 1 + 1) ≫ shiftL (insL μ (m + 1)) =
        (delL μ' (m + 1) ≫ shiftL (insL μ m)) ▷ X' := by
      rw [delL_succ, insL_succ, shiftL_whiskerRight, comp_whiskerRight]
    exact (congrArg (G.hom (n + m + 1 + 1) (n + m + 1 + 1)) e1).trans
      ((hR _).trans ((congrArg (· ▷ X') ih).trans e2.symm))

omit [MonoidalPreadditive C] [MonoidalPreadditive C'] in
/-- The endomorphisms `(X ⊗ ν' ⊗ 𝟙) ≫ (ν ⊗ 𝟙 ⊗ X)` of the powers `X^(n+m+1)` correspond, when
the one of `X^(n+1)` does and tensoring with `X` on the right is respected. -/
theorem map_shiftL_delL_comp_insL
    (hR : ∀ {m m' : ℕ} (f : lpow X m ⟶ lpow X m'),
      G.hom (m + 1) (m' + 1) (f ▷ X) = G.hom m m' f ▷ X')
    (h₁ : G.hom (n + 1) (n + 1) (shiftL (b := n) (b' := 0) ν' ≫ ν ▷ X) =
      shiftL (b := n) (b' := 0) μ' ≫ μ ▷ X') (m : ℕ) :
    G.hom (n + m + 1) (n + m + 1) (shiftL (delL ν' m) ≫ insL ν (m + 1)) =
      shiftL (delL μ' m) ≫ insL μ (m + 1) := by
  induction m with
  | zero =>
    have e1 : shiftL (delL ν' 0) ≫ insL ν (0 + 1) =
        shiftL (b := n) (b' := 0) ν' ≫ ν ▷ X := by
      rw [insL_succ, delL_zero, insL_zero]
    have e2 : shiftL (delL μ' 0) ≫ insL μ (0 + 1) =
        shiftL (b := n) (b' := 0) μ' ≫ μ ▷ X' := by
      rw [insL_succ, delL_zero, insL_zero]
    exact (congrArg (G.hom (n + 1) (n + 1)) e1).trans (h₁.trans e2.symm)
  | succ m ih =>
    have e1 : shiftL (delL ν' (m + 1)) ≫ insL ν (m + 1 + 1) =
        (shiftL (delL ν' m) ≫ insL ν (m + 1)) ▷ X := by
      rw [delL_succ, insL_succ, shiftL_whiskerRight, comp_whiskerRight]
    have e2 : shiftL (delL μ' (m + 1)) ≫ insL μ (m + 1 + 1) =
        (shiftL (delL μ' m) ≫ insL μ (m + 1)) ▷ X' := by
      rw [delL_succ, insL_succ, shiftL_whiskerRight, comp_whiskerRight]
    exact (congrArg (G.hom (n + m + 1 + 1) (n + m + 1 + 1)) e1).trans
      ((hR _).trans ((congrArg (· ▷ X') ih).trans e2.symm))

/-- A functor between the full subcategories on the tensor powers of `X` and of `X'`
respects tensoring with the generating object on the left, read between left-normed powers,
when it does so on endomorphisms, respects tensoring on the right, sends the morphisms
`ν ⊗ 𝟙` and `ν' ⊗ 𝟙` to their counterparts, and matches the two endomorphisms
`(X ⊗ ν') ≫ (ν ⊗ X)` and `(ν' ⊗ X) ≫ (X ⊗ ν)` of `X^(n+1)` with their counterparts. Here the
unit object is a retract of the `n`-th powers through `ν`, `ν'` and their counterparts, and
there are no nonzero morphisms between powers of `X` whose exponents are not congruent
modulo `n`. -/
theorem map_shiftL_of_endo (hν : ν ≫ ν' = 𝟙 (𝟙_ C)) (hμ : μ ≫ μ' = 𝟙 (𝟙_ C'))
    (far : ∀ {m m' : ℕ} (f : lpow X m ⟶ lpow X m'), ¬ m ≡ m' [MOD n] → f = 0)
    (hR : ∀ {m m' : ℕ} (f : lpow X m ⟶ lpow X m'),
      G.hom (m + 1) (m' + 1) (f ▷ X) = G.hom m m' f ▷ X')
    (hI : ∀ m, G.hom m (n + m) (insL ν m) = insL μ m)
    (hD : ∀ m, G.hom (n + m) m (delL ν' m) = delL μ' m)
    (hL : ∀ {m : ℕ} (a : lpow X m ⟶ lpow X m),
      G.hom (m + 1) (m + 1) (shiftL a) = shiftL (G.hom m m a))
    (h₁ : G.hom (n + 1) (n + 1) (shiftL (b := n) (b' := 0) ν' ≫ ν ▷ X) =
      shiftL (b := n) (b' := 0) μ' ≫ μ ▷ X')
    (h₂ : G.hom (n + 1) (n + 1) (ν' ▷ X ≫ shiftL (b := 0) (b' := n) ν) =
      μ' ▷ X' ≫ shiftL (b := 0) (b' := n) μ)
    {m m' : ℕ} (f : lpow X m ⟶ lpow X m') :
    G.hom (m + 1) (m' + 1) (shiftL f) = shiftL (G.hom m m' f) := by
  refine hom_induction ν ν' hν
    (fun {m m'} f => G.hom (m + 1) (m' + 1) (shiftL f) = shiftL (G.hom m m' f))
    ?_ (fun a => hL a) ?_ ?_ ?_ f
  · intro m m' m'' f g hf hg
    rw [shiftL_comp, G.map_comp, hf, hg, G.map_comp, shiftL_comp]
  · intro m
    have e1 : shiftL (insL ν m) =
        insL ν (m + 1) ≫ delL ν' (m + 1) ≫ shiftL (insL ν m) := by
      rw [reassoc_of% (insL_comp_delL ν ν' hν (m + 1))]
    have e2 : shiftL (insL μ m) =
        insL μ (m + 1) ≫ delL μ' (m + 1) ≫ shiftL (insL μ m) := by
      rw [reassoc_of% (insL_comp_delL μ μ' hμ (m + 1))]
    have e3 := map_delL_comp_shiftL_insL G hR h₂ m
    exact (congrArg (G.hom (m + 1) (n + m + 1)) e1).trans ((G.map_comp _ _).trans
      ((congrArg₂ (· ≫ ·) (hI (m + 1)) e3).trans
        (e2.symm.trans (congrArg shiftL (hI m)).symm)))
  · intro m
    have e1 : shiftL (delL ν' m) =
        (shiftL (delL ν' m) ≫ insL ν (m + 1)) ≫ delL ν' (m + 1) := by
      rw [Category.assoc, insL_comp_delL ν ν' hν (m + 1), Category.comp_id]
    have e2 : shiftL (delL μ' m) =
        (shiftL (delL μ' m) ≫ insL μ (m + 1)) ≫ delL μ' (m + 1) := by
      rw [Category.assoc, insL_comp_delL μ μ' hμ (m + 1), Category.comp_id]
    have e3 := map_shiftL_delL_comp_insL G hR h₁ m
    exact (congrArg (G.hom (n + m + 1) (m + 1)) e1).trans ((G.map_comp _ _).trans
      ((congrArg₂ (· ≫ ·) e3 (hD (m + 1))).trans
        (e2.symm.trans (congrArg shiftL (hD m)).symm)))
  · intro m m' f hmm
    simp [far f hmm, shiftL]

/-- The functor of the categories of tensor powers, respecting tensoring with the
generating objects on either side, given by a functor `G` between the full subcategories
on the tensor powers of `X` and of `X'` with the following properties. The unit objects are
retracts of the `n`-th powers through `ν`, `ν'` and `μ`, `μ'`; there are no nonzero morphisms
between powers of `X` whose exponents are not congruent modulo `n`; `G` sends the morphisms
`ν ⊗ 𝟙` and `ν' ⊗ 𝟙` to `μ ⊗ 𝟙` and `μ' ⊗ 𝟙`; on endomorphisms of the powers `G` respects
tensoring with the generating object on the right and on the left; and `G` matches the two
endomorphisms `(X ⊗ ν') ≫ (ν ⊗ X)` and `(ν' ⊗ X) ≫ (X ⊗ ν)` of `X^(n+1)` with their
counterparts. -/
def PowerHom.ofFamilyHom (hν : ν ≫ ν' = 𝟙 (𝟙_ C)) (hμ : μ ≫ μ' = 𝟙 (𝟙_ C'))
    (far : ∀ {m m' : ℕ} (f : lpow X m ⟶ lpow X m'), ¬ m ≡ m' [MOD n] → f = 0)
    (hI : ∀ m, G.hom m (n + m) (insL ν m) = insL μ m)
    (hD : ∀ m, G.hom (n + m) m (delL ν' m) = delL μ' m)
    (hR : ∀ {m : ℕ} (a : lpow X m ⟶ lpow X m), G.hom (m + 1) (m + 1) (a ▷ X) = G.hom m m a ▷ X')
    (hL : ∀ {m : ℕ} (a : lpow X m ⟶ lpow X m),
      G.hom (m + 1) (m + 1) (shiftL a) = shiftL (G.hom m m a))
    (h₁ : G.hom (n + 1) (n + 1) (shiftL (b := n) (b' := 0) ν' ≫ ν ▷ X) =
      shiftL (b := n) (b' := 0) μ' ≫ μ ▷ X')
    (h₂ : G.hom (n + 1) (n + 1) (ν' ▷ X ≫ shiftL (b := 0) (b' := n) ν) =
      μ' ▷ X' ≫ shiftL (b := 0) (b' := n) μ) : PowerHom k X X' where
  toFamilyHom := G
  map_whiskerRight f := map_whiskerRight_of_endo G hν far hI hD hR f
  map_whiskerLeft f := by
    rw [← shiftL_eq, ← shiftL_eq]
    exact map_shiftL_of_endo G hν hμ far (map_whiskerRight_of_endo G hν far hI hD hR) hI hD hL
      h₁ h₂ f

end Iso

end KazhdanWenzl
