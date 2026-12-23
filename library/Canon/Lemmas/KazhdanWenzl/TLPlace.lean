/-
Temperley–Lieb generators on tensor powers bracketed to the left and to the right.
-/
import Canon.Lemmas.BraidRep.Markov
import Canon.Lemmas.CategoryTheory.Monoidal.OppositeLinear
import Canon.Lemmas.KazhdanWenzl.PowerHecke
import Canon.Lemmas.TensorCat.ActionExact

/-!
# Temperley–Lieb generators on tensor powers bracketed to the left

For an object `X` of a linear monoidal category and an endomorphism `e` of `X ⊗ X`, the
endomorphisms `KazhdanWenzl.revPlace e n j` of `lpow X (n + 1)` place `e` at a position counted
from the right. They correspond to the placed endomorphisms of the powers of `mop X` in the
monoidal opposite, bracketed to the right.

* `KazhdanWenzl.revPlace`, `KazhdanWenzl.revPlace_eq_ePlace`: the placed endomorphisms.
* `KazhdanWenzl.isTLFamily_revPlace`: the cup–caps of a self-pairing form a Temperley–Lieb family.
* `KazhdanWenzl.exists_algEquiv_tlEnd`: the endomorphism algebra of a power of `V` is that of the
  power of `mop V` bracketed to the left, the Temperley–Lieb generators corresponding.
* `KazhdanWenzl.markov_revPlace`: the Markov property from its behaviour at the last two factors.
-/

open CategoryTheory MonoidalCategory MonoidalOpposite BraidRep

namespace KazhdanWenzl

universe w v u

attribute [local instance] Preadditive.monoidalOpposite Linear.monoidalOpposite

/-- An algebra homomorphism takes a Temperley–Lieb family to a Temperley–Lieb family. -/
theorem isTLFamily_map {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A]
    [Algebra R B] {δ : R} {m : ℕ} {U : Fin m → A} (hU : IsTLFamily δ U) (φ : A →ₐ[R] B) :
    IsTLFamily δ fun i => φ (U i) where
  sq i := by rw [← map_mul, hU.sq, map_smul]
  far i j h := by rw [← map_mul, hU.far i j h, map_mul]
  braid i j h := ⟨by rw [← map_mul, ← map_mul, (hU.braid i j h).1],
    by rw [← map_mul, ← map_mul, (hU.braid i j h).2]⟩

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- An endomorphism of `X ⊗ X` placed on the factors of `lpow X (n + 1)` at position `j`
counted from the right. -/
def revPlace {X : C} (e : X ⊗ X ⟶ X ⊗ X) : ∀ n : ℕ, Fin n → End (lpow X (n + 1))
  | 0, i => i.elim0
  | n + 1, i => Fin.cases (lastTwo e (lpow X n)) (fun j => revPlace e n j ▷ X) i

omit [MonoidalPreadditive C] in
/-- The position counted from the right and the position counted from the left. -/
theorem revPlace_eq_ePlace {X : C} (e : X ⊗ X ⟶ X ⊗ X) : ∀ (n : ℕ) (j : Fin n),
    revPlace e n j = ePlace e (n + 1) (n - 1 - (j : ℕ))
  | 0, j => j.elim0
  | n + 1, j => by
    induction j using Fin.cases with
    | zero => exact (ePlace_last e n).symm
    | succ i =>
      have h : n + 1 - 1 - (i.succ : ℕ) = n - 1 - (i : ℕ) := by
        simp only [Fin.val_succ]
        omega
      rw [h, ePlace_succ e (show n - 1 - (i : ℕ) + 2 ≤ n + 1 by omega),
        ← revPlace_eq_ePlace e n i]
      rfl

omit [MonoidalPreadditive C] in
/-- Placed endomorphisms are the values of `revPlace`. -/
theorem range_revPlace {X : C} (e : X ⊗ X ⟶ X ⊗ X) (n : ℕ) :
    Set.range (revPlace e n) =
      {x : End (lpow X (n + 1)) | ∃ i, i + 2 ≤ n + 1 ∧ x = ePlace e (n + 1) i} := by
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨n - 1 - (j : ℕ), by omega, revPlace_eq_ePlace e n j⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨⟨n - 1 - i, by omega⟩, (revPlace_eq_ePlace e n _).trans ?_⟩
    rw [show n - 1 - (n - 1 - i) = i by omega]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Placing on the last two factors commutes with isomorphisms of the other factors. -/
theorem whiskerRight_lastTwo {X Y Y' : C} (e : X ⊗ X ⟶ X ⊗ X) (f : Y ⟶ Y') :
    (f ▷ X) ▷ X ≫ lastTwo e Y' = lastTwo e Y ≫ (f ▷ X) ▷ X := by
  simp only [lastTwo]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left]
  simp

/-- An isomorphism gives an isomorphism of endomorphism algebras, by conjugation. -/
def conjEndAlgEquiv {A B : C} (π : A ≅ B) : End A ≃ₐ[k] End B where
  toFun f := π.inv ≫ f ≫ π.hom
  invFun g := π.hom ≫ g ≫ π.inv
  left_inv f := by simp
  right_inv g := by simp
  map_mul' f g := by simp [End.mul_def]
  map_add' f g := by
    change π.inv ≫ (f + g) ≫ π.hom = π.inv ≫ f ≫ π.hom + π.inv ≫ g ≫ π.hom
    rw [Preadditive.add_comp, Preadditive.comp_add]
  commutes' r := by
    change π.inv ≫ (r • 𝟙 A) ≫ π.hom = r • 𝟙 B
    simp

/-- The endomorphism algebra of an object of the monoidal opposite is that of the object. -/
def unmopEndAlgEquiv (A : Cᴹᵒᵖ) : End A ≃ₐ[k] End (unmop A) where
  toFun f := Quiver.Hom.unmop f
  invFun g := Quiver.Hom.mop g
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The powers of `mop X`, bracketed to the right, are the powers of `X`, bracketed to the
left. -/
def unmopPowIso (X : C) : ∀ m, unmop (tensorPow (mop X) m) ≅ lpow X m
  | 0 => Iso.refl _
  | m + 1 => whiskerRightIso (unmopPowIso X m) X

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The placed endomorphisms correspond under `KazhdanWenzl.unmopPowIso`. -/
theorem place_unmop_comp {X : C} (e : mop X ⊗ mop X ⟶ mop X ⊗ mop X) : ∀ (n : ℕ) (j : Fin n),
    (place (mop X) e n j).unmop ≫ (unmopPowIso X (n + 1)).hom =
      (unmopPowIso X (n + 1)).hom ≫ revPlace e.unmop n j
  | 0, j => j.elim0
  | n + 1, j => by
    induction j using Fin.cases with
    | zero =>
      change lastTwo e.unmop (unmop (tensorPow (mop X) n)) ≫ ((unmopPowIso X n).hom ▷ X) ▷ X =
        ((unmopPowIso X n).hom ▷ X) ▷ X ≫ lastTwo e.unmop (lpow X n)
      exact (whiskerRight_lastTwo e.unmop _).symm
    | succ i =>
      change (place (mop X) e n i).unmop ▷ X ≫ (unmopPowIso X (n + 1)).hom ▷ X =
        (unmopPowIso X (n + 1)).hom ▷ X ≫ revPlace e.unmop n i ▷ X
      rw [← comp_whiskerRight, place_unmop_comp e n i, comp_whiskerRight]

/-- **The cup–caps of a self-pairing form a Temperley–Lieb family.** -/
theorem isTLFamily_revPlace {X : C} [ExactPairing X X] {δ : k}
    (hloop : η_ X X ≫ ε_ X X = δ • 𝟙 (𝟙_ C)) (n : ℕ) :
    IsTLFamily δ (revPlace (ε_ X X ≫ η_ X X) n) := by
  have : MonoidalPreadditive Cᴹᵒᵖ := MonoidalPreadditive.monoidalOpposite
  have : MonoidalLinear k Cᴹᵒᵖ := MonoidalLinear.monoidalOpposite k
  let _ := TensorCat.exactPairingMop X X
  let π := unmopPowIso X (n + 1)
  let φ : End (tensorPow (mop X) (n + 1)) →ₐ[k] End (lpow X (n + 1)) :=
    ((unmopEndAlgEquiv _).trans (conjEndAlgEquiv π)).toAlgHom
  have h := isTLFamily_map (isTLFamily_tlEnd (V := mop X) (δ := δ)
    (Quiver.Hom.unmop_inj hloop) n) φ
  have e : (fun i => φ (tlEnd (mop X) n i)) = revPlace (ε_ X X ≫ η_ X X) n := funext fun i => by
    change π.inv ≫ (place (mop X) (ε_ (mop X) (mop X) ≫ η_ (mop X) (mop X)) n i).unmop ≫ π.hom = _
    rw [place_unmop_comp, Iso.inv_hom_id_assoc]
    rfl
  rwa [e] at h

/-- The powers of `V`, bracketed to the right, are the powers of `mop V`, bracketed to the
left. -/
def mopPowIso (V : C) : ∀ m, tensorPow V m ≅ unmop (lpow (mop V) m)
  | 0 => Iso.refl _
  | m + 1 => whiskerLeftIso V (mopPowIso V m)

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The placed endomorphisms correspond under `KazhdanWenzl.mopPowIso`. -/
theorem place_comp_mopPowIso {V : C} (e : V ⊗ V ⟶ V ⊗ V) : ∀ (n : ℕ) (j : Fin n),
    place V e n j ≫ (mopPowIso V (n + 1)).hom =
      (mopPowIso V (n + 1)).hom ≫ (revPlace (C := Cᴹᵒᵖ) (X := mop V) e.mop n j).unmop
  | 0, j => j.elim0
  | n + 1, j => by
    induction j using Fin.cases with
    | zero =>
      change onFirstTwo V (tensorPow V n) e ≫ V ◁ V ◁ (mopPowIso V n).hom =
        V ◁ V ◁ (mopPowIso V n).hom ≫ onFirstTwo V (unmop (lpow (mop V) n)) e
      simp only [onFirstTwo, Category.assoc]
      rw [← associator_naturality_right, ← whisker_exchange_assoc,
        associator_inv_naturality_right_assoc]
    | succ i =>
      change V ◁ place V e n i ≫ V ◁ (mopPowIso V (n + 1)).hom =
        V ◁ (mopPowIso V (n + 1)).hom ≫
          V ◁ (revPlace (C := Cᴹᵒᵖ) (X := mop V) e.mop n i).unmop
      rw [← whiskerLeft_comp, place_comp_mopPowIso e n i, whiskerLeft_comp]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The endomorphism algebra of a power of `V` is that of the power of `mop V` bracketed to the
left, the Temperley–Lieb generators corresponding to the placed cup–caps. -/
theorem exists_algEquiv_tlEnd (V : C) [ExactPairing V V] (n : ℕ) :
    ∃ φ : End (tensorPow V (n + 1)) ≃ₐ[k] End (lpow (mop V) (n + 1)),
      ∀ i, φ (tlEnd V n i) = revPlace (C := Cᴹᵒᵖ) (X := mop V) (ε_ V V ≫ η_ V V).mop n i := by
  refine ⟨(conjEndAlgEquiv (mopPowIso V (n + 1))).trans
    (unmopEndAlgEquiv (lpow (mop V) (n + 1))).symm, fun i => ?_⟩
  refine Quiver.Hom.unmop_inj ?_
  change (mopPowIso V (n + 1)).inv ≫ place V (ε_ V V ≫ η_ V V) n i ≫
    (mopPowIso V (n + 1)).hom = _
  rw [place_comp_mopPowIso, Iso.inv_hom_id_assoc]

/-- **The Markov property of linear functionals.** Functionals on the endomorphism algebras of
the powers that are unchanged by one more factor and multiply a shorter endomorphism followed
by `e` on the last two factors by `c` have the Markov property for the placed endomorphisms. -/
theorem markov_revPlace {X : C} (e : X ⊗ X ⟶ X ⊗ X) (τ : ∀ m, End (lpow X m) →ₗ[k] k) (c : k)
    (h1 : ∀ m (y : lpow X m ⟶ lpow X m), τ (m + 1) (y ▷ X) = τ m y)
    (h2 : ∀ m (y : lpow X (m + 1) ⟶ lpow X (m + 1)),
      τ (m + 2) (y ▷ X ≫ lastTwo e (lpow X m)) = c * τ (m + 1) y) :
    ∀ (n : ℕ) (j : Fin n) (x : End (lpow X (n + 1))),
      x ∈ Algebra.adjoin k (revPlace e n '' {i | j < i}) →
        τ (n + 1) (revPlace e n j * x) = c * τ (n + 1) x := by
  intro n
  induction n with
  | zero => exact fun j => j.elim0
  | succ n ih =>
    intro j
    let L : End (lpow X (n + 1)) →ₐ[k] End (lpow X (n + 1 + 1)) :=
      whiskerRightAlgHom k (lpow X (n + 1)) X
    refine Fin.cases ?_ (fun j' => ?_) j
    · intro x hx
      have hle : Algebra.adjoin k (revPlace e (n + 1) '' {i | 0 < i}) ≤ L.range := by
        refine Algebra.adjoin_le ?_
        rintro _ ⟨i, hi, rfl⟩
        obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.2 (ne_of_gt hi)
        exact ⟨revPlace e n i', rfl⟩
      obtain ⟨y, rfl⟩ : ∃ y, L y = x := hle hx
      exact (h2 n y).trans (congrArg (c * ·) (h1 (n + 1) y).symm)
    · intro x hx
      have hsub : revPlace e (n + 1) '' {i | j'.succ < i} ⊆
          L '' (revPlace e n '' {i | j' < i}) := by
        rintro _ ⟨i, hi, rfl⟩
        obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.2 (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hi))
        exact ⟨revPlace e n i', ⟨i', Fin.succ_lt_succ_iff.1 hi, rfl⟩, rfl⟩
      have hx' : x ∈ (Algebra.adjoin k (revPlace e n '' {i | j' < i})).map L := by
        rw [AlgHom.map_adjoin]
        exact Algebra.adjoin_mono hsub hx
      obtain ⟨x', hx', rfl⟩ : ∃ x' ∈ Algebra.adjoin k (revPlace e n '' {i | j' < i}),
          L x' = x := hx'
      have h3 : revPlace e (n + 1) j'.succ * L x' = L (revPlace e n j' * x') :=
        (map_mul L _ _).symm
      rw [h3]
      exact (h1 (n + 1) _).trans ((ih j' x' hx').trans (congrArg (c * ·) (h1 (n + 1) x').symm))

end KazhdanWenzl
