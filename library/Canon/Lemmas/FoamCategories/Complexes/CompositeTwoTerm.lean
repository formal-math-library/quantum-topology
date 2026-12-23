/-
Horizontal composites of two complexes with two terms each, such as those of two crossings.
-/
import Canon.FoamCategories.ComplexComposite
import Canon.Lemmas.Bicategory.Preadditive
import Canon.Lemmas.MatrixFactorization.ComplexEquiv
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.Double
import Mathlib.Data.Int.Interval
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Composites of two complexes with two terms

A composite of `X ⟶ Y` and `Z ⟶ W`, both in the degrees `0` and `1`, is the square of a pair of
crossings: three terms, the middle one the sum of `X Z`'s two neighbours, with one of the four
edges negated (`FoamCat.exists_hcompComplex_twoTerm`).  Over the integers, the composite of the
multiplications by `2` and by `3` has a surjective last differential and that of two
multiplications by `2` has not.

## Main results

* `FoamCat.twoTermComplex`, `FoamCat.exists_hcompComplex_twoTerm`.
* `FoamCat.exists_section_hcompComplex_two_three`,
  `FoamCat.not_exists_section_hcompComplex_two_two`,
  `FoamCat.isEmpty_homotopy_zero_hcompComplex_two_two`.
-/

noncomputable section

open CategoryTheory Limits HomologicalComplex Bicategory

universe w v u

namespace FoamCat

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, HasFiniteBiproducts (a ⟶ b)]

/-- The complex of a 2-morphism, in the degrees `0` and `1`. -/
abbrev twoTermComplex {a b : B} {X Y : a ⟶ b} (f : X ⟶ Y) : BoundedHomComplex a b :=
  haveI : HasZeroObject (a ⟶ b) := hasZeroObject_of_hasFiniteBiproducts _
  ⟨double f (show (ComplexShape.up ℤ).Rel 0 1 from zero_add 1),
    (Set.finite_Icc 0 1).subset fun p hp => by
      by_contra hc
      refine hp (isZero_double_X _ _ p ?_ ?_) <;>
        · rintro rfl
          simp at hc⟩

variable [LocallyPreadditive B]

section Summands

variable {a b c : B} (K : BoundedHomComplex a b) (L : BoundedHomComplex b c)

/-- The inclusion of the composite of `K^i` and `L^j` into the composite complex. -/
def hcompComplexι (i j n : ℤ) (h : i + j = n) :
    K.1.X i ≫ L.1.X j ⟶ (hcompComplex K L).1.X n :=
  haveI := precomposing_additive a b c
  haveI : ∀ x : a ⟶ b, ((precomposing a b c).obj x).Additive := precomposing_obj_additive a b c
  haveI := hasMapBifunctor_of_isBounded (precomposing a b c) K.2 L.2
  ιMapBifunctor K.1 L.1 (precomposing a b c) (ComplexShape.up ℤ) i j n h

variable {K L}

/-- Maps out of a term of the composite agree if they agree on every summand. -/
theorem hcompComplex_hom_ext {n : ℤ} {T : a ⟶ c} {s t : (hcompComplex K L).1.X n ⟶ T}
    (h : ∀ i j hij, hcompComplexι K L i j n hij ≫ s = hcompComplexι K L i j n hij ≫ t) : s = t :=
  haveI := precomposing_additive a b c
  haveI : ∀ x : a ⟶ b, ((precomposing a b c).obj x).Additive := precomposing_obj_additive a b c
  haveI := hasMapBifunctor_of_isBounded (precomposing a b c) K.2 L.2
  mapBifunctor.hom_ext h

/-- Maps on the summands give a map out of the term of the composite. -/
theorem exists_hcompComplex_desc {n : ℤ} {T : a ⟶ c}
    (φ : ∀ i j, i + j = n → (K.1.X i ≫ L.1.X j ⟶ T)) :
    ∃ t, ∀ i j hij, hcompComplexι K L i j n hij ≫ t = φ i j hij :=
  haveI := precomposing_additive a b c
  haveI : ∀ x : a ⟶ b, ((precomposing a b c).obj x).Additive := precomposing_obj_additive a b c
  haveI := hasMapBifunctor_of_isBounded (precomposing a b c) K.2 L.2
  ⟨mapBifunctorDesc φ, fun i j hij => ι_mapBifunctorDesc _ i j hij⟩

/-- The differential of the composite on a summand. -/
theorem hcompComplexι_d (i j n i' j' n' : ℤ) (h : i + j = n) (hi : i + 1 = i') (hj : j + 1 = j')
    (hn : n + 1 = n') :
    hcompComplexι K L i j n h ≫ (hcompComplex K L).1.d n n' =
      K.1.d i i' ▷ L.1.X j ≫ hcompComplexι K L i' j n' (by omega) +
        i.negOnePow • (K.1.X i ◁ L.1.d j j' ≫ hcompComplexι K L i j' n' (by omega)) := by
  subst h hi hj hn
  have := precomposing_additive a b c
  have : ∀ x : a ⟶ b, ((precomposing a b c).obj x).Additive := precomposing_obj_additive a b c
  have := hasMapBifunctor_of_isBounded (precomposing a b c) K.2 L.2
  change ιMapBifunctor K.1 L.1 (precomposing a b c) (ComplexShape.up ℤ) i j (i + j) rfl ≫
      (mapBifunctor.D₁ K.1 L.1 (precomposing a b c) (ComplexShape.up ℤ) (i + j) (i + j + 1) +
        mapBifunctor.D₂ K.1 L.1 (precomposing a b c) (ComplexShape.up ℤ) (i + j) (i + j + 1)) = _
  rw [Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
    mapBifunctor.d₁_eq _ _ _ _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl) j (i + j + 1)
      (by simp; omega),
    mapBifunctor.d₂_eq _ _ _ _ i (show (ComplexShape.up ℤ).Rel j (j + 1) from rfl) (i + j + 1)
      (by simp; omega)]
  simp
  rfl

omit [∀ a b : B, HasFiniteBiproducts (a ⟶ b)] in
/-- A summand with a zero factor is zero. -/
theorem isZero_summand {x : a ⟶ b} {y : b ⟶ c} (h : IsZero x ∨ IsZero y) : IsZero (x ≫ y) :=
  haveI := precomposing_additive a b c
  haveI : ∀ g : a ⟶ b, ((precomposing a b c).obj g).Additive := precomposing_obj_additive a b c
  isZero_obj_obj (precomposing a b c) h

/-- The only summand that is not zero is the whole term. -/
theorem isIso_hcompComplexι {i j n : ℤ} (h : i + j = n)
    (hz : ∀ s t, s + t = n → s ≠ i → IsZero (K.1.X s) ∨ IsZero (L.1.X t)) :
    IsIso (hcompComplexι K L i j n h) := by
  obtain ⟨t, ht⟩ := exists_hcompComplex_desc (K := K) (L := L)
    (fun s t (hst : s + t = n) => if hs : s = i then
      eqToHom (show K.1.X s ≫ L.1.X t = K.1.X i ≫ L.1.X j by
        obtain rfl : t = j := by omega
        rw [hs]) else 0)
  refine ⟨t, (ht i j h).trans ((dif_pos rfl).trans rfl), hcompComplex_hom_ext fun p q hpq => ?_⟩
  by_cases hp : p = i
  · obtain rfl : q = j := by omega
    subst hp
    rw [← Category.assoc, ht, dif_pos rfl, eqToHom_refl, Category.id_comp, Category.comp_id]
  · exact (isZero_summand (hz p q hpq hp)).eq_of_src _ _

end Summands

/-- The composite of two complexes with two terms is a square with one edge negated: it has the
corners in the degrees `0` and `2`, a middle term that is the sum of the other two composites,
and nothing else. -/
theorem exists_hcompComplex_twoTerm {a b c : B} {X Y : a ⟶ b} {Z W : b ⟶ c} (f : X ⟶ Y)
    (g : Z ⟶ W) :
    (∀ n : ℤ, n ≠ 0 → n ≠ 1 → n ≠ 2 →
      IsZero ((hcompComplex (twoTermComplex f) (twoTermComplex g)).1.X n)) ∧
    ∃ (p : X ≫ Z ≅ (hcompComplex (twoTermComplex f) (twoTermComplex g)).1.X 0)
      (q : Y ≫ W ≅ (hcompComplex (twoTermComplex f) (twoTermComplex g)).1.X 2)
      (u : Y ≫ Z ⟶ (hcompComplex (twoTermComplex f) (twoTermComplex g)).1.X 1)
      (v : X ≫ W ⟶ (hcompComplex (twoTermComplex f) (twoTermComplex g)).1.X 1),
      p.hom ≫ (hcompComplex (twoTermComplex f) (twoTermComplex g)).1.d 0 1 =
          f ▷ Z ≫ u + X ◁ g ≫ v ∧
        u ≫ (hcompComplex (twoTermComplex f) (twoTermComplex g)).1.d 1 2 =
          -(Y ◁ g ≫ q.hom) ∧
        v ≫ (hcompComplex (twoTermComplex f) (twoTermComplex g)).1.d 1 2 = f ▷ W ≫ q.hom ∧
        ∀ {T : a ⟶ c} (φ : Y ≫ Z ⟶ T) (ψ : X ≫ W ⟶ T),
          ∃! t, u ≫ t = φ ∧ v ≫ t = ψ := by
  have : HasZeroObject (a ⟶ b) := hasZeroObject_of_hasFiniteBiproducts _
  have : HasZeroObject (b ⟶ c) := hasZeroObject_of_hasFiniteBiproducts _
  have hr : (ComplexShape.up ℤ).Rel 0 1 := zero_add 1
  set K := twoTermComplex f
  set L := twoTermComplex g
  have hK : ∀ i, i ≠ 0 → i ≠ 1 → IsZero (K.1.X i) := fun i => isZero_double_X f hr i
  have hL : ∀ j, j ≠ 0 → j ≠ 1 → IsZero (L.1.X j) := fun j => isZero_double_X g hr j
  have hz : ∀ s t, ¬((s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1)) →
      IsZero (K.1.X s) ∨ IsZero (L.1.X t) := fun s t h => by
    by_cases hs : s = 0 ∨ s = 1
    · exact Or.inr (hL t (by omega) (by omega))
    · exact Or.inl (hK s (by omega) (by omega))
  refine ⟨fun n h₀ h₁ h₂ => (IsZero.iff_id_eq_zero _).2 (hcompComplex_hom_ext fun i j hij =>
    (isZero_summand (hz i j (by omega))).eq_of_src _ _), ?_⟩
  let x : X ≅ K.1.X 0 := (doubleXIso₀ f hr).symm
  let y : Y ≅ K.1.X 1 := (doubleXIso₁ f hr zero_ne_one).symm
  let z : Z ≅ L.1.X 0 := (doubleXIso₀ g hr).symm
  let w : W ≅ L.1.X 1 := (doubleXIso₁ g hr zero_ne_one).symm
  have hxy : x.hom ≫ K.1.d 0 1 = f ≫ y.hom := by simp [x, y, K, double_d]
  have hzw : z.hom ≫ L.1.d 0 1 = g ≫ w.hom := by simp [z, w, L, double_d]
  have hK' : K.1.d 1 2 = 0 := (hK 2 (by norm_num) (by norm_num)).eq_of_tgt _ _
  have hL' : L.1.d 1 2 = 0 := (hL 2 (by norm_num) (by norm_num)).eq_of_tgt _ _
  have h00 : IsIso (hcompComplexι K L 0 0 0 rfl) :=
    isIso_hcompComplexι _ fun s t hst hs => hz s t (by omega)
  have h11 : IsIso (hcompComplexι K L 1 1 2 rfl) :=
    isIso_hcompComplexι _ fun s t hst hs => hz s t (by omega)
  have l0 : ∀ (r : a ⟶ b), r ◁ (0 : L.1.X 1 ⟶ L.1.X 2) = 0 :=
    fun r => haveI := precomposing_obj_additive a b c r
      ((precomposing a b c).obj r).map_zero _ _
  have r0 : ∀ (r : b ⟶ c), (0 : K.1.X 1 ⟶ K.1.X 2) ▷ r = 0 := fun r => by
    have := precomposing_additive a b c
    exact congrArg (fun s : (precomposing a b c).obj (K.1.X 1) ⟶ _ => s.app r)
      ((precomposing a b c).map_zero (K.1.X 1) (K.1.X 2))
  refine ⟨whiskerRightIso x Z ≪≫ whiskerLeftIso _ z ≪≫ asIso (hcompComplexι K L 0 0 0 rfl),
    whiskerRightIso y W ≪≫ whiskerLeftIso _ w ≪≫ asIso (hcompComplexι K L 1 1 2 rfl),
    y.hom ▷ Z ≫ K.1.X 1 ◁ z.hom ≫ hcompComplexι K L 1 0 1 rfl,
    x.hom ▷ W ≫ K.1.X 0 ◁ w.hom ≫ hcompComplexι K L 0 1 1 rfl, ?_, ?_, ?_, ?_⟩
  · simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, asIso_hom, Category.assoc]
    rw [hcompComplexι_d 0 0 0 1 1 1 rfl rfl rfl rfl]
    simp only [Int.negOnePow_zero, one_smul, Preadditive.comp_add]
    congr 1
    · rw [whisker_exchange_assoc, ← comp_whiskerRight_assoc, hxy, comp_whiskerRight_assoc]
    · rw [← whiskerLeft_comp_assoc, hzw, ← whisker_exchange_assoc, whiskerLeft_comp_assoc,
        ← whisker_exchange_assoc]
  · simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, asIso_hom, Category.assoc]
    rw [hcompComplexι_d 1 0 1 2 1 2 rfl rfl rfl rfl, hK', r0, zero_comp, zero_add,
      Int.negOnePow_one, Units.neg_smul, one_smul]
    simp only [Preadditive.comp_neg, neg_inj]
    rw [← whiskerLeft_comp_assoc, hzw, ← whisker_exchange_assoc, whiskerLeft_comp_assoc,
      ← whisker_exchange_assoc]
  · simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, asIso_hom, Category.assoc]
    rw [hcompComplexι_d 0 1 1 1 2 2 rfl rfl rfl rfl, hL', l0, zero_comp, smul_zero, add_zero,
      whisker_exchange_assoc, ← comp_whiskerRight_assoc, hxy, comp_whiskerRight_assoc]
  · intro T φ ψ
    obtain ⟨t, ht⟩ := exists_hcompComplex_desc (K := K) (L := L) (n := 1) (T := T) fun i j hij =>
      if hi : i = 1 then
        eqToHom (show K.1.X i ≫ L.1.X j = K.1.X 1 ≫ L.1.X 0 by
          obtain rfl : j = 0 := by omega
          rw [hi]) ≫ K.1.X 1 ◁ z.inv ≫ y.inv ▷ Z ≫ φ
      else if hi' : i = 0 then
        eqToHom (show K.1.X i ≫ L.1.X j = K.1.X 0 ≫ L.1.X 1 by
          obtain rfl : j = 1 := by omega
          rw [hi']) ≫ K.1.X 0 ◁ w.inv ≫ x.inv ▷ W ≫ ψ
      else 0
    refine ⟨t, ⟨?_, ?_⟩, fun t' ⟨hu, hv⟩ => hcompComplex_hom_ext fun i j hij => ?_⟩
    · simp [ht, ← whiskerLeft_comp_assoc, ← comp_whiskerRight_assoc]
    · simp [ht, ← whiskerLeft_comp_assoc, ← comp_whiskerRight_assoc]
    · rw [ht]
      by_cases hi : i = 1
      · subst hi
        obtain rfl : j = 0 := by omega
        rw [dif_pos rfl, eqToHom_refl, Category.id_comp, ← hu]
        simp [← whiskerLeft_comp_assoc, ← comp_whiskerRight_assoc]
      · by_cases hi' : i = 0
        · subst hi'
          obtain rfl : j = 1 := by omega
          rw [dif_neg hi, dif_pos rfl, eqToHom_refl, Category.id_comp, ← hv]
          simp [← whiskerLeft_comp_assoc, ← comp_whiskerRight_assoc]
        · exact (isZero_summand (hz i j (by omega))).eq_of_src _ _

section Multiples

variable {a b c : B} (X : a ⟶ b) (Z : b ⟶ c)

/-- The composite of the multiplications by two coprime integers has a last differential with
a section. -/
theorem exists_section_hcompComplex_of_isCoprime {m n : ℤ} (h : IsCoprime m n) :
    ∃ s, s ≫ (hcompComplex (twoTermComplex (m • 𝟙 X)) (twoTermComplex (n • 𝟙 Z))).1.d 1 2 =
      𝟙 _ := by
  obtain ⟨-, -, q, u, v, -, hu, hv, -⟩ := exists_hcompComplex_twoTerm (m • 𝟙 X) (n • 𝟙 Z)
  obtain ⟨r, t, hrt⟩ := h
  refine ⟨q.inv ≫ (r • v - t • u), ?_⟩
  have := ((locallyPreadditive_iff_additive (B := B)).1 ‹_›).1 X c
  have := ((locallyPreadditive_iff_additive (B := B)).1 ‹_›).2 a Z
  have h₁ : (m • 𝟙 X) ▷ Z = m • 𝟙 (X ≫ Z) := by
    exact ((postcomp a Z).map_zsmul (f := 𝟙 X) (r := m)).trans
      (congrArg (m • ·) (id_whiskerRight X Z))
  have h₂ : X ◁ (n • 𝟙 Z) = n • 𝟙 (X ≫ Z) := by
    exact ((precomp c X).map_zsmul (f := 𝟙 Z) (r := n)).trans
      (congrArg (n • ·) (Bicategory.whiskerLeft_id X Z))
  rw [Category.assoc, Preadditive.sub_comp, Preadditive.zsmul_comp, Preadditive.zsmul_comp, hv, hu,
    h₁, h₂]
  simp only [smul_neg, sub_neg_eq_add, Preadditive.zsmul_comp, Category.id_comp, smul_smul,
    ← add_smul, hrt, one_smul, Iso.inv_hom_id]

/-- The composite of two multiplications by `2` has such a section only if the identity of the
composite of the two terms is a double. -/
theorem exists_two_zsmul_eq_id_of_section
    (h : ∃ s, s ≫ (hcompComplex (twoTermComplex ((2 : ℤ) • 𝟙 X))
      (twoTermComplex ((2 : ℤ) • 𝟙 Z))).1.d 1 2 = 𝟙 _) :
    ∃ e : X ≫ Z ⟶ X ≫ Z, (2 : ℤ) • e = 𝟙 _ := by
  obtain ⟨-, -, q, u, v, -, hu, hv, huniv⟩ :=
    exists_hcompComplex_twoTerm ((2 : ℤ) • 𝟙 X) ((2 : ℤ) • 𝟙 Z)
  obtain ⟨s, hs⟩ := h
  have := ((locallyPreadditive_iff_additive (B := B)).1 ‹_›).1 X c
  have := ((locallyPreadditive_iff_additive (B := B)).1 ‹_›).2 a Z
  have h₁ : ((2 : ℤ) • 𝟙 X) ▷ Z = (2 : ℤ) • 𝟙 (X ≫ Z) := by
    exact ((postcomp a Z).map_zsmul (f := 𝟙 X) (r := (2 : ℤ))).trans
      (congrArg ((2 : ℤ) • ·) (id_whiskerRight X Z))
  have h₂ : X ◁ ((2 : ℤ) • 𝟙 Z) = (2 : ℤ) • 𝟙 (X ≫ Z) := by
    exact ((precomp c X).map_zsmul (f := 𝟙 Z) (r := (2 : ℤ))).trans
      (congrArg ((2 : ℤ) • ·) (Bicategory.whiskerLeft_id X Z))
  rw [h₂] at hu
  rw [h₁] at hv
  obtain ⟨t, ⟨htu, htv⟩, -⟩ := huniv (-q.hom) q.hom
  obtain ⟨t', -, ht'⟩ := huniv (-((2 : ℤ) • q.hom)) ((2 : ℤ) • q.hom)
  have e₁ := ht' _ ⟨by simpa [Preadditive.zsmul_comp] using hu,
    by simpa [Preadditive.zsmul_comp] using hv⟩
  have e₂ := ht' ((2 : ℤ) • t) ⟨by simp [htu], by simp [htv]⟩
  refine ⟨q.hom ≫ s ≫ t ≫ q.inv, ?_⟩
  rw [← Preadditive.comp_zsmul, ← Preadditive.comp_zsmul, ← Preadditive.zsmul_comp, e₂, ← e₁,
    ← Category.assoc s, hs]
  simp

end Multiples

section Integers

attribute [local instance] singleObjHomPreadditive

local instance : ∀ a b : MonoidalSingleObj (ModuleCat.{0} ℤ), HasFiniteBiproducts (a ⟶ b) :=
  fun _ _ => inferInstanceAs (HasFiniteBiproducts (ModuleCat.{0} ℤ))

local instance : LocallyPreadditive (MonoidalSingleObj (ModuleCat.{0} ℤ)) :=
  locallyPreadditive_singleObj _

/-- Over the integers the composite of the multiplications by `2` and by `3` has a last
differential with a section. -/
theorem exists_section_hcompComplex_two_three :
    let o := MonoidalSingleObj.star (ModuleCat.{0} ℤ)
    ∃ s, s ≫ (hcompComplex (twoTermComplex ((2 : ℤ) • 𝟙 (𝟙 o)))
      (twoTermComplex ((3 : ℤ) • 𝟙 (𝟙 o)))).1.d 1 2 = 𝟙 _ :=
  exists_section_hcompComplex_of_isCoprime _ _ ⟨-1, 1, by norm_num⟩

/-- Over the integers the composite of two multiplications by `2` has none. -/
theorem not_exists_section_hcompComplex_two_two :
    let o := MonoidalSingleObj.star (ModuleCat.{0} ℤ)
    ¬ ∃ s, s ≫ (hcompComplex (twoTermComplex ((2 : ℤ) • 𝟙 (𝟙 o)))
      (twoTermComplex ((2 : ℤ) • 𝟙 (𝟙 o)))).1.d 1 2 = 𝟙 _ := by
  intro o h
  obtain ⟨e, he⟩ := exists_two_zsmul_eq_id_of_section _ _ h
  have h₁ := congrArg (fun x => (λ_ (𝟙 o)).inv ≫ x ≫ (λ_ (𝟙 o)).hom) he
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp,
    Iso.inv_hom_id] at h₁
  have key : ∀ g : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ, (2 : ℤ) • g ≠ 𝟙 _ := fun g hg => by
    have h₂ := congrArg (fun g : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => g.hom (1 : ℤ)) hg
    change (2 : ℤ) • g.hom (1 : ℤ) = (1 : ℤ) at h₂
    exact absurd (show (2 : ℤ) ∣ 1 from ⟨(show ℤ from g.hom (1 : ℤ)), h₂.symm⟩) (by norm_num)
  exact key _ h₁

/-- So that composite is not contractible. -/
theorem isEmpty_homotopy_zero_hcompComplex_two_two :
    let o := MonoidalSingleObj.star (ModuleCat.{0} ℤ)
    IsEmpty (Homotopy (𝟙 (hcompComplex (twoTermComplex ((2 : ℤ) • 𝟙 (𝟙 o)))
      (twoTermComplex ((2 : ℤ) • 𝟙 (𝟙 o)))).1) 0) := by
  intro o
  refine ⟨fun h => not_exists_section_hcompComplex_two_two ⟨h.hom 2 1, ?_⟩⟩
  have e := h.comm 2
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 2 3 from rfl),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel 1 2 from rfl)] at e
  have hd : (hcompComplex (twoTermComplex ((2 : ℤ) • 𝟙 (𝟙 o)))
      (twoTermComplex ((2 : ℤ) • 𝟙 (𝟙 o)))).1.d 2 3 = 0 :=
    ((exists_hcompComplex_twoTerm _ _).1 3 (by norm_num) (by norm_num) (by norm_num)).eq_of_tgt _ _
  rw [hd, zero_comp, zero_add, HomologicalComplex.zero_f, add_zero] at e
  exact e.symm

end Integers

end FoamCat

end
