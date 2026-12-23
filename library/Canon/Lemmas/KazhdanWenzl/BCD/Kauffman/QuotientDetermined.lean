/-
The quotient of the Kauffman tangle category is determined by its parameters, over any field.
-/
import Canon.Lemmas.CategoryTheory.RetractFamily.Braided
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.NegligibleTangles

/-!
# The parameters determine the quotient of the tangle category

The tensor powers of the generator of a Kauffman quotient are a family closed under the tensor
product, whose morphisms are the framed tangles modulo the negligible combinations.  So two Kauffman
quotients with the same parameters are braided equivalent, over any field and without any
semisimplicity.

## Main definitions

* `TubaWenzl.powFamily`: the tensor powers of an object.

## Main results

* `TubaWenzl.powFamily_assoc`, `TubaWenzl.powFamily_leftUnit`, `TubaWenzl.powFamily_rightUnit`,
  `TubaWenzl.powFamily_braid_one_one`: its structure morphisms.
* `TubaWenzl.IsKauffmanQuotient.exists_linear_braided_equivalence`: the equivalence.
-/

open BraidRep (tensorPow)
open CategoryTheory MonoidalCategory Limits
open FurtherNotions FurtherNotions.UndirectedTangle

noncomputable section

namespace TubaWenzl

universe w v u v' u'

section Powers

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] (V : D)

/-- The tensor powers of an object as a family closed under the tensor product. -/
def powFamily : MonoidalFamily D (fun a b : ℕ => b + a) 0 where
  obj := tensorPow V
  μ := powAppend V
  ε := Iso.refl _

/-- The associator of three powers is the identity. -/
theorem powFamily_assoc (b c : ℕ) : ∀ a : ℕ, (powFamily V).assoc a b c =
    eqToHom (congrArg (tensorPow V) (Nat.add_assoc c b a).symm)
  | 0 => by
    change (powAppend V b c).inv ≫ (λ_ _).inv ▷ _ ≫ (α_ (𝟙_ D) _ _).hom ≫
      𝟙_ D ◁ (powAppend V b c).hom ≫ (λ_ _).hom = 𝟙 _
    simp
  | a + 1 => by
    have h := congrArg (V ◁ ·) (powFamily_assoc b c a)
    refine Eq.trans ?_ (h.trans (whiskerLeft_eqToHom_tensorPow (Nat.add_assoc c b a).symm))
    change (α_ V _ _ ≪≫ whiskerLeftIso V (powAppend V (b + a) c)).inv ≫
      (α_ V _ _ ≪≫ whiskerLeftIso V (powAppend V a b)).inv ▷ _ ≫ (α_ (V ⊗ _) _ _).hom ≫
        (V ⊗ _) ◁ (powAppend V b c).hom ≫
          (α_ V _ _ ≪≫ whiskerLeftIso V (powAppend V a (c + b))).hom =
      V ◁ ((powAppend V (b + a) c).inv ≫ (powAppend V a b).inv ▷ _ ≫ (α_ _ _ _).hom ≫
        _ ◁ (powAppend V b c).hom ≫ (powAppend V a (c + b)).hom)
    simp only [Iso.trans_inv, Iso.trans_hom, whiskerLeftIso_inv, whiskerLeftIso_hom]
    monoidal

/-- The left unitor of a power is the identity. -/
theorem powFamily_leftUnit (a : ℕ) : (powFamily V).leftUnit a = 𝟙 (tensorPow V a) := by
  change (λ_ _).inv ≫ 𝟙 _ ▷ _ ≫ (λ_ _).hom = 𝟙 _
  simp

/-- The right unitor of a power is the identity. -/
theorem powFamily_rightUnit : ∀ a : ℕ, (powFamily V).rightUnit a =
    eqToHom (congrArg (tensorPow V) (Nat.zero_add a))
  | 0 => by
    change (λ_ (𝟙_ D)).inv ≫ 𝟙_ D ◁ 𝟙 _ ≫ (ρ_ (𝟙_ D)).hom = 𝟙 _
    monoidal
  | a + 1 => by
    have h := congrArg (V ◁ ·) (powFamily_rightUnit a)
    refine Eq.trans ?_ (h.trans (whiskerLeft_eqToHom_tensorPow (Nat.zero_add a)))
    change (α_ V _ _ ≪≫ whiskerLeftIso V (powAppend V a 0)).inv ≫ (V ⊗ _) ◁ 𝟙 _ ≫ (ρ_ _).hom =
      V ◁ ((powAppend V a 0).inv ≫ _ ◁ 𝟙 _ ≫ (ρ_ _).hom)
    simp only [Iso.trans_inv, whiskerLeftIso_inv]
    monoidal

/-- The braiding of the first power with itself. -/
theorem powFamily_braid_one_one [BraidedCategory D] :
    (powFamily V).braid 1 1 = crossOn (β_ V V).hom (𝟙_ D) := by
  have h : (β_ (V ⊗ 𝟙_ D) (V ⊗ 𝟙_ D)).hom = ((ρ_ V).hom ⊗ₘ (ρ_ V).hom) ≫ (β_ V V).hom ≫
      ((ρ_ V).inv ⊗ₘ (ρ_ V).inv) := by
    rw [BraidedCategory.braiding_naturality_assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id,
      id_tensorHom_id, Category.comp_id]
  change (α_ V (𝟙_ D) (V ⊗ 𝟙_ D) ≪≫ whiskerLeftIso V (λ_ (V ⊗ 𝟙_ D))).inv ≫
    (β_ (V ⊗ 𝟙_ D) (V ⊗ 𝟙_ D)).hom ≫
      (α_ V (𝟙_ D) (V ⊗ 𝟙_ D) ≪≫ whiskerLeftIso V (λ_ (V ⊗ 𝟙_ D))).hom = _
  simp only [h, crossOn, MonoidalCategory.tensorHom_def, Iso.trans_inv, Iso.trans_hom,
    whiskerLeftIso_inv, whiskerLeftIso_hom]
  monoidal

end Powers

section Equivalence

variable {k : Type w} [Field k] {D : Type u} [Category.{v} D] [MonoidalCategory D]
  [BraidedCategory D] [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]
  {D' : Type u'} [Category.{v'} D'] [MonoidalCategory D'] [BraidedCategory D'] [Preadditive D']
  [Linear k D'] [MonoidalPreadditive D'] [MonoidalLinear k D'] {V : D} {V' : D'}

omit [BraidedCategory D] in
/-- Multiples side by side. -/
theorem smul_beside_smul {a a' b b' : ℕ} (c c' : k) (f : tensorPow V a ⟶ tensorPow V a')
    (g : tensorPow V b ⟶ tensorPow V b') :
    beside (c • f) (c' • g) = (c * c') • beside f g := by
  simp [beside, MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul,
    MonoidalLinear.smul_whiskerRight, smul_smul, mul_comm c']

/-- The values of two tangles side by side are the value of their juxtaposition. -/
theorem beside_framedValue {p : ExactPairing V V} {r : kˣ}
    (hk : p.coevaluation' ≫ (β_ V V).hom = (r⁻¹ : k) • p.coevaluation') {a a' b b' : ℕ}
    (x : UndirectedTangle a a') (y : UndirectedTangle b b') :
    beside (framedValue p x) (framedValue p y) =
      eqToHom (congrArg (tensorPow V) (Nat.add_comm b a)) ≫ framedValue p (tensor x y) ≫
        eqToHom (congrArg (tensorPow V) (Nat.add_comm a' b')) := by
  rw [framedValue_tensor hk]
  simp [powTensor, beside]

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
/-- A statement on the morphisms between two powers that holds for the multiples of tangles and for
sums holds for all, when the tangles span. -/
theorem framedValue_induction {p : ExactPairing V V} {m n : ℕ} {N : Submodule k _}
    (e : ((UndirectedTangle m n →₀ k) ⧸ N) ≃ₗ[k] (tensorPow V m ⟶ tensorPow V n))
    (he : ∀ x, e (Submodule.Quotient.mk (Finsupp.single x 1)) = framedValue p x)
    {P : (tensorPow V m ⟶ tensorPow V n) → Prop} (hz : P 0)
    (hs : ∀ (c : k) x, P (c • framedValue p x)) (ha : ∀ f g, P f → P g → P (f + g)) (f) : P f := by
  obtain ⟨a, rfl⟩ := e.surjective f
  induction a using Submodule.Quotient.induction_on with | _ a
  induction a using Finsupp.induction_linear with
  | zero => simpa using hz
  | add a b iha ihb =>
    rw [Submodule.Quotient.mk_add, map_add]
    exact ha _ _ iha ihb
  | single x c =>
    have h : Finsupp.single x c = c • Finsupp.single x (1 : k) := by simp
    rw [h, Submodule.Quotient.mk_smul, map_smul, he]
    exact hs c x

/-- **The parameters determine the quotient of the tangle category.** Over any field, two Kauffman
quotients with the same skein parameter, kink value and loop value are equivalent as linear braided
categories, by an equivalence that takes generator to generator. -/
theorem IsKauffmanQuotient.exists_linear_braided_equivalence {z r d : k}
    (h : IsKauffmanQuotient k V z r d) (h' : IsKauffmanQuotient k V' z r d) :
    ∃ (F : D ⥤ D') (_ : F.Braided) (_ : F.Additive), F.Linear k ∧ F.IsEquivalence ∧
      Nonempty (F.obj V ≅ V') := by
  lift r to kˣ using h.kink_ne_zero.isUnit
  obtain ⟨-, p, hk, he⟩ := h.exists_quotient_negligible_equiv
  obtain ⟨-, p', hk', he'⟩ := h'.exists_quotient_negligible_equiv
  choose e he using he
  choose e' he' using he'
  let φ (m n : ℕ) : (tensorPow V m ⟶ tensorPow V n) ≃ₗ[k] (tensorPow V' m ⟶ tensorPow V' n) :=
    (e m n).symm.trans (e' m n)
  have hφ {m n : ℕ} (x : UndirectedTangle m n) : φ m n (framedValue p x) = framedValue p' x := by
    rw [← he, ← he']
    exact congrArg (e' m n) ((e m n).symm_apply_apply _)
  have hid (m : ℕ) : φ m m (𝟙 _) = 𝟙 _ := by
    rw [← framedValue_strands hk, hφ, framedValue_strands hk']
  have hcast {m m' n n' : ℕ} (hm : m' = m) (hn : n = n') (f : tensorPow V m ⟶ tensorPow V n) :
      φ m' n' (eqToHom (congrArg _ hm) ≫ f ≫ eqToHom (congrArg _ hn)) =
        eqToHom (congrArg _ hm) ≫ φ m n f ≫ eqToHom (congrArg _ hn) := by
    subst hm hn
    simp
  have hcast' {m n : ℕ} (hm : m = n) :
      φ m n (eqToHom (congrArg _ hm)) = eqToHom (congrArg _ hm) := by
    subst hm
    exact hid m
  have hcomp {m n l : ℕ} (f : tensorPow V m ⟶ tensorPow V n) (g : tensorPow V n ⟶ tensorPow V l) :
      φ m l (f ≫ g) = φ m n f ≫ φ n l g := by
    induction f using framedValue_induction (e m n) (he m n) with
    | hz => simp
    | ha f f' hf hf' => rw [Preadditive.add_comp, map_add, map_add, hf, hf', Preadditive.add_comp]
    | hs c x =>
      induction g using framedValue_induction (e n l) (he n l) with
      | hz => simp
      | ha g g' hg hg' => rw [Preadditive.comp_add, map_add, map_add, hg, hg', Preadditive.comp_add]
      | hs c' y =>
        simp only [Linear.smul_comp, Linear.comp_smul, map_smul]
        rw [← framedValue_comp hk, hφ, hφ, hφ, framedValue_comp hk']
  have hten {a a' b b' : ℕ} (f : tensorPow V a ⟶ tensorPow V a')
      (g : tensorPow V b ⟶ tensorPow V b') :
      φ (b + a) (b' + a') (beside f g) = beside (φ a a' f) (φ b b' g) := by
    induction f using framedValue_induction (e a a') (he a a') with
    | hz => simp [beside]
    | ha f f' hf hf' =>
      simp only [beside, MonoidalPreadditive.add_tensor, Preadditive.add_comp, Preadditive.comp_add,
        map_add] at hf hf' ⊢
      rw [hf, hf']
    | hs c x =>
      induction g using framedValue_induction (e b b') (he b b') with
      | hz => simp [beside]
      | ha g g' hg hg' =>
        simp only [beside, MonoidalPreadditive.tensor_add, Preadditive.add_comp,
          Preadditive.comp_add, map_add] at hg hg' ⊢
        rw [hg, hg']
      | hs c' y =>
        rw [map_smul, map_smul, hφ, hφ, smul_beside_smul, smul_beside_smul, map_smul,
          beside_framedValue hk, beside_framedValue hk',
          hcast (Nat.add_comm b a) (Nat.add_comm a' b'), hφ]
  let Φ : MonoidalFamilyHom k (powFamily V) (powFamily V') :=
    { hom m n := (φ m n).toLinearMap
      map_id := hid
      map_comp := hcomp
      map_tensorHom := hten
      map_assoc a b c := by
        rw [powFamily_assoc, powFamily_assoc]
        exact hcast' (Nat.add_assoc c b a).symm
      map_leftUnit a := by
        rw [powFamily_leftUnit, powFamily_leftUnit]
        exact hid a
      map_rightUnit a := by
        rw [powFamily_rightUnit, powFamily_rightUnit]
        exact hcast' (Nat.zero_add a) }
  have hβ₁ : Φ.hom 2 2 ((powFamily V).braid 1 1) = (powFamily V').braid 1 1 := by
    rw [powFamily_braid_one_one, powFamily_braid_one_one]
    exact (congrArg (φ 2 2) (framedValue_crossing hk true).symm).trans
      ((hφ _).trans (framedValue_crossing hk' true))
  have hβ₂ (n : ℕ) : Φ.hom _ _ ((powFamily V).braid 1 n) = (powFamily V').braid 1 n := by
    induction n with
    | zero => exact Φ.map_braid_one_right 1
    | succ n ih => exact Φ.map_braid_mul_right hβ₁ ih
  have hβ (m n : ℕ) : Φ.hom _ _ ((powFamily V).braid m n) = (powFamily V').braid m n := by
    induction m with
    | zero => exact Φ.map_braid_one_left n
    | succ m ih => exact Φ.map_braid_mul_left (hβ₂ n) ih
  have := h.hasFiniteBiproducts
  have := h.isIdempotentComplete
  have := h'.hasFiniteBiproducts
  have := h'.isIdempotentComplete
  obtain ⟨F, hB, hA, hL, hE, hF⟩ := Φ.exists_braided_equivalence
    (fun Y => let ⟨l, e, s, r, h⟩ := h.exists_retract Y; ⟨l, e, ⟨⟨s, r, h⟩⟩⟩)
    (fun Y => let ⟨l, e, s, r, h⟩ := h'.exists_retract Y; ⟨l, e, ⟨⟨s, r, h⟩⟩⟩)
    (fun m n => (φ m n).bijective) hβ
  obtain ⟨i⟩ := hF 1
  exact ⟨F, hB, hA, hL, hE, ⟨F.mapIso (ρ_ V).symm ≪≫ i ≪≫ ρ_ V'⟩⟩

end Equivalence

end TubaWenzl
