/-
The label of a pair of translations at a product of two regular boundaries.
-/
import Canon.Lemmas.FusionFieldTheory.Boundary.RegularLabels
import Canon.TensorCat.TC.Product

/-!
# The label of a pair of translations

Let the pair of two boundaries be the regular boundary of `E = D ⊠ C` in two ways, one carrying
the translations of the first boundary to those by `b ⊠ 1`, the other those of the second to
those by `1 ⊠ a`. The two differ by an invertible object of `E`. When that object is `β ⊠ α` with
`β` invertible, moving one identification by `β` gives one that carries each pair of translations
to the translation by `b ⊠ a`.

* `FusionFieldTheory.Boundary.exists_pairLabel`: the statement.
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.FinBimodCat
open scoped Bicategory

universe w w₁ v₁ u₁ v₂ v₃ u₂ u₃

namespace FusionFieldTheory.Boundary

variable {k : Type w} [Field k] {C D E : FinTensorCat.{w, w, w + 1} k}

/-- The tensor product of two objects presented by pairs is presented by their tensor products. -/
theorem nonempty_product_tensor_iso (P : FinTensorCat.Product D C E) {b b' b'' : D.carrier}
    {a a' a'' : C.carrier} (i : b ⊗ b' ≅ b'') (j : a ⊗ a' ≅ a'') :
    Nonempty (P.functor.obj (b, a) ⊗ P.functor.obj (b', a') ≅ P.functor.obj (b'', a'')) :=
  ⟨Functor.Monoidal.μIso P.functor (b, a) (b', a') ≪≫ P.functor.mapIso (Iso.prod i j)⟩

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] (R : Dualizable.TCReading k B)
  (P : FinTensorCat.Product D C E) {U : Type u₂} [Category.{v₂} U] {V : Type u₃}
  [Category.{v₃} V] {u : U} {v : V}

/-- **The label of a pair of translations.** Two identifications of a pair with the regular
boundary of a product, one good for each factor, give one that is good for both. -/
theorem exists_pairLabel (pairing : V × U ⥤ (R.pt (FinTensorCat.vect k) ⟶ R.pt E))
    (Φu : C.carrier → (u ⟶ u)) (Φv : D.carrier → (v ⟶ v))
    (jv : pairing.obj (v, u) ≅ R.one (vectRegular E))
    (hjv : ∀ b, ∃ h : vectRegular E ⟶ vectRegular E,
      pairing.map (Prod.mkHom (Φv b) (𝟙 u)) ≫ jv.hom = jv.hom ≫ R.two h ∧
        Nonempty (h.toFunctor.obj (𝟙_ E.carrier) ≅ P.functor.obj (b, 𝟙_ C.carrier)))
    (ju : pairing.obj (v, u) ≅ R.one (vectRegular E))
    (hju : ∀ a, ∃ h : vectRegular E ⟶ vectRegular E,
      pairing.map (Prod.mkHom (𝟙 v) (Φu a)) ≫ ju.hom = ju.hom ≫ R.two h ∧
        Nonempty (h.toFunctor.obj (𝟙_ E.carrier) ≅ P.functor.obj (𝟙_ D.carrier, a)))
    (hinv : ∀ s s' : E.carrier, Nonempty (s ⊗ s' ≅ 𝟙_ E.carrier) →
      Nonempty (s' ⊗ s ≅ 𝟙_ E.carrier) → ∃ β β' α, Nonempty (β ⊗ β' ≅ 𝟙_ D.carrier) ∧
        Nonempty (β' ⊗ β ≅ 𝟙_ D.carrier) ∧ Nonempty (s ≅ P.functor.obj (β, α))) :
    ∃ i : pairing.obj (v, u) ≅ R.one (vectRegular E),
      ∀ b a, ∃ h : vectRegular E ⟶ vectRegular E,
        pairing.map (Prod.mkHom (Φv b) (Φu a)) ≫ i.hom = i.hom ≫ R.two h ∧
          Nonempty (h.toFunctor.obj (𝟙_ E.carrier) ≅ P.functor.obj (b, a)) := by
  obtain ⟨Φ, hiff, hsurj, hone, hmul, hkey⟩ := exists_translationClasses R E
  obtain ⟨s, hs⟩ := hsurj (jv.inv ≫ ju.hom)
  obtain ⟨s', hs'⟩ := hsurj (ju.inv ≫ jv.hom)
  obtain ⟨i₁⟩ : Nonempty (s ⊗ s' ≅ 𝟙_ E.carrier) :=
    (hiff _ _).1 (by rw [← hmul, hone, hs, hs']; simp)
  obtain ⟨i₂⟩ : Nonempty (s' ⊗ s ≅ 𝟙_ E.carrier) :=
    (hiff _ _).1 (by rw [← hmul, hone, hs, hs']; simp)
  obtain ⟨β, β', α, ⟨hβ⟩, ⟨hβ'⟩, ⟨hsα⟩⟩ := hinv s s' ⟨i₁⟩ ⟨i₂⟩
  let one : P.functor.obj (𝟙_ D.carrier, 𝟙_ C.carrier) ≅ 𝟙_ E.carrier :=
    (Functor.Monoidal.εIso P.functor).symm
  let ρ := P.functor.obj (β', 𝟙_ C.carrier)
  let ρ' := P.functor.obj (β, 𝟙_ C.carrier)
  have e₁ : Φ ρ ≫ Φ ρ' = 𝟙 _ := by
    rw [hmul, ← hone, hiff]
    exact ⟨(nonempty_product_tensor_iso P hβ (λ_ (𝟙_ C.carrier))).some ≪≫ one⟩
  have e₂ : Φ ρ' ≫ Φ ρ = 𝟙 _ := by
    rw [hmul, ← hone, hiff]
    exact ⟨(nonempty_product_tensor_iso P hβ' (λ_ (𝟙_ C.carrier))).some ≪≫ one⟩
  refine ⟨ju ≪≫ ⟨Φ ρ, Φ ρ', e₁, e₂⟩, fun b a => ?_⟩
  -- the identification is also `jv`, moved by a translation of the second factor only
  have hρs : Φ (P.functor.obj (𝟙_ D.carrier, α)) = Φ (ρ ⊗ s) := by
    rw [hiff]
    exact ⟨(nonempty_product_tensor_iso P hβ' (λ_ α)).some.symm ≪≫
      whiskerLeftIso ρ hsα.symm⟩
  have hju' : ju.hom ≫ Φ ρ = jv.hom ≫ Φ (P.functor.obj (𝟙_ D.carrier, α)) := by
    rw [hρs, ← hmul, hs]
    simp
  obtain ⟨h₁, hh₁, hv₁⟩ := hjv b
  obtain ⟨h₂, hh₂, hv₂⟩ := hju a
  rw [hkey h₁ _ hv₁] at hh₁
  rw [hkey h₂ _ hv₂] at hh₂
  obtain ⟨h, hh⟩ := exists_obj_unit (N := vectRegular E) (P.functor.obj (b, a))
  refine ⟨h, ?_, hh⟩
  have c₁ : Φ (P.functor.obj (b, 𝟙_ C.carrier)) ≫ Φ (P.functor.obj (𝟙_ D.carrier, α)) =
      Φ (P.functor.obj (𝟙_ D.carrier, α)) ≫ Φ (P.functor.obj (b, 𝟙_ C.carrier)) := by
    rw [hmul, hmul, hiff]
    exact ⟨(nonempty_product_tensor_iso P (λ_ b) (ρ_ α)).some ≪≫
      (nonempty_product_tensor_iso P (ρ_ b) (λ_ α)).some.symm⟩
  have c₂ : Φ (P.functor.obj (𝟙_ D.carrier, a)) ≫ Φ ρ =
      Φ ρ ≫ Φ (P.functor.obj (𝟙_ D.carrier, a)) := by
    rw [hmul, hmul, hiff]
    exact ⟨(nonempty_product_tensor_iso P (ρ_ β') (λ_ a)).some ≪≫
      (nonempty_product_tensor_iso P (λ_ β') (ρ_ a)).some.symm⟩
  have c₃ : Φ (P.functor.obj (b, 𝟙_ C.carrier)) ≫ Φ (P.functor.obj (𝟙_ D.carrier, a)) =
      R.two h := by
    rw [hkey h _ hh, hmul, hiff]
    exact nonempty_product_tensor_iso P (λ_ b) (ρ_ a)
  have hsplit : pairing.map (Prod.mkHom (Φv b) (Φu a)) =
      pairing.map (Prod.mkHom (Φv b) (𝟙 u)) ≫ pairing.map (Prod.mkHom (𝟙 v) (Φu a)) := by
    rw [← pairing.map_comp]
    exact congrArg _ (Prod.ext (Category.comp_id _).symm (Category.id_comp _).symm)
  rw [hsplit, ← c₃]
  simp only [Iso.trans_hom, Category.assoc]
  rw [reassoc_of% hh₂, c₂, reassoc_of% hju', reassoc_of% hh₁, reassoc_of% c₁,
    reassoc_of% hju']

end FusionFieldTheory.Boundary
