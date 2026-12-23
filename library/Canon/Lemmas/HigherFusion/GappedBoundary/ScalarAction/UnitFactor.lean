/-
Morphisms over a section with a prescribed factor at the unit.
-/
import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Products.Basic

/-!
# Products with a factor at the unit, abstractly

A section `I : H ⥤ K` of two functors `P₁`, `P₂` has a third image through a category `V` with
exactly one morphism between any two objects, `I ⋙ P₀ = Z ⋙ U`. A morphism `t` between values of
`I` is then the product of `φ : a ⟶ a` with `η = P₁ t`, with value `P₂ t`, when `P₀ t` is a
conjugate of `φ` followed by a morphism from `V`.

* `HigherFusion.IsUnitFactor`: the relation.
* `HigherFusion.exists_unitFactor`: such morphisms exist when `(P₀, P₁)` is full.
* `HigherFusion.unitFactor_unique`: they are unique when it is faithful and `End a` commutes.
* `HigherFusion.exists_unitFactor_comp`: they are stable under composition with values of `I`.
* `HigherFusion.exists_unitFactor_map`: they are carried along maps of such data.
-/

open CategoryTheory

namespace HigherFusion

variable {H K S V : Type*} [Category H] [Category K] [Category S] [Category V]
  {I : H ⥤ K} {P₁ : K ⥤ H} {P₀ : K ⥤ S} {Z : H ⥤ V} {U : V ⥤ S}
  (h₁ : I ⋙ P₁ = 𝟭 H) (h₀ : I ⋙ P₀ = Z ⋙ U)

/-- The morphism `θ` is the product of `φ` with `η` through the section: some `t` between values
of `I` has values `η` and `θ` under `P₁` and `P₂` and, under `P₀`, a conjugate of `φ` followed by
a morphism from `V`. -/
def IsUnitFactor {P₂ : K ⥤ H} (h₁ : I ⋙ P₁ = 𝟭 H) (h₂ : I ⋙ P₂ = 𝟭 H) (h₀ : I ⋙ P₀ = Z ⋙ U)
    {a : S} (φ : a ⟶ a) {g h : H} (η θ : g ⟶ h) : Prop :=
  ∃ t : I.obj g ⟶ I.obj h,
    P₁.map t = eqToHom (Functor.congr_obj h₁ g) ≫ η ≫ eqToHom (Functor.congr_obj h₁ h).symm ∧
      P₂.map t = eqToHom (Functor.congr_obj h₂ g) ≫ θ ≫ eqToHom (Functor.congr_obj h₂ h).symm ∧
        ∃ (ρ : Z.obj g ⟶ Z.obj h) (i : U.obj (Z.obj g) ≅ a),
          P₀.map t = eqToHom (Functor.congr_obj h₀ g) ≫ (i.hom ≫ φ ≫ i.inv) ≫ U.map ρ ≫
            eqToHom (Functor.congr_obj h₀ h).symm

/-- Products exist. -/
theorem exists_unitFactor [(P₀.prod' P₁).Full] {g h : H} (η : g ⟶ h) {a : S} (φ : a ⟶ a)
    (i : U.obj (Z.obj g) ≅ a) :
    ∃ t : I.obj g ⟶ I.obj h,
      P₁.map t =
          eqToHom (Functor.congr_obj h₁ g) ≫ η ≫ eqToHom (Functor.congr_obj h₁ h).symm ∧
        ∃ (ρ : Z.obj g ⟶ Z.obj h) (i' : U.obj (Z.obj g) ≅ a),
          P₀.map t = eqToHom (Functor.congr_obj h₀ g) ≫ (i'.hom ≫ φ ≫ i'.inv) ≫ U.map ρ ≫
            eqToHom (Functor.congr_obj h₀ h).symm := by
  obtain ⟨t, ht⟩ := (P₀.prod' P₁).map_surjective (X := I.obj g) (Y := I.obj h)
    ((eqToHom (Functor.congr_obj h₀ g) ≫ (i.hom ≫ φ ≫ i.inv) ≫ U.map (Z.map η) ≫
        eqToHom (Functor.congr_obj h₀ h).symm,
      eqToHom (Functor.congr_obj h₁ g) ≫ η ≫ eqToHom (Functor.congr_obj h₁ h).symm))
  exact ⟨t, congrArg Prod.snd ht, Z.map η, i, congrArg Prod.fst ht⟩

/-- Products are unique. -/
theorem unitFactor_unique [(P₀.prod' P₁).Faithful] (hV : ∀ v w : V, Subsingleton (v ⟶ w))
    {g h : H} {η : g ⟶ h} {a : S} (hcomm : ∀ φ ψ : a ⟶ a, φ ≫ ψ = ψ ≫ φ) {φ : a ⟶ a}
    {t t' : I.obj g ⟶ I.obj h}
    (ht : P₁.map t =
      eqToHom (Functor.congr_obj h₁ g) ≫ η ≫ eqToHom (Functor.congr_obj h₁ h).symm)
    (ht' : P₁.map t' =
      eqToHom (Functor.congr_obj h₁ g) ≫ η ≫ eqToHom (Functor.congr_obj h₁ h).symm)
    {ρ ρ' : Z.obj g ⟶ Z.obj h} {i i' : U.obj (Z.obj g) ≅ a}
    (hs : P₀.map t = eqToHom (Functor.congr_obj h₀ g) ≫ (i.hom ≫ φ ≫ i.inv) ≫ U.map ρ ≫
      eqToHom (Functor.congr_obj h₀ h).symm)
    (hs' : P₀.map t' = eqToHom (Functor.congr_obj h₀ g) ≫ (i'.hom ≫ φ ≫ i'.inv) ≫ U.map ρ' ≫
      eqToHom (Functor.congr_obj h₀ h).symm) : t = t' := by
  apply (P₀.prod' P₁).map_injective
  refine Prod.ext ?_ (ht.trans ht'.symm)
  have e : i.hom ≫ φ ≫ i.inv = i'.hom ≫ φ ≫ i'.inv := by
    rw [← cancel_epi i'.inv, ← cancel_mono i.hom]
    simpa using hcomm (i'.inv ≫ i.hom) φ
  change P₀.map t = P₀.map t'
  rw [hs, hs', e, (hV _ _).elim ρ ρ']

include h₁ h₀ in
/-- Composing with values of the section multiplies the second factor. -/
theorem exists_unitFactor_comp (hV : ∀ v w : V, Subsingleton (v ⟶ w))
    (hV' : ∀ v w : V, Nonempty (v ≅ w)) {g' g h h' : H} (ξ : g' ⟶ g) (χ : h ⟶ h') {η : g ⟶ h}
    {a : S} {φ : a ⟶ a} {t : I.obj g ⟶ I.obj h}
    (ht : P₁.map t =
      eqToHom (Functor.congr_obj h₁ g) ≫ η ≫ eqToHom (Functor.congr_obj h₁ h).symm)
    {ρ : Z.obj g ⟶ Z.obj h} {i : U.obj (Z.obj g) ≅ a}
    (hs : P₀.map t = eqToHom (Functor.congr_obj h₀ g) ≫ (i.hom ≫ φ ≫ i.inv) ≫ U.map ρ ≫
      eqToHom (Functor.congr_obj h₀ h).symm) :
    P₁.map (I.map ξ ≫ t ≫ I.map χ) =
        eqToHom (Functor.congr_obj h₁ g') ≫ (ξ ≫ η ≫ χ) ≫
          eqToHom (Functor.congr_obj h₁ h').symm ∧
      ∃ (ρ' : Z.obj g' ⟶ Z.obj h') (i' : U.obj (Z.obj g') ≅ a),
        P₀.map (I.map ξ ≫ t ≫ I.map χ) =
          eqToHom (Functor.congr_obj h₀ g') ≫ (i'.hom ≫ φ ≫ i'.inv) ≫ U.map ρ' ≫
            eqToHom (Functor.congr_obj h₀ h').symm := by
  have e₁ := fun {p q : H} (m : p ⟶ q) => Functor.congr_hom h₁ m
  have e₀ := fun {p q : H} (m : p ⟶ q) => Functor.congr_hom h₀ m
  simp only [Functor.comp_map, Functor.id_map] at e₁ e₀
  obtain ⟨w⟩ := hV' (Z.obj g') (Z.obj g)
  refine ⟨by simp [e₁, ht], w.hom ≫ ρ ≫ Z.map χ, U.mapIso w ≪≫ i, ?_⟩
  simp [e₀, hs, (hV _ _).elim (Z.map ξ) w.hom]

section Map

variable {H' K' S' V' : Type*} [Category H'] [Category K'] [Category S'] [Category V']
  {I' : H' ⥤ K'} {P₁' : K' ⥤ H'} {P₀' : K' ⥤ S'} {Z' : H' ⥤ V'} {U' : V' ⥤ S'}
  (h₁' : I' ⋙ P₁' = 𝟭 H') (h₀' : I' ⋙ P₀' = Z' ⋙ U')
  {P₂ : K ⥤ H} {P₂' : K' ⥤ H'} (h₂ : I ⋙ P₂ = 𝟭 H) (h₂' : I' ⋙ P₂' = 𝟭 H')
  {A : H ⥤ H'} {B : K ⥤ K'} {L : S ⥤ S'} {M : V ⥤ V'}

include h₁ h₁' h₀ h₀' h₂ h₂' in
/-- Products go along maps of data. -/
theorem exists_unitFactor_map (sI : I ⋙ B = A ⋙ I') (s₁ : B ⋙ P₁' = P₁ ⋙ A)
    (s₂ : B ⋙ P₂' = P₂ ⋙ A) (s₀ : B ⋙ P₀' = P₀ ⋙ L) (sU : U ⋙ L = M ⋙ U')
    (sZ : Z ⋙ M = A ⋙ Z') {g h : H} {η θ : g ⟶ h} {a : S} {φ : a ⟶ a} {t : I.obj g ⟶ I.obj h}
    (ht : P₁.map t =
      eqToHom (Functor.congr_obj h₁ g) ≫ η ≫ eqToHom (Functor.congr_obj h₁ h).symm)
    (ht₂ : P₂.map t =
      eqToHom (Functor.congr_obj h₂ g) ≫ θ ≫ eqToHom (Functor.congr_obj h₂ h).symm)
    {ρ : Z.obj g ⟶ Z.obj h} {i : U.obj (Z.obj g) ≅ a}
    (hs : P₀.map t = eqToHom (Functor.congr_obj h₀ g) ≫ (i.hom ≫ φ ≫ i.inv) ≫ U.map ρ ≫
      eqToHom (Functor.congr_obj h₀ h).symm) :
    ∃ t' : I'.obj (A.obj g) ⟶ I'.obj (A.obj h),
      P₁'.map t' = eqToHom (Functor.congr_obj h₁' (A.obj g)) ≫ A.map η ≫
          eqToHom (Functor.congr_obj h₁' (A.obj h)).symm ∧
        P₂'.map t' = eqToHom (Functor.congr_obj h₂' (A.obj g)) ≫ A.map θ ≫
          eqToHom (Functor.congr_obj h₂' (A.obj h)).symm ∧
        ∃ (ρ' : Z'.obj (A.obj g) ⟶ Z'.obj (A.obj h)) (i' : U'.obj (Z'.obj (A.obj g)) ≅ L.obj a),
          P₀'.map t' = eqToHom (Functor.congr_obj h₀' (A.obj g)) ≫
            (i'.hom ≫ L.map φ ≫ i'.inv) ≫ U'.map ρ' ≫
              eqToHom (Functor.congr_obj h₀' (A.obj h)).symm := by
  have m₁ := Functor.congr_hom s₁ t
  have m₂ := Functor.congr_hom s₂ t
  have m₀ := Functor.congr_hom s₀ t
  have mU := Functor.congr_hom sU ρ
  simp only [Functor.comp_map] at m₁ m₂ m₀ mU
  have eZ : ∀ p : H, M.obj (Z.obj p) = Z'.obj (A.obj p) := fun p => Functor.congr_obj sZ p
  refine ⟨eqToHom (Functor.congr_obj sI g).symm ≫ B.map t ≫ eqToHom (Functor.congr_obj sI h),
    ?_, ?_, eqToHom (eZ g).symm ≫ M.map ρ ≫ eqToHom (eZ h),
    eqToIso ((congrArg U'.obj (eZ g).symm).trans (Functor.congr_obj sU (Z.obj g)).symm) ≪≫
      L.mapIso i, ?_⟩
  · simp [m₁, ht, eqToHom_map]
  · simp [m₂, ht₂, eqToHom_map]
  · simp [m₀, hs, mU, eqToHom_map]

end Map

end HigherFusion
