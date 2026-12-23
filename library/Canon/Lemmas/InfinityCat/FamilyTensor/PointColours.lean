import Canon.Lemmas.InfinityCat.FamilyTensor.UnitPoints
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Points and forms of colours from those of values

Let a global section be isomorphic to the unit.  Scalars of its values, and points and forms
between its values and those of other sections, are scalars of the units of the colours, and
points and forms of the values of colours, with the same relations.

## Main results

* `InfinityCat.familyOver.exists_pointForms`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open CategoryTheory.Functor.LaxMonoidal (ε)
open CategoryTheory.Functor.OplaxMonoidal (η)
open InfinityCat.FreeSections
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat.familyOver

open SymmetricMonoidalInfinityCategory Operators

/-- A square with identified corners, of conjugated maps. -/
theorem map_conj_square {𝒞 𝒞' 𝒟 : Type*} [Category 𝒞] [Category 𝒞'] [Category 𝒟] (F : 𝒞 ⥤ 𝒟)
    (F' : 𝒞' ⥤ 𝒟) {x y a b : 𝒞} {x' y' a' b' : 𝒞'} {μ : a ⟶ b} {μ' : a' ⟶ b'}
    {α : F.obj x ⟶ F'.obj x'} {β : F.obj y ⟶ F'.obj y'} (e₁ : x = a) (e₂ : b = y) (e₃ : x' = a')
    (e₄ : b' = y') {p p' p₁ p₁'}
    (h : F.map μ ≫ eqToHom p ≫ β ≫ eqToHom p' =
      (eqToHom p₁ ≫ α ≫ eqToHom p₁') ≫ F'.map μ') :
    F.map (eqToHom e₁ ≫ μ ≫ eqToHom e₂) ≫ β =
      α ≫ F'.map (eqToHom e₃ ≫ μ' ≫ eqToHom e₄) := by
  subst e₁ e₂ e₃ e₄
  simpa using h

/-- An object of the homotopy category of the fibre at a point. -/
abbrev fibreObj {B : Type u} [Category.{0} B] {X S : SSet.{u}} {q : X ⟶ S ⊗ NFin.{u}}
    {f : nerve B ⟶ S} (c : B)
    (x : (fibre (proj q f (NFin.pt 1)) (nerveEquiv.symm c) : SSet.{u}) _⦋0⦌) :
    ((truncation 2).obj
      (fibre (proj q f (NFin.pt 1)) (nerveEquiv.symm c) : SSet.{u})).HomotopyCategory :=
  HomotopyCategory.mk x

variable {B : Type u} [Category.{0} B] {X S : SSet.{u}} {q : X ⟶ S ⊗ NFin.{u}}
  [Quasicategory S] {hq : IsCoCartesianFamily q} {f : nerve B ⟶ S}
  {r : ∀ c : B, (sectionsCategory hq f (𝟙 (nerve B))).total ⟶
    (pointSections hq f (nerveEquiv.symm c)).total}
  (hr : ∀ c, IsRestriction hq f (𝟙 (nerve B)) (SSet.const (nerveEquiv.symm c))
    (SSet.const (nerveEquiv.symm c)) (r c))
  {s : (sectionsAt q ((𝟙 (nerve B)) ▷ NFin.{u} ≫ f ▷ NFin.{u}) (NFin.pt 1) : SSet.{u}) _⦋0⦌}
  (i : colourAt (sectionsCategory hq f (𝟙 (nerve B))) s ≅
    𝟙_ (Colours (isOperatorCategory_homotopyIndex (sectionsCategory hq f (𝟙 (nerve B))))))
  [∀ c : B, Preadditive (Colours (isOperatorCategory_homotopyIndex
    (pointSections hq f (nerveEquiv.symm c))))]
  [∀ c : B, Preadditive ((truncation 2).obj
    (fibre (proj q f (NFin.pt 1)) (nerveEquiv.symm c) : SSet.{u})).HomotopyCategory]
  [∀ c : B, (colourFibre hq f (nerveEquiv.symm c)).Additive]
  [Quasicategory (familyOver q f (NFin.pt 1))]

set_option maxHeartbeats 800000 in -- the long types of colours
include i in
/-- **Scalars, points and forms of values are those of colours.** -/
theorem exists_pointForms {ι : Type*} [Preorder ι]
    {d : ι → (sectionsAt q ((𝟙 (nerve B)) ▷ NFin.{u} ≫ f ▷ NFin.{u}) (NFin.pt 1) : SSet.{u}) _⦋0⦌}
    (dm : ∀ {a b : ι}, a ≤ b → (colourAt (sectionsCategory hq f (𝟙 (nerve B))) (d a) ⟶
      colourAt (sectionsCategory hq f (𝟙 (nerve B))) (d b)))
    {S₁ : nerve B ⟶ familyOver q f (NFin.pt 1)} (hS : sectionMap q f (NFin.pt 1) (𝟙 _) s = S₁)
    {D₁ : ι → (nerve B ⟶ familyOver q f (NFin.pt 1))}
    (hD : ∀ a, sectionMap q f (NFin.pt 1) (𝟙 _) (d a) = D₁ a)
    {O : ∀ c : B, (fibre (proj q f (NFin.pt 1)) (nerveEquiv.symm c) : SSet.{u}) _⦋0⦌}
    (hO : ∀ c, (O c).1 = S₁.app (op ⦋0⦌) (nerveEquiv.symm c))
    {N : ι → ∀ c : B, (fibre (proj q f (NFin.pt 1)) (nerveEquiv.symm c) : SSet.{u}) _⦋0⦌}
    (hN : ∀ a c, (N a c).1 = (D₁ a).app (op ⦋0⦌) (nerveEquiv.symm c))
    (M : ∀ {a b : ι}, a ≤ b → ∀ c : B, fibreObj (q := q) (f := f) c (N a c) ⟶ fibreObj (q := q) (f := f) c (N b c))
    {Λ : B → Type*} (σ : ∀ c, Λ c → (fibreObj (q := q) (f := f) c (O c) ⟶ fibreObj (q := q) (f := f) c (O c)))
    {V F : ι → B → Type u} [∀ a c, AddCommGroup (V a c)]
    (smul : ∀ a c, Λ c → V a c → V a c) (app : ∀ a c, F a c → V a c → Λ c)
    (tr : ∀ {a b}, a ≤ b → ∀ c, V a c → V b c) (push : ∀ a {c c'}, (c ⟶ c') → V a c → V a c')
    (u : ∀ a c, V a c →+ (fibreObj (q := q) (f := f) c (O c) ⟶ fibreObj (q := q) (f := f) c (N a c)))
    (ψ : ∀ a c, F a c → (fibreObj (q := q) (f := f) c (N a c) ⟶ fibreObj (q := q) (f := f) c (O c))) :
    let G := fun c : B => colourFunctor
      (isOperatorCategory_homotopyIndex (sectionsCategory hq f (𝟙 (nerve B))))
      (isOperatorCategory_homotopyIndex (pointSections hq f (nerveEquiv.symm c)))
      (ofSymMon (hr c).isSymmetricMonoidalFunctor)
    (∀ {a b} (h : a ≤ b) c, ∃ p p',
      (colourFibre hq f (nerveEquiv.symm c)).map ((G c).map (dm h)) =
        eqToHom p ≫ M h c ≫ eqToHom p') →
    (∀ a c l t, u a c (smul a c l t) = σ c l ≫ u a c t) →
    (∀ {a b} (h : a ≤ b) c t, u a c t ≫ M h c = u b c (tr h c t)) →
    (∀ a {c c'} (θ : c ⟶ c') t, ∃ p p' p₁ p₁',
      (fibreι (proj q f (NFin.pt 1)) c).map (u a c t) ≫
          eqToHom p ≫ (nerveHoFunctor (D₁ a)).map θ ≫ eqToHom p' =
        (eqToHom p₁ ≫ (nerveHoFunctor S₁).map θ ≫ eqToHom p₁') ≫
          (fibreι (proj q f (NFin.pt 1)) c').map (u a c' (push a θ t))) →
    (∀ a c g t, u a c t ≫ ψ a c g = σ c (app a c g t)) →
    ∃ (σ₀ : ∀ c, Λ c → (𝟙_ (Colours (isOperatorCategory_homotopyIndex
          (pointSections hq f (nerveEquiv.symm c)))) ⟶ 𝟙_ _))
      (ν : ∀ c, (colourFibre hq f (nerveEquiv.symm c)).obj (𝟙_ _) ≅ fibreObj (q := q) (f := f) c (O c))
      (P : ∀ a c, V a c →+ (𝟙_ _ ⟶ (G c).obj (colourAt _ (d a))))
      (Q : ∀ a c, F a c → ((G c).obj (colourAt _ (d a)) ⟶ 𝟙_ _)),
      (∀ c l, (colourFibre hq f (nerveEquiv.symm c)).map (σ₀ c l) =
        (ν c).hom ≫ σ c l ≫ (ν c).inv) ∧
      (∀ a c l t, P a c (smul a c l t) = σ₀ c l ≫ P a c t) ∧
      (∀ {a b} (h : a ≤ b) c t, P a c t ≫ (G c).map (dm h) = P b c (tr h c t)) ∧
      (∀ a {c c'} (θ : c ⟶ c') t,
        (pointValue hq f (nerveEquiv.symm c)).map (η (G c) ≫ P a c t) ≫
            (valueArrow (hr c) (hr c') (h := 𝟙 (nerve B)) rfl rfl (nerve.edgeMk θ)).app
              (colourAt _ (d a)) =
          (valueArrow (hr c) (hr c') (h := 𝟙 (nerve B)) rfl rfl (nerve.edgeMk θ)).app (𝟙_ _) ≫
            (pointValue hq f (nerveEquiv.symm c')).map (η (G c') ≫ P a c' (push a θ t))) ∧
      (∀ a c g t, P a c t ≫ Q a c g = σ₀ c (app a c g t)) ∧
      ∀ {a b} (h : a ≤ b) c {n : ℕ} (g : Fin n → F a c) (t : Fin n → V b c),
        M h c = ∑ l, ψ a c (g l) ≫ u b c (t l) →
          (G c).map (dm h) = ∑ l, Q a c (g l) ≫ P b c (t l) := by
  intro G hdm huσ huM huθ huψ
  subst hS
  obtain rfl : D₁ = fun a => sectionMap q f (NFin.pt 1) (𝟙 _) (d a) :=
    funext fun a => (hD a).symm
  have gS : ∀ c, valueObj s c = fibreObj (q := q) (f := f) c (O c) := fun c =>
    congrArg HomotopyCategory.mk (Subtype.ext (hO c).symm)
  have gD : ∀ a c, valueObj (d a) c = fibreObj (q := q) (f := f) c (N a c) := fun a c =>
    congrArg HomotopyCategory.mk (Subtype.ext (hN a c).symm)
  let K := fun c : B => colourFibre hq f (nerveEquiv.symm c)
  have hK : ∀ c, (K c).IsEquivalence := fun c => isEquivalence_colourFibre _
  let E := fun c : B => Functor.Monoidal.εIso (G c) ≪≫ (G c).mapIso i.symm
  let oS := fun c : B => eqToIso ((colourFibre_obj_eq_valueObj hr s c).trans (gS c))
  let oD := fun a (c : B) => eqToIso ((colourFibre_obj_eq_valueObj hr (d a) c).trans (gD a c))
  let σ₀ := fun c l => (E c).hom ≫ (K c).preimage ((oS c).hom ≫ σ c l ≫ (oS c).inv) ≫ (E c).inv
  let P : ∀ a c, V a c →+ (𝟙_ _ ⟶ (G c).obj (colourAt _ (d a))) := fun a c =>
    AddMonoidHom.mk' (fun t => (E c).hom ≫ (K c).preimage ((oS c).hom ≫ u a c t ≫ (oD a c).inv))
      fun t t' => by
        rw [← Preadditive.comp_add]
        refine congrArg ((E c).hom ≫ ·) ((K c).map_injective ?_)
        simp only [Functor.map_add, Functor.map_preimage, map_add, Preadditive.add_comp,
          Preadditive.comp_add]
  let Q := fun a c g => (K c).preimage ((oD a c).hom ≫ ψ a c g ≫ (oS c).inv) ≫ (E c).inv
  refine ⟨σ₀, fun c => ((K c).mapIso (E c)) ≪≫ oS c, P, Q, fun c l => ?_, fun a c l t => ?_,
    fun {a b} h c t => ?_, fun a {c c'} θ t => ?_, fun a c g t => ?_,
    fun {a b} h c n g t hgt => ?_⟩
  · change (K c).map (σ₀ c l) = _
    simp [σ₀]
  · refine (K c).map_injective ?_
    simp [P, σ₀, huσ]
  · refine (K c).map_injective ?_
    have h' : (K c).map ((G c).map (dm h)) = (oD a c).hom ≫ M h c ≫ (oD b c).inv := by
      obtain ⟨_, _, e⟩ := hdm h c
      exact e
    simp [P, h', reassoc_of% (huM h c t)]
  · have hv : ∀ c t, η (G c) ≫ P a c t = (G c).map i.inv ≫
        (K c).preimage ((oS c).hom ≫ u a c t ≫ (oD a c).inv) := fun c t => by
      simp [P, E, Functor.Monoidal.η_ε_assoc]
    obtain ⟨_, _, _, _, hsq⟩ := huθ a θ t
    refine unitPoint_comp_valueArrow hr i θ
      (map_conj_square _ _ (gS c) (gD a c).symm (gS c') (gD a c').symm hsq) _ _ ?_ ?_
    all_goals
      rw [hv, ← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
        Category.id_comp]
      refine (Functor.map_preimage _ _).trans ?_
      simp [oS, oD]
  · refine (K c).map_injective ?_
    simp [P, Q, σ₀, reassoc_of% (huψ a c g t)]
  · refine (K c).map_injective ?_
    have h' : (K c).map ((G c).map (dm h)) = (oD a c).hom ≫ M h c ≫ (oD b c).inv := by
      obtain ⟨_, _, e⟩ := hdm h c
      exact e
    simp [h', hgt, P, Q, Functor.map_sum, Preadditive.comp_sum, Preadditive.sum_comp]

end InfinityCat.familyOver

end
