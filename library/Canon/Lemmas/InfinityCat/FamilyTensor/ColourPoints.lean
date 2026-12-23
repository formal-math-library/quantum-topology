import Canon.Lemmas.InfinityCat.FamilyTensor.MappedSections
import Canon.Lemmas.InfinityCat.NerveHoFunctor

/-!
# Colours of maps between the values of sections

Over each point a map between the values of two global sections is that of a unique map of
colours, and maps between the values that form squares with the arrows of the sections are those
of maps of colours that form squares with the arrows between the values of colours.

## Main definitions and results

* `InfinityCat.familyOver.valueObj`: the value of a section in the fibre at a point.
* `InfinityCat.familyOver.existsUnique_colourHom`: the map of colours.
* `InfinityCat.familyOver.pointValue_map_comp_valueArrow`: the squares.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat.SegalFibration (mapHo)
open InfinityCat.FreeSections
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat.familyOver

open SymmetricMonoidalInfinityCategory Operators

variable {B : Type u} [Category.{0} B] {X S : SSet.{u}} {q : X ⟶ S ⊗ NFin.{u}}
  [Quasicategory S] {hq : IsCoCartesianFamily q} {f : nerve B ⟶ S}
  {r : ∀ c : B, (sectionsCategory hq f (𝟙 (nerve B))).total ⟶
    (pointSections hq f (nerveEquiv.symm c)).total}
  (hr : ∀ c, IsRestriction hq f (𝟙 (nerve B)) (SSet.const (nerveEquiv.symm c))
    (SSet.const (nerveEquiv.symm c)) (r c))
  (a b : (sectionsAt q ((𝟙 (nerve B)) ▷ NFin.{u} ≫ f ▷ NFin.{u}) (NFin.pt 1) : SSet.{u}) _⦋0⦌)

/-- The value of a global section in the fibre at a point. -/
def valueObj (c : B) :
    ((truncation 2).obj
      (fibre (proj q f (NFin.pt 1)) (nerveEquiv.symm c) : SSet.{u})).HomotopyCategory :=
  HomotopyCategory.mk (partValue (T := Set.univ) a (fun _ => Set.mem_univ _) c).1

/-- It is the value of the colour. -/
theorem colourFibre_obj_eq_valueObj (c : B) :
    (colourFibre hq f (nerveEquiv.symm c)).obj ((colourFunctor (isOperatorCategory_homotopyIndex _)
        (isOperatorCategory_homotopyIndex _) (ofSymMon (hr c).isSymmetricMonoidalFunctor)).obj
          (colourAt (sectionsCategory hq f (𝟙 (nerve B))) a)) = valueObj a c :=
  colourFibre_obj_value hr (T := Set.univ) (fun _ => Set.mem_univ _) c

variable {a b}

/-- **A map between values is that of one map of colours.** -/
theorem existsUnique_colourHom {c : B} (u : valueObj a c ⟶ valueObj b c) :
    ∃! m : (colourFunctor (isOperatorCategory_homotopyIndex _) (isOperatorCategory_homotopyIndex _)
          (ofSymMon (hr c).isSymmetricMonoidalFunctor)).obj
            (colourAt (sectionsCategory hq f (𝟙 (nerve B))) a) ⟶
        (colourFunctor (isOperatorCategory_homotopyIndex _) (isOperatorCategory_homotopyIndex _)
          (ofSymMon (hr c).isSymmetricMonoidalFunctor)).obj
            (colourAt (sectionsCategory hq f (𝟙 (nerve B))) b),
      (colourFibre hq f (nerveEquiv.symm c)).map m =
        eqToHom (colourFibre_obj_eq_valueObj hr a c) ≫ u ≫
          eqToHom (colourFibre_obj_eq_valueObj hr b c).symm := by
  let K := colourFibre hq f (nerveEquiv.symm c)
  have : K.IsEquivalence := isEquivalence_colourFibre _
  exact ⟨K.preimage _, K.map_preimage _,
    fun m hm => K.map_injective (hm.trans (K.map_preimage _).symm)⟩

/-- The arrow of a section is the image of its edge. -/
theorem exists_valueArrow_eq [Quasicategory (familyOver q f (NFin.pt 1))] {c d : B} (θ : c ⟶ d) :
    ∃ h h', (valueArrow (hr c) (hr d) (h := 𝟙 (nerve B)) rfl rfl (nerve.edgeMk θ)).app
        (colourAt (sectionsCategory hq f (𝟙 (nerve B))) a) =
      eqToHom h ≫ (nerveHoFunctor (sectionMap q f (NFin.pt 1) (𝟙 _) a)).map θ ≫ eqToHom h' := by
  obtain ⟨h, h', hA⟩ := map_edge_eq_valueArrow hr (a := a) (T := Set.univ)
    (fun _ => Set.mem_univ _) θ
  obtain ⟨w, w', hw⟩ := homMk_eqToHom_conj ((nerve.edgeMk θ).map (sectionMap q f (NFin.pt 1) (𝟙 _) a))
    (((nerve.edgeMk θ).map (partSection (T := Set.univ) a fun _ => Set.mem_univ _)).map
      (InfinityCat.fullSubcomplex (familyOver q f (NFin.pt 1)) Set.univ).ι) rfl
  have hι := Truncated.mapHomotopyCategory_homMk
    ((truncation 2).map (InfinityCat.fullSubcomplex (familyOver q f (NFin.pt 1)) Set.univ).ι)
    ((nerve.edgeMk θ).map (partSection (T := Set.univ) a fun _ => Set.mem_univ _)).toTruncated
  have key : ∀ {𝒳 : Type u} [Category.{u} 𝒳] {s₀ s₁ t₀ t₁ v₀ v₁ : 𝒳} {M : t₀ ⟶ t₁}
      {A : v₀ ⟶ v₁} {N : s₀ ⟶ s₁} {o : t₀ = v₀} {o' : v₁ = t₁} {w : s₀ = t₀} {w' : t₁ = s₁},
      M = eqToHom o ≫ A ≫ eqToHom o' → N = eqToHom w ≫ M ≫ eqToHom w' →
        ∃ (g : v₀ = s₀) (g' : s₁ = v₁), A = eqToHom g ≫ N ≫ eqToHom g' := by
    intro 𝒳 _ s₀ s₁ t₀ t₁ v₀ v₁ M A N o o' w w' hM hN
    subst hM hN o o' w w'
    exact ⟨rfl, rfl, by simp⟩
  exact key (hι.symm.trans hA) hw

/-- **Squares of maps between values are squares of maps of colours.** -/
theorem pointValue_map_comp_valueArrow [Quasicategory (familyOver q f (NFin.pt 1))] {c d : B}
    (θ : c ⟶ d) {u₀ : valueObj a c ⟶ valueObj b c} {u₁ : valueObj a d ⟶ valueObj b d}
    {m₀ : (colourFunctor (isOperatorCategory_homotopyIndex _) (isOperatorCategory_homotopyIndex _)
          (ofSymMon (hr c).isSymmetricMonoidalFunctor)).obj
            (colourAt (sectionsCategory hq f (𝟙 (nerve B))) a) ⟶
        (colourFunctor (isOperatorCategory_homotopyIndex _) (isOperatorCategory_homotopyIndex _)
          (ofSymMon (hr c).isSymmetricMonoidalFunctor)).obj
            (colourAt (sectionsCategory hq f (𝟙 (nerve B))) b)}
    {m₁ : (colourFunctor (isOperatorCategory_homotopyIndex _) (isOperatorCategory_homotopyIndex _)
          (ofSymMon (hr d).isSymmetricMonoidalFunctor)).obj
            (colourAt (sectionsCategory hq f (𝟙 (nerve B))) a) ⟶
        (colourFunctor (isOperatorCategory_homotopyIndex _) (isOperatorCategory_homotopyIndex _)
          (ofSymMon (hr d).isSymmetricMonoidalFunctor)).obj
            (colourAt (sectionsCategory hq f (𝟙 (nerve B))) b)}
    (h₀ : (colourFibre hq f (nerveEquiv.symm c)).map m₀ =
      eqToHom (colourFibre_obj_eq_valueObj hr a c) ≫ u₀ ≫
        eqToHom (colourFibre_obj_eq_valueObj hr b c).symm)
    (h₁ : (colourFibre hq f (nerveEquiv.symm d)).map m₁ =
      eqToHom (colourFibre_obj_eq_valueObj hr a d) ≫ u₁ ≫
        eqToHom (colourFibre_obj_eq_valueObj hr b d).symm)
    (hu : (fibreι (proj q f (NFin.pt 1)) c).map u₀ ≫
        (nerveHoFunctor (sectionMap q f (NFin.pt 1) (𝟙 _) b)).map θ =
      (nerveHoFunctor (sectionMap q f (NFin.pt 1) (𝟙 _) a)).map θ ≫
        (fibreι (proj q f (NFin.pt 1)) d).map u₁) :
    let A := valueArrow (hr c) (hr d) (h := 𝟙 (nerve B)) rfl rfl (nerve.edgeMk θ)
    (pointValue hq f (nerveEquiv.symm c)).map m₀ ≫
        A.app (colourAt (sectionsCategory hq f (𝟙 (nerve B))) b) =
      A.app (colourAt (sectionsCategory hq f (𝟙 (nerve B))) a) ≫
        (pointValue hq f (nerveEquiv.symm d)).map m₁ := by
  intro A
  obtain ⟨ga, ga', hA⟩ := exists_valueArrow_eq hr (a := a) θ
  obtain ⟨gb, gb', hB⟩ := exists_valueArrow_eq hr (a := b) θ
  have key : ∀ {𝒦 𝒦' 𝒳 : Type u} [Category.{u} 𝒦] [Category.{u} 𝒦'] [Category.{u} 𝒳]
      (ι : 𝒦 ⥤ 𝒳) (ι' : 𝒦' ⥤ 𝒳) {s t sa sb : 𝒦} {s' t' sa' sb' : 𝒦'} {p p₁ : 𝒳} {p' p₁' : 𝒳}
      {P : p ⟶ p₁} {P' : p' ⟶ p₁'} {n : sa ⟶ sb} {n' : sa' ⟶ sb'} {u₀ : s ⟶ t} {u₁ : s' ⟶ t'}
      {α : ι.obj s ⟶ ι'.obj s'} {β : ι.obj t ⟶ ι'.obj t'} {Aa : p ⟶ p'} {Ab : p₁ ⟶ p₁'}
      {o : p = ι.obj sa} {o₁ : ι.obj sb = p₁} {o' : p' = ι'.obj sa'} {o₁' : ι'.obj sb' = p₁'}
      {i : sa = s} {i₁ : t = sb} {i' : sa' = s'} {i₁' : t' = sb'}
      {g g₁ g' g₁'},
      P = eqToHom o ≫ ι.map n ≫ eqToHom o₁ → P' = eqToHom o' ≫ ι'.map n' ≫ eqToHom o₁' →
      n = eqToHom i ≫ u₀ ≫ eqToHom i₁ → n' = eqToHom i' ≫ u₁ ≫ eqToHom i₁' →
      Aa = eqToHom g ≫ α ≫ eqToHom g' → Ab = eqToHom g₁ ≫ β ≫ eqToHom g₁' →
      ι.map u₀ ≫ β = α ≫ ι'.map u₁ → P ≫ Ab = Aa ≫ P' := by
    intro 𝒦 𝒦' 𝒳 _ _ _ ι ι' s t sa sb s' t' sa' sb' p p₁ p' p₁' P P' n n' u₀ u₁ α β Aa Ab o o₁
      o' o₁' i i₁ i' i₁' g g₁ g' g₁' hP hP' hn hn' hα hβ h
    subst hP hP' hn hn' hα hβ o o₁ o' o₁' i i₁ i' i₁'
    simpa using h
  exact key (fibreι (proj q f (NFin.pt 1)) c) (fibreι (proj q f (NFin.pt 1)) d)
    (Functor.congr_hom (colourFibre_comp_ι (hq := hq) (f := f) (nerveEquiv.symm c)).symm m₀)
    (Functor.congr_hom (colourFibre_comp_ι (hq := hq) (f := f) (nerveEquiv.symm d)).symm m₁)
    h₀ h₁ hA hB hu

end InfinityCat.familyOver

end
