import Canon.Lemmas.InfinityCat.FamilyTensor.MappedSections
import Canon.Lemmas.InfinityCat.Operators.ColourVertices

/-!
# Values of images of maps of sections

Let a map `ψ` to the sections of another family have at each object the values sent from those of
a map `ξ` to the global sections of a family.  Then the values of the image of a map are the maps
between values of the colours of its image under `ξ`.

## Main results

* `InfinityCat.familyOver.map_value_eq_valueHom`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open InfinityCat.FreeSections
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat.familyOver

open SymmetricMonoidalInfinityCategory Operators

section

variable {D : Type*} [Category* D]

/-- A conjugate of a conjugate of a map is a conjugate of it. -/
private theorem exists_eqToHom_conj_congr {a a' b b' c c' : D}
    {x : a ⟶ a'} {y : b ⟶ b'} (p : c = a) (p' : a' = c') (h : a = b) (h' : b' = a')
    (hxy : x = eqToHom h ≫ y ≫ eqToHom h') :
    ∃ (g : c = b) (g' : b' = c'), eqToHom p ≫ x ≫ eqToHom p' = eqToHom g ≫ y ≫ eqToHom g' := by
  subst hxy h h' p p'
  exact ⟨rfl, rfl, by simp⟩

/-- Conjugates of one map agree. -/
private theorem eq_conj_of_eq {a a' b b' e e' g g' : D} {x : a ⟶ a'} {z : b ⟶ b'} {w : g ⟶ g'}
    {y : e ⟶ e'} {i : a = b} {i' : b' = a'} (hxz : x = eqToHom i ≫ z ≫ eqToHom i') {j : b = e}
    {j' : e' = b'} (hzy : z = eqToHom j ≫ y ≫ eqToHom j') {k : g = e} {k' : e' = g'}
    (hwy : w = eqToHom k ≫ y ≫ eqToHom k') (m : a = g) (m' : g' = a') :
    x = eqToHom m ≫ w ≫ eqToHom m' := by
  subst hxz hzy hwy i i' j j' k k'
  simp

end

/-- Maps with equal images. -/
private theorem exists_map_of_eq {L Y : SSet.{u}} {α β : L ⟶ Y} (h : α = β) {s t : L _⦋0⦌}
    (l : HomotopyCategory.mk (V := (truncation 2).obj L) s ⟶ HomotopyCategory.mk t) :
    ∃ g g', (mapHo α).map l = eqToHom g ≫ (mapHo β).map l ≫ eqToHom g' := by
  subst h
  exact ⟨rfl, rfl, by simp⟩

section

variable {X S Z P : SSet.{u}} {q : X ⟶ S ⊗ NFin.{u}} [Quasicategory S] [Quasicategory P]
  {hq : IsCoCartesianFamily q} {f : P ⟶ S} {T : Set ((familyOver q f (NFin.pt 1)) _⦋0⦌)}
  {p : Z ⟶ P} (Φ : (InfinityCat.fullSubcomplex (familyOver q f (NFin.pt 1)) T : SSet.{u}) ⟶ Z)
  (hΦ : Φ ≫ p = (InfinityCat.fullSubcomplex _ T).ι ≫ proj q f (NFin.pt 1))
  {c : P _⦋0⦌}
  {A A' : Operators.Colours (Operators.isOperatorCategory_homotopyIndex (pointSections hq f c))}
  {a a' : (fibrePart T c : SSet.{u}) _⦋0⦌}
  (hA : (colourFibre hq f c).obj A =
    HomotopyCategory.mk (V := (truncation 2).obj (fibre (proj q f (NFin.pt 1)) c : SSet.{u})) a.1)
  (hA' : (colourFibre hq f c).obj A' =
    HomotopyCategory.mk (V := (truncation 2).obj (fibre (proj q f (NFin.pt 1)) c : SSet.{u})) a'.1)

/-- A map of colours that is a value of a map of the part gives the image of the latter. -/
theorem exists_mappedHom_eq_map {L : SSet.{u}} {E : L ⟶ (fibrePart T c : SSet.{u})}
    {s t : L _⦋0⦌} (hs : E.app _ s = a) (ht : E.app _ t = a') (m : A ⟶ A')
    (l : HomotopyCategory.mk (V := (truncation 2).obj L) s ⟶ HomotopyCategory.mk t) {h h'}
    (hm : (colourFibre hq f c).map m =
      eqToHom h ≫ (mapHo (E ≫ (fibrePart T c).ι)).map l ≫ eqToHom h') :
    ∃ g g', mappedHom Φ hΦ hA hA' m =
      eqToHom g ≫ (mapHo (E ≫ mappedFibre Φ hΦ c)).map l ≫ eqToHom g' := by
  subst hs ht
  have : Quasicategory (fibre (proj q f (NFin.pt 1)) c : SSet.{u}) :=
    have := (isCoCartesianFibration_proj (v := NFin.pt 1) (f := f) hq.1).1
    quasicategory_fibre _ _
  have := faithful_mapHomotopyCategory_ι
    {x : (fibre (proj q f (NFin.pt 1)) c : SSet.{u}) _⦋0⦌ | x.1 ∈ T}
  have hp : partHom hA hA' m = (mapHo E).map l := by
    refine (mapHo (fibrePart T c).ι).map_injective ?_
    refine (map_partHom hA hA' m).trans ?_
    rw [hm, Functor.congr_hom (mapHo_comp E (fibrePart T c).ι) l]
    simp only [Functor.comp_map, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    exact (Category.id_comp _).trans (Category.comp_id _)
  exact ⟨_, _, (congrArg (mapHo (mappedFibre Φ hΦ c)).map hp).trans
    (Functor.congr_hom (mapHo_comp E (mappedFibre Φ hΦ c)).symm l)⟩

end

section

variable {B : Type u} [Category.{0} B] {X S : SSet.{u}} {q : X ⟶ S ⊗ NFin.{u}}
  [Quasicategory S] {hq : IsCoCartesianFamily q} {f : nerve B ⟶ S}
  {r : ∀ c : B, (sectionsCategory hq f (𝟙 (nerve B))).total ⟶
    (pointSections hq f (nerveEquiv.symm c)).total}
  (hr : ∀ c, IsRestriction hq f (𝟙 (nerve B)) (SSet.const (nerveEquiv.symm c))
    (SSet.const (nerveEquiv.symm c)) (r c))
  {L : SSet.{u}}
  {ξ : L ⟶ (sectionsAt q ((𝟙 (nerve B)) ▷ NFin.{u} ≫ f ▷ NFin.{u}) (NFin.pt 1) : SSet.{u})}
  {c : B} {E : L ⟶ (fibre (proj q f (NFin.pt 1)) (nerveEquiv.symm c) : SSet.{u})}
  (hE : E ≫ (fibre (proj q f (NFin.pt 1)) (nerveEquiv.symm c)).ι =
    ξ ≫ evalSection q f (NFin.pt 1) (𝟙 (nerve B)) (nerveEquiv.symm c))
  {s t : L _⦋0⦌}

open SymmetricMonoidalInfinityCategory Operators

include hE in
/-- **The colours of images of maps are their values.** -/
theorem exists_colourFibre_map_eq
    (l : HomotopyCategory.mk (V := (truncation 2).obj L) s ⟶ HomotopyCategory.mk t) :
    ∃ h h', (colourFibre hq f (nerveEquiv.symm c)).map
        ((colourFunctor (isOperatorCategory_homotopyIndex _) (isOperatorCategory_homotopyIndex _)
          (ofSymMon (hr c).isSymmetricMonoidalFunctor)).map
            ((underlyingToColours (sectionsCategory hq f (𝟙 (nerve B)))).map ((mapHo ξ).map l))) =
      eqToHom h ≫ (mapHo E).map l ≫ eqToHom h' := by
  let C := sectionsCategory hq f (𝟙 (nerve B))
  let uF := underlyingFunctor (hr c).isSymmetricMonoidalFunctor
  have hev : E = (ξ ≫ uF.hom) ≫ pointEval hq f (nerveEquiv.symm c) := by
    refine (cancel_mono (fibre (proj q f (NFin.pt 1)) (nerveEquiv.symm c)).ι).1 (hE.trans ?_)
    simp only [pointEval, Category.assoc, Subcomplex.lift_ι]
    exact congrArg (ξ ≫ ·) (((hr c).comp_evalSection ((const_comp _ (𝟙 (nerve B))).trans rfl)
      (stdSimplex.obj₀Equiv.symm 0)).trans
        (congrArg (evalSection q f (NFin.pt 1) (𝟙 _)) (const_app_vertex _ _))).symm
  have h₁ := Functor.congr_hom (coloursToUnderlying_comp_functor
    (hr c).isSymmetricMonoidalFunctor) ((underlyingToColours C).map ((mapHo ξ).map l))
  have := isEquivalence_underlyingToColours C
  have h₂ : (coloursToUnderlying C).map ((underlyingToColours C).map ((mapHo ξ).map l)) =
      (mapHo ξ).map l :=
    (underlyingToColours C).map_injective (underlyingToColours_map_underlyingHom C _)
  have h₃ : mapHo E = mapHo ξ ⋙ mapHo uF.hom ⋙ mapHo (pointEval hq f (nerveEquiv.symm c)) :=
    (congrArg mapHo hev).trans ((mapHo_comp _ _).trans (congrArg (· ⋙ _) (mapHo_comp _ _)))
  change ∃ h h', (mapHo (pointEval hq f (nerveEquiv.symm c))).map
    ((coloursToUnderlying _).map _) = eqToHom h ≫ _ ≫ eqToHom h'
  erw [h₁]
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map, Functor.comp_map]
  erw [h₂]
  exact exists_eqToHom_conj_congr _ _ _ _ (Functor.congr_hom h₃.symm l)

end

open SymmetricMonoidalInfinityCategory Operators

variable {B : Type u} [Category.{0} B] {X S Z : SSet.{u}} {q : X ⟶ S ⊗ NFin.{u}}
  [Quasicategory S] {hq : IsCoCartesianFamily q} {f : nerve B ⟶ S}
  {T : Set ((familyOver q f (NFin.pt 1)) _⦋0⦌)}
  {r : ∀ c : B, (sectionsCategory hq f (𝟙 (nerve B))).total ⟶
    (pointSections hq f (nerveEquiv.symm c)).total}
  (hr : ∀ c, IsRestriction hq f (𝟙 (nerve B)) (SSet.const (nerveEquiv.symm c))
    (SSet.const (nerveEquiv.symm c)) (r c))
  {p : Z ⟶ nerve B}
  {Φ : (InfinityCat.fullSubcomplex (familyOver q f (NFin.pt 1)) T : SSet.{u}) ⟶ Z}
  (hΦ : Φ ≫ p = (InfinityCat.fullSubcomplex _ T).ι ≫ proj q f (NFin.pt 1))
  {L : SSet.{u}}
  {ξ : L ⟶ (sectionsAt q ((𝟙 (nerve B)) ▷ NFin.{u} ≫ f ▷ NFin.{u}) (NFin.pt 1) : SSet.{u})}
  {ψ : L ⟶ (sectionsIn p Set.univ : SSet.{u})} {c : B}
  {E : L ⟶ (fibrePart T (nerveEquiv.symm c) : SSet.{u})}
  (hψ : ψ ≫ value p Set.univ c = E ≫ mappedFibre Φ hΦ (nerveEquiv.symm c))
  (hE : E ≫ (fibrePart T (nerveEquiv.symm c)).ι ≫
      (fibre (proj q f (NFin.pt 1)) (nerveEquiv.symm c)).ι =
    ξ ≫ evalSection q f (NFin.pt 1) (𝟙 (nerve B)) (nerveEquiv.symm c))
  {s t : L _⦋0⦌}
  (ha : ∀ v, (sectionMap q f (NFin.pt 1) (𝟙 _) (ξ.app _ s)).app _ v ∈ T)
  (hb : ∀ v, (sectionMap q f (NFin.pt 1) (𝟙 _) (ξ.app _ t)).app _ v ∈ T)
  (hx : (homVertexEquiv (nerve B) Z).symm (ψ.app _ s).1 = partSection (ξ.app _ s) ha ≫ Φ)
  (hy : (homVertexEquiv (nerve B) Z).symm (ψ.app _ t).1 = partSection (ξ.app _ t) hb ≫ Φ)

include hψ hE in
/-- **The values of images are the maps between values of the colours.** -/
theorem map_value_eq_valueHom
    (l : HomotopyCategory.mk (V := (truncation 2).obj L) s ⟶ HomotopyCategory.mk t) :
    (mapHo (value p Set.univ c)).map ((mapHo ψ).map l) =
      valueHom hr ha hb hΦ hx hy
        ((colourFunctor (isOperatorCategory_homotopyIndex _) (isOperatorCategory_homotopyIndex _)
          (ofSymMon (hr c).isSymmetricMonoidalFunctor)).map
            ((underlyingToColours (sectionsCategory hq f (𝟙 (nerve B)))).map
              ((mapHo ξ).map l))) := by
  have hEa : ∀ (z : L _⦋0⦌) (hz : ∀ v, (sectionMap q f (NFin.pt 1) (𝟙 _) (ξ.app _ z)).app _ v ∈ T),
      E.app (op ⦋0⦌) z = partValue (ξ.app _ z) hz c := fun z hz => Subtype.ext (Subtype.ext
    ((congrArg (fun m : L ⟶ familyOver q f (NFin.pt 1) => m.app (op ⦋0⦌) z) hE).trans
      (evalSection_app _ _ _)))
  obtain ⟨h₁, h₂, hm⟩ := exists_colourFibre_map_eq hr
    (E := E ≫ (fibrePart T (nerveEquiv.symm c)).ι) ((Category.assoc _ _ _).trans hE) l
  obtain ⟨k, k', hk⟩ := exists_mappedHom_eq_map Φ hΦ (colourFibre_obj_value hr ha c)
    (colourFibre_obj_value hr hb c) (hEa s ha) (hEa t hb) _ _ hm
  obtain ⟨j, j', hj⟩ := exists_map_of_eq hψ l
  exact eq_conj_of_eq (Functor.congr_hom (mapHo_comp ψ (value p Set.univ c)).symm l) hj hk _ _

end InfinityCat.familyOver

end
