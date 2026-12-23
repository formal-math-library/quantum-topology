import Canon.Lemmas.InfinityCat.FamilyTensor.MappedValues
import Canon.Lemmas.InfinityCat.FreeSections.Evaluation

/-!
# Transport of the maps of values of sections sent to another family

Let global coCartesian sections over a nerve have their values in a set `T`, sent to another
family over the nerve.  A map of the colours of the values at an object then gives a map between
the values of the image sections, and maps that form a square with the arrows of the sections
along an arrow give maps that correspond under transport.

## Main definitions and results

* `InfinityCat.familyOver.valueHom`: the map between values of the image sections.
* `InfinityCat.familyOver.valueHom_comp`: composites.
* `InfinityCat.familyOver.transportMap_valueHom`: transport.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open InfinityCat.FreeSections
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat.familyOver

open SymmetricMonoidalInfinityCategory Operators

/-- Squares keep commuting under identifications of their corners. -/
theorem square_conj {𝒞 𝒞' 𝒟 : Type*} [Category 𝒞] [Category 𝒞'] [Category 𝒟] (F : 𝒞 ⥤ 𝒟)
    (F' : 𝒞' ⥤ 𝒟) {x y a b : 𝒞} {x' y' a' b' : 𝒞'} {μ : a ⟶ b} {μ' : a' ⟶ b'}
    (n : F.obj b ⟶ F'.obj b') (l : F.obj a ⟶ F'.obj a') (e₁ : x = a) (e₂ : b = y) (e₃ : x' = a')
    (e₄ : b' = y') (h : F.map μ ≫ n = l ≫ F'.map μ') (k₁ : F.obj x = F.obj a)
    (k₂ : F'.obj a' = F'.obj x') (k₃ : F.obj y = F.obj b) (k₄ : F'.obj b' = F'.obj y') :
    F.map (eqToHom e₁ ≫ μ ≫ eqToHom e₂) ≫ eqToHom k₃ ≫ n ≫ eqToHom k₄ =
      (eqToHom k₁ ≫ l ≫ eqToHom k₂) ≫ F'.map (eqToHom e₃ ≫ μ' ≫ eqToHom e₄) := by
  subst_vars
  simpa using h

variable {B : Type u} [Category.{0} B] {X S Z : SSet.{u}} {q : X ⟶ S ⊗ NFin.{u}}
  [Quasicategory S] {hq : IsCoCartesianFamily q} {f : nerve B ⟶ S}
  {T : Set ((familyOver q f (NFin.pt 1)) _⦋0⦌)}

/-- A global section with values in `T`, among the objects of `T`. -/
def partSection (a : (sectionsAt q ((𝟙 (nerve B)) ▷ NFin.{u} ≫ f ▷ NFin.{u}) (NFin.pt 1) :
      SSet.{u}) _⦋0⦌)
    (ha : ∀ v, (sectionMap q f (NFin.pt 1) (𝟙 _) a).app _ v ∈ T) :
    nerve B ⟶ (InfinityCat.fullSubcomplex (familyOver q f (NFin.pt 1)) T : SSet.{u}) :=
  Subcomplex.lift (sectionMap q f (NFin.pt 1) (𝟙 _) a)
    (InfinityCat.range_le_fullSubcomplex _ ha)

/-- Its value at an object. -/
def partValue (a : (sectionsAt q ((𝟙 (nerve B)) ▷ NFin.{u} ≫ f ▷ NFin.{u}) (NFin.pt 1) :
      SSet.{u}) _⦋0⦌)
    (ha : ∀ v, (sectionMap q f (NFin.pt 1) (𝟙 _) a).app _ v ∈ T) (c : B) :
    (fibrePart T (nerveEquiv.symm c) : SSet.{u}) _⦋0⦌ :=
  ⟨⟨(sectionMap q f (NFin.pt 1) (𝟙 _) a).app _ (nerveEquiv.symm c),
      (vertex_mem_fibre_iff _ _ _).2 (ConcreteCategory.congr_hom
        (NatTrans.congr_app (sectionMap_proj (𝟙 _) a) (op ⦋0⦌)) _)⟩,
    (InfinityCat.vertex_mem_fullSubcomplex_iff (P := {x : (fibre (proj q f (NFin.pt 1))
      (nerveEquiv.symm c) : SSet.{u}) _⦋0⦌ | x.1 ∈ T}) _).2 (ha _)⟩

variable {r : ∀ c : B, (sectionsCategory hq f (𝟙 (nerve B))).total ⟶
    (pointSections hq f (nerveEquiv.symm c)).total}
  (hr : ∀ c, IsRestriction hq f (𝟙 (nerve B)) (SSet.const (nerveEquiv.symm c))
    (SSet.const (nerveEquiv.symm c)) (r c))
  {a b e : (sectionsAt q ((𝟙 (nerve B)) ▷ NFin.{u} ≫ f ▷ NFin.{u}) (NFin.pt 1) :
    SSet.{u}) _⦋0⦌}
  (ha : ∀ v, (sectionMap q f (NFin.pt 1) (𝟙 _) a).app _ v ∈ T)
  (hb : ∀ v, (sectionMap q f (NFin.pt 1) (𝟙 _) b).app _ v ∈ T)
  (he : ∀ v, (sectionMap q f (NFin.pt 1) (𝟙 _) e).app _ v ∈ T)

/-- The colour of the value of a section. -/
theorem colourFibre_obj_value (c : B) :
    (colourFibre hq f (nerveEquiv.symm c)).obj ((colourFunctor (isOperatorCategory_homotopyIndex _)
        (isOperatorCategory_homotopyIndex _) (ofSymMon (hr c).isSymmetricMonoidalFunctor)).obj
          (colourAt (sectionsCategory hq f (𝟙 (nerve B))) a)) =
      HomotopyCategory.mk
        (V := (truncation 2).obj (fibre (proj q f (NFin.pt 1)) (nerveEquiv.symm c) : SSet.{u}))
        (partValue a ha c).1 := by
  change HomotopyCategory.mk
    (V := (truncation 2).obj (fibre (proj q f (NFin.pt 1)) (nerveEquiv.symm c) : SSet.{u}))
      ((pointEval hq f (nerveEquiv.symm c)).app _
        ((underlyingFunctor (hr c).isSymmetricMonoidalFunctor).hom.app _ a)) = _
  refine congrArg (HomotopyCategory.mk
    (V := (truncation 2).obj (fibre (proj q f (NFin.pt 1)) (nerveEquiv.symm c) : SSet.{u})))
    (Subtype.ext ?_)
  have h := (hr c).comp_evalSection ((const_comp _ (𝟙 (nerve B))).trans rfl)
    (stdSimplex.obj₀Equiv.symm 0)
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) a).trans ?_
  exact (evalSection_app _ _ a).trans (congrArg _ (const_app_vertex _ _))

variable {p : Z ⟶ nerve B}
  {Φ : (InfinityCat.fullSubcomplex (familyOver q f (NFin.pt 1)) T : SSet.{u}) ⟶ Z}
  (hΦ : Φ ≫ p = (InfinityCat.fullSubcomplex _ T).ι ≫ proj q f (NFin.pt 1))
  {x y z : (sectionsIn p Set.univ : SSet.{u}) _⦋0⦌}
  (hx : (homVertexEquiv (nerve B) Z).symm x.1 = partSection a ha ≫ Φ)
  (hy : (homVertexEquiv (nerve B) Z).symm y.1 = partSection b hb ≫ Φ)
  (hz : (homVertexEquiv (nerve B) Z).symm z.1 = partSection e he ≫ Φ)

include hx in
/-- The value of an image section is the image of the value. -/
theorem value_app_eq (c : B) :
    (value p Set.univ c).app _ x = (mappedFibre Φ hΦ (nerveEquiv.symm c)).app _ (partValue a ha c) :=
  Subtype.ext ((fullSectionsValue_app_val (q := p) (u := 𝟙 (nerve B)) (P := Set.univ)
    (nerveEquiv.symm c) x).trans
      (congrArg (fun ψ : nerve B ⟶ Z => ψ.app (op ⦋0⦌) (nerveEquiv.symm c)) hx))

include hx in
/-- The value of an image section, in the homotopy category of the fibre. -/
theorem value_obj_eq (c : B) :
    (mapHo (value p Set.univ c)).obj (HomotopyCategory.mk x) =
      HomotopyCategory.mk (V := (truncation 2).obj (fibre p (nerveEquiv.symm c) : SSet.{u}))
        ((mappedFibre Φ hΦ (nerveEquiv.symm c)).app _ (partValue a ha c)) :=
  congrArg (HomotopyCategory.mk (V := (truncation 2).obj (fibre p (nerveEquiv.symm c) : SSet.{u})))
    (value_app_eq ha hΦ hx c)

/-- **The map between values of image sections of a map of colours.** -/
def valueHom {c : B}
    (m : (colourFunctor (isOperatorCategory_homotopyIndex _) (isOperatorCategory_homotopyIndex _)
          (ofSymMon (hr c).isSymmetricMonoidalFunctor)).obj
            (colourAt (sectionsCategory hq f (𝟙 (nerve B))) a) ⟶
      (colourFunctor (isOperatorCategory_homotopyIndex _) (isOperatorCategory_homotopyIndex _)
          (ofSymMon (hr c).isSymmetricMonoidalFunctor)).obj
            (colourAt (sectionsCategory hq f (𝟙 (nerve B))) b)) :
    (mapHo (value p Set.univ c)).obj (HomotopyCategory.mk x) ⟶
      (mapHo (value p Set.univ c)).obj (HomotopyCategory.mk y) :=
  eqToHom (value_obj_eq ha hΦ hx c) ≫
    mappedHom Φ hΦ (colourFibre_obj_value hr ha c) (colourFibre_obj_value hr hb c) m ≫
      eqToHom (value_obj_eq hb hΦ hy c).symm

/-- Composites go to composites. -/
theorem valueHom_comp {c : B}
    (m : (colourFunctor (isOperatorCategory_homotopyIndex _) (isOperatorCategory_homotopyIndex _)
          (ofSymMon (hr c).isSymmetricMonoidalFunctor)).obj
            (colourAt (sectionsCategory hq f (𝟙 (nerve B))) a) ⟶
      (colourFunctor (isOperatorCategory_homotopyIndex _) (isOperatorCategory_homotopyIndex _)
          (ofSymMon (hr c).isSymmetricMonoidalFunctor)).obj
            (colourAt (sectionsCategory hq f (𝟙 (nerve B))) b))
    (n : (colourFunctor (isOperatorCategory_homotopyIndex _) (isOperatorCategory_homotopyIndex _)
          (ofSymMon (hr c).isSymmetricMonoidalFunctor)).obj
            (colourAt (sectionsCategory hq f (𝟙 (nerve B))) b) ⟶
      (colourFunctor (isOperatorCategory_homotopyIndex _) (isOperatorCategory_homotopyIndex _)
          (ofSymMon (hr c).isSymmetricMonoidalFunctor)).obj
            (colourAt (sectionsCategory hq f (𝟙 (nerve B))) e)) :
    valueHom hr ha he hΦ hx hz (m ≫ n) =
      valueHom hr ha hb hΦ hx hy m ≫ valueHom hr hb he hΦ hy hz n := by
  rw [valueHom, valueHom, valueHom, mappedHom_comp Φ hΦ _ (colourFibre_obj_value hr hb c)]
  exact (eqToHom_conj_comp _ _ _ _ _ _).symm

variable [InnerFibration p]

include hx in
/-- The image of the arrow of a section is the arrow of the image. -/
theorem arrow_app_eq_map [Quasicategory (familyOver q f (NFin.pt 1))] {c d : B} (θ : c ⟶ d) :
    ∃ h h', ((valueArrows p Set.univ).arrow θ).app (HomotopyCategory.mk x) =
      eqToHom h ≫ (mapHo Φ).map (HomotopyCategory.homMk
        ((nerve.edgeMk θ).map (partSection a ha)).toTruncated) ≫ eqToHom h' := by
  have := quasicategory_of_innerFibration p
  have he : (MapEdge.component (valueHomotopy p Set.univ θ) (ι₀_valueHomotopy p Set.univ θ)
      (ι₁_valueHomotopy p Set.univ θ) x).edge =
        (((nerve.edgeMk θ).map (partSection a ha)).map Φ).edge :=
    (component_valueHomotopy p Set.univ θ x).trans
      (congrArg (fun ψ : nerve B ⟶ Z => ψ.app _ (nerve.edgeMk θ).edge) hx)
  obtain ⟨w, w', hw⟩ := homMk_eqToHom_conj _ _ he
  exact ⟨w, w'.symm, (arrow_app p Set.univ θ x).trans (hw.trans (congrArg
    (fun g => eqToHom w ≫ g ≫ eqToHom w'.symm) (Truncated.mapHomotopyCategory_homMk _ _).symm))⟩

/-- The arrow of a section among the objects of `T` is the arrow of its edge. -/
theorem map_edge_eq_valueArrow [Quasicategory (familyOver q f (NFin.pt 1))] {c d : B} (θ : c ⟶ d) :
    ∃ h h', (mapHo (InfinityCat.fullSubcomplex (familyOver q f (NFin.pt 1)) T).ι).map
        (HomotopyCategory.homMk ((nerve.edgeMk θ).map (partSection a ha)).toTruncated) =
      eqToHom h ≫ (valueArrow (hr c) (hr d) (h := 𝟙 (nerve B)) rfl rfl (nerve.edgeMk θ)).app
        (colourAt (sectionsCategory hq f (𝟙 (nerve B))) a) ≫ eqToHom h' := by
  obtain ⟨o, o', ho⟩ := valueArrow_app (hr c) (hr d) (h := 𝟙 (nerve B)) rfl rfl (nerve.edgeMk θ)
    (colourAt (sectionsCategory hq f (𝟙 (nerve B))) a)
  have hedge : (((nerve.edgeMk θ).map (partSection a ha)).map
      (InfinityCat.fullSubcomplex (familyOver q f (NFin.pt 1)) T).ι).edge =
        (MapEdge.component (edgeValueHomotopy hq (𝟙 (nerve B)) (nerve.edgeMk θ))
          (ι₀_edgeValueHomotopy (𝟙 (nerve B)) (nerve.edgeMk θ))
          (ι₁_edgeValueHomotopy (𝟙 (nerve B)) (nerve.edgeMk θ)) a).edge := by
    change (sectionMap q f (NFin.pt 1) (𝟙 _) a).app _ (nerve.edgeMk θ).edge =
      SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const a) (𝟙 Δ[1]) ≫
        CartesianMonoidalCategory.lift (snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk θ).edge)
          (fst _ _) ≫ sectionFamily q f (NFin.pt 1) (𝟙 (nerve B)))
    rw [comp_lift_assoc, lift_fst, lift_snd_assoc, Category.id_comp,
      ← Equiv.apply_symm_apply SSet.yonedaEquiv (nerve.edgeMk θ).edge, ← SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply, sectionMap, comp_lift_assoc, Category.comp_id, comp_const]
  obtain ⟨w, w', hw⟩ := homMk_eqToHom_conj _ _ hedge
  have key : ∀ {𝒳 : Type u} [Category.{u} 𝒳] {s₀ s₁ u₀ u₁ v₀ v₁ : 𝒳} (M : u₀ ⟶ u₁)
      (w : s₀ = u₀) (w' : u₁ = s₁) (o : v₀ = u₀) (o' : u₁ = v₁) {M₀ : v₀ ⟶ v₁},
      M₀ = eqToHom o ≫ M ≫ eqToHom o' →
        eqToHom w ≫ M ≫ eqToHom w' =
          eqToHom (w.trans o.symm) ≫ M₀ ≫ eqToHom (o'.symm.trans w') := by
    intros
    subst_vars
    simp
  exact ⟨_, _, (Truncated.mapHomotopyCategory_homMk _ _).trans
    (hw.trans (key _ w w'.symm o o' ho))⟩

variable (hxc : ∀ {c d : B} (θ : c ⟶ d), (indexFunctor p).IsStronglyCocartesian θ
  (((valueArrows p Set.univ).arrow θ).app (HomotopyCategory.mk x)))

/-- **Squares of colours give corresponding maps under transport.** -/
theorem transportMap_valueHom {c d : B} (θ : c ⟶ d)
    (m : (colourFunctor (isOperatorCategory_homotopyIndex _) (isOperatorCategory_homotopyIndex _)
          (ofSymMon (hr c).isSymmetricMonoidalFunctor)).obj
            (colourAt (sectionsCategory hq f (𝟙 (nerve B))) a) ⟶
      (colourFunctor (isOperatorCategory_homotopyIndex _) (isOperatorCategory_homotopyIndex _)
          (ofSymMon (hr c).isSymmetricMonoidalFunctor)).obj
            (colourAt (sectionsCategory hq f (𝟙 (nerve B))) b))
    (m' : (colourFunctor (isOperatorCategory_homotopyIndex _) (isOperatorCategory_homotopyIndex _)
          (ofSymMon (hr d).isSymmetricMonoidalFunctor)).obj
            (colourAt (sectionsCategory hq f (𝟙 (nerve B))) a) ⟶
      (colourFunctor (isOperatorCategory_homotopyIndex _) (isOperatorCategory_homotopyIndex _)
          (ofSymMon (hr d).isSymmetricMonoidalFunctor)).obj
            (colourAt (sectionsCategory hq f (𝟙 (nerve B))) b))
    (hsq : (pointValue hq f (nerveEquiv.symm c)).map m ≫
        (valueArrow (hr c) (hr d) (h := 𝟙 (nerve B)) rfl rfl (nerve.edgeMk θ)).app
          (colourAt (sectionsCategory hq f (𝟙 (nerve B))) b) =
      (valueArrow (hr c) (hr d) (h := 𝟙 (nerve B)) rfl rfl (nerve.edgeMk θ)).app
          (colourAt (sectionsCategory hq f (𝟙 (nerve B))) a) ≫
        (pointValue hq f (nerveEquiv.symm d)).map m') :
    (valueArrows p Set.univ).transportMap (isFibreModel_fibreι p) hxc θ (HomotopyCategory.mk y)
        (valueHom hr ha hb hΦ hx hy m) =
      valueHom hr ha hb hΦ hx hy m' := by
  have : Quasicategory (familyOver q f (NFin.pt 1)) := (familyQCat hq.1 f (NFin.pt 1)).property
  refine (valueArrows p Set.univ).transportMap_eq (isFibreModel_fibreι p) hxc ?_
  obtain ⟨h₁, h₂, hxa⟩ := arrow_app_eq_map ha hx θ
  obtain ⟨h₃, h₄, hya⟩ := arrow_app_eq_map hb hy θ
  have hsq' := mappedHom_square Φ hΦ (colourFibre_obj_value hr ha c)
    (colourFibre_obj_value hr hb c) (colourFibre_obj_value hr ha d)
    (colourFibre_obj_value hr hb d) m m'
    (HomotopyCategory.homMk ((nerve.edgeMk θ).map (partSection a ha)).toTruncated)
    (HomotopyCategory.homMk ((nerve.edgeMk θ).map (partSection b hb)).toTruncated)
    (map_edge_eq_valueArrow hr ha θ) (map_edge_eq_valueArrow hr hb θ) hsq
  rw [hxa, hya, valueHom, valueHom]
  exact square_conj (fibreι p c) (fibreι p d) _ _ (value_obj_eq ha hΦ hx c)
    (value_obj_eq hb hΦ hy c).symm (value_obj_eq ha hΦ hx d) (value_obj_eq hb hΦ hy d).symm
    hsq' _ _ _ _

end InfinityCat.familyOver
