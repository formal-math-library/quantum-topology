import Canon.Lemmas.InfinityCat.FamilyTensor.EdgePairing
import Canon.Lemmas.InfinityCat.FamilyTensor.MappedSections

/-!
# Transport of the values of pairings sent to another family

The arrows between the values of coCartesian sections over a nerve are cocartesian, so maps of
colours over the target of an arrow are determined by their composites with it.  Hence points of
the values of one factor of a pairing that form squares with the arrows give maps between the
values of image sections that correspond under transport.

## Main results

* `InfinityCat.familyOver.valueArrow_app_cancel`: cancellation.
* `InfinityCat.familyOver.transportMap_valueHom_pairingValue`: transport of values of pairings.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open CategoryTheory.Functor.LaxMonoidal (ε)
open InfinityCat.SegalFibration (mapHo)
open InfinityCat.FreeSections
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat.familyOver

open SymmetricMonoidalInfinityCategory Operators

variable {B : Type u} [Category.{0} B] {X S Z : SSet.{u}} {q : X ⟶ S ⊗ NFin.{u}}
  [Quasicategory S] {hq : IsCoCartesianFamily q} {f : nerve B ⟶ S}

/-- **Maps over the target of an arrow are determined after it.** -/
theorem valueArrow_app_cancel {c d : B}
    {r : (sectionsCategory hq f (𝟙 (nerve B))).total ⟶
      (pointSections hq f (nerveEquiv.symm c)).total}
    {r' : (sectionsCategory hq f (𝟙 (nerve B))).total ⟶
      (pointSections hq f (nerveEquiv.symm d)).total}
    (hr : IsRestriction hq f (𝟙 (nerve B)) (SSet.const (nerveEquiv.symm c))
      (SSet.const (nerveEquiv.symm c)) r)
    (hr' : IsRestriction hq f (𝟙 (nerve B)) (SSet.const (nerveEquiv.symm d))
      (SSet.const (nerveEquiv.symm d)) r') (θ : c ⟶ d)
    (A : Colours (isOperatorCategory_homotopyIndex (sectionsCategory hq f (𝟙 (nerve B)))))
    {A' : Colours (isOperatorCategory_homotopyIndex (pointSections hq f (nerveEquiv.symm d)))}
    (v v' : (colourFunctor (isOperatorCategory_homotopyIndex _) (isOperatorCategory_homotopyIndex _)
      (ofSymMon hr'.isSymmetricMonoidalFunctor)).obj A ⟶ A')
    (h : (valueArrow hr hr' (h := 𝟙 (nerve B)) rfl rfl (nerve.edgeMk θ)).app A ≫
        (pointValue hq f (nerveEquiv.symm d)).map v =
      (valueArrow hr hr' (h := 𝟙 (nerve B)) rfl rfl (nerve.edgeMk θ)).app A ≫
        (pointValue hq f (nerveEquiv.symm d)).map v') : v = v' := by
  let p := proj q f (NFin.pt 1)
  have : Quasicategory (familyOver q f (NFin.pt 1)) := (familyQCat hq.1 f (NFin.pt 1)).property
  have hp := isCoCartesianFibration_proj (v := NFin.pt 1) (f := f) hq.1
  have := hp.1
  obtain ⟨o, o', hA⟩ := valueArrow_app hr hr' (h := 𝟙 (nerve B)) rfl rfl (nerve.edgeMk θ) A
  let E := MapEdge.component (edgeValueHomotopy hq (𝟙 (nerve B)) (nerve.edgeMk θ))
    (ι₀_edgeValueHomotopy (𝟙 (nerve B)) (nerve.edgeMk θ))
    (ι₁_edgeValueHomotopy (𝟙 (nerve B)) (nerve.edgeMk θ)) ((underlyingObj _ A).as.as)
  let s : (sectionsAt q ((𝟙 (nerve B)) ▷ NFin.{u} ≫ f ▷ NFin.{u}) (NFin.pt 1) : SSet.{u}) _⦋0⦌ :=
    (underlyingObj _ A).as.as
  have hE : E.edge = (sectionMap q f (NFin.pt 1) (𝟙 _) s).app _ (nerve.edgeMk θ).edge := by
    symm
    change (sectionMap q f (NFin.pt 1) (𝟙 _) s).app _ (nerve.edgeMk θ).edge = SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const s) (𝟙 Δ[1]) ≫
      CartesianMonoidalCategory.lift (snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk θ).edge)
        (fst _ _) ≫ sectionFamily q f (NFin.pt 1) (𝟙 (nerve B)))
    rw [comp_lift_assoc, lift_fst, lift_snd_assoc, Category.id_comp,
      ← Equiv.apply_symm_apply SSet.yonedaEquiv (nerve.edgeMk θ).edge, ← SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply, sectionMap, comp_lift_assoc, Category.comp_id, comp_const]
  have hθ : p.app _ E.edge = ComposableArrows.mk₁ θ := by
    rw [hE]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (sectionMap_proj (𝟙 _) _) (op ⦋1⦌)) _
  have := IsCoCartesianEdge.isStronglyCocartesian_homMk (p := p) (e := E)
    (hE ▸ isCoCartesianEdge_sectionMap hq.1 (𝟙 _) _ _) θ hθ
  have hι := isFibreModel_fibreι p d
  let K := colourFibre hq f (nerveEquiv.symm d)
  have : K.IsEquivalence := isEquivalence_colourFibre _
  refine K.map_injective (hι.map_injective ?_)
  have e : ∀ w : (colourFunctor (isOperatorCategory_homotopyIndex _)
      (isOperatorCategory_homotopyIndex _) (ofSymMon hr'.isSymmetricMonoidalFunctor)).obj A ⟶ A',
      (fibreι p d).map (K.map w) = eqToHom (Functor.congr_obj (colourFibre_comp_ι _) _) ≫
        (pointValue hq f (nerveEquiv.symm d)).map w ≫
          eqToHom (Functor.congr_obj (colourFibre_comp_ι _) _).symm :=
    fun w => Functor.congr_hom (colourFibre_comp_ι _) w
  have := hι.isHomLift (K.map v)
  have := hι.isHomLift (K.map v')
  have cancel : ∀ {𝒳 : Type u} [Category.{u} 𝒳] (π : 𝒳 ⥤ B) {s t t' w : 𝒳} (φ : s ⟶ t)
      [π.IsStronglyCocartesian θ φ] (k : t = t') (ψ ψ' : t' ⟶ w) [π.IsHomLift (𝟙 d) ψ]
      [π.IsHomLift (𝟙 d) ψ'], φ ≫ eqToHom k ≫ ψ = φ ≫ eqToHom k ≫ ψ' → ψ = ψ' := by
    intro 𝒳 _ π s t t' w φ _ k ψ ψ' _ _ hψ
    subst k
    simp only [eqToHom_refl, Category.id_comp] at hψ
    exact Functor.IsStronglyCocartesian.ext π θ φ (𝟙 d) hψ
  refine cancel (indexFunctor p) (HomotopyCategory.homMk E.toTruncated)
    (o'.trans (Functor.congr_obj (colourFibre_comp_ι (hq := hq) (f := f) (nerveEquiv.symm d))
      _).symm) _ _ ?_
  rw [e v, e v']
  rw [hA] at h
  simp only [Category.assoc, cancel_epi] at h
  simp only [eqToHom_trans_assoc]
  exact (reassoc_of% h) _

variable {T : Set ((familyOver q f (NFin.pt 1)) _⦋0⦌)}
  {r : ∀ c : B, (sectionsCategory hq f (𝟙 (nerve B))).total ⟶
    (pointSections hq f (nerveEquiv.symm c)).total}
  (hr : ∀ c, IsRestriction hq f (𝟙 (nerve B)) (SSet.const (nerveEquiv.symm c))
    (SSet.const (nerveEquiv.symm c)) (r c))
  {a b : (sectionsAt q ((𝟙 (nerve B)) ▷ NFin.{u} ≫ f ▷ NFin.{u}) (NFin.pt 1) : SSet.{u}) _⦋0⦌}
  (ha : ∀ v, (sectionMap q f (NFin.pt 1) (𝟙 _) a).app _ v ∈ T)
  (hb : ∀ v, (sectionMap q f (NFin.pt 1) (𝟙 _) b).app _ v ∈ T)
  {p : Z ⟶ nerve B} [InnerFibration p]
  {Φ : (InfinityCat.fullSubcomplex (familyOver q f (NFin.pt 1)) T : SSet.{u}) ⟶ Z}
  (hΦ : Φ ≫ p = (InfinityCat.fullSubcomplex _ T).ι ≫ proj q f (NFin.pt 1))
  {x y : (sectionsIn p Set.univ : SSet.{u}) _⦋0⦌}
  (hx : (homVertexEquiv (nerve B) Z).symm x.1 = partSection a ha ≫ Φ)
  (hy : (homVertexEquiv (nerve B) Z).symm y.1 = partSection b hb ≫ Φ)
  (hxc : ∀ {c d : B} (θ : c ⟶ d), (indexFunctor p).IsStronglyCocartesian θ
    (((valueArrows p Set.univ).arrow θ).app (HomotopyCategory.mk x)))
  {M : Colours (isOperatorCategory_homotopyIndex (sectionsCategory hq f (𝟙 (nerve B))))}

/-- **Transport of values of pairings.**  Points of the values of `M` that form a square with
the arrows give maps between the values of the image sections that correspond under transport. -/
theorem transportMap_valueHom_pairingValue
    (e : colourAt (sectionsCategory hq f (𝟙 (nerve B))) a ⊗ M ⟶
      colourAt (sectionsCategory hq f (𝟙 (nerve B))) b) {c d : B} (θ : c ⟶ d) :
    let G := fun c : B => colourFunctor
      (isOperatorCategory_homotopyIndex (sectionsCategory hq f (𝟙 (nerve B))))
      (isOperatorCategory_homotopyIndex _) (ofSymMon (hr c).isSymmetricMonoidalFunctor)
    let A := valueArrow (hr c) (hr d) (h := 𝟙 (nerve B)) rfl rfl (nerve.edgeMk θ)
    ∀ (v₀ : (G c).obj (𝟙_ _) ⟶ (G c).obj M) (v₁ : (G d).obj (𝟙_ _) ⟶ (G d).obj M),
      (pointValue hq f (nerveEquiv.symm c)).map v₀ ≫ A.app M =
        A.app (𝟙_ _) ≫ (pointValue hq f (nerveEquiv.symm d)).map v₁ →
      (valueArrows p Set.univ).transportMap (isFibreModel_fibreι p) hxc θ (HomotopyCategory.mk y)
          (valueHom hr ha hb hΦ hx hy (pairingValue (mapPairing (G c) e) (ε (G c) ≫ v₀))) =
        valueHom hr ha hb hΦ hx hy (pairingValue (mapPairing (G d) e) (ε (G d) ≫ v₁)) := by
  intro G A v₀ v₁ hv
  have : Quasicategory (nerve B) := inferInstance
  exact transportMap_valueHom hr ha hb hΦ hx hy hxc θ _ _
    (pairingValue_valueArrow (hr c) (hr d) (nerve.edgeMk θ) e v₀ v₁ hv
      fun u u' hu => valueArrow_app_cancel (hr c) (hr d) θ (𝟙_ _) u u' hu)

end InfinityCat.familyOver
