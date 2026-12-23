import Canon.Lemmas.CategoryTheory.Monoidal.TwistValues
import Canon.Lemmas.InfinityCat.FamilyTensor.MappedPairing

/-!
# Images of the values of twists

Twists of a global section by objects with duals, sent to another family, have maps between
their values at points of the values of the objects twisted by and at forms on them.  These are
linear, compatible along the twists and under transport, and express the maps of the twists as
sums wherever the maps of the objects twisted by are sums of products of forms and points.

## Main results

* `InfinityCat.familyOver.exists_twistedImages`: the maps between values.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open CategoryTheory.Functor.LaxMonoidal (ε)
open CategoryTheory.Functor.OplaxMonoidal (η)
open InfinityCat.SegalFibration (mapHo)
open InfinityCat.FreeSections
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat.familyOver

open SymmetricMonoidalInfinityCategory Operators

variable {B : Type u} [Category.{0} B] {X S Z : SSet.{u}} {q : X ⟶ S ⊗ NFin.{u}}
  [Quasicategory S] {hq : IsCoCartesianFamily q} {f : nerve B ⟶ S}
  {T : Set ((familyOver q f (NFin.pt 1)) _⦋0⦌)}
  {r : ∀ c : B, (sectionsCategory hq f (𝟙 (nerve B))).total ⟶
    (pointSections hq f (nerveEquiv.symm c)).total}
  (hr : ∀ c, IsRestriction hq f (𝟙 (nerve B)) (SSet.const (nerveEquiv.symm c))
    (SSet.const (nerveEquiv.symm c)) (r c))
  [∀ c : B, Preadditive (Colours (isOperatorCategory_homotopyIndex
    (pointSections hq f (nerveEquiv.symm c))))]
  [∀ c : B, MonoidalPreadditive (Colours (isOperatorCategory_homotopyIndex
    (pointSections hq f (nerveEquiv.symm c))))]
  {p : Z ⟶ nerve B} [InnerFibration p]
  [∀ c : B, Preadditive ((truncation 2).obj
    (fibre p (nerveEquiv.symm c) : SSet.{u})).HomotopyCategory]
  {Φ : (InfinityCat.fullSubcomplex (familyOver q f (NFin.pt 1)) T : SSet.{u}) ⟶ Z}
  (hΦ : Φ ≫ p = (InfinityCat.fullSubcomplex _ T).ι ≫ proj q f (NFin.pt 1))

set_option maxHeartbeats 800000 in -- the long types of colours
/-- **The maps between values of the images of twists at points and forms.** -/
theorem exists_twistedImages {ι : Type*} [Preorder ι]
    {s : ι → (sectionsAt q ((𝟙 (nerve B)) ▷ NFin.{u} ≫ f ▷ NFin.{u}) (NFin.pt 1) : SSet.{u}) _⦋0⦌}
    {w : (sectionsAt q ((𝟙 (nerve B)) ▷ NFin.{u} ≫ f ▷ NFin.{u}) (NFin.pt 1) : SSet.{u}) _⦋0⦌}
    (hs : ∀ a v, (sectionMap q f (NFin.pt 1) (𝟙 _) (s a)).app _ v ∈ T)
    (hw : ∀ v, (sectionMap q f (NFin.pt 1) (𝟙 _) w).app _ v ∈ T)
    {z : ι → (sectionsIn p Set.univ : SSet.{u}) _⦋0⦌} {x : (sectionsIn p Set.univ : SSet.{u}) _⦋0⦌}
    (hz : ∀ a, (homVertexEquiv (nerve B) Z).symm (z a).1 = partSection (s a) (hs a) ≫ Φ)
    (hx : (homVertexEquiv (nerve B) Z).symm x.1 = partSection w hw ≫ Φ)
    (hzc : ∀ a {c d : B} (θ : c ⟶ d), (indexFunctor p).IsStronglyCocartesian θ
      (((valueArrows p Set.univ).arrow θ).app (HomotopyCategory.mk (z a))))
    (D : ι ⥤ Colours (isOperatorCategory_homotopyIndex (sectionsCategory hq f (𝟙 (nerve B)))))
    (hD : ∀ a, ∃ M, Nonempty (ExactPairing (D.obj a) M))
    (e : ∀ a, colourAt (sectionsCategory hq f (𝟙 (nerve B))) (s a) ⊗ D.obj a ⟶
      colourAt (sectionsCategory hq f (𝟙 (nerve B))) w)
    (he : ∀ a, IsTransposeUniversal (e a))
    (m : ∀ {a b : ι}, a ≤ b → (colourAt (sectionsCategory hq f (𝟙 (nerve B))) (s b) ⟶
      colourAt (sectionsCategory hq f (𝟙 (nerve B))) (s a)))
    (hm : ∀ {a b} (h : a ≤ b), m h ▷ D.obj a ≫ e a =
      colourAt (sectionsCategory hq f (𝟙 (nerve B))) (s b) ◁ D.map (homOfLE h) ≫ e b)
    (hadd : ∀ {a b : (sectionsAt q ((𝟙 (nerve B)) ▷ NFin.{u} ≫ f ▷ NFin.{u}) (NFin.pt 1) :
        SSet.{u}) _⦋0⦌} (ha : ∀ v, (sectionMap q f (NFin.pt 1) (𝟙 _) a).app _ v ∈ T)
      (hb : ∀ v, (sectionMap q f (NFin.pt 1) (𝟙 _) b).app _ v ∈ T)
      {x y : (sectionsIn p Set.univ : SSet.{u}) _⦋0⦌}
      (hx : (homVertexEquiv (nerve B) Z).symm x.1 = partSection a ha ≫ Φ)
      (hy : (homVertexEquiv (nerve B) Z).symm y.1 = partSection b hb ≫ Φ) (c : B) g g',
      valueHom hr ha hb hΦ hx hy (c := c) (g + g') =
        valueHom hr ha hb hΦ hx hy g + valueHom hr ha hb hΦ hx hy g')
    {Λ : B → Type*}
    (σ₀ : ∀ c, Λ c → (𝟙_ (Colours (isOperatorCategory_homotopyIndex
      (pointSections hq f (nerveEquiv.symm c)))) ⟶ 𝟙_ _))
    (σ : ∀ c, Λ c → End ((mapHo (value p Set.univ c)).obj (HomotopyCategory.mk x))) :
    let G := fun c : B => colourFunctor
      (isOperatorCategory_homotopyIndex (sectionsCategory hq f (𝟙 (nerve B))))
      (isOperatorCategory_homotopyIndex (pointSections hq f (nerveEquiv.symm c)))
      (ofSymMon (hr c).isSymmetricMonoidalFunctor)
    (∀ c l, valueHom hr hw hw hΦ hx hx ((ρ_ ((G c).obj
          (colourAt (sectionsCategory hq f (𝟙 (nerve B))) w))).inv ≫
        (G c).obj (colourAt (sectionsCategory hq f (𝟙 (nerve B))) w) ◁ σ₀ c l ≫
          (ρ_ _).hom) = σ c l) →
    ∀ {V F : ι → B → Type u} [∀ a c, AddCommGroup (V a c)]
      (smul : ∀ a c, Λ c → V a c → V a c) (app : ∀ a c, F a c → V a c → Λ c)
      (tr : ∀ {a b}, a ≤ b → ∀ c, V a c → V b c) (push : ∀ a {c d}, (c ⟶ d) → V a c → V a d)
      (P : ∀ a c, V a c →+ (𝟙_ _ ⟶ (G c).obj (D.obj a)))
      (Q : ∀ a c, F a c → ((G c).obj (D.obj a) ⟶ 𝟙_ _)),
      (∀ a c l t, P a c (smul a c l t) = σ₀ c l ≫ P a c t) →
      (∀ {a b} (h : a ≤ b) c t, P a c t ≫ (G c).map (D.map (homOfLE h)) = P b c (tr h c t)) →
      (∀ a {c d} (θ : c ⟶ d) t,
        (pointValue hq f (nerveEquiv.symm c)).map (η (G c) ≫ P a c t) ≫
            (valueArrow (hr c) (hr d) (h := 𝟙 (nerve B)) rfl rfl (nerve.edgeMk θ)).app (D.obj a) =
          (valueArrow (hr c) (hr d) (h := 𝟙 (nerve B)) rfl rfl (nerve.edgeMk θ)).app (𝟙_ _) ≫
            (pointValue hq f (nerveEquiv.symm d)).map (η (G d) ≫ P a d (push a θ t))) →
      (∀ a c g t, P a c t ≫ Q a c g = σ₀ c (app a c g t)) →
      ∃ (κ : ∀ a c, V a c →+ ((mapHo (value p Set.univ c)).obj (HomotopyCategory.mk (z a)) ⟶
          (mapHo (value p Set.univ c)).obj (HomotopyCategory.mk x)))
        (φ : ∀ a c, F a c → ((mapHo (value p Set.univ c)).obj (HomotopyCategory.mk x) ⟶
          (mapHo (value p Set.univ c)).obj (HomotopyCategory.mk (z a)))),
        (∀ a c l t, κ a c (smul a c l t) = κ a c t ≫ σ c l) ∧
        (∀ {a b} (h : a ≤ b) c t,
          valueHom hr (hs b) (hs a) hΦ (hz b) (hz a) ((G c).map (m h)) ≫ κ a c t =
            κ b c (tr h c t)) ∧
        (∀ a {c d} (θ : c ⟶ d) t, (valueArrows p Set.univ).transportMap (isFibreModel_fibreι p)
          (hzc a) θ (HomotopyCategory.mk x) (κ a c t) = κ a d (push a θ t)) ∧
        (∀ a c g t, φ a c g ≫ κ a c t = σ c (app a c g t)) ∧
        ∀ {a b} (h : a ≤ b) c {n : ℕ} (g : Fin n → F a c) (t : Fin n → V b c),
          (G c).map (D.map (homOfLE h)) = ∑ l, Q a c (g l) ≫ P b c (t l) →
            valueHom hr (hs b) (hs a) hΦ (hz b) (hz a) ((G c).map (m h)) =
              ∑ l, κ b c (t l) ≫ φ a c (g l) := by
  intro G hσ V F _ smul app tr push P Q hPσ hPD hPθ hPQ
  have hu : ∀ a c, IsTransposeUniversal (mapPairing (G c) (e a)) := fun a c => by
    obtain ⟨M, ⟨pr⟩⟩ := hD a
    obtain ⟨θ, hθ, hθe⟩ := (he a).exists_isIso
      (@isTransposeUniversal_pairingAt _ _ _ (D.obj a) M pr
        (colourAt (sectionsCategory hq f (𝟙 (nerve B))) w))
    refine (@isTransposeUniversal_mapPairing_pairingAt _ _ _ _ _ _ (G c) _ (D.obj a) M pr
      (colourAt (sectionsCategory hq f (𝟙 (nerve B))) w)).of_iso ((G c).map θ) (𝟙 _) ?_
    rw [Category.comp_id, mapPairing, mapPairing, ← hθe, Functor.map_comp,
      Functor.LaxMonoidal.μ_natural_left_assoc]
  choose φ₀ hφ₀ hφsum using fun c => exists_twistForms (G c) D e (fun a => hu a c) @m @hm
    (fun a => app a c) (σ₀ c) (fun a t => P a c t) (fun a g => Q a c g) (fun a g t => hPQ a c g t)
  let κ : ∀ a c, V a c →+ ((mapHo (value p Set.univ c)).obj (HomotopyCategory.mk (z a)) ⟶
      (mapHo (value p Set.univ c)).obj (HomotopyCategory.mk x)) := fun a c =>
    (AddMonoidHom.mk' (valueHom hr (hs a) hw hΦ (hz a) hx) (hadd (hs a) hw (hz a) hx c)).comp
      ((pairingValueHom (mapPairing (G c) (e a))).comp (P a c))
  refine ⟨κ, fun a c g => valueHom hr hw (hs a) hΦ hx (hz a) (φ₀ c a g), fun a c l t => ?_,
    fun {a b} h c t => ?_, fun a {c d} θ t => ?_, fun a c g t => ?_,
    fun {a b} h c n g t hgt => ?_⟩
  · change valueHom hr (hs a) hw hΦ (hz a) hx (pairingValue _ (P a c (smul a c l t))) = _
    rw [hPσ, pairingValue_scalar_comp]
    exact (valueHom_comp hr (hs a) hw hw hΦ (hz a) hx hx _ _).trans (congrArg (_ ≫ ·) (hσ c l))
  · change _ ≫ valueHom hr (hs a) hw hΦ (hz a) hx (pairingValue _ (P a c t)) =
      valueHom hr (hs b) hw hΦ (hz b) hx (pairingValue _ (P b c (tr h c t)))
    rw [← valueHom_comp, map_comp_pairingValue_mapPairing (G c) (hm h), hPD h c t]
  · change (valueArrows p Set.univ).transportMap (isFibreModel_fibreι p) (hzc a) θ _
      (valueHom hr (hs a) hw hΦ (hz a) hx (pairingValue _ (P a c t))) =
        valueHom hr (hs a) hw hΦ (hz a) hx (pairingValue _ (P a d (push a θ t)))
    have h := transportMap_valueHom_pairingValue hr (hs a) hw hΦ (hz a) hx (hzc a) (e a) θ
      (η (G c) ≫ P a c t) (η (G d) ≫ P a d (push a θ t)) (hPθ a θ t)
    simpa only [G, Functor.Monoidal.ε_η_assoc] using h
  · refine (valueHom_comp hr hw (hs a) hw hΦ hx (hz a) hx _ _).symm.trans ?_
    exact (congrArg (valueHom hr hw hw hΦ hx hx) (hφ₀ c a g t)).trans (hσ c _)
  · rw [hφsum c h g t hgt]
    refine (map_sum (AddMonoidHom.mk' (valueHom hr (hs b) (hs a) hΦ (hz b) (hz a))
      (hadd (hs b) (hs a) (hz b) (hz a) c)) _ _).trans (Finset.sum_congr rfl fun l _ => ?_)
    exact valueHom_comp hr (hs b) hw (hs a) hΦ (hz b) hx (hz a) _ _

end InfinityCat.familyOver

end
