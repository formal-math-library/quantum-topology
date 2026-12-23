import Canon.Lemmas.Kirby.Handlebody.Represents
import Canon.Lemmas.CategoryTheory.Monoidal.HopfPairing

/-!
# Tangles representing the structure morphisms of a handle

Each structure morphism of the handle, and the inverses of antipode and ribbon morphism, is
represented by a tangle whose action on bundles is known.
-/

open CategoryTheory MonoidalCategory

namespace Kirby.HandlebodyCat

open KirbyTangleCat ActionAlgebra

attribute [local instance] strandPairing

/-- The tangle of the product. -/
def mulT : pair ⊗ pair ⟶ pair :=
  (proj ⊗ₘ proj) ≫ mulTangle ≫ proj

/-- The tangle of the coproduct. -/
def comulT : pair ⟶ pair ⊗ pair :=
  proj ≫ comulTangle ≫ (proj ⊗ₘ proj)

/-- The tangle of the antipode. -/
def antipodeT : pair ⟶ pair :=
  antipodeTangle ≫ proj

/-- The tangle of the integral form. -/
def integralT : pair ⟶ 𝟙_ KirbyTangleCat :=
  proj ≫ capOne

theorem represents_mulHandle : Represents mulHandle mulT := by
  refine represents_of_tangle _ ?_
  change idClass 2 ≫ homMk (((KirbyDiagram.id 1).tensor KirbyDiagram.cap).tensor
    (KirbyDiagram.id 1)) ≫ idClass 1 = _
  rw [idClass_one, idClass_two]
  refine congrArg (fun t => (proj ⊗ₘ proj) ≫ t ≫ proj) ?_
  simp only [mulTangle, KirbyTangleCat.associator_eq, KirbyTangleCat.leftUnitor_eq, eqToIso.hom,
    eqToIso.inv]
  repeat erw [Category.id_comp]
  repeat erw [Category.comp_id]
  exact eq_of_heq (whisker_assoc_heq strand strand capOne)

theorem represents_unitHandle : Represents unitHandle cupOne := by
  refine represents_of_tangle _ ?_
  change idClass 0 ≫ homMk KirbyDiagram.cup ≫ idClass 1 = _
  rw [idClass_one]
  exact (Category.id_comp _).trans cupOne_comp_proj

theorem represents_counitHandle : Represents counitHandle counitTangle := by
  refine represents_of_tangle _ ?_
  change idClass 1 ≫ homMk (((KirbyDiagram.id 1).tensor (KirbyDiagram.ring 1)).comp
    KirbyDiagram.cap) ≫ idClass 0 = _
  rw [idClass_one]
  exact (congrArg (proj ≫ ·) (Category.comp_id _)).trans proj_comp_counitTangle

theorem represents_comulHandle : Represents comulHandle comulT := by
  refine represents_of_tangle _ ?_
  change idClass 1 ≫ homMk ((((KirbyDiagram.id 2).tensor (KirbyDiagram.nestedCup 2)).comp
    ((((KirbyDiagram.id 1).tensor (KirbyDiagram.ring 3)).comp
      (KirbyDiagram.cap.tensor (KirbyDiagram.id 2))).tensor (KirbyDiagram.id 2))).comp
        ((KirbyDiagram.id 1).tensor (KirbyDiagram.crossing 2 1))) ≫ idClass 2 = _
  rw [idClass_one, idClass_two]
  refine congrArg (fun t => proj ≫ t ≫ (proj ⊗ₘ proj)) ?_
  simp only [comulTangle, action, LoopTurn.act, KirbyTangleCat.associator_eq,
    KirbyTangleCat.leftUnitor_eq, KirbyTangleCat.rightUnitor_eq, eqToIso.hom, eqToIso.inv,
    MonoidalCategory.whiskerLeft_comp, whiskerLeft_eqToHom]
  repeat erw [Category.id_comp]
  repeat erw [Category.comp_id]
  rfl

theorem antipodeTangle_eq : homMk ((KirbyDiagram.crossing 1 1).comp
    ((KirbyDiagram.bundleKink true 1).tensor (KirbyDiagram.id 1))) = antipodeTangle := by
  rw [antipodeTangle]
  exact congrArg (fun K : strand ⟶ strand => (β_ strand strand).hom ≫ K ▷ strand)
    (bundleTwist_strand true)

theorem represents_antipodeHandle : Represents antipodeHandle antipodeT := by
  refine represents_of_tangle _ ?_
  change idClass 1 ≫ homMk ((KirbyDiagram.crossing 1 1).comp
    ((KirbyDiagram.bundleKink true 1).tensor (KirbyDiagram.id 1))) ≫ idClass 1 = _
  rw [idClass_one, antipodeTangle_eq, ← Category.assoc, proj_comp_antipodeTangle, Category.assoc,
    proj_comp_proj, antipodeT]

/-- The crossing and curl of the inverse antipode. -/
def antipodeInvTangle : pair ⟶ pair :=
  bundleTwist false strand ▷ strand ≫ (β_ strand strand).inv

theorem antipodeTangle_comp_inv : antipodeTangle ≫ antipodeInvTangle = 𝟙 pair ∧
    antipodeInvTangle ≫ antipodeTangle = 𝟙 pair := by
  have h1 : bundleTwist true strand ≫ bundleTwist false strand = 𝟙 strand :=
    bundleTwist_strand_comp true
  have h2 : bundleTwist false strand ≫ bundleTwist true strand = 𝟙 strand :=
    bundleTwist_strand_comp false
  rw [antipodeTangle, antipodeInvTangle, show Curl.curlRight strand = bundleTwist true strand from
    (bundleTwist_strand true).symm]
  constructor
  · rw [Category.assoc, ← comp_whiskerRight_assoc, h1, id_whiskerRight, Category.id_comp,
      Iso.hom_inv_id]
  · rw [Category.assoc, Iso.inv_hom_id_assoc, ← comp_whiskerRight, h2, id_whiskerRight]

theorem proj_comp_antipodeInvTangle :
    proj ≫ antipodeInvTangle = antipodeInvTangle ≫ proj := by
  have h := congrArg (fun t => antipodeInvTangle ≫ t ≫ antipodeInvTangle) proj_comp_antipodeTangle
  simp only [Category.assoc, antipodeTangle_comp_inv.1, Category.comp_id] at h
  rw [reassoc_of% antipodeTangle_comp_inv.2] at h
  exact h.symm

/-- The inverse antipode. -/
def antipodeInvHandle : one ⟶ one :=
  ofTangle (antipodeInvTangle ≫ proj) (by
    change idClass 1 ≫ _ ≫ idClass 1 = _
    rw [idClass_one, Category.assoc, proj_comp_proj, ← Category.assoc,
      proj_comp_antipodeInvTangle, Category.assoc, proj_comp_proj])

theorem antipodeHandle_comp_inv :
    antipodeHandle ≫ antipodeInvHandle = 𝟙 one ∧ antipodeInvHandle ≫ antipodeHandle = 𝟙 one := by
  have e : ∀ {s t : pair ⟶ pair}, proj ≫ t = t ≫ proj → s ≫ t = 𝟙 pair →
      (s ≫ proj) ≫ t ≫ proj = proj := by
    intro s t h h'
    rw [Category.assoc, ← Category.assoc proj t, h, Category.assoc, proj_comp_proj,
      reassoc_of% h']
  constructor
  · refine hom_ext ?_
    rw [tangle_id]
    refine Eq.trans ?_ idClass_one.symm
    obtain ⟨_, _, ef, -⟩ := represents_antipodeHandle
    change tangle antipodeHandle ≫ (antipodeInvTangle ≫ proj) = proj
    rw [ef, idClass_one, antipodeT]
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rw [Category.assoc, e proj_comp_antipodeInvTangle antipodeTangle_comp_inv.1, proj_comp_proj]
  · refine hom_ext ?_
    rw [tangle_id]
    refine Eq.trans ?_ idClass_one.symm
    obtain ⟨_, _, ef, -⟩ := represents_antipodeHandle
    change (antipodeInvTangle ≫ proj) ≫ tangle antipodeHandle = proj
    rw [ef, idClass_one, antipodeT]
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rw [Category.assoc, reassoc_of% proj_comp_proj, ← Category.assoc]
    exact e proj_comp_antipodeTangle antipodeTangle_comp_inv.2

/-- The ribbon morphism and its inverse. -/
def ribbonHandleSigned (b : Bool) : one ⟶ one :=
  ofTangle (ribbonTangle b) (by
    change idClass 1 ≫ _ ≫ idClass 1 = _
    rw [idClass_one, ribbonTangle_comp_proj, ribbonTangle, ← Category.assoc, proj_comp_proj])

theorem represents_ribbonHandleSigned (b : Bool) :
    Represents (ribbonHandleSigned b) (ribbonTangle b) :=
  represents_of_tangle _ rfl

theorem ribbonHandle_eq : ribbonHandle = ribbonHandleSigned true := by
  refine hom_ext ?_
  change idClass 1 ≫ (bundleTwist true strand ▷ strand) ≫ idClass 1 = ribbonTangle true
  rw [idClass_one, ← Category.assoc]
  exact ribbonTangle_comp_proj true

theorem represents_integralHandle : Represents integralHandle integralT := by
  refine represents_of_tangle _ ?_
  change idClass 1 ≫ homMk KirbyDiagram.cap ≫ idClass 0 = _
  rw [idClass_one]
  exact congrArg (proj ≫ ·) (Category.comp_id _)

theorem represents_cointegralHandle : Represents cointegralHandle cointegralTangle := by
  refine represents_of_tangle _ ?_
  change idClass 0 ≫ homMk (KirbyDiagram.cup.comp ((KirbyDiagram.id 1).tensor
    (KirbyDiagram.ring 1))) ≫ idClass 1 = _
  rw [idClass_one]
  exact (Category.id_comp _).trans cointegralTangle_comp_proj

theorem mulT_action (A : KirbyTangleCat) :
    mulT ▷ A ≫ action A = (α_ pair pair A).hom ≫ pair ◁ action A ≫ action A :=
  mulTangle_action A

theorem comulT_action (A B : KirbyTangleCat) :
    comulT ▷ (A ⊗ B) ≫ pairAct (action A) (action B) = action (A ⊗ B) :=
  comulTangle_proj_action A B

theorem antipodeT_action (A : KirbyTangleCat) :
    antipodeT ▷ A ≫ action A = antipodeTangle ▷ A ≫ action A := by
  rw [antipodeT, comp_whiskerRight, Category.assoc, proj_action]

end Kirby.HandlebodyCat
