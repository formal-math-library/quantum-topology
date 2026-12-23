/-
The BP Hopf algebra of the handles, and the one on the tensor unit.
-/
import Canon.CategoryTheory.Monoidal.BPHopf.StructureMaps
import Canon.Lemmas.Kirby.HandleColouringFunctor
import Canon.Lemmas.Kirby.HandleColouringValues
import Canon.Lemmas.Kirby.Handlebody.HandleIntegrals
import Canon.Lemmas.Kirby.Handlebody.HandleRibbon
import Mathlib.Tactic.Group

/-!
# BP Hopf algebras of handles

The object `1` of 4-dimensional 2-handlebodies is a BP Hopf algebra with the structure morphisms of
the handles.  Like every tensor unit, the object `0` is one too, with identities for structure
morphisms.  The two objects are not isomorphic.

## Main results

* `FurtherTheory.BP.handleAlgebra`: the BP Hopf algebra of the handles;
  `FurtherTheory.BP.pairColours_copairing`: the colours of its copairing.
* `FurtherTheory.BP.unitAlgebra`: the BP Hopf algebra on the tensor unit.
* `FurtherTheory.BP.isEmpty_one_iso_unit`: the genus of a handlebody is an invariant.
-/

universe v u

open CategoryTheory MonoidalCategory Kirby HandlebodyCat
open scoped MonObj ComonObj HopfObj

namespace FurtherTheory.BP

/-- The BP Hopf algebra of the handles on the object `1`. -/
def handleAlgebra : BPHopfObj one where
  hopf := handleHopf
  antipodeInv := antipodeInvHandle
  antipode_antipodeInv := antipodeHandle_comp_inv.1
  antipodeInv_antipode := antipodeHandle_comp_inv.2
  integral := integralHandle
  cointegral := cointegralHandle
  ribbon := ⟨ribbonHandleSigned true, ribbonHandleSigned false, ribbonHandleSigned_comp true,
    ribbonHandleSigned_comp false⟩
  copairing := copairingHandle
  comul_integral := comulHandle_integral
  cointegral_mul := cointegralHandle_mul
  cointegral_integral := cointegralHandle_integral
  cointegral_antipode := cointegralHandle_antipode
  antipode_integral := antipodeHandle_integral
  ribbon_antipode := ribbonHandle_antipode
  ribbon_counit := ribbonHandleSigned_counit true
  ribbon_mul := ribbonHandleSigned_mul true
  copairing_eq := rfl
  copairing_comul := copairingHandle_comul
  ribbonInv_comul := ribbonInv_comul
  braiding_eq := braidingComposite_eq

/-- Its structure morphisms are those of the handles. -/
theorem handleAlgebra_hasStructureMaps :
    handleAlgebra.HasStructureMaps mulHandle unitHandle comulHandle counitHandle antipodeHandle
      ribbonHandle integralHandle cointegralHandle :=
  ⟨rfl, rfl, rfl, rfl, rfl, ribbonHandle_eq.symm, rfl, rfl⟩

/-- **Handlebodies of genus one and zero are not isomorphic.** -/
theorem isEmpty_one_iso_unit : IsEmpty (one ≅ 𝟙_ HandlebodyCat) := by
  refine ⟨fun e => ?_⟩
  have h : ∀ s : ℤ, pairColours e.hom [(1, Multiplicative.ofAdd s)] [] ∧
      pairColours e.inv [] [(1, Multiplicative.ofAdd s)] := fun s => by
    obtain ⟨q, h₁, h₂⟩ := (pairColours_comp e.hom e.inv _ _).1
      (e.hom_inv_id ▸ (pairColours_id 1 [(1, Multiplicative.ofAdd s)] _).2 ⟨rfl, rfl⟩)
    obtain rfl := List.eq_nil_of_length_eq_zero (pairColours_length h₁).2
    exact ⟨h₁, h₂⟩
  have h' := (pairColours_comp e.hom e.inv _ _).2 ⟨[], (h 0).1, (h 1).2⟩
  rw [e.hom_inv_id] at h'
  simpa [eq_comm (a := (1 : Multiplicative ℤ))] using ((pairColours_id 1 _ _).1 h').2

section Colours

variable {G : Type*} [Group G]

/-- An endomorphism of the object `1` relates a single pair to single pairs only. -/
theorem exists_eq_singleton {f : one ⟶ one} {s : G × G} {q : List (G × G)}
    (h : pairColours f [s] q) : ∃ t, q = [t] :=
  List.length_eq_one_iff.1 (pairColours_length h).2

/-- The inverse ribbon morphism divides the second entry by the first. -/
theorem pairColours_ribbonInv (s t : G × G) :
    pairColours handleAlgebra.ribbon.inv [s] [t] ↔ s.1 = t.1 ∧ s.2 = t.2 * t.1 := by
  have e : handleAlgebra.ribbon.hom = ribbonHandle := handleAlgebra_hasStructureMaps.2.2.2.2.2.1
  have h₁ := handleAlgebra.ribbon.inv_hom_id
  have h₂ := handleAlgebra.ribbon.hom_inv_id
  rw [e] at h₁ h₂
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := (pairColours_comp _ _ _ _).2 ⟨_, h, (ribbonHandle_pairs t (t.1, t.2 * t.1)).2
      ⟨rfl, rfl⟩⟩
    rw [h₁] at h'
    obtain rfl : s = (t.1, t.2 * t.1) := by simpa using ((pairColours_id 1 _ _).1 h').2
    exact ⟨rfl, rfl⟩
  · have h' : pairColours (𝟙 one) [t] [t] := (pairColours_id 1 _ _).2 ⟨rfl, rfl⟩
    rw [← h₂, pairColours_comp] at h'
    obtain ⟨q, hq, hq'⟩ := h'
    obtain ⟨r, rfl⟩ := exists_eq_singleton hq
    obtain ⟨hr, hr'⟩ := (ribbonHandle_pairs _ _).1 hq
    obtain rfl : r = s := Prod.ext (hr.trans h.1.symm) (hr'.trans h.2.symm)
    exact hq'

/-- **The colours of the copairing**: two hooked arcs, each of which runs around the other. -/
theorem pairColours_copairing (u v : G × G) :
    pairColours handleAlgebra.copairing [] [u, v] ↔
      u.1 = v.2 * v.1 * v.2⁻¹ * v.1⁻¹ * v.2⁻¹ ∧ u.2 = v.2 * v.1⁻¹ * v.2⁻¹ := by
  have e : handleAlgebra.copairing = unitHandle ≫ handleAlgebra.ribbon.inv ≫ comulHandle ≫
      (ribbonHandle ⊗ₘ ribbonHandle) := by
    rw [ribbonHandle_eq]
    rfl
  rw [e]
  simp only [pairColours_comp, pairColours_tensor]
  constructor
  · rintro ⟨q, h₁, r, h₂, s, h₃, a, b, c, d, rfl, hcd, h₄, h₅⟩
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 (pairColours_length h₁).2
    obtain ⟨y, rfl⟩ := exists_eq_singleton h₂
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 (pairColours_length h₄).1
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 (pairColours_length h₅).1
    obtain ⟨c, rfl⟩ := exists_eq_singleton h₄
    obtain ⟨d, rfl⟩ := exists_eq_singleton h₅
    obtain ⟨rfl, rfl⟩ : u = c ∧ v = d := by simpa using hcd
    obtain ⟨-, h₂⟩ := (pairColours_ribbonInv _ _).1 h₂
    obtain ⟨h₃, h₃', h₃''⟩ := (comulHandle_pairs _ _ _).1 h₃
    obtain ⟨h₄, h₄'⟩ := (ribbonHandle_pairs _ _).1 h₄
    obtain ⟨h₅, h₅'⟩ := (ribbonHandle_pairs _ _).1 h₅
    have hy : y.2 = v.2 * v.1⁻¹ := by rw [h₅', h₃, ← h₅, mul_inv_cancel_right]
    have hy' : y.1 = v.1 * v.2⁻¹ := by
      rw [eq_inv_mul_of_mul_eq (h₂.symm.trans ((unitHandle_pairs _).1 h₁)), hy]
      group
    rw [h₄', h₃', h₄, h₃'', hy, hy', ← h₅]
    constructor <;> group
  · rintro ⟨h, h'⟩
    refine ⟨[(v.1 * v.2⁻¹, 1)], (unitHandle_pairs _).2 rfl, [(v.1 * v.2⁻¹, v.2 * v.1⁻¹)],
      (pairColours_ribbonInv _ _).2 ⟨rfl, by group⟩, [(u.1, u.2 * u.1⁻¹), (v.1, v.2 * v.1⁻¹)],
      (comulHandle_pairs _ _ _).2 ⟨rfl, ?_, ?_⟩, [_], [_], [u], [v], rfl, rfl,
      (ribbonHandle_pairs _ _).2 ⟨rfl, (inv_mul_cancel_right _ _).symm⟩,
      (ribbonHandle_pairs _ _).2 ⟨rfl, (inv_mul_cancel_right _ _).symm⟩⟩
    · rw [h, h']
      group
    · rw [h]
      group

end Colours

section Unit

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The braiding of the unit with itself is trivial. -/
theorem braiding_unit : β_ (𝟙_ C) (𝟙_ C) = Iso.refl _ := by
  ext
  rw [braiding_tensorUnit_left, ← unitors_inv_equal, Iso.hom_inv_id, Iso.refl_hom]

/-- The tensor unit is a Hopf algebra. -/
abbrev unitHopf : HopfObj (𝟙_ C) where
  one := 𝟙 _
  mul := (λ_ _).hom
  counit := 𝟙 _
  comul := (λ_ _).inv
  antipode := 𝟙 _
  one_mul := by monoidal
  mul_one := by monoidal
  mul_assoc := by monoidal
  counit_comul := by monoidal
  comul_counit := by monoidal
  comul_assoc := by monoidal
  mul_comul := by
    simp only [tensorμ, braiding_unit, Iso.refl_hom]
    monoidal
  one_comul := by
    change 𝟙 _ ≫ (λ_ (𝟙_ C)).inv = (λ_ (𝟙_ C)).inv ≫ (𝟙 _ ⊗ₘ 𝟙 _)
    monoidal
  mul_counit := by
    change (λ_ (𝟙_ C)).hom ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ (λ_ (𝟙_ C)).hom
    monoidal
  one_counit := Category.id_comp _
  antipode_left := by monoidal
  antipode_right := by monoidal

attribute [local instance] unitHopf

/-- **The tensor unit is a BP Hopf algebra**, all of whose structure morphisms are identities. -/
def unitAlgebra : BPHopfObj (𝟙_ C) where
  antipodeInv := 𝟙 _
  antipode_antipodeInv := Category.id_comp _
  antipodeInv_antipode := Category.id_comp _
  integral := 𝟙 _
  cointegral := 𝟙 _
  ribbon := Iso.refl _
  copairing := (λ_ _).inv
  comul_integral := by
    change (λ_ (𝟙_ C)).inv ≫ _ = _ ≫ 𝟙 _
    monoidal
  cointegral_mul := by
    change _ ≫ _ ≫ (λ_ (𝟙_ C)).hom = 𝟙 _ ≫ _
    monoidal
  cointegral_integral := Category.id_comp _
  cointegral_antipode := Category.id_comp _
  antipode_integral := Category.id_comp _
  ribbon_antipode := rfl
  ribbon_counit := Category.id_comp _
  ribbon_mul := by simp
  copairing_eq := by
    change _ = 𝟙 _ ≫ _ ≫ (λ_ (𝟙_ C)).inv ≫ _
    simp
  copairing_comul := by
    rw [BPHopfObj.insertCopairing]
    change _ ≫ _ ◁ (λ_ (𝟙_ C)).inv = _ ≫ _ ≫ (λ_ (𝟙_ C)).hom ▷ _
    monoidal
  ribbonInv_comul := by
    rw [BPHopfObj.monodromy, BPHopfObj.insertCopairing, braiding_unit]
    change 𝟙 _ ≫ (λ_ (𝟙_ C)).inv =
      (λ_ (𝟙_ C)).inv ≫ 𝟙 _ ≫ (_ ≫ ((λ_ (𝟙_ C)).hom ⊗ₘ (λ_ (𝟙_ C)).hom)) ≫ (𝟙 _ ⊗ₘ 𝟙 _)
    monoidal
  braiding_eq := by
    have hμ : μ[𝟙_ C] = (λ_ (𝟙_ C)).hom := rfl
    have hS : 𝒮[𝟙_ C] = 𝟙 _ := rfl
    rw [BPHopfObj.braidingComposite, BPHopfObj.monodromy, BPHopfObj.insertCopairing,
      BPHopfObj.leftCoaction, BPHopfObj.rightCoaction, braiding_unit, Iso.refl_inv, Iso.refl_hom,
      hμ, hS]
    monoidal

end Unit

end FurtherTheory.BP
