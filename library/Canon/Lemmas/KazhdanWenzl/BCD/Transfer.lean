/-
Marks and labellings carried from one braided categorification of a ring to another.
-/
import Canon.KazhdanWenzl.BoxRule
import Canon.KazhdanWenzl.BraidedCategorification
import Canon.Lemmas.BoxRule.YoungDiagram
import Canon.Lemmas.Grothendieck.ClassIso
import Canon.TensorCat.RSymbol

/-!
# Transfer along the identification of Grothendieck rings

Two braided categorifications of one ring with distinguished set have simple objects in
bijection, compatibly with the tensor product. So a labelling by Young diagrams with the one-box
rule passes from one to the other, and the marked elements determine their objects up to
isomorphism; a scalar R-symbol passes along an isomorphism of objects.

* `TubaWenzl.BraidedCategorification.nonempty_iso_of_iso_eq_mk`: marks determine objects.
* `TubaWenzl.BraidedCategorification.exists_labelling`: transfer of a labelling.
* `TubaWenzl.rSymbol_eq_smul_id_of_iso`: R-symbols along isomorphisms.
-/

open CategoryTheory MonoidalCategory Limits TensorCat

namespace TubaWenzl

universe w' w v u v₂ u₂

section RSymbol

variable {k : Type w'} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] {X X' Y Y' : C}

/-- A scalar R-symbol of `X`, `X`, `Y` is that scalar for isomorphic objects. -/
theorem rSymbol_eq_smul_id_of_iso (e : X ≅ X') (f : Y ≅ Y') {a : k}
    (h : rSymbol k X X Y = a • LinearMap.id) : rSymbol k X' X' Y' = a • LinearMap.id := by
  refine LinearMap.ext fun g => ?_
  have h1 := LinearMap.congr_fun h (f.hom ≫ g ≫ (e.inv ⊗ₘ e.inv))
  simp only [rSymbol, Linear.rightComp_apply, LinearMap.smul_apply, LinearMap.id_apply] at h1 ⊢
  rw [Category.assoc, Category.assoc, BraidedCategory.braiding_naturality] at h1
  have h2 : g ≫ (β_ X' X').hom =
      f.inv ≫ (f.hom ≫ g ≫ (β_ X' X').hom ≫ (e.inv ⊗ₘ e.inv)) ≫ (e.hom ⊗ₘ e.hom) := by
    simp
  rw [h2, h1, Linear.smul_comp, Linear.comp_smul]
  simp

omit [Preadditive C] [Linear k C] [BraidedCategory C] in
/-- Nonzero morphisms into `X ⊗ X` pass along isomorphisms. -/
theorem nontrivial_hom_tensor_self_of_iso (e : X ≅ X') (f : Y ≅ Y')
    (h : Nontrivial (Y ⟶ X ⊗ X)) : Nontrivial (Y' ⟶ X' ⊗ X') :=
  (Equiv.nontrivial_congr (f.homCongr (tensorIso e e))).1 h

end RSymbol

namespace BraidedCategorification

variable {k : Type w'} [Field k] [IsAlgClosed k] {A : Type w} [Ring A] {B : Set A}
  (𝒞 : BraidedCategorification.{w', w, v, u} k B)

instance instIsSemisimple : IsSemisimple 𝒞.C := 𝒞.isSemisimple

instance instIsTensor : IsTensor k 𝒞.C := 𝒞.isTensor

/-- Objects whose classes match one element are isomorphic. -/
theorem nonempty_iso_of_iso_eq_mk {a : A} {X Y : 𝒞.C} (hX : 𝒞.iso.1 a = GrothendieckRing.mk X)
    (hY : 𝒞.iso.1 a = GrothendieckRing.mk Y) : Nonempty (X ≅ Y) :=
  GrothendieckRing.nonempty_iso_of_mk_eq k (hX.symm.trans hY)

variable (𝒞' : BraidedCategorification.{w', w, v₂, u₂} k B)

/-- **Transfer of a labelling.** If the simple objects of one categorification are labelled
with the one-box rule, so are those of every other, by the objects with the same elements. -/
theorem exists_labelling {S : Set YoungDiagram} {X : YoungDiagram → 𝒞.C}
    (hX : IsBoxRuleLabelling S X) : ∃ X' : YoungDiagram → 𝒞'.C, IsBoxRuleLabelling S X' ∧
      ∀ μ ∈ S, 𝒞'.iso.1 (𝒞.iso.1.symm (GrothendieckRing.mk (X μ))) =
        GrothendieckRing.mk (X' μ) := by
  classical
  obtain ⟨h0, h1, ⟨e0⟩, hs, hu, hr⟩ := hX
  have := IsLocallyFinite.hasFiniteBiproducts k 𝒞.C
  have := IsLocallyFinite.hasFiniteBiproducts k 𝒞'.C
  let i : GrothendieckRing 𝒞.C ≃+* GrothendieckRing 𝒞'.C := 𝒞.iso.1.symm.trans 𝒞'.iso.1
  have hi : i '' GrothendieckRing.simpleClasses 𝒞.C = GrothendieckRing.simpleClasses 𝒞'.C := by
    rw [← 𝒞.iso.2, ← 𝒞'.iso.2, Set.image_image]
    exact Set.image_congr fun b _ => by simp [i]
  have hex : ∀ μ ∈ S, ∃ Z : 𝒞'.C, Simple Z ∧ i (GrothendieckRing.mk (X μ)) =
      GrothendieckRing.mk Z := fun μ hμ => by
    obtain ⟨Z, hZ, h⟩ := hi.le (Set.mem_image_of_mem i ⟨X μ, hs μ hμ, rfl⟩)
    exact ⟨Z, hZ, h⟩
  let X' : YoungDiagram → 𝒞'.C := fun μ => if h : μ ∈ S then (hex μ h).choose else 𝟙_ 𝒞'.C
  have hX' : ∀ μ ∈ S, Simple (X' μ) ∧ i (GrothendieckRing.mk (X μ)) =
      GrothendieckRing.mk (X' μ) := fun μ hμ => by
    simp only [X', dif_pos hμ]
    exact (hex μ hμ).choose_spec
  refine ⟨X', ⟨h0, h1, ?_, fun μ hμ => (hX' μ hμ).1, fun Z hZ => ?_, fun μ hμ => ?_⟩,
    fun μ hμ => (hX' μ hμ).2⟩
  · refine GrothendieckRing.nonempty_iso_of_mk_eq k ?_
    rw [← (hX' ⊥ h0).2, ← GrothendieckRing.mk_eq_of_iso e0, GrothendieckRing.mk_unit,
      GrothendieckRing.mk_unit, map_one]
  · obtain ⟨W, hW, hWZ⟩ := hi.ge ⟨Z, hZ, rfl⟩
    obtain ⟨W₀, hW₀, rfl⟩ := hW
    obtain ⟨μ, ⟨hμ, ⟨e⟩⟩, huniq⟩ := hu W₀ hW₀
    refine ⟨μ, ⟨hμ, GrothendieckRing.nonempty_iso_of_mk_eq k ?_⟩, ?_⟩
    · rw [← hWZ, GrothendieckRing.mk_eq_of_iso e, (hX' μ hμ).2]
    · rintro ν ⟨hν, ⟨f⟩⟩
      refine huniq ν ⟨hν, GrothendieckRing.nonempty_iso_of_mk_eq k (i.injective ?_)⟩
      rw [hWZ, GrothendieckRing.mk_eq_of_iso f, (hX' ν hν).2]
  · have : Finite {ν : YoungDiagram // ν ∈ S ∧ Adjacent μ ν} :=
      ((YoungDiagram.finite_setOf_oneBox μ).subset fun ν hν => hν.2).to_subtype
    refine ⟨inferInstance, GrothendieckRing.nonempty_iso_of_mk_eq k ?_⟩
    obtain ⟨_, ⟨e⟩⟩ := hr μ hμ
    have h := congrArg i (GrothendieckRing.mk_eq_of_iso e)
    rw [GrothendieckRing.mk_tensor, map_mul, (hX' μ hμ).2, (hX' _ h1).2,
      GrothendieckRing.mk_biproduct] at h
    rw [GrothendieckRing.mk_tensor, h, GrothendieckRing.mk_biproduct]
    rw [show i _ = i.toAddEquiv.toAddMonoidHom _ from rfl,
      AddMonoidHom.map_finsum _ (Set.toFinite _)]
    exact finsum_congr fun ν => (hX' ν.1 ν.2.1).2

end BraidedCategorification

end TubaWenzl
