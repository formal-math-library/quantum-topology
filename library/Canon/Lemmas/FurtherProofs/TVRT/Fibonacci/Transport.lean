/-
Fusion rules pass along equivalences that keep products up to isomorphism.
-/
import Canon.Lemmas.BraidRep.SimpleMap
import Canon.Lemmas.TensorCat.HasFusionRules

/-!
# Fusion rules and equivalences

Fusion rules speak of objects and of products up to isomorphism only.  So they pass along every
equivalence of categories that keeps the unit and the products up to isomorphism; it need not be
linear, and the isomorphisms need not be natural or coherent.

* `FurtherProofs.TVRT.realisesFusionRules_of_isEquivalence`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w v v' u u' t

namespace FurtherProofs.TVRT

/-- An equivalence between a fusion and a multifusion category that keeps the unit and the products
up to isomorphism carries objects that realise fusion rules to objects that realise them. -/
theorem realisesFusionRules_of_isEquivalence {k : Type w} [Field k] [IsAlgClosed k]
    {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A] [IsFusion k A]
    {B : Type u'} [Category.{v'} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
    [IsMultifusion k B] {ι : Type t} [Zero ι] {N : ι → ι → ι → ℕ} {L : ι → A}
    (h : RealisesFusionRules k N L) (F : A ⥤ B) [F.IsEquivalence]
    (hunit : Nonempty (F.obj (𝟙_ A) ≅ 𝟙_ B))
    (htensor : ∀ X Y : A, Nonempty (F.obj (X ⊗ Y) ≅ F.obj X ⊗ F.obj Y)) :
    RealisesFusionRules k N fun i => F.obj (L i) := by
  have := IsLocallyFinite.hasKernels k B
  have := fun X Y : B => IsLocallyFinite.finite_hom (k := k) X Y
  obtain ⟨u⟩ := h.unit_iso
  obtain ⟨u'⟩ := hunit
  refine RealisesFusionRules.of_bicone ⟨F.mapIso u ≪≫ u'⟩
    (fun i => (BraidRep.simple_map_iff F _).2 (h.simple i))
    (fun i j ⟨e⟩ => h.eq_of_iso (F.preimageIso e)) (fun X hX => ?_) fun i j => ?_
  · have : Simple (F.objPreimage X) := (BraidRep.simple_map_iff F _).1
      (Simple.of_iso (F.objObjPreimageIso X))
    obtain ⟨i, ⟨e⟩⟩ := h.exists_iso (F.objPreimage X)
    exact ⟨i, ⟨(F.objObjPreimageIso X).symm ≪≫ F.mapIso e⟩⟩
  · obtain ⟨n, c, b, ⟨hb⟩, ⟨e⟩, hc⟩ := h.exists_bicone i j
    obtain ⟨e'⟩ := htensor (L i) (L j)
    have : PreservesBiproduct (fun a => L (c a)) F := preservesBiproduct_of_preservesProduct F
    exact ⟨n, c, F.mapBicone b, ⟨isBilimitOfPreserves F hb⟩, ⟨e'.symm ≪≫ F.mapIso e⟩, hc⟩

end FurtherProofs.TVRT
