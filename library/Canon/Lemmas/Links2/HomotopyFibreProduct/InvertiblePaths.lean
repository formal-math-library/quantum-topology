/-
Mapping path spaces of maps into Kan complexes.
-/
import Canon.Export.Higher.MappingPathSpace
import Canon.Lemmas.HigherCat.HomotopyFiberProduct
import Canon.Lemmas.InfinityCat.CoherentQuasiHorn
import Canon.Published3.SimplicialSet.InvertiblePathSpace

/-!
# Mapping path spaces of maps into Kan complexes

All paths of a Kan complex are invertible.  The mapping path object of a map into a Kan complex,
which is made of the invertible paths, is therefore the homotopy fibre product of the map with the
identity.
-/

universe u

open CategoryTheory Limits Simplicial HigherCat MonoidalCategory

namespace Published2.HomotopyFibreProductLemmas

/-- In a Kan complex all paths are invertible. -/
theorem invertiblePaths_eq_top (Z : SSet.{u}) [SSet.KanComplex Z] :
    Export.invertiblePaths Z = ⊤ :=
  top_unique fun _ x _ v => SSet.nonempty_invStruct_of_kanComplex
    (SSet.Edge.mk' (SSet.edgeOfArrowVertex (((ihom Δ[1]).obj Z).map v.op x)))

/-- The mapping path object of a map into a Kan complex is its homotopy fibre product with the
identity, with the same starts and ends of paths. -/
theorem exists_iso_mappingPathSpace {X Z : SSet.{u}} (f : X ⟶ Z) [SSet.KanComplex Z] :
    ∃ e : hoPullback f (𝟙 Z) ≅ Export.mappingPathSpace f,
      e.hom ≫ Export.mappingPathSpace.start f = hoPullback.fst f (𝟙 Z) ∧
        e.hom ≫ Published3.InvertiblePathSpace.finish f = hoPullback.snd f (𝟙 Z) := by
  obtain ⟨p, hp⟩ : ∃ p : hoPullback f (𝟙 Z) ⟶ (Export.invertiblePaths Z : SSet.{u}),
      p ≫ (Export.invertiblePaths Z).ι = hoPullback.path f (𝟙 Z) :=
    ⟨SSet.Subcomplex.lift _ (by rw [invertiblePaths_eq_top]; exact le_top), rfl⟩
  obtain ⟨a, b, ha, hb, hab, hext⟩ : ∃ (a : Export.mappingPathSpace f ⟶ X)
      (b : Export.mappingPathSpace f ⟶ (Export.invertiblePaths Z : SSet.{u})),
      a = Export.mappingPathSpace.start f ∧
      b ≫ (Export.invertiblePaths Z).ι ≫ pathSpace.ev Z 1 =
        Published3.InvertiblePathSpace.finish f ∧
      a ≫ f = b ≫ (Export.invertiblePaths Z).ι ≫ pathSpace.ev Z 0 ∧
      ∀ {W : SSet.{u}} (a' : W ⟶ X) (b' : W ⟶ (Export.invertiblePaths Z : SSet.{u})),
        a' ≫ f = b' ≫ (Export.invertiblePaths Z).ι ≫ pathSpace.ev Z 0 →
          ∃! φ : W ⟶ Export.mappingPathSpace f, φ ≫ a = a' ∧ φ ≫ b = b' :=
    ⟨pullback.fst _ _, pullback.snd _ _, rfl, (Category.assoc _ _ _).symm, pullback.condition,
      fun a' b' h =>
      ⟨pullback.lift a' b' h, ⟨pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩, fun ψ hψ =>
        pullback.hom_ext (hψ.1.trans (pullback.lift_fst _ _ _).symm)
          (hψ.2.trans (pullback.lift_snd _ _ _).symm)⟩⟩
  obtain ⟨F, ⟨hF1, hF2⟩, -⟩ := hext (hoPullback.fst f (𝟙 Z)) p (by
    rw [hoPullback.condition₀, ← hp, Category.assoc])
  obtain ⟨G, hG1, hG2, hG3⟩ : ∃ G : Export.mappingPathSpace f ⟶ hoPullback f (𝟙 Z),
      G ≫ hoPullback.fst f (𝟙 Z) = a ∧
      G ≫ hoPullback.snd f (𝟙 Z) = b ≫ (Export.invertiblePaths Z).ι ≫ pathSpace.ev Z 1 ∧
      G ≫ hoPullback.path f (𝟙 Z) = b ≫ (Export.invertiblePaths Z).ι :=
    ⟨hoPullback.mk a (b ≫ (Export.invertiblePaths Z).ι ≫ pathSpace.ev Z 1)
      (b ≫ (Export.invertiblePaths Z).ι) (by rw [hab, Category.assoc])
      (by rw [Category.comp_id, Category.assoc]), hoPullback.mk_fst _ _ _ _ _,
      hoPullback.mk_snd _ _ _ _ _, hoPullback.mk_path _ _ _ _ _⟩
  have hsnd : F ≫ b ≫ (Export.invertiblePaths Z).ι ≫ pathSpace.ev Z 1 =
      hoPullback.snd f (𝟙 Z) := by
    have h := hoPullback.condition₁ f (𝟙 Z)
    rw [Category.comp_id, ← hp, Category.assoc] at h
    rw [h, reassoc_of% hF2]
  refine ⟨⟨F, G, hoPullback.hom_ext ?_ ?_ ?_, (hext a b hab).unique ⟨?_, ?_⟩ ⟨?_, ?_⟩⟩, ?_, ?_⟩
  · rw [Category.assoc, hG1, hF1, Category.id_comp]
  · rw [Category.assoc, hG2, Category.id_comp, hsnd]
  · rw [Category.assoc, hG3, Category.id_comp, reassoc_of% hF2, hp]
  · rw [Category.assoc, hF1, hG1]
  · rw [Category.assoc, hF2, ← cancel_mono (Export.invertiblePaths Z).ι, Category.assoc, hp, hG3]
  · rw [Category.id_comp]
  · rw [Category.id_comp]
  · rw [← ha, hF1]
  · rw [← hb, hsnd]

/-- The mapping path object of a map into a Kan complex is its homotopy fibre product with the
identity. -/
theorem nonempty_iso_mappingPathSpace {X Z : SSet.{u}} (f : X ⟶ Z) [SSet.KanComplex Z] :
    Nonempty (hoPullback f (𝟙 Z) ≅ Export.mappingPathSpace f) :=
  ⟨(exists_iso_mappingPathSpace f).choose⟩

end Published2.HomotopyFibreProductLemmas
