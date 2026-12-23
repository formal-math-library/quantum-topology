import Canon.Lemmas.LanglandsSpectral.LS.Nilp.ReductionFamilies
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.IsoTransport

/-!
# Changing the bundle of a reduction

A map from a bundle with connection to the bundle of a reduction over the identity of the algebra
gives a reduction of the first bundle, mapping to the given one.

## Main results

* `LanglandsSpectral.TorsorMapAlong.exists_comp_mapOver`
* `LanglandsSpectral.Reduction.exists_changeBundle`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands DerivedGeometry LanglandsStatement DeRhamCrystal
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd)
open AlgebraicGeometry.SchemeTorsor (pointAlong pointAlong_mapOver pointAlong_congr MapOver)

namespace LanglandsSpectral

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {π : H →ₐc[k] H'} {X S : Over (Spec (CommRingCat.of k))}
  [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {Q : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) (X ⊗ S)}
  {P₀ P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ S)}
  {c' : Q.ConnectionAlongFst} {c₀ : P₀.ConnectionAlongFst} {c : P.ConnectionAlongFst}

omit [SmoothOfRelativeDimension 1 X.hom] in
/-- A compatible map composes with a map of torsors over the identity commuting with the
connections. -/
theorem TorsorMapAlong.exists_comp_mapOver (w₀ : TorsorMapAlong π Q P₀)
    (hw₀ : w₀.IsCompatible c' c₀) {f : X ⊗ S ⟶ X ⊗ S} (hf : f = 𝟙 _) (t : MapOver f P₀ P)
    {g : firstOver X ⊗ S ⟶ firstOver X ⊗ S} (hg : g = 𝟙 _)
    {w₂ : g ≫ firstSnd X ▷ S = firstSnd X ▷ S ≫ f}
    {w₁ : g ≫ firstFst X ▷ S = firstFst X ▷ S ≫ f} (ht : t.Commutes g w₂ w₁ c₀.iso c.iso) :
    ∃ w : TorsorMapAlong π Q P, w.IsCompatible c' c ∧ w.hom = w₀.hom ≫ t.hom := by
  subst hf hg
  let w : TorsorMapAlong π Q P :=
    { hom := w₀.hom ≫ t.hom
      hom_proj := by rw [Category.assoc, t.isPullback.w, Category.comp_id, w₀.hom_proj]
      act_hom := by
        rw [← Category.assoc, w₀.act_hom, Category.assoc, t.act_hom,
          ← Category.assoc, comp_lift, lift_fst_assoc, Category.assoc, lift_snd] }
  refine ⟨w, w.isCompatible_of_affinePointAlong fun A _ _ z p hp => ?_, rfl⟩
  show pointAlong c'.iso z p hp ≫ w₀.hom ≫ t.hom = _
  rw [← Category.assoc, w₀.pointAlong_comp hw₀ z p hp,
    pointAlong_mapOver _ t ht]
  exact pointAlong_congr _ _ _ _ (Category.comp_id _) (Category.assoc _ _ _)

namespace Reduction

variable {R : CommAlgCat.{u} k}
  {Q : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) (X ⊗ parameters R)}
  {P₀ P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ parameters R)}
  {c' : Q.ConnectionAlongFst} {c₀ : P₀.ConnectionAlongFst} {c : P.ConnectionAlongFst}

/-- A reduction of a bundle with connection, and its map to the given one, from a map over the
identity of the algebra to the bundle of a reduction. -/
theorem exists_changeBundle (w₀ : TorsorMapAlong π Q P₀) (hw₀ : w₀.IsCompatible c' c₀)
    (m : (⟨⟨R, P⟩, c⟩ : LocalSystemPoint X _) ⟶ (⟨⟨R, P₀⟩, c₀⟩ : LocalSystemPoint X _))
    (hm : m.toBunHom.map = 𝟙 R) :
    ∃ (w : TorsorMapAlong π Q P) (hw : w.IsCompatible c' c)
      (f : (⟨⟨⟨R, P⟩, c⟩, Q, c', w, hw⟩ : Reduction π X) ⟶
        (⟨⟨⟨R, P₀⟩, c₀⟩, Q, c', w₀, hw₀⟩ : Reduction π X)),
      f.bundle = m ∧ f.small = 𝟙 (⟨⟨R, Q⟩, c'⟩ : LocalSystemPoint X _) := by
  have hid : ∀ Y : Over (Spec (CommRingCat.of k)),
      Y ◁ (algSpec (CommRingCat.of k)).map m.toBunHom.map.op = 𝟙 _ := fun Y => by
    rw [hm]
    simp
  obtain ⟨w, hw, hwt⟩ := w₀.exists_comp_mapOver hw₀ (hid X) m.toBunHom.torsor (hid _) m.comm
  exact ⟨w, hw, ⟨m, 𝟙 _, hm.symm, (Category.id_comp _).trans hwt⟩, rfl, rfl⟩

end Reduction

end LanglandsSpectral

end
