import Canon.Lemmas.ClassicalLanglands.BunG.Atlas.Lifting
import Canon.Lemmas.RingTheory.SmoothEtaleSection

/-!
# Bundles met by a chart lift to it étale locally

Let a scheme with a bundle be affine and smooth over the stack of bundles.  A bundle over an
affine scheme every point of which is, after a map, in the image of the chart comes from the chart
after an étale covering: the fibre product is affine, smooth and surjective over the base, and
smooth surjections have sections étale locally.

## Main results

* `LanglandsSpectral.exists_etale_map_of_isSchematicAt`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open AlgebraicGeometry

namespace LanglandsSpectral

open ClassicalLanglands ClassicalLanglands.BunG

variable {k H : Type u} [Field k] [Infinite k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))}

/-- **Étale local lifts to a smooth chart**: a bundle over an affine scheme whose points all lie
under bundles with a map to the chart has, after an étale covering, a map to the chart. -/
theorem exists_etale_map_of_isSchematicAt {x : Bun X ((Spec (.of H)).asOver (Spec (.of k)))}
    (hx : Bun.toBase.IsSchematicAt (@IsAffineHom ⊓ @Smooth) x) {T : Type u} [CommRing T]
    [Algebra k T] {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of T)).asOver (Spec (.of k)))}
    (hQ : ∀ y : Spec (CommRingCat.of T), ∃ (b : Bun X ((Spec (.of H)).asOver (Spec (.of k))))
      (g : b ⟶ ⟨(Spec (.of T)).asOver (Spec (.of k)), Q⟩) (_ : b ⟶ x),
      y ∈ Set.range g.base.left) :
    ∃ (T' : Type u) (_ : CommRing T') (_ : Algebra k T') (g : T →ₐ[k] T'),
      g.toRingHom.Etale ∧ g.toRingHom.FaithfullyFlat ∧
        ∃ (Q' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
            (X ⊗ (Spec (.of T')).asOver (Spec (.of k))))
          (r : (⟨_, Q'⟩ : Bun X ((Spec (.of H)).asOver (Spec (.of k)))) ⟶ ⟨_, Q⟩),
          r.base = algHomEquivSpec g ∧
            Nonempty ((⟨_, Q'⟩ : Bun X ((Spec (.of H)).asOver (Spec (.of k)))) ⟶ x) := by
  let p := (Bun.toBase : Bun X ((Spec (.of H)).asOver (Spec (.of k))) ⥤ _)
  have hp : p.IsStackInGroupoids _ := isStackInGroupoids_spec
  obtain ⟨d, φ, ψ, ⟨hd⟩, haff, hsm⟩ := hx ⟨_, Q⟩
  let ψb : d.base.left ⟶ Spec (CommRingCat.of T) := (p.map ψ).left
  have : IsAffineHom ψb := haff
  have : Smooth ψb := hsm
  have : IsAffine d.base.left := isAffine_of_isAffineHom ψb
  have hψb : Function.Surjective ψb := fun y ↦ by
    obtain ⟨b, g, h, z, rfl⟩ := hQ y
    obtain ⟨l, -, hl⟩ := BinaryFan.IsLimit.lift' hd h g
    replace hl : l ≫ ψ = g := hl
    refine ⟨l.base.left z, ?_⟩
    rw [← hl]
    rfl
  let σ := d.base.left.isoSpec
  let a : CommRingCat.of T ⟶ Γ(d.base.left, ⊤) := Spec.preimage (σ.inv ≫ ψb)
  have ha : Smooth (Spec.map a) := by
    rw [Spec.map_preimage]
    infer_instance
  let := a.hom.toAlgebra
  have : Algebra.Smooth T Γ(d.base.left, ⊤) :=
    RingHom.smooth_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Smooth)).1 ha)
  have hsurj : Function.Surjective (PrimeSpectrum.comap (algebraMap T Γ(d.base.left, ⊤))) := by
    intro y
    obtain ⟨z, hz⟩ := hψb y
    refine ⟨σ.hom z, ?_⟩
    change (Spec.map a) (σ.hom z) = y
    rw [Spec.map_preimage, ← Scheme.Hom.comp_apply, σ.hom_inv_id_assoc, hz]
  obtain ⟨T', _, _, hEt, hff, ⟨s⟩⟩ :=
    Algebra.Smooth.exists_etale_faithfullyFlat_algHom k (R := T) hsurj
  let := ((algebraMap T T').comp (algebraMap k T)).toAlgebra
  have : IsScalarTower k T T' := .of_algebraMap_eq fun _ ↦ rfl
  let g := IsScalarTower.toAlgHom k T T'
  let t : Spec (CommRingCat.of T') ⟶ d.base.left :=
    Spec.map (CommRingCat.ofHom s.toRingHom) ≫ σ.inv
  have ht : t ≫ ψb = (algHomEquivSpec g).left := by
    rw [Category.assoc, ← Spec.map_preimage (σ.inv ≫ ψb), ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext s.commutes))
  let tB : (Spec (.of T')).asOver (Spec (.of k)) ⟶ d.base := Over.homMk t (by
    refine Eq.trans (congrArg (t ≫ ·) (Over.w (p.map ψ)).symm) ?_
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) ht).trans (Over.w (algHomEquivSpec g))))
  let r : (⟨_, Q.pullback (X ◁ algHomEquivSpec g)⟩ :
      Bun X ((Spec (.of H)).asOver (Spec (.of k)))) ⟶ ⟨_, Q⟩ :=
    { base := algHomEquivSpec g
      map := SchemeTorsor.MapOver.ofPullback Q (X ◁ algHomEquivSpec g) }
  obtain ⟨χ, -⟩ := (Functor.IsFiberedInGroupoids.existsUnique_lift (p := p) ψ r tB
    (Over.OverMorphism.ext ht)).exists
  exact ⟨T', inferInstance, inferInstance, g, RingHom.etale_algebraMap.2 hEt,
    RingHom.faithfullyFlat_algebraMap_iff.2 hff, _, r, rfl, ⟨χ ≫ φ⟩⟩

end LanglandsSpectral
