/-
In the centre of a fusion 2-category with invertible simple objects 2-morphisms between images have
unique presentations.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.FixedPoints.Injective
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.PermutedCopies
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.Presented
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.RelatedTransports
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.SimpleCover

/-!
# Unique presentations

Let `K` exhibit the Drinfeld centre of a fusion 2-category whose simple objects are invertible, and
let a point of the image of an endomorphism `T` of the unit represent the points of the images of
all of them. Then `T` is a sum of copies of the identity permuted by the components, and so is
`T ⊗ g`, of copies of `1 ⊗ g`. So the transports of the point represent too, and every 2-morphism
between images has exactly one presentation.

## Main results

* `FurtherProofs.EmergentFermions.bijective_map₂_comp_transported`: the transports represent.
* `FurtherProofs.EmergentFermions.existsUnique_presents`: unique presentations.
-/

universe w₀ w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} {D : Type u₂} [Bicategory.{w₂, v₂} D] {MD : MonoidalBicategory D}
  {k : Type w₀} [Field k] [IsAlgClosed k] [∀ a b : D, Preadditive (a ⟶ b)]
  [∀ a b : D, Linear k (a ⟶ b)] (hD : IsFusionTwoCategory k MD) {K : CentralHomomorphism Br MD}
  (hK : K.IsDrinfeldCentre) {Γ : Type} [Group Γ] [Finite Γ] {R : Γ → D}
  (hR : ∀ g, Simple (𝟙 (R g)))
  (hR' : ∀ X : D, Simple (𝟙 X) → ∃ g, Nonempty (Bicategory.Equivalence X (R g)))
  (h₁ : ∃ e : MD.tensorUnit.unit ⟶ R 1, Bicategory.IsEquivalence e)
  (p : ∀ a b, MD.tensorObj (R a) (R b) ⟶ R (a * b)) (hp : ∀ a b, Bicategory.IsEquivalence (p a b))
  {T : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit} {r : K.map T ⟶ K.map (𝟙 MZ.tensorUnit.unit)}
  (hr : ∀ v : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit,
    Function.Bijective fun φ : v ⟶ T => K.map₂ φ ≫ r) {a b : Z}
include hD hK hR hR' h₁ hp hr

/-- **The transports of a representing point** represent. -/
theorem bijective_map₂_comp_transported
    {f : MZ.tensorObj MZ.tensorUnit.unit a ⟶ MZ.tensorObj MZ.tensorUnit.unit b} {g : a ⟶ b}
    {ζ : K.map (MZ.tensorHom T g) ⟶ K.map (MZ.tensorHom (𝟙 MZ.tensorUnit.unit) g)}
    (hζ : Transported K r (𝟙 (K.map g)) ζ) :
    Function.Bijective fun θ : f ⟶ MZ.tensorHom T g => K.map₂ θ ≫ ζ := by
  have := hD.isLinear.toLocallyLinear
  have hc := exists_cover_of_simple hD.isFiniteSemisimpleTwoCategory hR'
  obtain ⟨N, _, hN, hN'⟩ := exists_subgroup_of_components hD hR p hp
  have := Fintype.ofFinite (Γ ⧸ N)
  obtain ⟨t, ι, π, h₀, h₀', hs, hι⟩ := exists_permuted_unit hD hK hc p hp (QuotientGroup.mk' N)
    (fun x hx => QuotientGroup.eq.2 (hN x hx)) MZ.tensorUnit.unit
  choose ι' hι' using fun i => exists_transported (ι i) (𝟙 (K.map g))
  choose π' hπ' using fun i => exists_transported (π i) (𝟙 (K.map g))
  have B := bijective_map₂_comp_of_permuted hD.isLinear hc h₁ p hp
    (QuotientGroup.mk'_surjective N) (fun h => hN' (QuotientGroup.eq.1 h)) hK h₀ h₀' hs hι
  have B' := bijective_map₂_comp_of_permuted hD.isLinear hc h₁ p hp
    (QuotientGroup.mk'_surjective N) (fun h => hN' (QuotientGroup.eq.1 h)) hK (ι := ι') (π := π')
    (fun i => ((hι' i).comp (hπ' i)).unique (by
      rw [h₀ i, Category.comp_id]
      exact Transported.id _ _))
    (fun i j h => ((hι' i).comp (hπ' j)).unique (by
      rw [h₀' i j h, Category.comp_id]
      exact Transported.sum_left (J := PEmpty.{1}) (s := ∅) (η := PEmpty.elim) (ζ := PEmpty.elim)
        hD.isLinear fun j => j.elim))
    ((Transported.sum_left hD.isLinear fun i => (hπ' i).comp (hι' i)).unique (by
      rw [hs, Category.comp_id]
      exact Transported.id _ _))
    (fun g' i => (hι' i).related (hι' _) (hι g' i) (.of_compatible (.id _) _)) f
  -- the given point is the first projection along an isomorphism
  obtain ⟨u, hu⟩ := (B T).2 r
  obtain ⟨u', hu'⟩ := (hr t).2 (π 1)
  let U : T ≅ t := ⟨u, u', (hr T).1 (by simp_all), (B t).1 (by simp_all)⟩
  let W : MZ.tensorHom T g ≅ MZ.tensorHom t g := MZ.tensorHomIso U (Iso.refl g)
  have hW : ζ = K.map₂ W.hom ≫ π' 1 := hζ.unique (by
    have h := (Transported.image (K := K) u (𝟙 g)).comp (hπ' 1)
    rw [K.map₂_id, Category.comp_id] at h
    exact (congrArg (Transported K · _ _) hu).mp h)
  have e : (fun θ : f ⟶ MZ.tensorHom T g => K.map₂ θ ≫ ζ) =
      (fun θ => K.map₂ θ ≫ π' 1) ∘ fun θ => θ ≫ W.hom := by
    ext θ
    simp [hW]
  rw [e]
  exact B'.comp W.homToEquiv.bijective

/-- **Unique presentations**: in the centre of a fusion 2-category with invertible simple objects
every 2-morphism between images has exactly one presentation by a point that represents the points
of the unit, and every presentation presents exactly one. -/
theorem existsUnique_presents {f g : a ⟶ b} : (∀ φ : K.map f ⟶ K.map g, ∃! θ, Presents K r θ φ) ∧
    ∀ θ : MZ.tensorHom (𝟙 MZ.tensorUnit.unit) f ⟶ MZ.tensorHom T g, ∃! φ, Presents K r θ φ := by
  obtain ⟨ζ, hζ⟩ := exists_transported (K := K) r (𝟙 (K.map g))
  have B := bijective_map₂_comp_transported hD hK hR hR' h₁ p hp hr hζ
    (f := MZ.tensorHom (𝟙 MZ.tensorUnit.unit) f)
  have hP {θ} {φ : K.map f ⟶ K.map g} : Presents K r θ φ ↔
      Transported K (𝟙 (K.map (𝟙 MZ.tensorUnit.unit))) φ (K.map₂ θ ≫ ζ) := by
    refine ⟨fun h => ?_, fun h => ⟨ζ, hζ, h⟩⟩
    obtain ⟨ζ', h, h'⟩ := h
    rwa [h.unique hζ] at h'
  simp only [hP]
  refine ⟨fun φ => ?_, fun θ => existsUnique_transported_id _⟩
  obtain ⟨ξ, hξ⟩ := exists_transported (K := K) (𝟙 (K.map (𝟙 MZ.tensorUnit.unit))) φ
  obtain ⟨θ, rfl⟩ := B.2 ξ
  exact ⟨θ, hξ, fun θ' h => B.1 (h.unique hξ)⟩

end FurtherProofs.EmergentFermions

end
