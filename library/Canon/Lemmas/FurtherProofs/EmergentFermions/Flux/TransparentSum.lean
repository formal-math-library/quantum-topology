/-
Endomorphisms of the unit which become sums of central copies of the identity are transparent.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.FixedPoints.Invisible
import Canon.Lemmas.FurtherProofs.EmergentFermions.Flux.Transparent
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.CentralSum
import Canon.Lemmas.FurtherProofs.EmergentFermions.Recognition.LegSums

/-!
# Transparent sums of copies of the identity

A central homomorphism carries an endomorphism of the unit to a sum of copies of the image of the
identity.  If the inclusions of the summands are compatible with the half-braidings at the image of
an object, then the endomorphism is transparent at this object.

## Main results

* `FurtherProofs.EmergentFermions.transported_sum`: transports respect sums.
* `FurtherProofs.EmergentFermions.isTransparentAt_of_sum`: the transparent endomorphisms.
-/

universe w₀ w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {D : Type u₂} [Bicategory.{w₂, v₂} D] {MD : MonoidalBicategory D} {k : Type w₀} [Field k]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} {K : CentralHomomorphism Br MD}

/-- **Transports respect sums** in the first factor. -/
theorem transported_sum (hD : MD.IsLinear k) {J : Type*} (s : Finset J) {b d b' d' : Z}
    {f f' : b ⟶ d} {g g' : b' ⟶ d'} {η : J → (K.map f ⟶ K.map f')} {θ : K.map g ⟶ K.map g'}
    {ζ : J → (K.map (MZ.tensorHom f g) ⟶ K.map (MZ.tensorHom f' g'))}
    (h : ∀ j, Transported K (η j) θ (ζ j)) :
    Transported K (∑ j ∈ s, η j) θ (∑ j ∈ s, ζ j) := by
  have := hD.toLocallyLinear
  exact (congrArg (LegsComm _ _ · _) (tensorHom₂_sum hD s η θ)).mpr (legsComm_sum k s fun j _ => h j)

/-- **Transparent sums.**  An endomorphism `f` of the unit is transparent at `b` if its image is a
sum of copies of that of the identity whose inclusions are compatible with the half-braidings at the
image of `b`. -/
theorem isTransparentAt_of_sum (hD : MD.IsLinear k)
    (hK : ∀ {a b : Z} {f g : a ⟶ b}, Function.Injective fun η : f ⟶ g => K.map₂ η)
    {f : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit} {b : Z}
    (hb : Nonempty ((doubleBraiding Br.braiding).app (MZ.tensorUnit.unit, b) ≅ 𝟙 _))
    {J : Type} [Fintype J] (ι : J → (K.map (𝟙 MZ.tensorUnit.unit) ⟶ K.map f))
    (π : J → (K.map f ⟶ K.map (𝟙 MZ.tensorUnit.unit))) (hs : ∑ j, π j ≫ ι j = 𝟙 (K.map f))
    (h : ∀ j, rightMap₂ (ι j) (K.obj b) ▷ (K.halfBraiding _).app (K.obj b) ≫
        (K.cell f (K.obj b)).hom =
      (K.cell (𝟙 _) (K.obj b)).hom ≫
        (K.halfBraiding _).app (K.obj b) ◁ leftMap₂ (K.obj b) (ι j)) :
    IsTransparentAt Br f b := by
  obtain ⟨e⟩ := hb
  refine ⟨e, (collapse_hom_eq_id_iff _ e e).1 (hK ?_)⟩
  choose ζ hζ using fun j => exists_transported (K := K) (ι j) (𝟙 (K.map (𝟙 b)))
  choose ζ' hζ' using fun j => exists_transported (K := K) (π j) (𝟙 (K.map (𝟙 b)))
  have h1 : ∑ j, ζ' j ≫ ζ j = 𝟙 (K.map (MZ.tensorHom f (𝟙 b))) := by
    have h2 := transported_sum hD Finset.univ fun j => (hζ' j).comp (hζ j)
    rw [hs, Category.comp_id] at h2
    have h3 := Transported.image (K := K) (𝟙 f) (𝟙 (𝟙 b))
    rw [K.map₂_id, K.map₂_id] at h3
    exact (h2.unique h3).trans ((congrArg K.map₂ (MZ.tensor.map₂_id _)).trans (K.map₂_id _))
  have h0 : (collapse ((doubleBraiding Br.braiding).naturality (𝟙 MZ.tensorUnit.unit ×ₘ 𝟙 b))
      e e).hom = 𝟙 _ := (collapse_hom_eq_id_iff _ e e).2 (commutesWith_id e)
  have h2 (j : J) : ζ j ≫ K.map₂ (collapse ((doubleBraiding Br.braiding).naturality (f ×ₘ 𝟙 b))
      e e).hom = ζ j := by
    rw [map₂_collapse]
    refine (collapse_natural ((hζ j).legsComm_doubleBraiding (h j)) _ _).trans ?_
    rw [← map₂_collapse, h0, K.map₂_id]
    exact Category.id_comp _
  show K.map₂ _ = K.map₂ _
  rw [K.map₂_id]
  refine (Category.id_comp _).symm.trans ?_
  rw [← h1, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun j _ => by rw [Category.assoc, h2]

end FurtherProofs.EmergentFermions
