/-
Systems of pairs with surgery: the second map determines the first.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Pairs.System
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Systems of pairs with surgery

What a system of pairs of the bordisms between surfaces has besides its laws: balls, solid tori and
tubes join all bordisms to each other, and the pairs of these few pieces are known.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.PairSystem.SurgeryData`
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe w v u u₁

namespace FurtherTheorems.GeneralisedOrbifolds

namespace PairSystem

variable {k : Type v} [Field k] {B : Type u} [Category.{w} B] [MonoidalCategory B]

/-- The ball, the solid tori and the surgeries in a system of pairs of bordisms. -/
structure SurgeryData (𝒮 : PairSystem.{w, v, u, u₁} k B) where
  /-- The sphere. -/
  S : B
  /-- The sphere with the opposite orientation. -/
  S' : B
  pairing : ExactPairing S S'
  pairing' : ExactPairing S' S
  /-- The ball as a filling of the sphere. -/
  ball : 𝟙_ B ⟶ S
  /-- The ball as a bordism from the sphere. -/
  cap : S ⟶ 𝟙_ B
  /-- The torus. -/
  T : B
  /-- A solid torus. -/
  solid : T ⟶ 𝟙_ B
  /-- The solid torus that replaces it in a surgery. -/
  turned : T ⟶ 𝟙_ B
  /-- The common exterior of both in the three-sphere. -/
  exterior : 𝟙_ B ⟶ T
  exterior_solid : exterior ≫ solid = ball ≫ cap
  exterior_turned : exterior ≫ turned = ball ≫ cap
  /-- The connected bordisms. -/
  IsConnected : ∀ {M N : B}, (M ⟶ N) → Prop
  connected_ball : IsConnected ball
  connected_cap : IsConnected cap
  connected_id_sphere : IsConnected (𝟙 S)
  connected_solid : IsConnected solid
  connected_turned : IsConnected turned
  connected_exterior : IsConnected exterior
  connected_id_torus : IsConnected (𝟙 T)
  /-- The surfaces with a point. -/
  IsInhabited : B → Prop
  inhabited_sphere : IsInhabited S
  inhabited_or_iso : ∀ M : B, IsInhabited M ∨ Nonempty (M ≅ 𝟙_ B)
  exists_through_sphere : ∀ {M : B}, IsInhabited M →
    ∃ (f : M ⟶ S) (g : S ⟶ M), IsConnected (f ≫ g)
  /-- Connected bordisms are joined by surgeries. -/
  surgery : ∀ {M N : B} {f f' : M ⟶ N}, IsConnected f → IsConnected f' → ∀ Q : (M ⟶ N) → Prop,
    (∀ E : M ⟶ T ⊗ N, Q (E ≫ solid ▷ N ≫ (λ_ N).hom) → Q (E ≫ turned ▷ N ≫ (λ_ N).hom)) →
      Q f → Q f'
  /-- Every bordism is connected after tubes have been put in. -/
  tube : ∀ {M N : B}, IsInhabited M ∨ IsInhabited N → ∀ Q : (M ⟶ N) → Prop,
    (∀ f, IsConnected f → Q f) →
      (∀ E : (S ⊗ S') ⊗ M ⟶ N, Q ((λ_ M).inv ≫ pairing.coevaluation' ▷ M ≫ E) →
        Q ((λ_ M).inv ≫ (pairing.coevaluation' ≫ (cap ≫ ball) ▷ S') ▷ M ≫ E)) → ∀ f, Q f
  /-- The data over the empty surface. -/
  o : 𝒮.Ob (𝟙_ B)
  eq_o : ∀ c : 𝒮.Ob (𝟙_ B), c = o
  /-- A generator of the line of the empty surface in the first theory. -/
  one : 𝒮.fst o
  one_ne_zero : one ≠ 0
  exists_smul_one : ∀ x : 𝒮.fst o, ∃ c : k, x = c • one
  finrank_snd_o : Module.finrank k (𝒮.snd o) = 1
  /-- The second maps of the pairs of a connected bordism span. -/
  span : ∀ {M N : B} {f : M ⟶ N}, IsConnected f → ∀ (a : 𝒮.Ob M) (b : 𝒮.Ob N)
    (z : 𝒮.snd a ⟶ 𝒮.snd b), ∃ y, (y, z) ∈ 𝒮.hull f a b
  /-- So do those of two balls. -/
  span_caps : ∀ (c : 𝒮.Ob (S ⊗ S')) (z : 𝒮.snd c ⟶ 𝒮.snd o),
    ∃ y, (y, z) ∈ 𝒮.hull ((cap ≫ ball) ▷ S' ≫ pairing'.evaluation') c o
  /-- The sphere without strands. -/
  sphere : 𝒮.Ob S
  faithful_ball : ∀ c, 𝒮.tri c = 𝒮.tri sphere → 𝒮.IsFaithfulOn ball o c
  faithful_cap : ∀ c, 𝒮.tri c = 𝒮.tri sphere → 𝒮.IsFaithfulOn cap c o
  finrank_snd_sphere : Module.finrank k (𝒮.snd sphere) = 1
  finite_fst_sphere : Module.Finite k (𝒮.fst sphere)
  /-- A cylinder over it has a first map of rank one. -/
  exists_thin_sphere : ∃ e : 𝒮.fst sphere ⟶ 𝒮.fst sphere,
    (e, 𝟙 _) ∈ 𝒮.hull (𝟙 S) sphere sphere ∧ Module.finrank k (LinearMap.range e.hom) ≤ 1
  /-- The two maps of the three-sphere are equal. -/
  exists_threeSphere : ∃ c : k, c ≠ 0 ∧ (c • 𝟙 _, c • 𝟙 _) ∈ 𝒮.hull (ball ≫ cap) o o
  /-- The torus without strands. -/
  torus : 𝒮.Ob T
  exists_faithful_solid : ∃ τ : 𝒮.Tri T, ∀ c, 𝒮.tri c = τ → 𝒮.IsFaithfulOn solid c o
  exists_faithful_turned : ∃ τ : 𝒮.Tri T, ∀ c, 𝒮.tri c = τ → 𝒮.IsFaithfulOn turned c o
  finite_fst_torus : Module.Finite k (𝒮.fst torus)
  finrank_snd_torus : 0 < Module.finrank k (𝒮.snd torus)
  /-- A cylinder over it has a first map of no bigger rank than the second. -/
  exists_thin_torus : ∃ e : 𝒮.fst torus ⟶ 𝒮.fst torus, (e, 𝟙 _) ∈ 𝒮.hull (𝟙 T) torus torus ∧
    Module.finrank k (LinearMap.range e.hom) ≤ Module.finrank k (𝒮.snd torus)

end PairSystem

end FurtherTheorems.GeneralisedOrbifolds

end
