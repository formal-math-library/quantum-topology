import Canon.CobordismProgram.UnitSourceArrows
import Canon.HigherFusion.GappedBoundary.Fus
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.CompleteObjects
import Canon.Lemmas.HigherCat.HoCatSegalSpace

/-!
# The regular module in `Fus`

* `hoPullbackFunctor_map_eq_id`: a map of levelwise homotopy fibre products induced by identities
  is the identity.
* `isEquivalentObj_arrows_of_π₀_mk_eq`: Arrows in one component are equivalent in the space of
  arrows.
* `mem_fusArrows_of_π₀_mk_eq`: a 1-morphism in the component of one of `Fus` is one of `Fus`.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open HigherFusion

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

open _root_.HigherCat HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)}

/-- A map of levelwise homotopy fibre products induced by identities is the identity. -/
theorem hoPullbackFunctor_map_eq_id {J : Type*} [Category J] {F G H : J ⥤ SSet.{u}} {f : F ⟶ H}
    {g : G ⟶ H} {a : F ⟶ F} {b : G ⟶ G} {c : H ⟶ H} (h₁ : f ≫ c = a ≫ f) (h₂ : g ≫ c = b ≫ g)
    (ha : a = 𝟙 F) (hb : b = 𝟙 G) (hc : c = 𝟙 H) :
    hoPullbackFunctor.map a b c h₁ h₂ = 𝟙 (hoPullbackFunctor f g) := by
  subst ha hb hc
  ext j : 2
  exact hoPullback.map_id _ _

end HigherFusion.Condensation

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops

open CategoryTheory Simplicial Opposite _root_.HigherCat HigherCat CobordismProgram

open HigherCat.NUpleSimplicialSpace MonoidalCategory

noncomputable section

namespace HigherFusion

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- Arrows in one component are equivalent in the space of arrows. -/
theorem isEquivalentObj_arrows_of_π₀_mk_eq {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hA : IsSymmetricMonoidalComplete A)
    {u v : ((A.obj (1 : ℕ)).obj (op (arrowIndex 2))) _⦋0⦌} (h : SSet.π₀.mk u = SSet.π₀.mk v) :
    IsEquivalentObj ((NUpleSimplicialSpace.curry (A.obj (1 : ℕ))).obj (op ⦋1⦌)) u v := by
  have : SSet.KanComplex ((A.obj (1 : ℕ)).obj (op (arrowIndex 2))) :=
    (hA.2 (1 : ℕ)).2.1 (arrowIndex 2)
  obtain ⟨E⟩ := nonempty_edge_of_π₀_mk_eq
    (K := (A.obj (1 : ℕ)).obj (op (arrowIndex 2))) h
  exact isEquivalentObj_of_nonempty_edge _ ⟨E⟩

end HigherFusion

end

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherFusion

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite _root_.HigherCat
  HigherCat

open HigherCat.NUpleSimplicialSpace TensorCat CobordismProgram

open FusionFieldTheory

noncomputable section

namespace HigherFusion

/-- The arrows of a complete fold Segal space form one. -/
theorem isCompleteNFoldSegal_firstArrows {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 1)}
    (h : IsCompleteNFoldSegal X) : IsCompleteNFoldSegal (X.curry.obj (op ⦋1⦌)) :=
  ⟨h.1.curry_obj _, fun _ => h.2.1 _, fun i => (h.2.2 i.succ).curry_obj _⟩

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A)

/-- A 1-morphism in the component of one of `Fus` is one of `Fus`. -/
theorem mem_fusArrows_of_π₀_mk_eq {f f' : ((A.obj (1 : ℕ)).curry _⦋1⦌).Obj}
    (hf : f' ∈ fusArrows P) (h : SSet.π₀.mk f' = SSet.π₀.mk f) : f ∈ fusArrows P := by
  obtain ⟨Φ, Ψ, M, hΦ, hΨ, hM, he⟩ := hf
  exact ⟨Φ, Ψ, M, hΦ, hΨ, hM, isEquivalentObj_trans_of_isCompleteNFoldSegal
    (isCompleteNFoldSegal_firstArrows P.complete) he
    (isEquivalentObj_arrows_of_π₀_mk_eq P.monoidal h)⟩

end HigherFusion

end

end FurtherTheory.FusionLoops
