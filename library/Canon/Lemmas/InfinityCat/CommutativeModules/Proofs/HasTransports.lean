import Canon.Lemmas.InfinityCat.CommutativeModules.AdmissibleExistence
import Canon.Lemmas.InfinityCat.CommutativeModules.CoCartesianProj
import Canon.Lemmas.InfinityCat.CommutativeModules.Proofs.Composition
import Canon.Lemmas.InfinityCat.CommutativeModules.Proofs.LiftTransport
import Canon.Lemmas.InfinityCat.CommutativeModules.PureExtension

/-!
# Transports of modules over commutative algebras

A symmetric monoidal infinity-category with geometric realisations preserved by the tensor
product has transports of modules: admissible extensions exist, are right Kan extensions, and
transports exist and compose (Lurie, *Higher algebra*, Theorem 3.4.4.3).

## Main results

* `InfinityCat.commutativeModules.hasTransports`
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

open LabelledSemiInert

/-- **Transports of modules exist and compose.** -/
theorem commutativeModules.hasTransports {C : SSet.{u}} {q : C ⟶ NFin.{u}} [IsSymmetricMonoidal q]
    (hq : IsCompatibleWithColimitsOfShape (NDelta.{u} 1) (𝟙 NFin.{u}) q) :
    commutativeModules.HasTransports q where
  isRightKanExtension _ _ hF := ⟨isRightKanExtension_isPure hF, isRightKanExtension_initialPart hF⟩
  exists_admissible _ _ hG := exists_isAdmissible hG
  exists_transport _ H hHq hH := exists_isTransport hq H hHq hH
  isTransport_comp _ _ hG := isTransport_comp hq hG

end InfinityCat
