import Canon.Lemmas.FurtherProofs.RelativeLoops.Proofs.Adjoints
import Canon.Lemmas.FurtherProofs.RelativeLoops.Proofs.Complete
import Canon.Lemmas.FurtherProofs.RelativeLoops.Proofs.Fibre
import Canon.Lemmas.FurtherProofs.RelativeLoops.Proofs.Integers
import Canon.Lemmas.FurtherProofs.RelativeLoops.Proofs.Marked
import Canon.Lemmas.FurtherProofs.RelativeLoops.Proofs.NCategory

/-!
# The relative loops of a map of objects

For a map `φ : Q ⟶ coreGamma D` out of a disjoint union of contractible spaces over the tuples of
integers, the arrows of `D` between the objects `φ q` form an `(n + 1)`-category, and the arrows
between two of these objects are a full part of it.
-/

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

namespace FurtherProofs.RelativeLoops

open HigherCat NUpleSimplicialSpace WittPowers

variable {n : ℕ} {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 2)}
  (hD : IsSymmetricMonoidalComplete D)
  {Q : SegalGamma ⥤ SSet.{0}} (kQ : ∀ m, SSet.KanComplex (Q.obj m))
  (μ : Q ⟶ integerTuples ⋙ discrete) (hμ : ∀ m, IsWeakEquivalence (μ.app m))
  (φ : Q ⟶ coreGamma D)

theorem bijective_integerTuples (m : ℕ) :
    Function.Bijective fun (a : integerTuples.obj m) (β : Fin m) =>
      integerTuples.map (SegalGamma.segalMorphism m β) a := by
  have e : ∀ (a : integerTuples.obj m) (β : Fin m),
      integerTuples.map (SegalGamma.segalMorphism m β) a = fun _ => a β := map_segalMorphism
  refine ⟨fun a b h => funext fun β => ?_, fun c => ⟨fun β => c β 0, funext fun β => ?_⟩⟩
  · have := congrFun h β
    simp only [e] at this
    exact congrFun this 0
  · refine (e _ β).trans (funext fun i => ?_)
    exact congrArg (c β) (Subsingleton.elim _ _)

include kQ hμ in
theorem isHomotopicallyDiscrete_pairs (m : SegalGamma) :
    IsHomotopicallyDiscrete ((Q ⊗ Q).obj m) := by
  have := kQ m
  exact isHomotopicallyDiscrete_tensor (isHomotopicallyDiscrete_of_mark _ (hμ m))
    (isHomotopicallyDiscrete_of_mark _ (hμ m))

include kQ in
theorem kanComplex_pairs (m : SegalGamma) : SSet.KanComplex ((Q ⊗ Q).obj m) := by
  have := kQ m
  exact kanComplex_tensor (Q.obj m) (Q.obj m)

include kQ hμ in
theorem isNCategory_relativeLoops (hN : IsNCategory (D.obj (1 : ℕ))) :
    IsNCategory ((relativeLoops φ).obj (1 : ℕ)) := by
  have := kanComplex_pairs kQ (1 : ℕ)
  exact isNCategory_arrowsOver (X := D.obj (1 : ℕ)) hN (isHomotopicallyDiscrete_pairs kQ μ hμ _) _ _

include hD kQ hμ in
/-- The arrows from `φ q` to `φ r` are a full part of the relative loops. -/
theorem isDwyerKanEquivalence_homSpaceMap_pairHom (m : SegalGamma) (q r : (Q.obj m) _⦋0⦌)
    {x y : (D.obj m).Obj} (hx : (φ.app m).app (op ⦋0⦌) q = x) (hy : (φ.app m).app (op ⦋0⦌) r = y)
    (f g : ((D.obj m).homSpace x y).Obj) :
    IsDwyerKanEquivalence (homSpaceMap (pairHom φ m q r hx hy) f g) := by
  have := kanComplex_pairs kQ m
  exact isDwyerKanEquivalence_homSpaceMap_fibreHom (X := D.obj m) (hD.2 m)
    (isHomotopicallyDiscrete_pairs kQ μ hμ m) _ _ _ _ _ f g

include hD kQ hμ in
/-- The loops at the unit are a full part of the relative loops. -/
theorem isDwyerKanEquivalence_homSpaceMap_ofLoop {e : (D.obj (0 : ℕ)).Obj}
    {q : (Q.obj (0 : ℕ)) _⦋0⦌} (hq : (φ.app (0 : ℕ)).app (op ⦋0⦌) q = e) (m : SegalGamma)
    (f g : ((loopGamma 1 D e).obj m).Obj) :
    IsDwyerKanEquivalence (homSpaceMap ((ofLoop φ hq).app m) f g) :=
  isDwyerKanEquivalence_homSpaceMap_pairHom hD kQ μ hμ φ m _ _ (app_unitHom_eq φ hq m)
    (app_unitHom_eq φ hq m) f g

end FurtherProofs.RelativeLoops
