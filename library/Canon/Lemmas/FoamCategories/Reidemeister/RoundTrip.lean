/-
There and back by maps of a move is the identity on the side without crossings.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.ReidemeisterUnique

/-!
# There and back is the identity

On the side of a move that has no crossing in the disc, a map made of pieces followed by one back is
diagonal on coloured resolutions.  So it is an integer, and if the powers of the value of a sphere
cancel it is the identity, not only up to homotopy.

* `FoamCat.compose_toFun_eq_id`: **there and back is the identity.**
* `FoamCat.sum_component_comp_eq_id`: the same for the components.
-/

open GlFoam FloerLinks FloerLinks.RootValue FloerLinks.Sweep

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N m : ℕ} {E E' : DrawnDiagram} {U : Set (ℝ × ℝ)} {p : ℤ} {F : GradedChainMap N E E' 0}
  {G : GradedChainMap N E' E 0} {tf tg : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)}

/-- **There and back is the identity**, not only up to homotopy. -/
theorem compose_toFun_eq_id (hN : 0 < N) (hA : AgreeOutside E E' U m) (hE : E.numCrossings = m)
    (hr : ∀ r, IsRankedInside U (E.resolution r)) (hF : IsLocalMapWith U m tf F)
    (hG : IsLocalMapWith U m tg G) (hp : TangleMaps.IsRootBalanced p F)
    (hq : TangleMaps.IsRootBalanced (-p) G) (i : ℤ) :
    (FoamKom.compose F G).toFun i = LinearMap.id := by
  have hD := hA.2.2.2.1
  obtain ⟨z, hz, hz'⟩ := exists_toFun_eq_zsmul (F := FoamKom.compose F G) hD
    (fun x y h => FurtherTheory.eq_of_componentEntries_compose_ne_zero hA hE hr hF hG h)
    (ClassCyclic.isClassCyclic_resolution E N) (ClassCyclic.hasConnectedClasses_resolution E N)
    (isStepConnected hD)
  have e := (hp.compose hA.2.2.2.2.1 hq).isRootNormal hD hD ⟨0, hN⟩
  rw [add_neg_cancel, TangleMaps.rootFactor_self hD, hz'] at e
  rw [hz, show z = 1 by exact_mod_cast e, one_smul]

/-- The same for the components. -/
theorem sum_component_comp_eq_id (hN : 0 < N) (hA : AgreeOutside E E' U m)
    (hE : E.numCrossings = m) (hr : ∀ r, IsRankedInside U (E.resolution r))
    (hF : IsLocalMapWith U m tf F) (hG : IsLocalMapWith U m tg G)
    (hp : TangleMaps.IsRootBalanced p F) (hq : TangleMaps.IsRootBalanced (-p) G) (r : E.State) :
    ∑ t, G.component t r ∘ₗ F.component r t = LinearMap.id := by
  classical
  have e := congrFun (congrFun (component_of_comp F G (FoamKom.compose F G) fun _ => rfl) r) r
  refine Eq.trans e.symm (LinearMap.ext fun x => ?_)
  rw [component_apply _ rfl rfl, compose_toFun_eq_id hN hA hE hr hF hG hp hq, LinearMap.id_apply,
    Pi.single_eq_same]
  rfl

end FoamCat
