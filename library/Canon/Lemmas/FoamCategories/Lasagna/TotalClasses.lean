/-
The maps on foam homology as maps of the homology of the whole complexes.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaKuenneth.Homology

/-!
# Maps on foam homology and the whole complexes

The homology `KhR` of a drawn diagram is a sum over bidegrees.  It is also the homology of the whole
complex, cycles modulo boundaries.  The map that a chain map induces on `KhR` is the map that it
induces there: the class of every cycle goes to the class of its image.

## Main result

* `FoamCat.GradedChainMap.homologyClasses_homologyMap`
-/

open GlFoam KhovanovStudies KhovanovStudies.LasagnaKuenneth
open scoped DirectSum

noncomputable section

namespace FoamCat.GradedChainMap

set_option maxSynthPendingDepth 3

attribute [local instance 2000] chainGroup chainMonoid chainModule

variable {N : ℕ} {D D' : DrawnDiagram} {d : ℤ} (k : Type) [CommRing k]
  (f : GradedChainMap N D D' d)

/-- A chain map on the chains of all degrees together. -/
def totalChainMap : TotalChain N k D →ₗ[k] TotalChain N k D' :=
  DirectSum.lmap fun i => f.specialMap k i

theorem totalDifferential_totalChainMap (x : TotalChain N k D) :
    totalDifferential N k D' (f.totalChainMap k x) =
      f.totalChainMap k (totalDifferential N k D x) := by
  refine LinearMap.congr_fun (f := totalDifferential N k D' ∘ₗ f.totalChainMap k)
    (g := f.totalChainMap k ∘ₗ totalDifferential N k D) (DirectSum.linearMap_ext k fun i =>
      LinearMap.ext fun x => ?_) x
  simp only [LinearMap.comp_apply, totalChainMap, DirectSum.lmap_lof, totalMap_lof]
  exact congrArg _ (f.specialMap_comm k i (i + 1) x)

/-- The map of the homology of the whole complexes, the cycles modulo the boundaries. -/
def totalClassesMap : KunnethPID.classes (totalDifferential N k D) →ₗ[k]
    KunnethPID.classes (totalDifferential N k D') :=
  Submodule.mapQ _ _ ((f.totalChainMap k).restrict fun z hz => LinearMap.mem_ker.2 <| by
    rw [totalDifferential_totalChainMap, LinearMap.mem_ker.1 hz, map_zero]) <| by
      rintro z ⟨y, hy⟩
      exact ⟨f.totalChainMap k y, (f.totalDifferential_totalChainMap k y).trans
        (congrArg (f.totalChainMap k) hy)⟩

/-- **The induced map on `KhR` is that of the whole complexes.** -/
theorem homologyClasses_homologyMap (x : KhR N k D) :
    homologyClasses N k D' (f.homologyMap k x) = f.totalClassesMap k (homologyClasses N k D x) := by
  refine LinearMap.congr_fun (f := homologyClasses N k D' ∘ₗ f.homologyMap k)
    (g := f.totalClassesMap k ∘ₗ homologyClasses N k D) (KhR.hom_ext fun i j y => ?_) x
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  refine (congrArg (homologyClasses N k D') (f.homologyMap_of i j _)).trans
    ((KhR.lift_of _ i (j + d) _).trans (Eq.trans ?_ (congrArg (f.totalClassesMap k)
      (KhR.lift_of _ i j _).symm)))
  exact congrArg Submodule.Quotient.mk (Subtype.ext
    (DirectSum.lmap_lof (fun i => f.specialMap k i) i c.1).symm)

end FoamCat.GradedChainMap
