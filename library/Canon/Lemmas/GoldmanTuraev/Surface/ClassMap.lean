/-
Conjugacy classes of a free group as free classes of loops of a planar surface.
-/
import Canon.GoldmanTuraev.Operations
import Canon.Lemmas.GoldmanTuraev.Surface.ClassConj
import Mathlib.Algebra.Group.Conj
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Classes of words as free classes of loops

A homomorphism to the fundamental group of a planar surface gives a map from conjugacy classes to
free classes of loops, a bijection when the homomorphism is one.  Pairs of classes go to tensors.

## Main definitions and results

* `GoldmanTuraev.classMap`, `GoldmanTuraev.classMap_bijective`.
* `GoldmanTuraev.classPairs`: a combination of pairs of classes as a tensor.
-/

open scoped TensorProduct

noncomputable section

set_option maxSynthPendingDepth 3

namespace GoldmanTuraev

variable {n : ℕ} {P : PlanarSurface n} {G : Type*} [Group G]

/-- The free classes of the images of conjugacy classes. -/
def classMap (f : G →* P.Pi) : ConjClasses G → Goldman.FreeLoopClass P.carrier :=
  Quotient.lift (fun a => P.classOf (f a)) fun a b h => by
    obtain ⟨c, rfl⟩ := isConj_iff.1 h
    rw [map_mul, map_mul, map_inv, classOf_conj]

theorem classMap_comp_map {H : Type*} [Group H] (f : G →* P.Pi) (g : H →* G) :
    classMap f ∘ ConjClasses.map g = classMap (f.comp g) :=
  funext fun x => by
    obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective x
    rfl

/-- A bijective homomorphism gives a bijection of classes. -/
theorem classMap_bijective {f : G →* P.Pi} (hf : Function.Bijective f)
    (hc : Function.Surjective P.classOf) : Function.Bijective (classMap f) := by
  refine ⟨fun x y h => ?_, fun z => ?_⟩
  · obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective x
    obtain ⟨b, rfl⟩ := ConjClasses.mk_surjective y
    obtain ⟨c, hb⟩ := exists_eq_conj_of_classOf_eq h
    obtain ⟨d, rfl⟩ := hf.2 c
    refine ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨d, hf.1 ?_⟩)
    rw [map_mul, map_mul, map_inv, ← hb]
  · obtain ⟨g, rfl⟩ := hc z
    obtain ⟨a, rfl⟩ := hf.2 g
    exact ⟨ConjClasses.mk a, rfl⟩

variable (K : Type*) [Field K] {ι : Type*}

/-- A combination of pairs, as the tensor of the loops at their images. -/
def classPairs (c : ι → Goldman.FreeLoopClass P.carrier) :
    (ι × ι →₀ K) →ₗ[K] LoopModule K P ⊗[K] LoopModule K P :=
  Finsupp.linearCombination K fun z => Finsupp.single (c z.1) 1 ⊗ₜ[K] Finsupp.single (c z.2) 1

theorem classPairs_mapDomain {κ : Type*} (c : ι → Goldman.FreeLoopClass P.carrier) (g : κ → ι)
    (u : κ × κ →₀ K) :
    classPairs K c (Finsupp.mapDomain (Prod.map g g) u) = classPairs K (c ∘ g) u := by
  rw [classPairs, Finsupp.linearCombination_mapDomain]
  rfl

end GoldmanTuraev

end
