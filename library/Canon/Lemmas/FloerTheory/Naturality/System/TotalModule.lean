/-
The sums over all Spin^c structures: maps of diffeomorphisms and the action of the mapping classes.
-/
import Canon.Lemmas.FloerTheory.Naturality.System.InducedMaps
import Canon.Lemmas.FloerAnalysis.Naturality.MappingClass
import Canon.Lemmas.FloerAnalysis.SpinClass.SphereVectorField
import Canon.Lemmas.FloerAnalysis.Naturality.SphereVertices

/-!
# The total Floer module

A based diffeomorphism carries each `Spin^c` structure to one and induces exactly one isomorphism
of their modules, so it induces an isomorphism of the sums over all structures, and the based
mapping class group acts on the sum.  On the three-sphere there is one structure, and the sum is
its module.

## Main results

* `FloerTheory.NaturalitySystem.isInducedMap_symm`: inverses.
* `FloerTheory.NaturalitySystem.isInducedFamily`: the induced maps form a family of actions.
* `FloerTheory.NaturalitySystem.exists_totalModule_equiv`: the isomorphism of the sums.
* `FloerTheory.NaturalitySystem.exists_action_totalModule`: the action of the mapping classes.
* `FloerTheory.NaturalitySystem.nonempty_totalModule_sphere_equiv`: the sum on the sphere.
-/

open scoped Manifold ContDiff Polynomial DirectSum
open HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.NaturalitySystem

variable {X X' : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {s' : X'.SpinClass}

/-- The inverse diffeomorphism induces the inverse map. -/
theorem isInducedMap_symm {d : BasedDiffeomorphism X X'}
    {F : floerModule f s ≃ₗ[(ZMod 2)[X]] floerModule f s'} (hF : IsInducedMap d F) :
    IsInducedMap d.inv F.symm := by
  have hG := isInducedMap_pushModule (f := f) hF.1.inv
  have h := isInducedMap_trans hF hG
  have e := (existsUnique_isInducedMap h.1).unique h
    (isInducedMap_of_forall_eq_self (fun p => d.inv_apply_apply p) f s)
  suffices F.symm = pushModule hF.1.inv from this ▸ hG
  refine LinearEquiv.ext fun y => ?_
  conv_rhs => rw [← F.apply_symm_apply y]
  exact (LinearEquiv.congr_fun e (F.symm y)).symm

variable (X f) in
/-- The induced maps of a based manifold are unique, exist, compose and do not see isotopies. -/
theorem isInducedFamily :
    IsInducedFamily (X := X) (M := fun s => floerModule f s)
      (fun d _ _ F => IsInducedMap d F) where
  existsUnique _ _ _ hs := existsUnique_isInducedMap hs
  pushesForward hF := hF.1
  comp hF hG := isInducedMap_trans hF hG
  congr hdd _ _ _ hF := isInducedMap_of_areIsotopic hdd hF

open scoped Classical in
/-- **A based diffeomorphism induces an isomorphism of the sums over all structures**, which is on
each summand the induced map to the summand of the image. -/
theorem exists_totalModule_equiv (d : BasedDiffeomorphism X X') (f : Flavour) :
    ∃ e : totalModule X f ≃ₗ[(ZMod 2)[X]] totalModule X' f,
      ∀ (s : X.SpinClass) (s' : X'.SpinClass)
        (F : floerModule f s ≃ₗ[(ZMod 2)[X]] floerModule f s'), IsInducedMap d F → ∀ x,
          e (DirectSum.of (fun s => floerModule f s) s x) =
            DirectSum.of (fun s => floerModule f s) s' (F x) := by
  choose t ht using fun s => (d.existsUnique_pushesForward s).exists
  choose t' ht' using fun s => (d.inv.existsUnique_pushesForward s).exists
  let T : totalModule X f →ₗ[(ZMod 2)[X]] totalModule X' f :=
    DirectSum.toModule _ _ _ fun s =>
      (DirectSum.lof (ZMod 2)[X] _ (fun s => floerModule f s) (t s)).comp
        (pushModule (ht s)).toLinearMap
  let T' : totalModule X' f →ₗ[(ZMod 2)[X]] totalModule X f :=
    DirectSum.toModule _ _ _ fun s =>
      (DirectSum.lof (ZMod 2)[X] _ (fun s => floerModule f s) (t' s)).comp
        (pushModule (ht' s)).toLinearMap
  have hT : ∀ {s s'} {F : floerModule f s ≃ₗ[(ZMod 2)[X]] floerModule f s'}, IsInducedMap d F →
      ∀ x, T (DirectSum.lof (ZMod 2)[X] _ (fun s => floerModule f s) s x) =
        DirectSum.lof (ZMod 2)[X] _ (fun s => floerModule f s) s' (F x) := fun {s s' F} hF x => by
    obtain rfl : s' = t s := hF.1.unique (ht s)
    rw [(existsUnique_isInducedMap hF.1).unique hF (isInducedMap_pushModule (ht s))]
    simp [T, DirectSum.toModule_lof]
  have hT' : ∀ {s s'} {F : floerModule f s ≃ₗ[(ZMod 2)[X]] floerModule f s'},
      IsInducedMap d.inv F → ∀ x, T' (DirectSum.lof (ZMod 2)[X] _ (fun s => floerModule f s) s x) =
        DirectSum.lof (ZMod 2)[X] _ (fun s => floerModule f s) s' (F x) := fun {s s' F} hF x => by
    obtain rfl : s' = t' s := hF.1.unique (ht' s)
    rw [(existsUnique_isInducedMap hF.1).unique hF (isInducedMap_pushModule (ht' s))]
    simp [T', DirectSum.toModule_lof]
  refine ⟨LinearEquiv.ofLinearMap T T' ?_ ?_, fun s s' F hF x => hT hF x⟩
  · refine DirectSum.linearMap_ext _ fun s => LinearMap.ext fun x => ?_
    have hG := isInducedMap_pushModule (f := f) (ht' s)
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    rw [hT' hG]
    have hG' := isInducedMap_symm hG
    rw [show d.inv.inv = d from BasedDiffeomorphism.ext fun _ => rfl] at hG'
    rw [hT hG', LinearEquiv.symm_apply_apply]
  · refine DirectSum.linearMap_ext _ fun s => LinearMap.ext fun x => ?_
    have hG := isInducedMap_pushModule (f := f) (ht s)
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    rw [hT hG, hT' (isInducedMap_symm hG), LinearEquiv.symm_apply_apply]

open scoped Classical in
/-- **The based mapping class group acts on the sum**, by the induced maps on the summands. -/
theorem exists_action_totalModule (X : BasedThreeManifold) (f : Flavour) :
    ∃ A : Surface.Mod X.orientation {X.basepoint} →*
        (totalModule X f ≃ₗ[(ZMod 2)[X]] totalModule X f),
      ∀ (g : Surface.diffeoGroup X.orientation {X.basepoint}) (d : BasedDiffeomorphism X X),
        (∀ p, d p = g.1 p) → ∀ (s s' : X.SpinClass)
          (F : floerModule f s ≃ₗ[(ZMod 2)[X]] floerModule f s'), IsInducedMap d F → ∀ x,
          A (QuotientGroup.mk g) (DirectSum.of (fun s => floerModule f s) s x) =
            DirectSum.of (fun s => floerModule f s) s' (F x) :=
  (isInducedFamily X f).exists_action

open scoped Classical in
/-- **On the three-sphere the sum is the module of its one structure.** -/
theorem nonempty_totalModule_sphere_equiv (f : Flavour) :
    Nonempty (totalModule StabilisationExample.baseSphere f ≃ₗ[(ZMod 2)[X]]
      (floerModule f SphereVertices.frameClass :
        Submodule (ZMod 2)[X] (∀ n : FloerVertex StabilisationExample.baseSphere f
          SphereVertices.frameClass, n.floerGroup))) := by
  have hsub : Subsingleton StabilisationExample.baseSphere.SpinClass :=
    SphereVectorField.subsingleton_vectorFieldClass
  let _ : Unique StabilisationExample.baseSphere.SpinClass :=
    { default := SphereVertices.frameClass, uniq := fun _ => Subsingleton.elim _ _ }
  refine ⟨LinearEquiv.ofLinearMap
    (DirectSum.component (ZMod 2)[X] _ (fun s => floerModule f s) SphereVertices.frameClass)
    (DirectSum.lof (ZMod 2)[X] _ (fun s => floerModule f s) SphereVertices.frameClass) ?_ ?_⟩
  · refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    exact DirectSum.component.lof_self (ZMod 2)[X] _ _
  · refine LinearMap.ext fun x => DirectSum.ext_component (ZMod 2)[X] fun t => ?_
    obtain rfl := Subsingleton.elim t SphereVertices.frameClass
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    exact DirectSum.component.lof_self (ZMod 2)[X] _ _

end FloerTheory.NaturalitySystem

end
