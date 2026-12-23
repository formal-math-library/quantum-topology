/-
Gluing classes of first cohomology along retractions, and cocycles with a given restriction.
-/
import Canon.Lemmas.TopologicalTheories.CG.Seam.Cocycle

/-!
# Extending classes of first cohomology

Classes of first cohomology of two spaces to which the parts of an open cover retract glue, if the
retractions move on the common part to one map into a third space, where the classes agree.  A
cocycle whose class is the restriction of a class of a larger space is the restriction of a cocycle.

## Main results

* `FloerTheory.CobordismDegree.exists_map_eq_of_retractions`: the gluing.
* `FloerTheory.CobordismDegree.exists_singularCochainMap_eq`: the cocycle.
-/

open AlgebraicTopology Set Function SingularSimplex

noncomputable section

namespace FloerTheory.CobordismDegree

variable {A B P X G : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace P]
  [TopologicalSpace X] [AddCommGroup G]

/-- A cocycle whose class is the restriction of a class is the restriction of a cocycle. -/
theorem exists_singularCochainMap_eq {f : C(A, X)} (hf : Injective f)
    {φ : singularCocyclesB ℤ A G 1} {c : singularCohomologyB ℤ X G 1}
    (h : singularCohomologyB.map ℤ G 1 f c = Submodule.Quotient.mk φ) :
    ∃ Φ ∈ singularCocyclesB ℤ X G 1, singularCochainMap ℤ G 1 f Φ = φ := by
  obtain ⟨Φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
  obtain ⟨κ, hκ⟩ := exists_eq_add_sub_of_class_eq h.symm
  refine ⟨_, FarTopology.CG.add_increase_mem_singularCocycles Φ.2 (extend f κ fun _ => 0),
    funext fun e => ?_⟩
  refine Eq.trans ?_ (hκ e).symm
  show Φ.1 _ + (extend f κ _ (f _) - extend f κ _ (f _)) = _
  rw [hf.extend_apply, hf.extend_apply]
  rfl

/-- **Gluing along retractions.** -/
theorem exists_map_eq_of_retractions {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = univ) (r : C(U, A)) (s : C(V, B)) {p : C(↥(U ∩ V), P)} {pA : C(P, A)}
    {pB : C(P, B)} (hr : (r.comp (.inclusion inter_subset_left)).Homotopic (pA.comp p))
    (hs : (s.comp (.inclusion inter_subset_right)).Homotopic (pB.comp p))
    {a : singularCohomologyB ℤ A G 1} {b : singularCohomologyB ℤ B G 1}
    (h : singularCohomologyB.map ℤ G 1 pA a = singularCohomologyB.map ℤ G 1 pB b) :
    ∃ x : singularCohomologyB ℤ X G 1,
      singularCohomologyB.map ℤ G 1 ⟨Subtype.val, continuous_subtype_val⟩ x =
        singularCohomologyB.map ℤ G 1 r a := by
  obtain ⟨α, rfl⟩ := singularCohomologyB.exists_mk_eq a
  obtain ⟨β, rfl⟩ := singularCohomologyB.exists_mk_eq b
  obtain ⟨κ, hκ⟩ := exists_eq_add_sub_of_class_eq
    (φ := singularCocycleMap ℤ G 1 (r.comp (.inclusion inter_subset_left)) α)
    (φ' := singularCocycleMap ℤ G 1 (s.comp (.inclusion inter_subset_right)) β) (by
      rw [← singularCohomologyB.map_mk, ← singularCohomologyB.map_mk,
        singularCohomologyB.map_eq_of_homotopic ℤ G 1 hr,
        singularCohomologyB.map_eq_of_homotopic ℤ G 1 hs]
      exact congrArg (singularCohomologyB.map ℤ G 1 p) h)
  obtain ⟨α', hα', hαv⟩ := FarTopology.CG.exists_eq_on_open r α.2
  obtain ⟨β', hβ', hβv⟩ := FarTopology.CG.exists_eq_on_open s β.2
  set κ' : X → G := extend Subtype.val κ fun _ => 0
  set ν : singularCochain X G 1 := fun e => (0 : singularCochain X G 1) e +
    (κ' (toMap e (stdSimplex.vertex 1)) - κ' (toMap e (stdSimplex.vertex 0)))
  have hνc : singularCoboundary ℤ X G 1 ν = 0 := mem_singularCocycles_iff.1
    (FarTopology.CG.add_increase_mem_singularCocycles (zero_mem _) κ')
  have hag : IsVanishingOn (α' - (β' + ν)) (U ∩ V) := fun e he => by
    have hv : ∀ i, κ' (toMap e (stdSimplex.vertex i)) =
        κ (toMap (restrictSimplex e he) (stdSimplex.vertex i)) := fun i => by
      rw [← toMap_restrictSimplex e he]
      exact Subtype.val_injective.extend_apply _ _ _
    have hν : ν e = κ (toMap (restrictSimplex e he) (stdSimplex.vertex 1)) -
        κ (toMap (restrictSimplex e he) (stdSimplex.vertex 0)) :=
      (zero_add _).trans (congrArg₂ _ (hv 1) (hv 0))
    rw [Pi.sub_apply, Pi.add_apply, hν, hαv e fun t => (he t).1, hβv e fun t => (he t).2,
      sub_eq_zero]
    exact hκ (restrictSimplex e he)
  obtain ⟨ψ, hψ, hψU, -⟩ := exists_cocycle_of_isOpen_union hU hV hUV hα' (β := β' + ν)
    (by rwa [map_add, hνc, add_zero]) hag
  refine ⟨Submodule.Quotient.mk ⟨ψ, hψ⟩, ?_⟩
  rw [singularCohomologyB.map_mk, singularCohomologyB.map_mk]
  refine congrArg _ (Subtype.ext (funext fun e => ?_))
  have he : ∀ t, toMap (singularSimplexMap 1 ⟨Subtype.val, continuous_subtype_val⟩ e) t ∈ U :=
    fun t => by
      rw [toMap_singularSimplexMap]
      exact (toMap e t).2
  have hres : restrictSimplex _ he = e := ext_toMap fun t => Subtype.ext <| by
    rw [toMap_restrictSimplex, toMap_singularSimplexMap]
    rfl
  exact (sub_eq_zero.1 (hψU _ he)).trans ((hαv _ he).trans
    (congrArg (fun q => α.1 (singularSimplexMap 1 r q)) hres))

end FloerTheory.CobordismDegree
