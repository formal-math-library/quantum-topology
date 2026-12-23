import Canon.InfinityCat.CoCartesianUpToEquivalence
import Canon.InfinityCat.OperadFibration
import Canon.Lemmas.FoundationalLemmas.CoCartesianUpToEquivalence.Transfer
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.ConeExtension
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.InnerFactorisation
import Canon.Lemmas.InfinityCat.InnerFibrationInverse
import Canon.Lemmas.InfinityCat.Stable.CofiberFunctor

/-!
# CoCartesian fibrations up to equivalence: the choice of factorisation is harmless

An edge is `InfinityCat.IsCoCartesianEdgeOfFunctor` for a map to a quasicategory when it is a
coCartesian edge after some factorisation of the map as an equivalence followed by an inner
fibration.  Then it is one after every such factorisation: any two receive one map each from an
inner anodyne factorisation, and coCartesian edges are invariant under equivalences over the base.
So for an inner fibration the coCartesian morphisms of the map are its coCartesian edges, and an
isofibration is a coCartesian fibration with lifts up to equivalence only if it is a coCartesian
fibration, with lifts on the nose (Lurie, *Higher topos theory*, Proposition 2.4.1.3, Remark
2.4.1.12 and §2.4.2).

## Main results

* `FoundationalLemmas.isCoCartesianEdgeOfFunctor_iff_forall`: independence of the factorisation.
* `FoundationalLemmas.isCoCartesianEdgeOfFunctor_iff_isCoCartesianEdge`: the case of an inner
  fibration.
* `FoundationalLemmas.isCoCartesianFibration_of_upToEquivalence`: the case of an isofibration.
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat

namespace FoundationalLemmas

variable {C D : SSet.{u}} {π : C ⟶ D}

/-- An edge that is coCartesian after one factorisation of a map, as an equivalence followed by an
inner fibration, is so after every other. -/
theorem isCoCartesianEdge_of_factorisation [Quasicategory D] {f : C _⦋1⦌}
    (hf : IsCoCartesianEdgeOfFunctor π f) {C₂ : SSet.{u}} {j₂ : C ⟶ C₂} {p₂ : C₂ ⟶ D}
    (hj₂ : IsEquivalence j₂) (h₂ : j₂ ≫ p₂ = π) [InnerFibration p₂] :
    IsCoCartesianEdge p₂ (j₂.app _ f) := by
  obtain ⟨C₁, j₁, p₁, hj₁, h₁, hp₁, hc⟩ := hf
  have := hj₁.1
  let φ := MorphismProperty.factorizationData innerHornInclusions.{u}.rlp.llp
    innerHornInclusions.{u}.rlp π
  have hq : InnerFibration φ.p := ⟨φ.hp⟩
  have : Quasicategory φ.Z := quasicategory_of_innerFibration φ.p
  have hi : IsEquivalence φ.i := isEquivalence_of_innerAnodyne φ.hi
  have key : ∀ {C' : SSet.{u}} {j : C ⟶ C'} {p : C' ⟶ D}, IsEquivalence j → j ≫ p = π →
      InnerFibration p →
        (IsCoCartesianEdge p (j.app _ f) ↔ IsCoCartesianEdge φ.p (φ.i.app _ f)) := by
    intro C' j p hj hjp hp
    have := φ.hi p hp.mem
    have sq : CommSq j φ.i p φ.p := ⟨hjp.trans φ.fac.symm⟩
    have hk : IsEquivalence sq.lift := IsEquivalence.of_comp_left hi (by rw [sq.fac_left]; exact hj)
    have : InnerFibration (sq.lift ≫ p) := by rw [sq.fac_right]; exact hq
    have e : j.app _ f = sq.lift.app _ (φ.i.app _ f) :=
      (congrArg (fun t : C ⟶ C' => t.app _ f) sq.fac_left).symm
    rw [e, isCoCartesianEdge_app_iff hk, sq.fac_right]
  exact (key hj₂ h₂ inferInstance).2 ((key hj₁ h₁ hp₁).1 hc)

/-- **Independence of the factorisation**: an edge is coCartesian for a map of quasicategories
exactly when it is a coCartesian edge after every factorisation as an equivalence followed by an
inner fibration. -/
theorem isCoCartesianEdgeOfFunctor_iff_forall [Quasicategory C] [Quasicategory D] (f : C _⦋1⦌) :
    IsCoCartesianEdgeOfFunctor π f ↔ ∀ (C' : SSet.{u}) (j : C ⟶ C') (p : C' ⟶ D),
      IsEquivalence j → j ≫ p = π → InnerFibration p → IsCoCartesianEdge p (j.app _ f) := by
  refine ⟨fun hf C' j p hj hjp hp => isCoCartesianEdge_of_factorisation hf hj hjp, fun h => ?_⟩
  obtain ⟨C', j, p, -, hp, hj, -, hjp⟩ := exists_innerFibration_factorisation π
  exact ⟨C', j, p, hj, hjp, hp, h C' j p hj hjp hp⟩

/-- **For an inner fibration the coCartesian morphisms of the map are its coCartesian edges.** -/
theorem isCoCartesianEdgeOfFunctor_iff_isCoCartesianEdge [Quasicategory C] [Quasicategory D]
    [InnerFibration π] (f : C _⦋1⦌) :
    IsCoCartesianEdgeOfFunctor π f ↔ IsCoCartesianEdge π f :=
  ⟨fun hf => isCoCartesianEdge_of_factorisation hf (isEquivalence_identity C) (Category.id_comp π),
    fun h => ⟨C, 𝟙 C, π, isEquivalence_identity C, Category.id_comp π, inferInstance, h⟩⟩

/-- An isofibration that is a coCartesian fibration with lifts up to equivalence has coCartesian
lifts lying over the given morphisms. -/
theorem isCoCartesianFibration_of_upToEquivalence (hπ : InfinityCat.IsIsofibration π)
    (h : IsCoCartesianFibrationUpToEquivalence π) : IsCoCartesianFibration π := by
  obtain ⟨hC, hD, hπi, hlift⟩ := hπ
  refine ⟨hπi, fun x g hg => ?_⟩
  obtain ⟨y, f', e, hf', he, ⟨tri⟩⟩ := h.2.2 x (D.δ 0 g) (Edge.mk g hg rfl)
  obtain ⟨x', ē, hē, hπē⟩ := hlift y _ e (IsInvertibleEdge.nonempty_invStruct he)
  obtain ⟨s, hs₂, hs₀, hs⟩ := exists_triangle_over (q := π) f'.edge ē.edge
    (f'.tgt_eq.trans ē.src_eq.symm) tri.simplex tri.d₂ (tri.d₀.trans hπē.symm)
  refine ⟨C.δ 1 s, ?_, ?_, ?_⟩
  · rw [← f'.src_eq, ← hs₂]
    exact SSet.δ_comp_δ_self_apply (S := C) (i := (1 : Fin 2)) s
  · rw [δ_naturality_apply, hs, tri.d₁]
    rfl
  · refine IsCoCartesianEdge.long_of_triangle hπi s
      (hs₂.symm ▸ (isCoCartesianEdgeOfFunctor_iff_isCoCartesianEdge _).1 hf') (hs₀.symm ▸ ?_)
    obtain ⟨I⟩ := hē
    exact isCoCartesianEdge_of_invStruct π ⟨I.ofEq rfl⟩

end FoundationalLemmas
