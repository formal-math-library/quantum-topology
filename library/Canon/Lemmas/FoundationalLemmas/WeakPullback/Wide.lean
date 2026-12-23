import Canon.AlgebraicTopology.Quasicategory.Comma.WeakHomotopyPullback
import Canon.Lemmas.Export.Higher.TwoPointFunctorComplex
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.PrLLimits.ArrowEnds
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan
import Canon.Lemmas.Quasicategory.ChainColimit
import Canon.Lemmas.SSet.MappingSpaceVertex

/-!
# A weak homotopy pullback in the wide sense that is not a pullback

Over the point, the coherent isomorphism is a weak homotopy pullback of two points in the sense
with a surjection on objects: composition with its map to the point is an equivalence on the
homotopy category of maps out of every simplicial set.

## Main results

* `FoundationalLemmas.WeakPullback.isWideWeakHomotopyPullback_coherentIso`.
-/

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Simplicial Opposite SSet

namespace FoundationalLemmas.WeakPullback

/-- Composition with the map from the coherent isomorphism to the point is an equivalence of
homotopy categories of maps out of every simplicial set. -/
theorem isEquivalence_hoEHomMap_coherentIso (A : SSet.{0}) :
    (hoEHomMap A (stdSimplex.isTerminalObj₀.from SSet.coherentIso.{0})).IsEquivalence := by
  have hp : trivialFibrations (stdSimplex.isTerminalObj₀.from SSet.coherentIso.{0}) := by
    intro X Y i hi
    constructor
    intro f g sq
    have := Export.rlp_monomorphisms_coherentIso_toPoint i hi
    have sq' : CommSq f i (toUnit SSet.coherentIso.{0}) (toUnit Y) := ⟨toUnit_unique _ _⟩
    exact ⟨⟨⟨sq'.lift, sq'.fac_left, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩⟩
  have h := trivialFibrations_ihom_map hp A
  have := SSet.ChainColimit.quasicategory_stdSimplex.{0} 0
  exact InfinityCat.isEquivalence_hoFunctor_map
    (InfinityCat.isEquivalence_of_trivialFibration ((ihom A).map _)
      fun n => h _ (MorphismProperty.monomorphisms.infer_property _))

/-- The coherent isomorphism over the point is a weak homotopy pullback of two points in the wide
sense. -/
theorem isWideWeakHomotopyPullback_coherentIso :
    IsWideWeakHomotopyPullback (𝟙 (Δ[0] : SSet.{0})) (𝟙 Δ[0])
      (stdSimplex.isTerminalObj₀.from SSet.coherentIso.{0})
      (stdSimplex.isTerminalObj₀.from SSet.coherentIso.{0}) := by
  have := SSet.ChainColimit.quasicategory_stdSimplex.{0} 0
  refine ⟨inferInstance, InfinityCat.isIsofibration_isoMap _, inferInstance, rfl,
    fun A x y _ => ?_, fun A z z' u v h => ?_, fun A z z' w hu _ => ?_⟩
  · have hsub : ∀ a b : hoFunctor.obj (sHom A (Δ[0] : SSet.{0})), a = b := fun a b => by
      obtain ⟨φ, rfl⟩ := ((hoFunctor.obj.equiv _).symm.surjective.comp
        (homEquiv' A (Δ[0] : SSet.{0})).surjective) a
      obtain ⟨ψ, rfl⟩ := ((hoFunctor.obj.equiv _).symm.surjective.comp
        (homEquiv' A (Δ[0] : SSet.{0})).surjective) b
      exact congrArg _ (stdSimplex.isTerminalObj₀.hom_ext φ ψ)
    exact ⟨(hoFunctor.obj.equiv _).symm (homEquiv' A _ (const coherentIso.x₀)),
      hsub _ _, hsub _ _⟩
  · have := isEquivalence_hoEHomMap_coherentIso A
    refine ⟨(hoEHomMap A _).preimage u, Functor.map_preimage _ u, ?_⟩
    rw [Functor.map_preimage]
    have hid : hoEHomMap A (𝟙 (Δ[0] : SSet.{0})) = 𝟭 _ := by
      simp only [hoEHomMap, eHomWhiskerLeft_id, CategoryTheory.Functor.map_id,
        Cat.Hom.id_toFunctor]
    rw [hid] at h
    exact (Arrow.mk_inj _ _).1 h
  · have := isEquivalence_hoEHomMap_coherentIso A
    exact isIso_of_reflects_iso w
      (hoEHomMap A (stdSimplex.isTerminalObj₀.from SSet.coherentIso.{0}))

end FoundationalLemmas.WeakPullback
