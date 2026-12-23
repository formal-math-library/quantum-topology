import Canon.Lemmas.CobordismLow.DimensionOne.ComponentInclusion
import Canon.Lemmas.HigherCat.HoCatSegalFunctor
import Canon.Lemmas.FurtherProofs.Hurewicz.Products
import Canon.Lemmas.FurtherProofs.WittPowers.Basic
import Canon.Lemmas.FurtherProofs.WittPowers.Family
import Canon.Lemmas.FurtherProofs.WittPowers.Proofs.Homology

/-!
# The fourth homology groups of the components named by tuples of integers

The component named by a tuple is weakly equivalent to the product of the components named by its
entries, so its fourth homology group is the product of theirs.

## Main results

* `FurtherProofs.WittPowers.bijective_homology_of_pi_lift`: a Kan complex weakly equivalent to a
  product.
* `FurtherProofs.WittPowers.bijective_homology_entry`: the components named by tuples.
-/

open CategoryTheory HigherCat Simplicial Opposite Limits CobordismLow.DualLink

namespace FurtherProofs.WittPowers

/-- A weak equivalence from a Kan complex to a product of Kan complexes in which boundaries of
dimension at most four extend gives the fourth homology group as a product. -/
theorem bijective_homology_of_pi_lift {K : SSet.{0}} [SSet.KanComplex K] {ι : Type}
    {L : ι → SSet.{0}} [∀ i, SSet.KanComplex (L i)] {φ : ∀ i, K ⟶ L i}
    (hφ : IsWeakEquivalence (Pi.lift φ)) (hL : ∀ i, ∀ n ≤ 4, Fills (L i) n) :
    Function.Bijective fun (x : (homology 4).obj K) (i : ι) => (homology 4).map (φ i) x := by
  have := kanComplex_pi L
  have := isIso_homology_map hφ 4
  have e : (fun (x : (homology 4).obj K) (i : ι) => (homology 4).map (φ i) x) =
      (fun (x : (homology 4).obj (∏ᶜ L)) (i : ι) => (homology 4).map (Pi.π L i) x) ∘
        (homology 4).map (Pi.lift φ) :=
    funext fun x ↦ funext fun i ↦ by
      rw [Function.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp, Pi.lift_π]
  rw [e]
  exact (CoherentPoint.bijective_homologyMap_pi L hL).comp
    (ConcreteCategory.bijective_of_isIso ((homology 4).map (Pi.lift φ)))

variable {Y : SegalGamma ⥤ SSet.{0}} (θ : integerTuples ⟶ Y ⋙ SSet.π₀Functor)

/-- The components named by tuples are included as components. -/
theorem isComponentInclusion_powersFamilyι (e : integerTuples.Elements) :
    IsComponentInclusion ((powersFamilyι θ).app e) where
  injective := (isComponentwiseMono_componentsSubcomplex _).1
  mem_range := (isComponentwiseMono_componentsSubcomplex _).2 _

/-- The component named by a tuple is weakly equivalent to the product of the components named by
its entries. -/
theorem isWeakEquivalence_pi_lift_entry (hK : ∀ m, SSet.KanComplex (Y.obj m))
    (hY : ∀ m : ℕ,
      IsWeakEquivalence (Pi.lift fun β : Fin m => Y.map (SegalGamma.segalMorphism m β)))
    (m : ℕ) (a : Fin m → ℤ) :
    IsWeakEquivalence (Pi.lift fun i : Fin m => (powersFamily θ).map (Tuples.proj a i)) := by
  have : SSet.KanComplex ((CategoryOfElements.π integerTuples ⋙ Y).obj (Tuples.mk a)) := hK _
  have (i : Fin m) : SSet.KanComplex
      ((CategoryOfElements.π integerTuples ⋙ Y).obj (Tuples.one (a i))) := hK _
  refine IsComponentInclusion.isWeakEquivalence_pi_lift (isComponentInclusion_powersFamilyι θ _)
    (fun i ↦ isComponentInclusion_powersFamilyι θ _)
    (fun i ↦ (powersFamilyι θ).naturality (Tuples.proj a i)) (fun w hw ↦ ?_) (hY m)
  refine ⟨⟨w, mem_componentsSubcomplex_zero.2 ((bijective_π₀_of_pi_lift _ (hY m)).1 ?_)⟩, rfl⟩
  funext i
  obtain ⟨⟨v, hv⟩, e⟩ := hw i
  have hθ := NatTrans.naturality_apply θ (SegalGamma.segalMorphism m i) a
  rw [map_segalMorphism] at hθ
  exact (SSet.mapπ₀_mk _ _).trans ((congrArg SSet.π₀.mk e.symm).trans
    ((Set.mem_singleton_iff.1 (mem_componentsSubcomplex_zero.1 hv)).trans hθ))

/-- The fourth homology group of the component named by a tuple is the product of those of the
components named by its entries. -/
theorem bijective_homology_entry (hK : ∀ m, SSet.KanComplex (Y.obj m))
    (hY : ∀ m : ℕ,
      IsWeakEquivalence (Pi.lift fun β : Fin m => Y.map (SegalGamma.segalMorphism m β)))
    (h : ∀ n ≤ 4, ∀ e, Fills ((powersFamily θ).obj e) n) (m : ℕ) (a : Fin m → ℤ) :
    Function.Bijective fun (x : (homology 4).obj ((powersFamily θ).obj (Tuples.mk a)))
        (i : Fin m) => (homology 4).map ((powersFamily θ).map (Tuples.proj a i)) x := by
  have (e : integerTuples.Elements) : SSet.KanComplex ((powersFamily θ).obj e) :=
    have := hK e.1
    kanComplex_componentsSubcomplex _
  exact bijective_homology_of_pi_lift (isWeakEquivalence_pi_lift_entry θ hK hY m a)
    fun i n hn ↦ h n hn _

end FurtherProofs.WittPowers
