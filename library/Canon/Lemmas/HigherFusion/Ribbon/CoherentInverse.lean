import Canon.Lemmas.CobordismLow.PairingHomotopy
import Canon.Lemmas.HigherCat.CoherentEvalEdge
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherFusion.Condensation.SourceInvariance
import Canon.Lemmas.FusionFieldTheory.Components.Basic

/-!
# Coherent transformations from zigzags

A zigzag `F ⟵ F' ⟶ T` of levelwise weak homotopy equivalences of diagrams of simplicial sets,
with `T` a diagram of Kan complexes, is realised by one homotopy coherent natural transformation
from `F` to `T` all of whose components are weak homotopy equivalences.

## Main results

* `HigherCat.coherentNat.exists_isWeakEquivalence_component`
* `HigherCat.coherentNat.exists_extension_component`
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe u

namespace HigherCat

namespace coherentNat

variable {D : Type} [SmallCategory D] {F F' G T : D ⥤ SSet.{u}}

/-- The component of the transformation of a natural transformation is its value. -/
theorem component_ofNatTrans (α : F ⟶ G) (d : D) :
    component (ofNatTrans α) d = α.app d := by
  ext c x
  exact congrArg (fun f : F.obj d ⟶ F.obj d => (α.app d).app c (f.app c x)) (F.map_id d)

/-- The components are the restrictions of the evaluation along the identity to the vertices. -/
theorem component_eq_evalAlong (φ : coherentNat F G _⦋0⦌) (d : D) :
    component φ d =
      lift (𝟙 _) (SSet.const φ) ≫ (β_ _ _).hom ≫ evalAlong d (𝟙 (F.obj d)) := by
  ext c x
  have : Subsingleton ((Δ[0] : SSet.{u}).obj c) :=
    ⟨fun s t => SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)⟩
  refine congrArg (fun a => (φ.1 0 (ComposableArrows.mk₀ d)).app c a)
    (Prod.ext ?_ (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)))
  exact (Equiv.apply_symm_apply SSet.yonedaEquiv x).symm

/-- Transformations in one path component have homotopic components. -/
theorem homotopyClass_component_eq {φ ψ : coherentNat F G _⦋0⦌}
    (h : SSet.π₀.mk φ = SSet.π₀.mk ψ) (d : D) :
    HomotopyClass.mk (component φ d) = HomotopyClass.mk (component ψ d) :=
  congrArg (SSet.π₀.lift (fun v => HomotopyClass.mk (component v d)) fun v w e => by
    rw [component_eq_evalAlong, component_eq_evalAlong]
    exact HomotopyClass.mk_comp_congr_left (CobordismLow.mk_lift_const_eq_of_edge e) _) h

/-- A coherent transformation with weak homotopy equivalences as components, into a diagram of
Kan complexes, extends up to homotopy along a levelwise weak homotopy equivalence of sources to
one with weak homotopy equivalences as components. -/
theorem exists_extension_component (a : F' ⟶ F) (u : coherentNat F' T _⦋0⦌)
    (ha : ∀ d, IsWeakEquivalence (a.app d)) (hu : ∀ d, IsWeakEquivalence (component u d))
    (hT : ∀ d, SSet.KanComplex (T.obj d)) :
    ∃ v : coherentNat F T _⦋0⦌, (∀ d, IsWeakEquivalence (component v d)) ∧
      SSet.π₀.mk ((precomp a T).app (op ⦋0⦌) v) = SSet.π₀.mk u := by
  obtain ⟨c, hc⟩ := (HigherFusion.coherentNat.isWeakEquivalence_precomp a ha hT).bijective_mapπ₀.2
    (SSet.π₀.mk u)
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  refine ⟨v, fun d => (ha d).of_comp_left ((hu d).of_homotopyClass_eq ?_), hc⟩
  have h := homotopyClass_component_eq hc.symm d
  rwa [FusionFieldTheory.component_precomp] at h

/-- A zigzag of levelwise weak homotopy equivalences into a diagram of Kan complexes gives a
coherent transformation with weak homotopy equivalences as components, whose restriction along
the left leg is in the path component of the right leg. -/
theorem exists_isWeakEquivalence_component (a : F' ⟶ F) (b : F' ⟶ T)
    (ha : ∀ d, IsWeakEquivalence (a.app d)) (hb : ∀ d, IsWeakEquivalence (b.app d))
    (hT : ∀ d, SSet.KanComplex (T.obj d)) :
    ∃ v : coherentNat F T _⦋0⦌, (∀ d, IsWeakEquivalence (component v d)) ∧
      SSet.π₀.mk ((precomp a T).app (op ⦋0⦌) v) = SSet.π₀.mk (ofNatTrans b) :=
  exists_extension_component a (ofNatTrans b) ha
    (fun d => by rw [component_ofNatTrans]; exact hb d) hT

end coherentNat

end HigherCat
