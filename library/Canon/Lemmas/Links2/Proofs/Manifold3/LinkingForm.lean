/-
The linking form of the proofs and the official linking pairing.
-/
import Canon.Bridge.Proofs.Manifold3.ClosedLinkingPairing

/-!
# The linking form and the linking pairing

The proofs define the linking form of an oriented 3-manifold on the torsion of the abelianised
fundamental group, by a tube round one knot and the multiple of its meridian that is homologous to a
multiple of the other curve.  Officially the linking pairing lives on the torsion of the first
homology, and its value is the intersection number of a curve with a surface that bounds a multiple
of the other.  For every closed connected oriented 3-manifold the two are the same, by the Hurewicz
isomorphism.

## Main statements

* `Published2.Links.LinkingForm.torsionEquiv`: the Hurewicz isomorphism of the torsion groups.
* `Published2.Links.LinkingForm.isLinkingForm_iff`: the two forms agree.
-/

open scoped Manifold ContDiff
open CategoryTheory AlgebraicTopology

noncomputable section

namespace Published2.Links.LinkingForm

/-- The Hurewicz isomorphism on the torsion subgroups: from the torsion of the abelianised
fundamental group to the torsion of the first singular homology. -/
def torsionEquiv {X : Type} [TopologicalSpace X] [PathConnectedSpace X] (x₀ : X) :
    Submodule.torsion ℤ (Canon.AbelianizedFundamentalGroup X x₀) ≃+
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) :=
  let Φ : Canon.AbelianizedFundamentalGroup X x₀ ≃+
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X) := Canon.abelianizedHomologyEquiv x₀
  have h (a : Canon.AbelianizedFundamentalGroup X x₀) :
      a ∈ Submodule.torsion ℤ (Canon.AbelianizedFundamentalGroup X x₀) ↔ IsOfFinAddOrder a := by
    rw [← Submodule.mem_toAddSubgroup, Submodule.torsion_int]
    rfl
  { toFun a := ⟨Φ a, Φ.toAddMonoidHom.isOfFinAddOrder ((h a).1 a.2)⟩
    invFun b := ⟨Φ.symm b, (h _).2 (Φ.symm.toAddMonoidHom.isOfFinAddOrder b.2)⟩
    left_inv a := Subtype.ext (Φ.symm_apply_apply _)
    right_inv b := Subtype.ext (Φ.apply_symm_apply _)
    map_add' a b := Subtype.ext (map_add Φ _ _) }

/-- The isomorphism of the torsion subgroups is the Hurewicz isomorphism on every element. -/
theorem coe_torsionEquiv {X : Type} [TopologicalSpace X] [PathConnectedSpace X] (x₀ : X)
    (a : Submodule.torsion ℤ (Canon.AbelianizedFundamentalGroup X x₀)) :
    (torsionEquiv x₀ a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) =
      Canon.abelianizedHomologyEquiv x₀ (a : Canon.AbelianizedFundamentalGroup X x₀) := rfl

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [PathConnectedSpace M]

/-- **The linking form is the linking pairing.**  On a closed connected oriented 3-manifold a
pairing `lk` of the torsion of the abelianised fundamental group is the linking form of the proofs
exactly when the corresponding pairing of the torsion of the first homology is the official linking
pairing. -/
theorem isLinkingForm_iff (o : Manifold.Orientation (𝓡 3) M) (x₀ : M)
    (lk : Submodule.torsion ℤ (Canon.AbelianizedFundamentalGroup M x₀) →+
      Submodule.torsion ℤ (Canon.AbelianizedFundamentalGroup M x₀) →+ AddCircle (1 : ℚ)) :
    Canon.IsLinkingForm o.toOther x₀ lk ↔ Manifold3.IsLinkingPairing o
      ((lk.comp (torsionEquiv x₀).symm.toAddMonoidHom).compl₂
        (torsionEquiv x₀).symm.toAddMonoidHom) := by
  let B : BordismB.ClosedOrientedManifold 3 := { carrier := M, orientation := o }
  have : PathConnectedSpace B.carrier := inferInstanceAs (PathConnectedSpace M)
  have : ConnectedSpace B.toOther.carrier := inferInstanceAs (ConnectedSpace M)
  have key : ∀ l, Canon.IsLinkingForm o.toOther x₀ l → Manifold3.IsLinkingPairing o
      ((l.comp (torsionEquiv x₀).symm.toAddMonoidHom).compl₂
        (torsionEquiv x₀).symm.toAddMonoidHom) := fun l hl =>
    Manifold3.isLinkingPairing_of_isLinkingValue fun a b => by
      have h := (Canon.isLinkingValue_iff (M := B) hl ((torsionEquiv x₀).symm a)
        ((torsionEquiv x₀).symm b) _).2 rfl
      have e := fun c => congrArg Subtype.val ((torsionEquiv x₀).apply_symm_apply c)
      simp only [coe_torsionEquiv] at e
      rwa [e, e] at h
  refine ⟨key lk, fun h => ?_⟩
  obtain ⟨L, N, hN, hMN⟩ := Canon.lickorish_wallace_proved B.toOther
  have hp : B.toOther.IsPresentedBy L := ⟨N, hN, hMN.symm⟩
  obtain ⟨-, -, -, ⟨l, hl⟩, -⟩ := hp.exists_linkingForm (x₀ : B.carrier)
  have hl' := key l hl
  suffices l = lk from this ▸ hl
  ext a b
  have e := (h (torsionEquiv x₀ a) (torsionEquiv x₀ b) _).1
    ((hl' (torsionEquiv x₀ a) (torsionEquiv x₀ b) _).2 rfl)
  simpa using e

end Published2.Links.LinkingForm
