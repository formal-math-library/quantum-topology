import Canon.Lemmas.FoundationalLemmas.MonoidalTensorUnique
import Canon.Lemmas.InfinityCat.MeetFamiliesDelta
import Canon.Lemmas.InfinityCat.SymmetricMonoidalOf
import Canon.InfinityCat.UnitAndTensor

/-!
# The unit of a meet-semilattice is its greatest element

For a partial order with finite meets, taken with the meet as tensor product, the unit objects are
exactly the objects of the greatest element, a terminal object: every object has an edge to a unit
object and only the units receive one from it.

## Main results

* `FoundationalLemmas.MonoidalTensor.isMonoidalUnit_meetFam_iff`: over the simplex category.
* `FoundationalLemmas.MonoidalTensor.isUnitObject_meetFam_iff`: over the pointed finite sets.
-/

universe w

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace FoundationalLemmas.MonoidalTensor

variable {L : Type w} [SemilatticeInf L] [OrderTop L]

/-- In the monoidal infinity-category of a lattice with the meet, the unit objects are the
objects of the greatest element. -/
theorem isMonoidalUnit_meetFam_iff {V : SSet.{w}} {t : V ⟶ nerve (MeetFam L)}
    {p : V ⟶ NDelta.{w} 1} (sq : IsPullback t p (MeetFam.proj L) (NDelta.cut.{w} 1))
    (x : (deltaUnderlying 1 p : SSet.{w}) _⦋0⦌) :
    IsMonoidalUnit p x ↔
      nerveEquiv ((MeetFam.deltaIso sq (NDelta.cut_corolla 1)).hom.app _ x) = (⊤ : L) := by
  have hp := isDeltaMonoidal_of_isPullback_cut sq (MeetFam.isSymmetricMonoidal_proj L)
  obtain ⟨T, hT⟩ := hp.exists_isMonoidalProduct
  have key : ∀ x, IsMonoidalUnit p x →
      nerveEquiv ((MeetFam.deltaIso sq (NDelta.cut_corolla 1)).hom.app _ x) = (⊤ : L) := by
    intro x hx
    let e := MeetFam.deltaIso sq (NDelta.cut_corolla 1)
    let z := e.inv.app (op ⦋0⦌) (nerveEquiv.symm (⊤ : L))
    have hz : nerveEquiv (e.hom.app (op ⦋0⦌) z) = (⊤ : L) :=
      (congrArg nerveEquiv (congrArg (fun φ : nerve L ⟶ nerve L => φ.app (op ⦋0⦌)
        (nerveEquiv.symm (⊤ : L))) e.inv_hom_id)).trans (Equiv.apply_symm_apply _ _)
    have h := congrArg (fun f => f.app (op ⦋0⦌) z)
      (MeetFam.eq_of_areNaturallyEquivalent_deltaUnderlying sq (NDelta.cut_corolla 1)
        (areNaturallyEquivalent_unit_left hT hx))
    have hxz : (lift (SSet.const x) (𝟙 (deltaUnderlying 1 p : SSet.{w}))).app (op ⦋0⦌) z =
        (x, z) := by
      refine Prod.ext ?_ rfl
      change (deltaUnderlying 1 p : SSet.{w}).map ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0).op x = x
      rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]
      rfl
    have h' : T.app (op ⦋0⦌) (x, z) = z := hxz ▸ h
    have hm : nerveEquiv (e.hom.app (op ⦋0⦌) (T.app (op ⦋0⦌) (x, z))) =
        nerveEquiv (e.hom.app (op ⦋0⦌) x) ⊓ nerveEquiv (e.hom.app (op ⦋0⦌) z) :=
      MeetFam.nerveEquiv_deltaIso_app_of_isMonoidalProduct sq NDelta.cutsTwo_cut hT (x, z)
    rw [h', hz, inf_top_eq] at hm
    exact hm.symm
  refine ⟨key x, fun hx => ?_⟩
  obtain ⟨F, -, -, -, G, -, -⟩ := hp.segal fun _ => ⦋0⦌
  let y := yonedaEquiv ((Limits.Pi.lift fun c : DeltaN.Cell (fun _ : Fin 1 => ⦋0⦌) =>
    (show Fin 0 from c 0).elim0 : Δ[0] ⟶ ∏ᶜ fun _ : DeltaN.Cell (fun _ : Fin 1 => ⦋0⦌) =>
      (fibre p (NDelta.corolla 1) : SSet.{w})) ≫ G)
  obtain ⟨U, hU⟩ := hp.isCoCartesianFibration.exists_isAssociatedFunctor
    (NDelta.edgeOf.{w} (SimplexCategory.σ (0 : Fin 1)))
  have hunit : IsMonoidalUnit p (U.app _ y) :=
    ⟨hp, U, _, Edge.id _, hU, isInvertibleEdge_id _⟩
  suffices h : x = U.app _ y from h ▸ hunit
  refine ((Iso.app (MeetFam.deltaIso sq (NDelta.cut_corolla 1)) (op ⦋0⦌)).toEquiv.injective
    (nerveEquiv.injective ?_))
  exact hx.trans (key _ hunit).symm

/-- In the symmetric monoidal infinity-category of a lattice with the meet, the unit objects are
the objects of the greatest element. -/
theorem isUnitObject_meetFam_iff (x : (underlying (MeetFam.proj L) : SSet.{w}) _⦋0⦌) :
    (SymmetricMonoidalInfinityCategory.of (MeetFam.proj L)).IsUnitObject x ↔
      MeetFam.val x = (⊤ : L) := by
  have key : ∀ z : (fibre (MeetFam.proj L) (NFin.pt 0) : SSet.{w}) _⦋0⦌,
      MeetFam.val ((MeetFam.pushMap (FinPtd.fold.{w} 0)).app _ z) = (⊤ : L) := fun z => by
    rw [MeetFam.val_eq_family, MeetFam.family_pushMap_app, MeetFam.push_fold]
    exact le_antisymm le_top (Finset.le_inf fun i => i.elim0)
  constructor
  · rintro ⟨F, z, hF, rfl⟩
    obtain rfl := MeetFam.eq_pushMap_of_isAssociatedFunctor (FinPtd.fold.{w} 0) hF
    exact key z
  · intro hx
    let z := (MeetFam.fibreIso (L := L) 0).hom.app (op ⦋0⦌)
      (nerveEquiv.symm ⟨fun a : Fin 0 => a.elim0⟩)
    refine ⟨_, z, MeetFam.isAssociatedFunctor_pushMap (FinPtd.fold.{w} 0), ?_⟩
    exact (Iso.app (MeetFam.underlyingIso (L := L)) (op ⦋0⦌)).toEquiv.injective
      (nerveEquiv.injective ((key z).trans hx.symm))

end FoundationalLemmas.MonoidalTensor
