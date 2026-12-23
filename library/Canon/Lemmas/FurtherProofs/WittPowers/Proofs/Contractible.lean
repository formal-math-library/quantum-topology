import Canon.HigherCat.InvertibleObj
import Canon.Lemmas.FurtherProofs.CoherentPoint.BarResolution
import Canon.Lemmas.FurtherProofs.CoherentPoint.Iso
import Canon.Lemmas.FurtherProofs.CoherentPoint.Main
import Canon.Lemmas.FurtherProofs.GammaExt.FreeTuples
import Canon.Lemmas.FurtherProofs.WittPowers.Proofs.EntryHomology
import Canon.Lemmas.FurtherProofs.WittPowers.Proofs.Powers
import Canon.Lemmas.FurtherProofs.WittPowers.Proofs.TopLoops
import Canon.Lemmas.FurtherProofs.WittPowers.Proofs.Translation

/-!
# Coherent powers of an invertible object

Let `B` be a symmetric monoidal complete fourfold Segal space in which the loops at the unit have
homotopy in the top dimension only, and there they have roots. The powers of an invertible object
of `B`, and the tuples of such powers, are defined up to equivalence. They can be chosen coherently:
there are contractible spaces, one for every tuple of integers and functorial in it, which map
naturally to the components of the corresponding tuples of powers.

## Main results

* `FurtherProofs.WittPowers.exists_coherentPowers`
-/

open CategoryTheory HigherCat NUpleSimplicialSpace Simplicial Opposite Limits
open TensorCat (IsUnitObj)

noncomputable section

namespace FurtherProofs.WittPowers

/-- The component named by zero is that of the unit objects. -/
theorem app_zero_eq_of_isUnitObj {n : ℕ} {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (hB : IsSymmetricMonoidalComplete B) (θ : integerTuples ⟶ coreGamma B ⋙ SSet.π₀Functor)
    {u : (B.obj (1 : ℕ)).Obj} (hu : IsUnitObj B u) :
    θ.app (1 : ℕ) (fun _ => (0 : ℤ)) = (SSet.π₀.mk u : SSet.π₀ (B.obj (1 : ℕ)).core) := by
  obtain ⟨-, e, he⟩ := hu
  have hp : Subsingleton
      (SSet.π₀ (∏ᶜ fun _ : Fin 0 => (B.obj (1 : ℕ)).obj (op (zeroIndex n)))) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective b
    exact congrArg _ (SSet.yonedaEquiv.symm.injective (Pi.hom_ext _ _ fun β => β.elim0))
  have hs : Subsingleton (SSet.π₀ ((coreGamma B).obj (0 : ℕ))) :=
    (hB.1.2 0 (op (zeroIndex n))).bijective_mapπ₀.1.subsingleton
  have h := NatTrans.naturality_apply θ (SegalGamma.unitHom (1 : ℕ)) (Fin.elim0 : Fin 0 → ℤ)
  have h0 : integerTuples.map (SegalGamma.unitHom (1 : ℕ)) (Fin.elim0 : Fin 0 → ℤ) =
      fun _ => 0 := by
    funext j
    change gammaPush _ _ _ = _
    simp [gammaPush]
  rw [h0] at h
  refine (h.trans (congrArg (SSet.mapπ₀ ((coreGamma B).map (SegalGamma.unitHom (1 : ℕ))))
    (Subsingleton.elim (α := SSet.π₀ ((coreGamma B).obj (0 : ℕ))) _ (SSet.π₀.mk e)))).trans ?_
  exact (isEquivalentObj_iff_of_isCompleteNFoldSegal (hB.2 _) _ _).1 he

/-- **Coherent powers of an invertible object.** If the loops at the unit have homotopy in the top
dimension only, the components of the powers of an invertible object receive a natural map from
contractible spaces. -/
theorem exists_coherentPowers {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 4}
    (hB : IsSymmetricMonoidalComplete B) {w : (B.obj (1 : ℕ)).Obj} (hw : IsInvertibleObj B w)
    {u : (B.obj (1 : ℕ)).Obj} (hu : IsUnitObj B u) (h : HasOnlyTopLoops (B.obj (1 : ℕ)) u) :
    ∃ (θ : integerTuples ⟶ coreGamma B ⋙ SSet.π₀Functor) (Q : integerTuples.Elements ⥤ SSet.{0}),
      θ.app (1 : ℕ) (fun _ => (1 : ℤ)) = (SSet.π₀.mk w : SSet.π₀ (B.obj (1 : ℕ)).core) ∧
        (∀ e n, Fills (Q.obj e) n) ∧ Nonempty (Q ⟶ powersFamily θ) := by
  obtain ⟨θ, hθ⟩ := exists_tuples_of_isInvertibleObj hB hw
  have hK (m) : SSet.KanComplex ((coreGamma B).obj m) := (hB.2 m).2.1 _
  have hY (m : ℕ) : IsWeakEquivalence
      (Pi.lift fun β : Fin m => (coreGamma B).map (SegalGamma.segalMorphism m β)) :=
    hB.1.2 m _
  have hc : (powersFamily θ).obj (Tuples.one 0) = component (B.obj (1 : ℕ)).core u :=
    congrArg (fun c => ((componentsSubcomplex (B.obj (1 : ℕ)).core {c} :
      SSet.Subcomplex _) : SSet.{0})) (app_zero_eq_of_isUnitObj hB θ hu)
  have hfill (e) (m : ℕ) (hm : m ≠ 5) : Fills ((powersFamily θ).obj e) m :=
    fills_powersFamily hK hY θ (hc ▸ h.fills (hB.2 _) hm) e
  have hH : Tuples.IsAdditive (powersFamily θ ⋙ homology 4) :=
    bijective_homology_entry θ hK hY fun n hn e => hfill e n (by omega)
  refine ⟨θ, _, hθ, (CoherentPoint.exists_contractible _
    (fun e => kanComplex_componentsSubcomplex _) hfill ?_).choose_spec⟩
  have hd : Divisible ((homology 4).obj ((powersFamily θ).obj (Tuples.one 0))) :=
    hc ▸ h.divisible (hB.2 _)
  have := HasExt.standard (SegalGamma ⥤ AddCommGrpCat.{0})
  exact .of_iso (Tuples.isoZeros hH).symm (CoherentPoint.cohomologyVanishes_elements _ _ 4
    (GammaExt.subsingleton_ext_free _ (Tuples.bijective_zeros hH) fun N hN => hd N hN))

end FurtherProofs.WittPowers

end
