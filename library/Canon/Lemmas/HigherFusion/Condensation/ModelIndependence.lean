import Canon.HigherFusion.Condensation.Completeness
import Canon.Lemmas.HigherFusion.Condensation.FreeComparison

/-!
# Splitting does not depend on the model of the walking condensation

Any free model `i` of the walking condensation is joined to the chosen one by levelwise weak
equivalences over the generators: the free replacement of `i` and the unit at the model.  They
restrict to the full subobjects on `X`, so into a space of Kan complexes every monad splits over
the one model exactly when every monad does over the other.

## Main results

* `HigherFusion.Condensation.forall_splitsIn_iff`.
* `HigherFusion.isCondensationComplete_succ_iff_models`.
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion

variable {n : ℕ}

namespace Condensation

/-- Along a levelwise weak equivalence of complete models over the generators, every monad splits
over the one model exactly when every monad does over the other. -/
theorem forall_splitsIn_iff_of_map {R R' C : NUpleSimplicialSpace.{u} n}
    {i : condensationPresentation.{u} n ⟶ R} {i' : condensationPresentation.{u} n ⟶ R'}
    (g : R ⟶ R') (hg : ∀ K, IsWeakEquivalence (g.app K)) (hi : i ≫ g = i')
    (kC : ∀ K, SSet.KanComplex (C.obj K)) :
    (∀ φ : (coherentNat (modelMonad i) C) _⦋0⦌, SplitsIn i φ) ↔
      ∀ φ : (coherentNat (modelMonad i') C) _⦋0⦌, SplitsIn i' φ := by
  subst hi
  let T := monadComponent (i ≫ g)
  have h : ∀ x : R.Obj, SSet.π₀.mk x ∈ monadComponent i → SSet.π₀.mk (objMap g x) ∈ T := by
    intro x hx
    refine ((SSet.mapπ₀_mk _ _).symm.trans
      ((congrArg (SSet.mapπ₀ (g.app (op (zeroIndex n)))) (Set.eq_of_mem_singleton hx)).trans
        (SSet.mapπ₀_mk _ _)))
  have h' : ∀ x : R.Obj, SSet.π₀.mk (objMap g x) ∈ T → SSet.π₀.mk x ∈ monadComponent i := by
    intro x hx
    refine (hg (op (zeroIndex n))).bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    exact Set.eq_of_mem_singleton hx
  let m : modelMonad i ⟶ modelMonad (i ≫ g) := fullSubMap g h
  have hR := coherentNat.isWeakEquivalence_precomp g hg kC
  have hM : IsWeakEquivalence (coherentNat.precomp m C) :=
    coherentNat.isWeakEquivalence_precomp m (isWeakEquivalence_fullSubMap g hg h h') kC
  have hc : modelMonadι i ≫ g = m ≫ modelMonadι (i ≫ g) :=
    (fullSubMap_comp_fullSubι g h).symm
  have hsq : ∀ c, SSet.mapπ₀ (coherentNat.precomp m C)
      (SSet.mapπ₀ (coherentNat.precomp (modelMonadι (i ≫ g)) C) c) =
        SSet.mapπ₀ (coherentNat.precomp (modelMonadι i) C)
          (SSet.mapπ₀ (coherentNat.precomp g C) c) := fun c => by
    rw [← SSet.mapπ₀_comp_apply, ← coherentNat.precomp_comp, ← hc, coherentNat.precomp_comp,
      SSet.mapπ₀_comp_apply]
  constructor
  · intro hs φ'
    obtain ⟨ψ, hψ⟩ := hs ((coherentNat.precomp m C).app (op ⦋0⦌) φ')
    obtain ⟨c, hψ'⟩ := hR.bijective_mapπ₀.2 (SSet.π₀.mk ψ)
    obtain ⟨ψ', rfl⟩ := c.mk_surjective
    refine ⟨ψ', hM.bijective_mapπ₀.1 ?_⟩
    refine (congrArg (SSet.mapπ₀ _) (SSet.mapπ₀_mk _ _).symm).trans ((hsq _).trans ?_)
    exact (congrArg (SSet.mapπ₀ _) hψ').trans
      ((SSet.mapπ₀_mk _ _).trans (hψ.trans (SSet.mapπ₀_mk _ _).symm))
  · intro hs φ
    obtain ⟨c, hφ⟩ := hM.bijective_mapπ₀.2 (SSet.π₀.mk φ)
    obtain ⟨φ', rfl⟩ := c.mk_surjective
    obtain ⟨ψ', hψ'⟩ := hs φ'
    refine ⟨(coherentNat.precomp g C).app (op ⦋0⦌) ψ', ?_⟩
    refine (SSet.mapπ₀_mk _ _).symm.trans
      ((congrArg (SSet.mapπ₀ _) (SSet.mapπ₀_mk _ _).symm).trans ((hsq _).symm.trans ?_))
    exact (congrArg (SSet.mapπ₀ _) ((SSet.mapπ₀_mk _ _).trans hψ')).trans hφ

/-- Every monad splits over a free model exactly when every monad splits over the chosen walking
condensation. -/
theorem forall_splitsIn_iff {R C : NUpleSimplicialSpace.{u} n}
    {i : condensationPresentation.{u} n ⟶ R} (hi : IsFreeOn i)
    (kC : ∀ K, SSet.KanComplex (C.obj K)) :
    (∀ φ : (coherentNat (modelMonad i) C) _⦋0⦌, SplitsIn i φ) ↔
      ∀ φ : (coherentNat (walkingCondensationMonad n) C) _⦋0⦌, Splits φ := by
  let η := freeReplacementUnit.{u} n
  have hη : ∀ K, IsWeakEquivalence ((η.app R).app K) :=
    isWeakEquivalence_app_of_precomp (η.app R) hi.1 (isFreeOn_freeReplacementUnit R).1
      (isFreeOn_freeReplacementUnit R).2
  have hnat : condensationShapeUnit n ≫ (freeReplacement n).map i = i ≫ η.app R :=
    (η.naturality i).symm
  have hFi : ∀ K, IsWeakEquivalence (((freeReplacement n).map i).app K) := by
    refine isWeakEquivalence_app_of_precomp _ (isFreeOn_condensationShapeUnit n).1
      (isFreeOn_freeReplacementUnit R).1 fun D hD => ?_
    have hsrc := (isFreeOn_condensationShapeUnit n).2 D hD
    have htgt := ((isFreeOn_freeReplacementUnit R).2 D hD).comp (hi.2 D hD)
    refine IsWeakEquivalence.of_comp_right hsrc ?_
    have e : coherentNat.precomp ((freeReplacement n).map i) D ≫
        coherentNat.precomp (condensationShapeUnit n) D =
          coherentNat.precomp (η.app R) D ≫ coherentNat.precomp i D :=
      (coherentNat.precomp_comp (condensationShapeUnit n) ((freeReplacement n).map i) D).symm.trans
        ((congrArg (fun t => coherentNat.precomp t D) hnat).trans
          (coherentNat.precomp_comp i (η.app R) D))
    exact e ▸ htgt
  exact (forall_splitsIn_iff_of_map (η.app R) hη rfl kC).trans
    (forall_splitsIn_iff_of_map ((freeReplacement n).map i) hFi hnat kC).symm

end Condensation

/-- An `(∞, n + 1)`-category is condensation complete exactly when its homs are and, over every
free model of the walking condensation, every monad splits. -/
theorem isCondensationComplete_succ_iff_models (C : NUpleSimplicialSpace.{u} (n + 1))
    (kC : ∀ K, SSet.KanComplex (C.obj K)) :
    IsCondensationComplete C ↔ IsLocallyCondensationComplete C ∧
      ∀ (R : NUpleSimplicialSpace.{u} (n + 1))
        (i : condensationPresentation.{u} (n + 1) ⟶ R),
        IsFreeOn i → ∀ φ : (coherentNat (modelMonad i) C) _⦋0⦌, SplitsIn i φ :=
  ⟨fun h => ⟨h.1, fun _ _ hi => (Condensation.forall_splitsIn_iff hi kC).2 h.2⟩,
    fun h => ⟨h.1, (Condensation.forall_splitsIn_iff (isFreeOn_condensationShapeUnit _) kC).1
      (h.2 _ _ (isFreeOn_condensationShapeUnit _))⟩⟩

end HigherFusion
