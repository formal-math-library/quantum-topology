import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.AdicExt
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SourceMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.PowerDivision
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.TorsionMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.ValueSequences

/-!
# Maps from constant sheaves on closed substacks

Let the restriction from the charts of the next level be divisible by `ℓ` for a sheaf. Then this
holds also for its restrictions to closed substacks. So up to a kernel that `ℓ` kills, the maps from
the constant `ℓ`-adic sheaf on a closed substack to a constructible sheaf are maps from the constant
sheaf with values in the coefficients.

## Main results

* `WebsterWilliamson.IsOpenQuotient.exists_transition_eq_smul`: the divisibility.
* `WebsterWilliamson.embedsUpTo_mapsSheaf_closedPart`: the comparison of the constant sheaves.
-/

open CategoryTheory DerivedCategory Limits Opposite
open StatementNotions.WebsterWilliamson FurtherNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

section

variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] {J : GrothendieckTopology C}
  {R : Type} [CommRing R] {s : C ⥤ C} (t : 𝟭 C ⟶ s) [s.IsContinuous J J] [s.IsCocontinuous J J]
  {P : ObjectProperty C} {hP : ∀ ⦃X Y : C⦄, (X ⟶ Y) → P Y → P X} {M N : Sheaf J (ModuleCat.{0} R)}
  {π : M ⟶ N} {r : R} {β : (s.sheafPushforwardContinuous _ J J).obj M ⟶ M}

/-- If the transition map of a sheaf is divisible by `r`, then so is that of its quotient by the
sections that vanish off an open part. -/
theorem IsOpenQuotient.exists_transition_eq_smul (hπ : IsOpenQuotient hP π)
    (hβ : transition t M = r • β) : ∃ β', transition t N = r • β' := by
  let G := s.sheafPushforwardContinuous (ModuleCat.{0} R) J J
  have := hπ.epi
  have := (s.sheafAdjunctionCocontinuous (ModuleCat.{0} R) J J).leftAdjoint_preservesColimits
  have : Epi (G.map π) := inferInstance
  have h : kernel.ι (G.map π) ≫ β ≫ π = 0 := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun q ↦ ModuleCat.hom_ext
      (LinearMap.ext fun x ↦ ?_)))
    let y := (kernel.ι (G.map π)).hom.app q x
    have hy : π.hom.app (op (s.obj q.unop)) y = 0 :=
      ConcreteCategory.congr_hom (congr(($(kernel.condition (G.map π))).hom.app q)) x
    refine (hπ.app_eq_zero_iff (q := q.unop) (β.hom.app q y)).2 (J.superset_covering
      (fun q' f hf ↦ ?_) (s.cover_lift J J ((hπ.app_eq_zero_iff (q := s.obj q.unop) y).1 hy)))
    refine hf.imp (hP (t.app q')) fun hf ↦ ?_
    exact (ConcreteCategory.congr_hom (β.hom.naturality f.op) y).symm.trans
      ((congrArg (β.hom.app (op q')) hf).trans (map_zero _))
  refine ⟨Abelian.epiDesc (G.map π) (β ≫ π) h, (cancel_epi (G.map π)).1 ?_⟩
  have h₁ : G.map π ≫ transition t N = transition t M ≫ π := ObjectProperty.hom_ext _
    (NatTrans.ext (funext fun q ↦ (π.hom.naturality (t.app q.unop).op).symm))
  rw [Linear.comp_smul, Abelian.comp_epiDesc, h₁, hβ, Linear.smul_comp]

end

section

variable {k : Type} [Field k] [Fintype k] {T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {ℓ : ℕ} {D : Type 1} [Category.{0} D]

open Charts QuotientStack

/-- If the restriction from the charts of the next level is divisible by `ℓ` for a sheaf `M`, then
`ℓ` kills the maps from the tensor products of `M` with linear combinations of maps to the shifts of
constructible sheaves. -/
theorem smul_pulledRestriction_eq_zero {M V : WeilSheaf T F R}
    {β : ((nextLevel T F).sheafPushforwardContinuous _ _ _).obj M ⟶ M}
    (hβ : transition (toNextLevel T F) M = (ℓ : R) • β) (hV : IsConstructible ℓ V)
    (s : Chart T F ⥤ D) (X : D) (n : ℤ)
    (f : ((derivedFamily (pulledRestriction (etaleTopology T F) R s)).obj X).obj
      ((Plus.singleFunctor _ 0).obj M) ⟶ ((Plus.singleFunctor _ 0).obj V)⟦n⟧) :
    (ℓ : R) • f = 0 := by
  obtain ⟨β', hβ'⟩ := exists_transition_tensor_eq_smul (toNextLevel T F) hβ
    (s.op ⋙ yoneda.obj X ⋙ ModuleCat.free R)
  have : HasExt.{1} (WeilSystem T F R) := hasExt_of_enoughInjectives _
  have : (toSystem T F R).Linear R := ⟨fun _ _ ↦ rfl⟩
  exact smul_eq_zero_of_ext_obj ((pulledRestriction (etaleTopology T F) R s).obj X) (toSystem T F R)
    (smul_ext_eq_zero_of_delay (W := (toSystem T F R).obj V) (toDelaySystem_eq_smul hβ') hV) n f

variable {S : QuotientStack k} [IsDomain R] [CharZero R] (hℓ : ℓ ≠ 0) (u : Rˣ) (U : OpenPart T)
  (s : Chart T F ⥤ Chart S F) {V : WeilSheaf T F R} (hV : IsConstructible ℓ V) (j : ℤ)

include hℓ hV

/-- The maps from the constant `ℓ`-adic sheaf and from the constant sheaf with values in the
coefficients on a closed substack. -/
theorem embedsUpTo_mapsSheaf_closedPart :
    let D := (mapsSheaf (etaleTopology S F) R (derivedFamily
      (pulledRestriction (etaleTopology T F) R s))).obj (((Plus.singleFunctor _ 0).obj V)⟦j⟧)
    let κ := Charts.closedPart F R U false
    EmbedsUpTo (ℓ : R)
      (D.obj (op (κ.obj ((Plus.singleFunctor _ 0).obj
        (locallyConstantSheaf F (adicQuotients ℓ R) (scalarAut _ u) ∅)))))
      (D.obj (op (κ.obj ((Plus.singleFunctor _ 0).obj
        (locallyConstantSheaf F (constantValues R) (scalarAut _ u) ∅))))) := by
  intro D κ
  obtain ⟨_, h⟩ := exists_shortExact_powerSystem (F := F) hℓ u (∅ : Set (SemiInvariant T))
  obtain ⟨_, _⟩ := exact_cokernel_counit (extensionByZeroAdjunction F R U)
    (restrictionAdjunction F R U)
  let i (X : WeilSheaf T F R) :=
    (rightDerivedSingleIso (cokernel (extensionByZeroAdjunction F R U).counit)).app X
  obtain ⟨δ, hT⟩ := exists_distTriang_single
    (h.map_of_exact (cokernel (extensionByZeroAdjunction F R U).counit))
  obtain ⟨β, hβ⟩ := (isOpenQuotient_cokernel_π U _).exists_transition_eq_smul _
    (transition_powerSystem (S := T) (F := F) (ℓ : R) u ∅)
  refine (embedsUpTo_mapsSheaf (etaleTopology S F) hT
    ((shiftFunctorAdd' _ j (-1) (j - 1) (by ring)).symm.app _) fun X x ↦
      smul_pulledRestriction_eq_zero hβ hV s X _ x).of_iso (D.mapIso (i _).op.symm)
        (D.mapIso (i _).op)

end

end WebsterWilliamson
