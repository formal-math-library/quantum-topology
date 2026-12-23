import Canon.Lemmas.Jacobi.Wheeling.LinkKernel
import Canon.Lemmas.Links3.Proofs.Jacobi.LinkRelations

/-!
# The spaces of mixed Jacobi diagrams

The proofs about finite type invariants have the spaces `Canon.FiniteType.MixedJacobiSpace` of the
mixed Jacobi diagrams on a skeleton with coloured legs, modulo AS, IHX, STU and the link relations.
They are the official spaces `Jacobi.MixedSpace`, diagram by diagram.

## Main definitions and results

* `Published3.Links.Jacobi.mixedEquiv`: the isomorphism.
* `Published3.Links.Jacobi.mixedEquiv_mkQ`: it is `Published3.Links.Jacobi.tangleEquiv` with the
  link relations imposed on both sides.
-/

noncomputable section

open Canon.FiniteType (Skeleton JacobiModule StarredSpace MixedJacobiSpace linkRelations)
open Jacobi (TangleDiagram TangleSpace SiteKind MixedSpace mixedKinds)

namespace Published3.Links.Jacobi

variable (R : Type*) [CommRing R] (X : Skeleton) (C : Type)

/-- The colours acquire link relations and the components of the skeleton stay as they are. -/
theorem mixedKinds_eq_or (s : Place X C) :
    mixedKinds (Sum.isLeft : X.Component → Bool) C s = starredKinds X C s ∨
      (starredKinds X C s = SiteKind.asterisk ∧
        mixedKinds (Sum.isLeft : X.Component → Bool) C s = SiteKind.circledAsterisk) := by
  rcases s with x | y
  exacts [.inl rfl, .inr ⟨rfl, rfl⟩]

/-- Imposing the link relations on the official space. -/
abbrev imposeLink : TangleSpace R (starredKinds X C) →ₗ[R]
    MixedSpace R (Sum.isLeft : X.Component → Bool) C :=
  TangleSpace.toLinked _ _ (mixedKinds_eq_or X C)

variable {R X C}

/-- The class of a link relation is the sum of the classes of its diagrams. -/
theorem mixedClass_linkRelation (T : TangleDiagram (Place X C)) (y : C)
    (ℓ : {l : T.L // l ∈ T.legs (.inr y)}) :
    mixedClass R X C (T.linkRelation R Sum.isLeft y ℓ) = ∑ v : {v : T.L // v ≠ ℓ.1},
      if v.1 ∈ T.legs (.inr y) then TangleSpace.of R (starredKinds X C) (T.fuse v.1 ℓ.1 v.2)
      else 0 := by
  rw [TangleDiagram.linkRelation, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs
  · rw [mixedClass, Finsupp.linearCombination_single, one_smul]
  · exact map_zero _

/-- The link relations vanish in the official space of mixed diagrams. -/
theorem imposeLink_mixedClass (T : TangleDiagram (Place X C)) (y : C)
    (ℓ : {l : T.L // l ∈ T.legs (.inr y)}) :
    imposeLink R X C (mixedClass R X C (T.linkRelation R Sum.isLeft y ℓ)) = 0 := by
  rw [mixedClass_linkRelation, map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) (TangleSpace.of_link (k := R)
    (κ := mixedKinds (Sum.isLeft : X.Component → Bool) C) (s := .inr y) T rfl ℓ.2)
  split_ifs
  · exact TangleSpace.toLinked_of _ _ _ _
  · exact map_zero _

variable [DecidableEq C]

/-- The link relations of the proofs vanish in the official space of mixed diagrams. -/
theorem linkRelations_le_ker : linkRelations R (X := X) (C := C) ≤
    LinearMap.ker (imposeLink R X C ∘ₗ (tangleEquiv R X C).toLinearMap) := by
  rw [LinearMap.ker_comp, ← Submodule.map_le_iff_le_comap, map_linkRelations, Submodule.span_le]
  rintro _ ⟨T, y, ℓ, rfl⟩
  exact imposeLink_mixedClass T y ℓ

variable (R X C)

/-- The class of a diagram in the space of mixed diagrams of the proofs. -/
def ofMixedSpace : MixedSpace R (Sum.isLeft : X.Component → Bool) C →ₗ[R] MixedJacobiSpace R X C :=
  TangleSpace.lift
    (fun T => (linkRelations R).mkQ ((tangleEquiv R X C).symm (TangleSpace.of R _ T)))
    (fun T E h => by
      refine congrArg _ (congrArg _ (TangleSpace.of_iso ?_))
      obtain ⟨f, g, hg, hl⟩ := h
      refine ⟨f, g, hg, fun s => ?_⟩
      rcases s with x | y
      exacts [hl (.inl x), hl (.inr y)])
    (fun T v i j hij => by rw [TangleSpace.of_swapSlots T v hij, map_neg, map_neg])
    (fun T v w hT hvw => by rw [TangleSpace.of_ihx T hT hvw, map_add, map_add])
    (fun T s l₁ l₂ p q hpq hs hl => by
      rw [TangleSpace.of_stu T hpq ?_ hl, map_sub, map_sub]
      rcases s with x | y
      · exact hs
      · rcases hs with hs | hs <;> cases hs)
    (fun T s ℓ hs hℓ => by
      rcases s with (x | x) | y
      · cases hs
      · cases hs
      · have h := (map_linkRelations (R := R) (X := X) (C := C)).ge
          (Submodule.subset_span ⟨T, y, ⟨ℓ, hℓ⟩, rfl⟩)
        obtain ⟨v, hv, hvw⟩ := h
        have h0 : (linkRelations R).mkQ ((tangleEquiv R X C).symm
            (mixedClass R X C (T.linkRelation R Sum.isLeft y ⟨ℓ, hℓ⟩))) = 0 := by
          rw [← hvw, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
          exact (Submodule.Quotient.mk_eq_zero _).2 hv
        rw [mixedClass_linkRelation, map_sum, map_sum] at h0
        refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) h0
        split_ifs
        · rfl
        · rw [map_zero, map_zero])

/-- **Mixed Jacobi diagrams.**  The space of mixed diagrams of the proofs, with a skeleton `X` and
legs coloured by `C`, modulo AS, IHX, STU and the link relations, is the official one. -/
def mixedEquiv : MixedJacobiSpace R X C ≃ₗ[R] MixedSpace R (Sum.isLeft : X.Component → Bool) C :=
  LinearEquiv.ofLinearMap
    ((linkRelations R).liftQ (imposeLink R X C ∘ₗ (tangleEquiv R X C).toLinearMap)
      linkRelations_le_ker)
    (ofMixedSpace R X C)
    (TangleSpace.hom_ext fun T => by
      rw [LinearMap.comp_apply, ofMixedSpace, TangleSpace.lift_of]
      refine (Submodule.liftQ_apply _ _ _).trans ?_
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      exact TangleSpace.toLinked_of _ _ _ _)
    (Submodule.linearMap_qext _ (JacobiModule.linearMap_ext fun D h => by
      have h₁ : imposeLink R X C (tangleEquiv R X C (JacobiModule.mk D h)) =
          TangleSpace.of R _ (tangle D h) :=
        (congrArg _ (tangleEquiv_mk h)).trans (TangleSpace.toLinked_of _ _ _ _)
      refine (congrArg (ofMixedSpace R X C) h₁).trans ((TangleSpace.lift_of ..).trans ?_)
      exact congrArg _ ((LinearEquiv.symm_apply_eq _).2 (tangleEquiv_mk h).symm)))

variable {R X C}

/-- The isomorphism imposes the link relations on both sides. -/
theorem mixedEquiv_mkQ (v : StarredSpace R X C) :
    mixedEquiv R X C ((linkRelations R).mkQ v) = imposeLink R X C (tangleEquiv R X C v) :=
  rfl

end Published3.Links.Jacobi

end
