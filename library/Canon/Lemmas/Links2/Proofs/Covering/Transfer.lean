import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.DoubleCover
import Canon.Published2.Covering.Transfer

/-!
# The transfer of a double cover is the transfer of a covering

`Canon.IsDeckInvolution.transferChain` sends a singular simplex of the base of a double cover to a
chosen lift plus the image of that lift under the deck involution. These are the two lifts of the
simplex, so the map is the transfer of the covering on chains, which sums all the lifts.

## Main results

* `Published2.Links.Covering.transferChain_eq`: the two transfers on integral chains agree.
* `Published2.Links.Covering.transfer_eq`: the two transfers on first homology agree.
-/

open CategoryTheory Limits Opposite Simplicial Canon

namespace Published2.Links.Covering

variable {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q] {π : C(X, Q)} {σ : C(X, X)}

/-- The fibres of a double cover are finite. -/
theorem finite_fibre (h : IsDeckInvolution π σ) (x : Q) : (π ⁻¹' {x}).Finite := by
  obtain ⟨a, rfl⟩ := h.surjective x
  exact (Set.toFinite {a, σ a}).subset fun b hb => (h.apply_eq_iff a b).1 (Eq.symm hb)

/-- The lifts of a simplex to a double cover are a chosen one and its image under the deck
involution, and these differ. -/
theorem sum_lifts {M : Type*} [AddCommMonoid M] (h : IsDeckInvolution π σ) {n : ℕ}
    (ρ : SingularSimplex Q n) (f : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ → M) :
    ∑ τ ∈ (Published2.Covering.finite_simplex_lifts (p := TopCat.ofHom π) h.isCoveringMap
        (finite_fibre h) (((TopCat.of Q).toSSetObjEquiv (op ⦋n⦌)).symm ρ)).toFinset, f τ =
      f (((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).symm (h.lift ρ)) +
        f (((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).symm (σ.comp (h.lift ρ))) := by
  classical
  let E := (TopCat.of X).toSSetObjEquiv (op ⦋n⦌)
  have hne : E.symm (h.lift ρ) ≠ E.symm (σ.comp (h.lift ρ)) := fun e =>
    h.apply_ne _ (DFunLike.congr_fun (E.symm.injective e).symm (stdSimplex.vertex 0))
  rw [← Finset.sum_pair hne]
  refine Finset.sum_congr (Finset.ext fun τ => ?_) fun _ _ => rfl
  obtain ⟨l, rfl⟩ := E.symm.surjective τ
  have key : (TopCat.toSSet.map (TopCat.ofHom π)).app (op ⦋n⦌) (E.symm l) =
      ((TopCat.of Q).toSSetObjEquiv (op ⦋n⦌)).symm ρ ↔ π.comp l = ρ :=
    ((TopCat.of Q).toSSetObjEquiv (op ⦋n⦌)).symm.injective.eq_iff (a := π.comp l)
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, key, Finset.mem_insert, Finset.mem_singleton,
    E.symm.injective.eq_iff, E.symm.injective.eq_iff]
  constructor
  · rintro rfl
    exact h.eq_lift_or l
  · rintro (rfl | rfl)
    · exact h.comp_lift ρ
    · rw [← ContinuousMap.comp_assoc, h.comp_involution, h.comp_lift]

/-- The transfer on integral chains that a proof uses for a double cover, a chosen lift plus its
image under the deck involution, is the transfer of the covering on chains. -/
theorem transferChain_eq (h : IsDeckInvolution π σ) (n : ℕ) :
    h.transferChain n =
      ((Published2.Covering.transferChain (p := TopCat.ofHom π) (ModuleCat.of ℤ ℤ) h.isCoveringMap
        (finite_fibre h)).f n).hom.toAddMonoidHom := by
  refine singularChains_addHom_ext fun ρ => ?_
  let T := Published2.Covering.transferChain (p := TopCat.ofHom π) (ModuleCat.of ℤ ℤ)
    h.isCoveringMap (finite_fibre h)
  have hT : ρ.chainHom ≫ T.f n = (h.lift ρ).chainHom +
      SingularSimplex.chainHom (σ.comp (h.lift ρ)) :=
    (Sigma.ι_desc _ _).trans (sum_lifts h ρ _)
  have h₁ : h.transferChain n ρ.toChain = (h.lift ρ).toChain +
      SingularSimplex.toChain (σ.comp (h.lift ρ)) := by
    simp [IsDeckInvolution.transferChain, IsDeckInvolution.liftChain]
  exact h₁.trans (ConcreteCategory.congr_hom hT (1 : ℤ)).symm

/-- The transfer on first homology that a proof uses for a double cover is the transfer of the
covering on homology, once the homology made of cycles modulo boundaries is identified with the
homology of the complex of chains. -/
theorem transfer_eq (h : IsDeckInvolution π σ) (b : ReducedHomology Q 1) :
    reducedHomologyEquiv X 0 (h.transfer b) =
      (Published2.Covering.transfer (p := TopCat.ofHom π) (ModuleCat.of ℤ ℤ) 1 h.isCoveringMap
        (finite_fibre h)).hom (reducedHomologyEquiv Q 0 b) := by
  obtain ⟨z, rfl⟩ := reducedClass_surjective b
  let T := Published2.Covering.transferChain (p := TopCat.ofHom π) (ModuleCat.of ℤ ℤ)
    h.isCoveringMap (finite_fibre h)
  refine Eq.symm ((ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality T 1)
    (toComplexCycle z)).trans (congrArg ((singularChainComplex X).homologyπ 1)
      (iCycles_injective (Eq.symm ?_))))
  exact (iCycles_toComplexCycle _).trans <| (DFunLike.congr_fun (transferChain_eq h 1) z.1).trans <|
    (congrArg (T.f 1) (iCycles_toComplexCycle z)).symm.trans
      (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i T 1) (toComplexCycle z)).symm

end Published2.Links.Covering
