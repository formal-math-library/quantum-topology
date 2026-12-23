import Canon.Bridge.Proofs.CGP.Torsion.EulerCovering
import Canon.Lemmas.Covering.MaximalAbelianBasic

/-!
# Maximal abelian coverings

The theorems on torsions describe a maximal abelian covering of a space `X` with a base point `x`
as a connected covering with an action of the abelianised fundamental group of `X` at `x`. The
official notion has an action of the first singular homology group instead and no base point. The
Hurewicz isomorphism turns one action into the other, and with it the two notions agree: the total
spaces, the projections and the actions are the same.

## Main definitions

* `Published2.Links.Covering.maximalAbelianCoverEquiv`: the maximal abelian coverings of the
  theorems at a base point are the official maximal abelian coverings.

## Main results

* `Published2.Links.Covering.isMaximalAbelianCovering_iff`: for actions that correspond to each
  other, the two lists of conditions on a map are equivalent.
* `Published2.Links.Covering.maximalAbelianCoverEquiv_proj`,
  `Published2.Links.Covering.maximalAbelianCoverEquiv_vadd`: the correspondence keeps the
  projection and the action.
-/

open CategoryTheory AlgebraicTopology Topology

noncomputable section

namespace Published2.Links.Covering

variable {X : Type} [TopologicalSpace X]

/-- The homology class of an element of the fundamental group, in the first singular homology
group that acts on an official maximal abelian covering. -/
abbrev loopClass (x : X) : Additive (FundamentalGroup X x) →+
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X) :=
  Hurewicz.loopClass (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) x

variable {x : X}

section Conditions

variable {E : Type} [TopologicalSpace E] [MulAction (Abelianization (FundamentalGroup X x)) E]
  [AddAction (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) E]

/-- Let the abelianised fundamental group of `X` at `x` and the first homology group of `X` act on
a space `E` so that an element of the fundamental group acts as its homology class. Then a map
`p : E → X` is a maximal abelian covering in the official sense exactly if it satisfies the
conditions of the theorems: it is the quotient covering map of the action, `E` is path connected,
and the lift of a loop at `x` ends at the translate of its start by the class of the loop. -/
theorem isMaximalAbelianCovering_iff
    (hact : ∀ (γ : FundamentalGroup X x) (e : E),
      loopClass x (Additive.ofMul γ) +ᵥ e = Abelianization.of γ • e) (p : C(E, X)) :
    IsMaximalAbelianCovering p ↔
      ∃ hp : IsQuotientCoveringMap p (Abelianization (FundamentalGroup X x)),
        PathConnectedSpace E ∧ ∀ (γ : FundamentalGroup X x) (e : p ⁻¹' {x}),
          (hp.isCoveringMap.monodromy γ e : E) = Abelianization.of γ • (e : E) := by
  constructor
  · intro h
    have := h.pathConnectedSpace_base
    have hp : IsQuotientCoveringMap p (Abelianization (FundamentalGroup X x)) :=
      { toIsQuotientMap := h.1.toIsQuotientMap
        continuous_const_smul := fun g => by
          obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective g
          exact (h.1.continuous_const_vadd _).congr (hact γ)
        apply_eq_iff_mem_orbit := fun {a b} => by
          refine h.1.apply_eq_iff_mem_orbit.trans ⟨?_, ?_⟩
          · rintro ⟨c, rfl⟩
            obtain ⟨γ, rfl⟩ := Hurewicz.loopClass_surjective
              (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) x c
            exact ⟨Abelianization.of γ.toMul, (hact γ.toMul b).symm⟩
          · rintro ⟨g, rfl⟩
            obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective g
            exact ⟨_, hact γ b⟩
        disjoint := fun a => by
          obtain ⟨U, hU, hU'⟩ := h.1.disjoint a
          refine ⟨U, hU, fun g hg => ?_⟩
          obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective g
          have h0 := hU' (loopClass x (Additive.ofMul γ))
            (by rwa [show ((loopClass x (Additive.ofMul γ)) +ᵥ · : E → E) = _ from
              funext (hact γ)])
          exact ((Hurewicz.loopClass_eq_iff _ x γ 1).1 (by rw [h0, ofMul_one, map_zero])).trans
            (map_one _) }
    refine ⟨hp, h.2.1, fun γ e => ?_⟩
    induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
    have h0 : (γ : C(unitInterval, X)) 0 = p e := γ.source.trans e.2.symm
    let Γ := hp.isCoveringMap.liftPath γ e h0
    have hΓ : ∀ t, p (Γ t) = γ t := congrFun (hp.isCoveringMap.liftPath_lifts γ e h0)
    have hΓ0 : Γ 0 = e := hp.isCoveringMap.liftPath_zero γ e h0
    rw [hp.isCoveringMap.monodromy_mk_eq_of_lift γ e Γ.continuous hΓ hΓ0]
    let σ : C(stdSimplex ℝ (Fin 2), E) := Γ.comp
      ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩
    have hσ0 : σ (stdSimplex.vertex 0) = e := hΓ0
    have hσ1 : σ (stdSimplex.vertex 1) = Γ 1 := rfl
    obtain ⟨z, hz, hzc⟩ := exists_cycles_homologyπ_eq_loopClass_of_simplex (p.comp σ) γ
      fun t => by simp [σ, hΓ]
    have key := h.vadd_eq_of_loop σ (by rw [hσ0, hσ1, hΓ, γ.target, e.2]) z hz _ hzc
    rw [hσ0, hσ1] at key
    exact key.symm.trans (hact _ _)
  · rintro ⟨hp, hE, hmon⟩
    let P : Canon.MaximalAbelianCover X x := ⟨E, p, hp, hE, hmon⟩
    have := hp.surjective.pathConnectedSpace p.continuous
    refine ⟨?_, hE, fun σ h hσ => ?_⟩
    · exact
        { toIsQuotientMap := hp.toIsQuotientMap
          continuous_const_vadd := fun c => by
            obtain ⟨γ, rfl⟩ := Hurewicz.loopClass_surjective
              (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) x c
            exact (hp.continuous_const_smul _).congr fun e => (hact γ.toMul e).symm
          apply_eq_iff_mem_orbit := fun {a b} => by
            refine hp.apply_eq_iff_mem_orbit.trans ⟨?_, ?_⟩
            · rintro ⟨g, rfl⟩
              obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective g
              exact ⟨_, hact γ b⟩
            · rintro ⟨c, rfl⟩
              obtain ⟨γ, rfl⟩ := Hurewicz.loopClass_surjective
                (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) x c
              exact ⟨Abelianization.of γ.toMul, (hact γ.toMul b).symm⟩
          disjoint := fun a => by
            obtain ⟨U, hU, hU'⟩ := hp.disjoint a
            refine ⟨U, hU, fun c hc => ?_⟩
            obtain ⟨γ, rfl⟩ := Hurewicz.loopClass_surjective
              (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) x c
            have h0 := hU' (Abelianization.of γ.toMul)
              (by rwa [show ((Abelianization.of γ.toMul) • · : E → E) = _ from
                (funext (hact γ.toMul)).symm])
            exact ((Hurewicz.loopClass_eq_iff _ x γ.toMul 1).2 (h0.trans (map_one _).symm)).trans
              (by rw [ofMul_one, map_zero]) }
    · obtain ⟨e₀, he₀⟩ := hp.surjective x
      obtain ⟨g, rfl⟩ := Hurewicz.loopClass_surjective
        (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) x h
      have hσ' := hσ.trans (hact g.toMul _)
      let α : Path (σ (stdSimplex.vertex 0)) (σ (stdSimplex.vertex 1)) :=
        { toFun := fun t => σ (stdSimplexHomeomorphUnitInterval.symm t)
          continuous_toFun := σ.continuous.comp stdSimplexHomeomorphUnitInterval.symm.continuous
          source' := by rw [Hurewicz.homeo_symm_zero]
          target' := by rw [Hurewicz.homeo_symm_one] }
      let γ : Path (p (σ (stdSimplex.vertex 0))) (p (σ (stdSimplex.vertex 0))) :=
        (α.map p.continuous).cast rfl (by rw [hσ', hp.map_smul])
      let Δ : Path e₀ (σ (stdSimplex.vertex 0)) := PathConnectedSpace.somePath _ _
      let δ : Path x (p (σ (stdSimplex.vertex 0))) := (Δ.map p.continuous).cast he₀.symm rfl
      have hg : Abelianization.of (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (δ.trans (γ.trans δ.symm)))) = Abelianization.of g.toMul :=
        P.of_conj_eq he₀ Δ α hσ' (fun t => rfl) (fun t => rfl)
      obtain ⟨z, hz, hzc⟩ := exists_cycles_homologyπ_eq_loopClass_of_simplex (p.comp σ) γ
        fun t => rfl
      refine ⟨z, hz, hzc.trans ?_⟩
      rw [← Hurewicz.loopClass_fundamentalGroupMulEquivOfPath (R := ℤ)
        (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) δ.symm]
      refine (Hurewicz.loopClass_eq_iff _ x _ _).2 (Eq.trans (congrArg _ ?_) hg)
      show FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (δ.symm.symm.trans (γ.trans δ.symm))) = _
      rw [Path.symm_symm]

end Conditions

section Equivalence

variable [PathConnectedSpace X]

/-- Over a path-connected space an action of the abelianised fundamental group is the same as an
action of the first homology group: an element of the fundamental group acts as its homology
class. -/
def actionEquiv (E : Type) : MulAction (Abelianization (FundamentalGroup X x)) E ≃
    AddAction (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) E where
  toFun _ :=
    { vadd := fun c e => ((Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
        ULift.moduleEquiv x).symm c).toMul • e
      zero_vadd := fun e => by
        show ((Hurewicz.hurewiczAddEquiv _ x).symm 0).toMul • e = e
        rw [map_zero, toMul_zero, one_smul]
      add_vadd := fun c d e => by
        show ((Hurewicz.hurewiczAddEquiv _ x).symm (c + d)).toMul • e = _
        rw [map_add, toMul_add, mul_smul]
        rfl }
  invFun _ :=
    { smul := fun g e => Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
        ULift.moduleEquiv x (Additive.ofMul g) +ᵥ e
      one_smul := fun e => by
        show Hurewicz.hurewiczAddEquiv _ x (Additive.ofMul 1) +ᵥ e = e
        rw [ofMul_one, map_zero, zero_vadd]
      mul_smul := fun g h e => by
        show Hurewicz.hurewiczAddEquiv _ x (Additive.ofMul (g * h)) +ᵥ e = _
        rw [ofMul_mul, map_add, add_vadd]
        rfl }
  left_inv a := by
    refine MulAction.ext (funext fun g => funext fun e => ?_)
    exact congrArg (fun k => a.smul (Additive.toMul k) e)
      ((Hurewicz.hurewiczAddEquiv _ x).symm_apply_apply (Additive.ofMul g))
  right_inv a := by
    refine AddAction.ext (funext fun c => funext fun e => ?_)
    exact congrArg (fun k => a.vadd k e) ((Hurewicz.hurewiczAddEquiv _ x).apply_symm_apply c)

/-- Under the correspondence an element of the fundamental group acts as its homology class. -/
theorem loopClass_vadd_actionEquiv {E : Type}
    (a : MulAction (Abelianization (FundamentalGroup X x)) E) (γ : FundamentalGroup X x) (e : E) :
    (actionEquiv E a).vadd (loopClass x (Additive.ofMul γ)) e = Abelianization.of γ • e := by
  refine congrArg (fun k => a.smul (Additive.toMul k) e) ?_
  rw [← Hurewicz.hurewiczAddEquiv_apply, AddEquiv.symm_apply_apply]
  rfl

end Equivalence

/-- The base of a maximal abelian covering is path connected. -/
theorem pathConnectedSpace_of_maximalAbelianCover (P : Canon.MaximalAbelianCover X x) :
    PathConnectedSpace X :=
  have := P.pathConnected
  P.isQuotientCoveringMap.surjective.pathConnectedSpace P.isQuotientCoveringMap.continuous

/-- **The maximal abelian coverings of the theorems are the official ones.** For every space `X`
and base point `x` they correspond to each other, with the same total space, the same projection
and the action carried over by the Hurewicz isomorphism. -/
def maximalAbelianCoverEquiv (x : X) : Canon.MaximalAbelianCover X x ≃
    Σ (E : Type) (_ : TopologicalSpace E)
      (_ : AddAction (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) E),
      {p : C(E, X) // IsMaximalAbelianCovering p} where
  toFun P :=
    have := pathConnectedSpace_of_maximalAbelianCover P
    ⟨P.Total, P.topology, actionEquiv P.Total P.action,
      ⟨⟨P.proj, P.isQuotientCoveringMap.continuous⟩,
        (@isMaximalAbelianCovering_iff X _ x P.Total _ P.action (actionEquiv P.Total P.action)
          (loopClass_vadd_actionEquiv P.action) _).2
          ⟨P.isQuotientCoveringMap, P.pathConnected, P.monodromy_eq⟩⟩⟩
  invFun := fun ⟨E, _, a, p, hp⟩ =>
    have := hp.pathConnectedSpace_base
    let b : MulAction (Abelianization (FundamentalGroup X x)) E := (actionEquiv E).symm a
    have h := (isMaximalAbelianCovering_iff (x := x) (fun γ e => by
      have := loopClass_vadd_actionEquiv b γ e
      rwa [Equiv.apply_symm_apply] at this) p).1 hp
    ⟨E, p, h.fst, h.snd.1, h.snd.2⟩
  left_inv P := by
    have := pathConnectedSpace_of_maximalAbelianCover P
    obtain ⟨E, p, h₁, h₂, h₃⟩ := P
    rename_i a
    have key : ∀ (b : MulAction (Abelianization (FundamentalGroup X x)) E), b = a →
        ∀ g₁ g₂ g₃, (@Canon.MaximalAbelianCover.mk X _ x E _ b p g₁ g₂ g₃) =
          @Canon.MaximalAbelianCover.mk X _ x E _ a p h₁ h₂ h₃ := by
      rintro b rfl _ _ _
      rfl
    exact key _ ((actionEquiv E).symm_apply_apply a) _ _ _
  right_inv := by
    rintro ⟨E, _, a, p, hp⟩
    have := hp.pathConnectedSpace_base
    have key : ∀ (b : AddAction (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) E), b = a →
        ∀ hq, (⟨E, _, b, p, hq⟩ : Σ (E : Type) (_ : TopologicalSpace E)
          (_ : AddAction (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) E),
          {p : C(E, X) // IsMaximalAbelianCovering p}) = ⟨E, _, a, p, hp⟩ := by
      rintro b rfl _
      rfl
    exact key _ ((actionEquiv (x := x) E).apply_symm_apply a) _

/-- The correspondence keeps the projection. -/
theorem maximalAbelianCoverEquiv_proj (P : Canon.MaximalAbelianCover X x) (e : P.Total) :
    (maximalAbelianCoverEquiv x P).2.2.2.1 e = P.proj e :=
  rfl

/-- The correspondence keeps the action: an element of the fundamental group acts on the total
space as its homology class. -/
theorem maximalAbelianCoverEquiv_vadd (P : Canon.MaximalAbelianCover X x)
    (γ : FundamentalGroup X x) (e : P.Total) :
    (maximalAbelianCoverEquiv x P).2.2.1.vadd (loopClass x (Additive.ofMul γ)) e =
      Abelianization.of γ • e :=
  have := pathConnectedSpace_of_maximalAbelianCover P
  loopClass_vadd_actionEquiv P.action γ e

end Published2.Links.Covering
