import Canon.Lemmas.Links2.AbelianCovering
import Canon.Lemmas.Links2.Proofs.Covering.MaximalAbelian
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoverHomology

/-!
# Coverings between the maximal abelian covering and the space

The theorems on torsions describe the covering of a space given by a homomorphism `π` of the
abelianised fundamental group onto a group `G` as the quotient of the maximal abelian covering by
the kernel of `π`.  Up to the Hurewicz isomorphism it is the official covering associated with `π`.

## Main results

* `Published2.Links.Covering.exists_isIntermediateCover_iff`: the coverings.
* `Published2.Links.Covering.isIntermediateCover_iff`: the coverings with the maps from the maximal
  abelian covering.
-/

open CategoryTheory AlgebraicTopology Topology

namespace Published2.Links.Covering

variable {X : Type} [TopologicalSpace X] {x : X} {G : Type} [CommGroup G] {E : Type}
  [TopologicalSpace E] [MulAction G E]

/-- **Intermediate coverings.**  Let `P` be the maximal abelian covering of the theorems of a
path-connected and locally path-connected space `X`, let `π` be a homomorphism of the abelianised
fundamental group of `X` to a commutative group `G`, and let `G` act on a space `E` over `X`.  There
is a map from `P` to `E` that makes `E` the quotient of `P` by the kernel of `π` in the sense of the
theorems if and only if `E` is the official covering associated with the homomorphism of the first
homology group that corresponds to `π`. -/
theorem exists_isIntermediateCover_iff [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (P : Canon.MaximalAbelianCover X x) (π : Abelianization (FundamentalGroup X x) →* G)
    (p : C(E, X)) :
    (∃ q : C(P.Total, E), P.IsIntermediateCover π p q) ↔
      AbelianCovering.IsAssociated ((MonoidHom.toAdditive π).comp
        (Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
          ULift.moduleEquiv x).symm.toAddMonoidHom) p := by
  let η := Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv x
  let := actionEquiv P.Total P.action
  have hr : IsMaximalAbelianCovering (⟨P.proj, P.isQuotientCoveringMap.continuous⟩ : C(_, X)) :=
    (maximalAbelianCoverEquiv x P).2.2.2.2
  have hvadd (g : Abelianization (FundamentalGroup X x)) (e : P.Total) :
      η (.ofMul g) +ᵥ e = g • e :=
    congrArg (fun k => Additive.toMul k • e) (η.symm_apply_apply (.ofMul g))
  have hπ (g : Abelianization (FundamentalGroup X x)) :
      (MonoidHom.toAdditive π).comp η.symm.toAddMonoidHom (η (.ofMul g)) = .ofMul (π g) :=
    congrArg (MonoidHom.toAdditive π) (η.symm_apply_apply (.ofMul g))
  constructor
  · rintro ⟨f, hf⟩
    have hloc : IsLocalHomeomorph f := IsLocalHomeomorph.of_comp (by
      rw [show p ∘ f = P.proj from funext hf.proj_comp]
      exact P.isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph)
      hf.isCoveringMap.isLocalHomeomorph f.continuous
    refine AbelianCovering.isAssociated_of_isQuotientMap hr
      (fun g => ?_) (hloc.isOpenMap.isQuotientMap f.continuous hf.surjective) hf.proj_comp
      (fun c e => hf.map_smul (η.symm c).toMul e) fun e e' h => ?_
    · obtain ⟨h, hh⟩ := hf.map_surjective g.toMul
      exact ⟨η (.ofMul h), (hπ h).trans (congrArg Additive.ofMul hh)⟩
    · obtain ⟨g, rfl⟩ := P.isQuotientCoveringMap.apply_eq_iff_mem_orbit.1
        (show P.proj e' = P.proj e by rw [← hf.proj_comp, ← h, hf.proj_comp])
      have hg : π g = 1 := hf.smul_injective (f e)
        ((hf.map_smul g e).symm.trans (h.symm.trans (one_smul G (f e)).symm))
      exact ⟨η (.ofMul g), (hπ g).trans (congrArg Additive.ofMul hg), hvadd g e⟩
  · intro h
    obtain ⟨f, hf, hpf, hqf, -⟩ := h.exists_isQuotientMap hr
    have hp := h.choose
    have := hp.isCancelVAdd
    exact ⟨f,
      { isCoveringMap := hp.isCoveringMap
        proj_comp := hpf
        map_smul := fun g e => by
          have := hqf (η (.ofMul g)) e
          rwa [hvadd, hπ] at this
        smul_injective := fun e g g' h =>
          congrArg Additive.toMul (IsCancelVAdd.right_cancel (Additive.ofMul g) (.ofMul g') e h)
        surjective := hf.surjective
        map_surjective := fun g =>
          let ⟨c, hc⟩ := h.surjective (.ofMul g)
          ⟨(η.symm c).toMul, congrArg Additive.toMul hc⟩ }⟩

/-- **The maps of intermediate coverings.**  A map from the maximal abelian covering of the theorems
to a space `E` over `X` on which `G` acts makes `E` the quotient by the kernel of `π` in the sense
of the theorems if and only if it is a map over `X` and `E` is the official covering associated with
the homomorphism of the first homology group that corresponds to `π`. -/
theorem isIntermediateCover_iff [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (P : Canon.MaximalAbelianCover X x) (π : Abelianization (FundamentalGroup X x) →* G)
    (p : C(E, X)) (f : C(P.Total, E)) :
    P.IsIntermediateCover π p f ↔ (∀ e, p (f e) = P.proj e) ∧
      AbelianCovering.IsAssociated ((MonoidHom.toAdditive π).comp
        (Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
          ULift.moduleEquiv x).symm.toAddMonoidHom) p := by
  refine ⟨fun h => ⟨h.proj_comp, (exists_isIntermediateCover_iff P π p).1 ⟨f, h⟩⟩,
    fun ⟨hf, h⟩ => ?_⟩
  obtain ⟨f₀, h₀⟩ := (exists_isIntermediateCover_iff P π p).2 h
  have hp := h.choose
  have := P.pathConnected
  obtain ⟨e₀⟩ := (inferInstance : Nonempty P.Total)
  obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 ((hf e₀).trans (h₀.proj_comp e₀).symm)
  have hfg : ⇑f = fun e => g +ᵥ f₀ e :=
    h₀.isCoveringMap.eq_of_comp_eq f.continuous
      ((hp.continuous_const_vadd g).comp f₀.continuous)
      (funext fun e => (hf e).trans ((h₀.proj_comp e).symm.trans (hp.map_vadd g).symm)) e₀ hg.symm
  exact
    { isCoveringMap := h₀.isCoveringMap
      proj_comp := hf
      map_smul := fun k e => by
        rw [hfg]
        exact (congrArg (g +ᵥ ·) (h₀.map_smul k e)).trans
          (vadd_comm g (Additive.ofMul (π k)) (f₀ e))
      smul_injective := h₀.smul_injective
      surjective := by
        rw [hfg]
        exact (AddAction.surjective g).comp h₀.surjective
      map_surjective := h₀.map_surjective }

end Published2.Links.Covering
