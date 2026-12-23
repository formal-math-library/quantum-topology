/-
Coverings associated with a homomorphism of the first homology group.
-/
import Canon.Published2.AbelianCovering
import Canon.Lemmas.Links2.Homology.HurewiczBijective
import Canon.Lemmas.Covering.MaximalAbelianBasic
import Canon.Lemmas.Covering.MaximalAbelianExistence
import Canon.Lemmas.Covering.KernelCovering

/-!
# Coverings associated with a homomorphism of the first homology group

## Main results

* `Published2.AbelianCovering.isAssociated_iff`: the description by paths in the covering space.
* `Published2.AbelianCovering.IsAssociated.surjective`: the homomorphism is onto.
* `Published2.AbelianCovering.IsAssociated.range_map`: the fundamental group of the covering.
* `Published2.AbelianCovering.exists_isAssociated`: existence of the covering.
* `Published2.AbelianCovering.isAssociated_of_isQuotientMap`,
  `Published2.AbelianCovering.IsAssociated.exists_isQuotientMap`: the covering is the quotient of
  the maximal abelian covering by the kernel of the homomorphism.
-/

universe u v w

open CategoryTheory AlgebraicTopology

namespace Published2.AbelianCovering

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
  {G : Type w} [AddGroup G] [AddAction G Y]
  {q : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X) →+ G} {p : C(Y, X)}

/-- The projection of a path in the covering space whose ends are in one orbit, as a loop. -/
private def loopOf (p : C(Y, X)) (σ : C(stdSimplex ℝ (Fin 2), Y))
    (h : p (σ (stdSimplex.vertex 1)) = p (σ (stdSimplex.vertex 0))) :
    Path (p (σ (stdSimplex.vertex 0))) (p (σ (stdSimplex.vertex 0))) where
  toFun := fun t => p (σ (stdSimplexHomeomorphUnitInterval.symm t))
  continuous_toFun := p.continuous.comp
    (σ.continuous.comp stdSimplexHomeomorphUnitInterval.symm.continuous)
  source' := by rw [Hurewicz.homeo_symm_zero]
  target' := by rw [Hurewicz.homeo_symm_one, h]

/-- The holonomy along the projection of a path whose ends are in one orbit. -/
private theorem holonomy_loopOf (hp : IsAddQuotientCoveringMap p G)
    (σ : C(stdSimplex ℝ (Fin 2), Y)) {g : G}
    (hσ : σ (stdSimplex.vertex 1) = g +ᵥ σ (stdSimplex.vertex 0))
    (h : p (σ (stdSimplex.vertex 1)) = p (σ (stdSimplex.vertex 0))) :
    hp.fundamentalGroupToMulOpposite ⟨σ (stdSimplex.vertex 0), rfl⟩
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (loopOf p σ h))) =
        MulOpposite.op (Multiplicative.ofAdd g) := by
  rw [hp.fundamentalGroupToMulOpposite_apply_eq_Iff]
  have h3 := hp.isCoveringMap.monodromy_mk_eq_of_lift (loopOf p σ h)
    ⟨σ (stdSimplex.vertex 0), rfl⟩ (Γ := fun t => σ (stdSimplexHomeomorphUnitInterval.symm t))
    (σ.continuous.comp stdSimplexHomeomorphUnitInterval.symm.continuous) (fun t => rfl)
    (by rw [Hurewicz.homeo_symm_zero])
  rw [h3, Hurewicz.homeo_symm_one, hσ]
  rfl

/-- **The description by paths.** A quotient covering map with path-connected total space is the
covering associated with `q` if and only if a path from a point to its translate by `g` projects
to a loop with a homology class that `q` sends to `g`. -/
theorem isAssociated_iff : IsAssociated q p ↔ IsAddQuotientCoveringMap p G ∧
    PathConnectedSpace Y ∧ ∀ (σ : C(stdSimplex ℝ (Fin 2), Y)) (g : G),
      σ (stdSimplex.vertex 1) = g +ᵥ σ (stdSimplex.vertex 0) →
      ∃ z : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles 1,
        ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles 1).hom z =
            simplexChain (p.comp σ) ∧
        q (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ 1).hom z) = g := by
  constructor
  · rintro ⟨hp, hY, h⟩
    refine ⟨hp, hY, fun σ g hσ => ?_⟩
    have hend : p (σ (stdSimplex.vertex 1)) = p (σ (stdSimplex.vertex 0)) := by
      rw [hσ]
      exact hp.map_vadd g
    obtain ⟨z, hz, hzc⟩ := exists_cycles_homologyπ_eq_loopClass_of_simplex (p.comp σ)
      (loopOf p σ hend) (fun t => rfl)
    refine ⟨z, hz, ?_⟩
    have h1 := h (σ (stdSimplex.vertex 0))
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (loopOf p σ hend)))
    rw [holonomy_loopOf hp σ hσ hend] at h1
    rw [hzc, ← Homology.toAdd_hurewiczMap]
    exact (congrArg Multiplicative.toAdd h1).symm
  · rintro ⟨hp, hY, h⟩
    refine ⟨hp, hY, fun y γ => ?_⟩
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath γ)
    have h0 : (γ : C(unitInterval, X)) 0 = p y := γ.source
    let Γ : C(unitInterval, Y) := hp.isCoveringMap.liftPath γ y h0
    have hΓ : ∀ t, p (Γ t) = γ t :=
      fun t => congrFun (hp.isCoveringMap.liftPath_lifts γ y h0) t
    have hΓ0 : Γ 0 = y := hp.isCoveringMap.liftPath_zero γ y h0
    have hmon := hp.isCoveringMap.monodromy_mk_eq_of_lift γ (⟨y, rfl⟩ : p ⁻¹' {p y})
      Γ.continuous hΓ hΓ0
    have hg := hp.unop_fundamentalGroupToMulOpposite_smul (e := (⟨y, rfl⟩ : p ⁻¹' {p y}))
      (γ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
    let φ : C(stdSimplex ℝ (Fin 2), unitInterval) :=
      ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩
    have hφ0 : φ (stdSimplex.vertex 0) = 0 := rfl
    have hφ1 : φ (stdSimplex.vertex 1) = 1 := rfl
    obtain ⟨z, hz, hzg⟩ := h (Γ.comp φ) (Multiplicative.toAdd (MulOpposite.unop
      (hp.fundamentalGroupToMulOpposite (⟨y, rfl⟩ : p ⁻¹' {p y})
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))))
      (by
        rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, hφ0, hφ1, hΓ0, ← hmon, ← hg]
        rfl)
    obtain ⟨z', hz', hzc⟩ := exists_cycles_homologyπ_eq_loopClass_of_simplex (p.comp (Γ.comp φ))
      γ (fun t => by
        show γ t = p (Γ (stdSimplexHomeomorphUnitInterval
          (stdSimplexHomeomorphUnitInterval.symm t)))
        rw [Homeomorph.apply_symm_apply, hΓ])
    have hzz : z = z' := Torsion.iCycles_injective _ 1 (hz.trans hz'.symm)
    rw [hzz, hzc, ← Homology.toAdd_hurewiczMap] at hzg
    exact congrArg Multiplicative.ofAdd hzg.symm

/-- The homomorphism of a covering is onto. -/
theorem IsAssociated.surjective (h : IsAssociated q p) : Function.Surjective q := by
  obtain ⟨hp, hY, h⟩ := h
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  intro g
  obtain ⟨γ, hγ⟩ := hp.fundamentalGroupToMulOpposite_surjective (⟨y, rfl⟩ : p ⁻¹' {p y})
    (MulOpposite.op (Multiplicative.ofAdd g))
  refine ⟨Multiplicative.toAdd (Homology.hurewiczMap (p y) γ), ?_⟩
  have h1 := h y γ
  rw [hγ] at h1
  exact (congrArg Multiplicative.toAdd h1).symm

/-- The fundamental group of the covering space is the kernel of the homomorphism from the
fundamental group of the base. -/
theorem IsAssociated.range_map (h : IsAssociated q p) (y : Y) :
    (FundamentalGroup.map p y).range =
      ((AddMonoidHom.toMultiplicative q).comp (Homology.hurewiczMap (p y))).ker := by
  obtain ⟨hp, hY, h⟩ := h
  have hmap : FundamentalGroup.map p y = FundamentalGroup.mapOfEq p (rfl : p y = p y) :=
    MonoidHom.ext fun γ => by
      rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
      rfl
  rw [hmap]
  refine (hp.ker_monodromyPerm (⟨y, rfl⟩ : p ⁻¹' {p y})).symm.trans ?_
  rw [← hp.ker_fundamentalGroupToMulOpposite (⟨y, rfl⟩ : p ⁻¹' {p y})]
  ext γ
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← MulOpposite.unop_inj, h y γ, MulOpposite.unop_one]
  rfl

/-- **Existence.** A path-connected, locally path-connected and semilocally simply connected space
has a covering associated with each homomorphism of its first homology group onto a group. -/
theorem exists_isAssociated [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (hX : SemilocallySimplyConnected X) {Q : Type w} [AddGroup Q]
    (q : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X) →+ Q) (hq : Function.Surjective q) :
    ∃ (Y : Type (max u w)) (_ : TopologicalSpace Y) (_ : AddAction Q Y) (p : C(Y, X)),
      IsAssociated q p := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let β : FundamentalGroup X x₀ →* (Multiplicative Q)ᵐᵒᵖ :=
    MonoidHom.mk' (fun γ => MulOpposite.op
      (AddMonoidHom.toMultiplicative q (Homology.hurewiczMap x₀ γ)))
      (fun γ γ' => by rw [map_mul, mul_comm, map_mul, MulOpposite.op_mul])
  obtain ⟨Y, tY, act, p, hp, e, he⟩ :=
    exists_isQuotientCoveringMap_fundamentalGroupToMulOpposite_eq β hX
  let : AddAction Q Y :=
    { vadd := fun h a => Multiplicative.ofAdd h • a
      zero_vadd := fun a => one_smul _ a
      add_vadd := fun h k a => mul_smul (Multiplicative.ofAdd h) (Multiplicative.ofAdd k) a }
  have hpa : IsAddQuotientCoveringMap p Q :=
    { toIsQuotientMap := hp.toIsQuotientMap
      continuous_const_vadd := fun h => hp.continuous_const_smul (Multiplicative.ofAdd h)
      apply_eq_iff_mem_orbit := by
        intro e₁ e₂
        rw [hp.apply_eq_iff_mem_orbit]
        constructor
        · rintro ⟨g, rfl⟩
          exact ⟨Multiplicative.toAdd g, rfl⟩
        · rintro ⟨h, rfl⟩
          exact ⟨Multiplicative.ofAdd h, rfl⟩
      disjoint := fun a => by
        obtain ⟨U, hU, hU'⟩ := hp.disjoint a
        exact ⟨U, hU, fun h hh =>
          Multiplicative.ofAdd.injective (hU' (Multiplicative.ofAdd h) hh)⟩ }
  have hs : Function.Surjective (hp.fundamentalGroupToMulOpposite e) := by
    rw [he]
    intro g
    obtain ⟨c, hc⟩ := hq (Multiplicative.toAdd g.unop)
    obtain ⟨γ, hγ⟩ := Hurewicz.loopClass_surjective
      (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ) x₀ c
    refine ⟨Additive.toMul γ, ?_⟩
    refine MulOpposite.unop_injective (Multiplicative.toAdd.injective ?_)
    refine Eq.trans ?_ hc
    rw [← hγ]
    exact congrArg q (Homology.toAdd_hurewiczMap x₀ _)
  have hpc : PathConnectedSpace Y := hp.pathConnectedSpace_of_surjective e hs
  refine ⟨Y, tY, inferInstance, ⟨p, hp.continuous⟩, hpa, hpc, fun a γ => ?_⟩
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath γ)
  let Δ : Path (e : Y) a := PathConnectedSpace.somePath _ _
  let δ : Path x₀ (p a) := (Δ.map hp.continuous).cast e.2.symm rfl
  have hmon : hp.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk δ) e =
      (⟨a, rfl⟩ : p ⁻¹' {p a}) :=
    Subtype.ext ((hp.isCoveringMap.monodromy_mk_eq_of_lift δ e Δ.continuous (fun t => rfl)
      Δ.source).trans Δ.target)
  refine (congrArg MulOpposite.unop
    (hp.fundamentalGroupToMulOpposite_eq_of_monodromy_eq hmon _)).trans ?_
  rw [he]
  have h1 := Hurewicz.loopClass_fundamentalGroupMulEquivOfPath (R := ℤ)
    (A₀ := ModuleCat.of ℤ (ULift.{u} ℤ)) (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ) δ.symm
    (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))
  have h3 : FundamentalGroup.fundamentalGroupMulEquivOfPath δ.symm
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (δ.symm.symm.trans (γ.trans δ.symm))) := rfl
  rw [Path.symm_symm] at h3
  refine congrArg (AddMonoidHom.toMultiplicative q) (Multiplicative.toAdd.injective ?_)
  refine (Homology.toAdd_hurewiczMap x₀ _).trans (Eq.trans ?_ (Homology.toAdd_hurewiczMap _ _).symm)
  refine Eq.trans (congrArg (fun g => Hurewicz.loopClass _ x₀ (Additive.ofMul g)) h3.symm) h1

section Quotient

variable {E : Type u} [TopologicalSpace E]
  [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E] {r : C(E, X)}

/-- The quotient of the maximal abelian covering by the kernel of a homomorphism `q` onto `G` is
the covering associated with `q`. -/
theorem isAssociated_of_isQuotientMap (hr : IsMaximalAbelianCovering r)
    (hq : Function.Surjective q) {f : E → Y} (hf : Topology.IsQuotientMap f)
    (hpf : ∀ e, p (f e) = r e) (hqf : ∀ c e, f (c +ᵥ e) = q c +ᵥ f e)
    (hker : ∀ e e', f e = f e' → ∃ c, q c = 0 ∧ c +ᵥ e = e') : IsAssociated q p := by
  have hE := hr.2.1
  have hvadd := hr.1.toContinuousConstVAdd
  have hopen : IsOpenMap f := by
    intro U hU
    rw [← hf.isOpen_preimage]
    have : f ⁻¹' (f '' U) = ⋃ c : {c // q c = 0}, (fun e => c.1 +ᵥ e) ⁻¹' U := by
      ext e
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, Subtype.exists]
      constructor
      · rintro ⟨u, hu, he⟩
        obtain ⟨c, hc, hcu⟩ := hker e u he.symm
        exact ⟨c, hc, by rwa [hcu]⟩
      · rintro ⟨c, hc, hu⟩
        exact ⟨_, hu, by rw [hqf, hc, zero_vadd]⟩
    rw [this]
    exact isOpen_iUnion fun c => hU.preimage (continuous_const_vadd c.1)
  have hquot : IsAddQuotientCoveringMap p G :=
    { toIsQuotientMap := Topology.IsQuotientMap.of_comp hf.continuous p.continuous (by
        have : p ∘ f = r := funext hpf
        rw [this]
        exact hr.1.toIsQuotientMap)
      continuous_const_vadd := by
        intro g
        obtain ⟨c, rfl⟩ := hq g
        rw [hf.continuous_iff]
        have : (fun y => q c +ᵥ y) ∘ f = fun e => f (c +ᵥ e) := funext fun e => (hqf c e).symm
        rw [this]
        exact hf.continuous.comp (continuous_const_vadd c)
      apply_eq_iff_mem_orbit := by
        intro y₁ y₂
        obtain ⟨e₁, rfl⟩ := hf.surjective y₁
        obtain ⟨e₂, rfl⟩ := hf.surjective y₂
        rw [hpf, hpf, AddAction.mem_orbit_iff]
        constructor
        · intro h
          obtain ⟨c, hc⟩ := hr.exists_vadd_eq h.symm
          exact ⟨q c, by rw [← hqf, hc]⟩
        · rintro ⟨g, hg⟩
          obtain ⟨c, rfl⟩ := hq g
          rw [← hqf] at hg
          rw [← hpf, ← hg, hpf, hr.apply_vadd]
      disjoint := by
        intro y
        obtain ⟨e, rfl⟩ := hf.surjective y
        obtain ⟨U, hU, hdis⟩ := hr.1.disjoint e
        refine ⟨f '' U, hopen.image_mem_nhds hU, ?_⟩
        rintro g ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, ⟨v, hv, hvu⟩⟩
        obtain ⟨c, rfl⟩ := hq g
        obtain ⟨d, hd, hdv⟩ := hker _ _ ((hqf c u).trans hvu.symm)
        rw [vadd_vadd] at hdv
        have h0 := congrArg q (hdis (d + c) ⟨v, ⟨u, hu, hdv⟩, hv⟩)
        rwa [map_add, hd, zero_add, map_zero] at h0 }
  refine isAssociated_iff.2 ⟨hquot, hf.surjective.pathConnectedSpace hf.continuous, ?_⟩
  intro σ g hσ
  obtain ⟨e, he⟩ := hf.surjective (σ (stdSimplex.vertex 0))
  let φ : C(stdSimplex ℝ (Fin 2), unitInterval) :=
    ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩
  let ψ : C(unitInterval, stdSimplex ℝ (Fin 2)) :=
    ⟨stdSimplexHomeomorphUnitInterval.symm, stdSimplexHomeomorphUnitInterval.symm.continuous⟩
  have hψφ : ∀ s, ψ (φ s) = s := stdSimplexHomeomorphUnitInterval.symm_apply_apply
  have h0 : ((p.comp σ).comp ψ) 0 = r e := by
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, ← hpf, he]
    exact congrArg (fun s => p (σ s)) Hurewicz.homeo_symm_zero
  let τ : C(stdSimplex ℝ (Fin 2), E) :=
    (hr.1.isCoveringMap.liftPath ((p.comp σ).comp ψ) e h0).comp φ
  have hτ : r.comp τ = p.comp σ := ContinuousMap.ext fun s => by
    refine (congrFun (hr.1.isCoveringMap.liftPath_lifts _ e h0) (φ s)).trans ?_
    show p (σ (ψ (φ s))) = p (σ s)
    rw [hψφ]
  have hτ0 : τ (stdSimplex.vertex 0) = e := hr.1.isCoveringMap.liftPath_zero _ e h0
  have hfτ : f ∘ τ = σ := by
    have hconn : PathConnectedSpace (stdSimplex ℝ (Fin 2)) :=
      isPathConnected_iff_pathConnectedSpace.1 ((convex_stdSimplex ℝ (Fin 2)).isPathConnected
        ⟨_, (stdSimplex.vertex (S := ℝ) (0 : Fin 2)).2⟩)
    refine hquot.isCoveringMap.eq_of_comp_eq (hf.continuous.comp τ.continuous) σ.continuous
      (funext fun s => ?_) (stdSimplex.vertex 0) ?_
    · show p (f (τ s)) = p (σ s)
      rw [hpf]
      exact congrArg (fun k => k s) hτ
    · show f (τ _) = _
      rw [hτ0, he]
  have hτ1 : r (τ (stdSimplex.vertex 0)) = r (τ (stdSimplex.vertex 1)) := by
    rw [← hpf, ← hpf]
    show p ((f ∘ τ) _) = p ((f ∘ τ) _)
    rw [hfτ, hσ]
    exact (hquot.map_vadd g).symm
  obtain ⟨c, hc⟩ := hr.exists_vadd_eq hτ1
  obtain ⟨z, hz, hzc⟩ := hr.2.2 τ c hc.symm
  refine ⟨z, by rw [hz, hτ], ?_⟩
  rw [hzc]
  have hcan := hquot.isCancelVAdd
  refine IsCancelVAdd.right_cancel _ _ (σ (stdSimplex.vertex 0)) ?_
  rw [← hσ, ← hfτ]
  show q c +ᵥ f (τ _) = f (τ _)
  rw [← hqf, hc]

/-- The covering associated with a homomorphism `q` is the quotient of the maximal abelian covering
by the kernel of `q`. -/
theorem IsAssociated.exists_isQuotientMap [LocallyPathConnectedSpace X] (h : IsAssociated q p)
    (hr : IsMaximalAbelianCovering r) :
    ∃ f : C(E, Y), Topology.IsQuotientMap f ∧ (∀ e, p (f e) = r e) ∧
      (∀ c e, f (c +ᵥ e) = q c +ᵥ f e) ∧ ∀ e e', f e = f e' → ∃ c, q c = 0 ∧ c +ᵥ e = e' := by
  obtain ⟨hp, hY, hpath⟩ := isAssociated_iff.1 h
  have hE := hr.2.1
  have hEl : LocallyPathConnectedSpace E := hr.isCoveringMap.locallyPathConnectedSpace
  obtain ⟨e₀⟩ := (inferInstance : Nonempty E)
  obtain ⟨y₀, hy₀⟩ := hp.surjective (r e₀)
  have hhol : ∀ {x : X} (y : p ⁻¹' {x}) (γ : FundamentalGroup X x),
      (hp.fundamentalGroupToMulOpposite y γ).unop =
        AddMonoidHom.toMultiplicative q (Homology.hurewiczMap x γ) := by
    rintro x ⟨y, rfl⟩ γ
    exact h.2.2 y γ
  have le : (FundamentalGroup.map r e₀).range ≤
      (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ hy₀).range := by
    have h1 := hp.toMultiplicative.range_mapOfEq ⟨y₀, hy₀⟩ hy₀
    rw [h1]
    intro γ hγ
    have h2 : IsAssociated (AddMonoidHom.id _) r := isAssociated_iff.2 hr
    rw [h2.range_map, MonoidHom.mem_ker] at hγ
    rw [MonoidHom.mem_ker, ← MulOpposite.unop_inj]
    refine (hhol ⟨y₀, hy₀⟩ γ).trans ?_
    have h3 : Homology.hurewiczMap (r e₀) γ = 1 := hγ
    rw [h3, map_one]
    rfl
  obtain ⟨f, ⟨-, hf⟩, -⟩ :=
    hp.isCoveringMap.existsUnique_continuousMap_lifts_of_range_le hy₀ le
  have hpf : ∀ e, p (f e) = r e := congrFun hf
  have hcan := hp.isCancelVAdd
  have hqf : ∀ c e, f (c +ᵥ e) = q c +ᵥ f e := by
    intro c e
    obtain ⟨σ, h0, h1, z, hz, hzc⟩ := hr.exists_loop c e
    have h2 : p (f (c +ᵥ e)) = p (f e) := by rw [hpf, hpf, hr.apply_vadd]
    obtain ⟨g, hg⟩ := AddAction.mem_orbit_iff.1 (hp.apply_eq_iff_mem_orbit.1 h2)
    obtain ⟨z', hz', hzg⟩ := hpath (f.comp σ) g (by
      rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, h0, h1]
      exact hg.symm)
    have h3 : p.comp (f.comp σ) = r.comp σ := ContinuousMap.ext fun s => hpf (σ s)
    rw [h3] at hz'
    rw [Torsion.iCycles_injective _ 1 (hz'.trans hz.symm), hzc] at hzg
    rw [hzg]
    exact hg.symm
  refine ⟨f, ?_, hpf, hqf, fun e e' hee => ?_⟩
  · have hloc : IsLocalHomeomorph f := IsLocalHomeomorph.of_comp
      (by rw [hf]; exact hr.isCoveringMap.isLocalHomeomorph) hp.isCoveringMap.isLocalHomeomorph
      f.continuous
    refine hloc.isOpenMap.isQuotientMap f.continuous fun y => ?_
    obtain ⟨e, he⟩ := hr.surjective (p y)
    obtain ⟨g, hg⟩ := AddAction.mem_orbit_iff.1 (hp.apply_eq_iff_mem_orbit.1
      (he.symm.trans (hpf e).symm))
    obtain ⟨c, rfl⟩ := h.surjective g
    exact ⟨c +ᵥ e, by rw [hqf, hg]⟩
  · obtain ⟨c, hc⟩ := hr.exists_vadd_eq (x := e) (y := e') (by rw [← hpf, ← hpf, hee])
    refine ⟨c, ?_, hc⟩
    rw [← hc, hqf] at hee
    exact IsCancelVAdd.right_cancel _ _ (f e) (by rw [← hee, zero_vadd])

end Quotient

end Published2.AbelianCovering
