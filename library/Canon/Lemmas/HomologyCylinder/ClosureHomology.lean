/-
The first homology of the closure of a homology cylinder acting trivially on `H`.
-/
import Canon.Lemmas.Covering.CircleMapRealisation
import Canon.Lemmas.HomologyCylinder.ClosureManifold
import Canon.Lemmas.HomologyCylinder.JohnsonHom
import Canon.Lemmas.HomologyCylinder.Stallings
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.Surface.FirstHomology
import Canon.Lemmas.Surface.OneBoundaryType
import Canon.Lemmas.TopManifold.LocalConnectivity
import Canon.Lemmas.Topology.BruschlinskySurgery
import Mathlib.Topology.TietzeExtension

/-!
# The first homology of the closure

For a homology cylinder `M` the map `H → H₁(M̂)` is onto: a covering of `M̂` whose holonomy
kills the image of `M` has a lift of `M → M̂`, which takes equal values at the identified points
and so is a section.  When the two embeddings agree on `H` it is also injective: a map to the
circle on `M` can be changed by a homotopy so that it descends to `M̂`, as its two restrictions
to `Σ` differ by the exponential of a real function that vanishes on `∂Σ`.

## Main results

* `HomologyCylinder.closurePlus_surjective`: `H → H₁(M̂)` is surjective.
* `HomologyCylinder.exists_homotopic_comp_toClosure`: the descent of maps to the circle.
* `HomologyCylinder.closurePlus_bijective`: it is bijective on the first Johnson term.
-/

open CategoryTheory AlgebraicTopology TopManifold Set

noncomputable section

namespace HomologyCylinder

variable {g : ℕ} {S : Surface.OneBoundary g} (M : HomologyCylinder S)

/-- The closure is path connected. -/
theorem pathConnectedSpace_closure : PathConnectedSpace M.Closure :=
  have := M.pathConnectedSpace_carrier
  M.toClosure_surjective.pathConnectedSpace M.toClosure.continuous

/-- The closure is a manifold. -/
theorem isTopologicalManifold_closure : IsTopologicalManifold 3 M.Closure :=
  (isClosedManifold_iff_isTopologicalManifold.1 M.isClosedManifold_closure).1

/-- The class of a loop of `Σ` pushed into the closure. -/
theorem closurePlus_homologyClass (γ : FundamentalGroup S.carrier S.basepoint) :
    M.closurePlus (S.homologyClass γ) = Hurewicz.loopClass (coeffEquiv.{0} ℤ)
      (M.toClosure (M.plus S.basepoint))
      (Additive.ofMul (FundamentalGroup.map M.toClosure _ (M.piPlus γ))) := by
  refine (Hurewicz.loopClass_map (coeffEquiv.{0} ℤ) (M.toClosure.comp M.plus) S.basepoint
    (Additive.ofMul γ)).trans ?_
  induction γ using Path.Homotopic.Quotient.ind with | mk γ => rfl

/-- **`H → H₁(M̂)` is surjective**, for every homology cylinder. -/
theorem closurePlus_surjective : Function.Surjective M.closurePlus := by
  have := M.pathConnectedSpace_carrier
  have := M.pathConnectedSpace_closure
  have := M.isTopologicalManifold.locallyPathConnectedSpace
  have := M.isTopologicalManifold_closure.locallyPathConnectedSpace
  have := Surface.IsOfType.pathConnectedSpace S.isOfType
  let q₀ := M.toClosure (M.plus S.basepoint)
  let π := QuotientAddGroup.mk' M.closurePlus.toAddMonoidHom.range
  let φ : FundamentalGroup M.Closure q₀ →* Multiplicative _ :=
    AddMonoidHom.toMultiplicativeRight (π.comp (Hurewicz.loopClass (coeffEquiv.{0} ℤ) q₀))
  obtain ⟨E, _, _, p, hp, e, he⟩ :=
    exists_isQuotientCoveringMap_fundamentalGroupToMulOpposite_eq
      ((MulOpposite.opMulEquiv).toMonoidHom.comp φ)
      M.isTopologicalManifold_closure.semilocallySimplyConnected
  -- the holonomy kills the loops of `M`
  have hφ : ∀ α : FundamentalGroup M.carrier (M.plus S.basepoint),
      φ (FundamentalGroup.map M.toClosure _ α) = 1 := by
    intro α
    have := M.isIso_plus 1
    obtain ⟨h, hh⟩ := (ConcreteCategory.bijective_of_isIso
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom M.plus))).2
      (Hurewicz.loopClass (coeffEquiv.{0} ℤ) (M.plus S.basepoint) (Additive.ofMul α))
    have h1 : M.closurePlus h = Hurewicz.loopClass (coeffEquiv.{0} ℤ) q₀
        (Additive.ofMul (FundamentalGroup.map M.toClosure _ α)) := by
      refine Eq.trans ?_
        (Hurewicz.loopClass_map (coeffEquiv.{0} ℤ) M.toClosure _ (Additive.ofMul α))
      refine Eq.trans ?_ (congrArg ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom M.toClosure)).hom) hh)
      exact congrArg (fun Φ => ModuleCat.Hom.hom Φ h)
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map_comp
          (TopCat.ofHom M.plus) (TopCat.ofHom M.toClosure))
    refine Multiplicative.toAdd.injective ?_
    exact (QuotientAddGroup.eq_zero_iff _).2 ⟨h, h1⟩
  -- the lift of `M → M̂` descends to a section
  obtain ⟨L, ⟨hL0, hL⟩, -⟩ := hp.isCoveringMap.existsUnique_continuousMap_lifts_of_range_le
    (f := M.toClosure) (a₀ := M.plus S.basepoint) (e₀ := e.1) e.2 (by
      rintro _ ⟨α, rfl⟩
      refine (hp.ker_monodromyPerm e).le ?_
      rw [← hp.ker_fundamentalGroupToMulOpposite, MonoidHom.mem_ker, he, MonoidHom.comp_apply,
        hφ α, map_one])
  have heq : ∀ x, L (M.plus x) = L (M.minus x) := congrFun
    (hp.isCoveringMap.eq_of_comp_eq (L.continuous.comp M.plus.continuous)
      (L.continuous.comp M.minus.continuous) (funext fun x => by
        change p (L (M.plus x)) = p (L (M.minus x))
        rw [show p (L (M.plus x)) = M.toClosure (M.plus x) from congrFun hL _,
          show p (L (M.minus x)) = M.toClosure (M.minus x) from congrFun hL _]
        exact toClosure_eq_iff.2 (Or.inr ⟨x, Or.inl ⟨rfl, rfl⟩⟩)) S.basepoint
      (congrArg L (M.eq_on_boundary _ S.basepoint_mem)))
  let s : C(M.Closure, E) := ⟨Quot.lift L (by rintro a b ⟨x, rfl, rfl⟩; exact heq x),
    continuous_quot_lift _ L.continuous⟩
  have hs : ∀ z, p (s z) = z := fun z => by
    obtain ⟨a, rfl⟩ := M.toClosure_surjective z
    exact congrFun hL a
  intro y
  obtain ⟨β, hβ⟩ := Hurewicz.loopClass_surjective (coeffEquiv.{0} ℤ) q₀ y
  induction β using Additive.rec with | ofMul β =>
  have hβ1 : φ β = 1 := by
    induction β using Path.Homotopic.Quotient.ind with | mk β =>
    have hmon : hp.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk β) e = e :=
      hp.isCoveringMap.monodromy_eq_of_map_eq
        (Γ := Path.Homotopic.Quotient.mk ((β.map s.continuous).cast hL0.symm hL0.symm))
        (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => hs (β t))))
    have h := hp.fundamentalGroupToMulOpposite_eq_one_iff.2 hmon
    rw [he] at h
    exact MulOpposite.opMulEquiv.injective (h.trans (map_one _).symm)
  obtain ⟨h, hh⟩ := (QuotientAddGroup.eq_zero_iff _).1 (congrArg Multiplicative.toAdd hβ1)
  exact ⟨h, hh.trans hβ⟩

/-- On the first Johnson term the two embeddings send a loop to the same homology class. -/
theorem loopClass_piPlus_eq_piMinus (h1 : M.InJohnsonTerm 2)
    (γ : FundamentalGroup S.carrier S.basepoint) :
    Hurewicz.loopClass (coeffEquiv.{0} ℤ) (M.plus S.basepoint) (Additive.ofMul (M.piPlus γ)) =
      Hurewicz.loopClass (coeffEquiv.{0} ℤ) (M.plus S.basepoint)
        (Additive.ofMul (M.piMinus γ)) := by
  have := M.pathConnectedSpace_carrier
  rw [Hurewicz.loopClass_eq_iff]
  have h : (QuotientGroup.mk (M.piPlus γ) : _ ⧸ (⊤ : Subgroup _).lowerCentralSeries 1) =
      QuotientGroup.mk (M.piMinus γ) := DFunLike.congr_fun h1 (QuotientGroup.mk γ)
  exact QuotientGroup.eq.2 (QuotientGroup.eq.1 h)

/-- **Descent of maps to the circle.**  On the first Johnson term every map of `M` to the circle
is homotopic to the composite of `M → M̂` with a map of `M̂` to the circle. -/
theorem exists_homotopic_comp_toClosure (h1 : M.InJohnsonTerm 2) (f : C(M.carrier, Circle)) :
    ∃ F : C(M.Closure, Circle), f.Homotopic (F.comp M.toClosure) := by
  classical
  have := M.compactSpace
  have := M.isTopologicalManifold.t2Space
  have := M.pathConnectedSpace_carrier
  have := Surface.IsOfType.pathConnectedSpace S.isOfType
  have := S.isOfType.locallyPathConnectedSpace
  have := S.isOfType.compactSpace
  let W := (Circle.fundamentalGroupEquiv (f (M.plus S.basepoint))).toMonoidHom.comp
    (FundamentalGroup.map f (M.plus S.basepoint))
  have key : ∀ {z : M.carrier} (hz : M.minus S.basepoint = z)
      (γ : FundamentalGroup S.carrier S.basepoint),
      Circle.fundamentalGroupEquiv (f z)
        (FundamentalGroup.map f z (FundamentalGroup.mapOfEq M.minus hz γ)) =
      Circle.fundamentalGroupEquiv ((f.comp M.minus) S.basepoint)
        (FundamentalGroup.map (f.comp M.minus) S.basepoint γ) := by
    rintro z rfl γ
    rw [FundamentalGroup.mapOfEq_rfl]
    induction γ using Path.Homotopic.Quotient.ind with | mk γ => rfl
  -- the quotient of the two restrictions has a logarithm
  have hW : ∀ γ, W (M.piPlus γ) = W (M.piMinus γ) := fun γ => by
    have h := (Hurewicz.loopClass_eq_iff (coeffEquiv.{0} ℤ) _ _ _).1
      (M.loopClass_piPlus_eq_piMinus h1 γ)
    simpa using congrArg (Abelianization.lift W) h
  obtain ⟨e, he⟩ := Circle.exists_lift_of_forall_map_eq_one
    ((f.comp M.plus) * (f.comp M.minus)⁻¹) S.basepoint fun γ => by
      apply (Circle.fundamentalGroupEquiv _).injective
      rw [Circle.fundamentalGroupEquiv_map_mul, Circle.fundamentalGroupEquiv_map_inv', map_one,
        mul_inv_eq_one]
      refine Eq.trans ?_ ((hW γ).trans (key (M.eq_on_boundary _ S.basepoint_mem).symm γ))
      induction γ using Path.Homotopic.Quotient.ind with | mk γ => rfl
  have he' : ∀ x, Circle.exp (e x) = f (M.plus x) * (f (M.minus x))⁻¹ := fun x => he x
  -- it is constant on the boundary circle, hence may be taken to vanish there
  obtain ⟨c, -, hcb⟩ := S.isOfType.exists_boundaryCircle S.basepoint_mem
  have hb : IsPreconnected S.boundary := by
    rw [show S.boundary = range c from hcb.1.symm]
    exact isPreconnected_range c.continuous
  obtain ⟨c₀, hc₀, hec⟩ := Bruschlinsky.exists_sub_eq_of_isPreconnected hb e.continuous.continuousOn
    (continuousOn_const (c := (0 : ℝ))) fun x hx => by
      rw [he' x, M.eq_on_boundary x hx, mul_inv_cancel, Circle.exp_zero]
  let e' : C(S.carrier, ℝ) := e - ContinuousMap.const _ c₀
  have he'b : ∀ x ∈ S.boundary, e' x = 0 := fun x hx => by
    have h := hec x hx
    simp [e'] at h ⊢
    linarith
  -- the function on the boundary of `M`
  have : Nonempty S.carrier := ⟨S.basepoint⟩
  let k : M.carrier → ℝ := fun y =>
    if y ∈ range M.plus then e' (Function.invFun M.plus y) else 0
  have hkp : ∀ x, k (M.plus x) = e' x := fun x => by
    simp only [k, mem_range_self, if_true,
      Function.leftInverse_invFun M.isEmbedding_plus.injective x]
  have hkm : ∀ x, k (M.minus x) = 0 := fun x => by
    by_cases h : M.minus x ∈ range M.plus
    · obtain ⟨y, hy⟩ := h
      obtain ⟨rfl, hyb⟩ := eq_and_mem_boundary_of_plus_eq_minus hy
      rw [← hy, hkp, he'b y hyb]
    · simp only [k, h, if_false]
  have hk : ContinuousOn k (range M.plus ∪ range M.minus) := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isCompact_range M.plus.continuous).isClosed
      (isCompact_range M.minus.continuous).isClosed
    · rw [← image_univ, M.isEmbedding_plus.isInducing.continuousOn_image_iff]
      exact e'.continuous.continuousOn.congr fun x _ => hkp x
    · exact continuousOn_const.congr fun y hy => by
        obtain ⟨x, rfl⟩ := hy
        exact hkm x
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq
    ((isCompact_range M.plus.continuous).union (isCompact_range M.minus.continuous)).isClosed
    ⟨_, continuousOn_iff_continuous_domRestrict.1 hk⟩
  have hGk : ∀ y ∈ range M.plus ∪ range M.minus, G y = k y := fun y hy =>
    DFunLike.congr_fun hG ⟨y, hy⟩
  let f' : C(M.carrier, Circle) := ⟨fun m => f m * Circle.exp (-G m), by fun_prop⟩
  have hf' : ∀ x, f' (M.plus x) = f' (M.minus x) := fun x => by
    change f (M.plus x) * Circle.exp (-G (M.plus x)) = f (M.minus x) * Circle.exp (-G (M.minus x))
    rw [hGk _ (Or.inl ⟨x, rfl⟩), hGk _ (Or.inr ⟨x, rfl⟩), hkp, hkm, neg_zero, Circle.exp_zero,
      mul_one, Circle.exp_neg]
    simp only [e', ContinuousMap.sub_apply, ContinuousMap.const_apply, Circle.exp_sub, hc₀,
      div_one, he']
    rw [mul_inv_rev, inv_inv, mul_left_comm, mul_inv_cancel, mul_one]
  refine ⟨⟨Quot.lift f' (by rintro a b ⟨x, rfl, rfl⟩; exact hf' x),
      continuous_quot_lift _ f'.continuous⟩,
    ⟨{ toFun := fun p => f p.2 * Circle.exp (-((p.1 : ℝ) * G p.2))
       continuous_toFun := by fun_prop
       map_zero_left := fun m => by simp
       map_one_left := fun m => by
         change f m * Circle.exp (-((1 : ℝ) * G m)) = f m * Circle.exp (-G m)
         rw [one_mul] }⟩⟩

/-- **`H → H₁(M̂)` is bijective** on the first Johnson term. -/
theorem closurePlus_bijective (h1 : M.InJohnsonTerm 2) : Function.Bijective M.closurePlus := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, M.closurePlus_surjective⟩
  have := M.compactSpace
  have := M.isTopologicalManifold.t2Space
  have := M.pathConnectedSpace_carrier
  have := M.pathConnectedSpace_closure
  have := M.isTopologicalManifold.locallyPathConnectedSpace
  have := Surface.IsOfType.pathConnectedSpace S.isOfType
  obtain ⟨b⟩ := S.isOfType.nonempty_addEquiv_abelianization (m := 0) S.basepoint
  have := M.isIso_plus 1
  let Ψ := (LinearEquiv.ofBijective _ (ConcreteCategory.bijective_of_isIso
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
      (TopCat.ofHom M.plus)))).toAddEquiv
  let B := (Hurewicz.hurewiczAddEquiv (coeffEquiv.{0} ℤ) S.basepoint).symm.trans b
  apply B.injective
  funext i
  refine Eq.trans ?_ (congrFun B.map_zero i).symm
  obtain ⟨γ, rfl⟩ := S.homologyClass_surjective x
  -- a map of `M` to the circle with the winding numbers of the coordinate
  let u := ((Pi.evalAddMonoidHom (fun _ => ℤ) i).comp B.toAddMonoidHom).comp
    (Ψ.symm.toAddMonoidHom.comp (Hurewicz.loopClass (coeffEquiv.{0} ℤ) (M.plus S.basepoint)))
  obtain ⟨f, hf⟩ := Circle.exists_fundamentalGroupEquiv_map_eq
    M.isTopologicalManifold.semilocallySimplyConnected (AddMonoidHom.toMultiplicativeRight u)
  obtain ⟨F, H⟩ := M.exists_homotopic_comp_toClosure h1 f
  rw [M.closurePlus_homologyClass, Hurewicz.loopClass_eq_zero_iff] at hx
  have h0 := Abelianization.commutator_subset_ker
    ((Circle.fundamentalGroupEquiv (F (M.toClosure (M.plus S.basepoint)))).toMonoidHom.comp
      (FundamentalGroup.map F _)) hx
  have h0' : Circle.fundamentalGroupEquiv (F (M.toClosure (M.plus S.basepoint)))
      (FundamentalGroup.map (F.comp M.toClosure) _ (M.piPlus γ)) = 1 := by
    refine Eq.trans ?_ h0
    induction M.piPlus γ using Path.Homotopic.Quotient.ind with | mk α => rfl
  have hu : u (Additive.ofMul (M.piPlus γ)) = 0 := by
    refine congrArg Multiplicative.toAdd ((hf (M.piPlus γ)).symm.trans ?_)
    rw [Circle.fundamentalGroupEquiv_map_eq_of_homotopic H]
    exact h0'
  have hΨ : Ψ.symm (Hurewicz.loopClass (coeffEquiv.{0} ℤ) (M.plus S.basepoint)
      (Additive.ofMul (M.piPlus γ))) = S.homologyClass γ :=
    Ψ.symm_apply_eq.2
      (Hurewicz.loopClass_map (coeffEquiv.{0} ℤ) M.plus S.basepoint (Additive.ofMul γ)).symm
  rw [← hΨ]
  exact hu

end HomologyCylinder
