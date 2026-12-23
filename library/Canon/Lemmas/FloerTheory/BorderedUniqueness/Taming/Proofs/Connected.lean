/-
The first circle of a weak compression body does not separate the surface.
-/
import Canon.Lemmas.Bordism.MaslovSum
import Canon.Lemmas.Bordism.SurfaceRealClasses
import Canon.Lemmas.Duality.OrientationPullback
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.EndClasses
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.SeparatingCircle
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Weak
import Canon.Lemmas.SingularCohomology.One
import Canon.Lemmas.SingularCohomology.SphereFactor
import Canon.Lemmas.Surface.FirstHomology
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.TopManifold.DomainImage
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.TopManifold.OrientationChains
import Canon.Lemmas.Topology.BruschlinskyPairing

/-!
# The first circle does not separate

Let `W` be a weak compression body with a surface of genus `n + 2` and `n + 1` circles.  At most
half of the first cohomology of its boundary, a space of dimension `2 (n + 2) + 2`, extends over
it.  A separating circle has degree zero under every map to the circle, so if the first circle
separated, the classes with degree zero on the other `n` circles would extend and give `n + 4`
independent ones, one too many.

Route: half lives, half dies.

## Main results

* `FloerTheory.BorderedUniqueness.IsWeakCompressionBody.isConnected_compl`.
-/

open Set Function Topology Module AlgebraicTopology BorderedFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-! ### First cohomology of surfaces -/

/-- The first rational cohomology of a closed surface of genus `g` has dimension at most `2 g`. -/
private theorem finrank_singularCohomology_one_le {X : Type} [TopologicalSpace X] {g : ℕ}
    (hX : Surface.IsOfType X g 0 0) :
    FiniteDimensional ℚ (singularCohomologyB ℚ X ℚ 1) ∧
      finrank ℚ (singularCohomologyB ℚ X ℚ 1) ≤ 2 * g := by
  have := hX.pathConnectedSpace
  obtain ⟨x⟩ := hX.nonempty
  obtain ⟨a, ha⟩ := hX.exists_closure_range_eq_top_of_closed x
  choose γ hγ using fun i => QuotientGroup.mk_surjective (a i)
  let L : singularCohomologyB ℚ X ℚ 1 →ₗ[ℚ] (Fin (2 * g) → ℚ) :=
    { toFun := fun c i => singularCohomologyOneEquivHom ℚ X ℚ x c (Additive.ofMul (γ i))
      map_add' := fun c d => funext fun i => by simp
      map_smul' := fun r c => funext fun i => by simp }
  have hL : Injective L := (injective_iff_map_eq_zero L).2 fun c hc => by
    refine (singularCohomologyOneEquivHom ℚ X ℚ x).map_eq_zero_iff.1 ?_
    set f := singularCohomologyOneEquivHom ℚ X ℚ x c
    let F : Abelianization (FundamentalGroup X x) →* Multiplicative ℚ :=
      Abelianization.lift (MonoidHom.toAdditiveLeft.symm f)
    have hF : F = 1 := MonoidHom.eq_of_eqOn_dense ha fun _ ⟨i, hi⟩ => by
      rw [← hi, ← hγ i]
      show Multiplicative.ofAdd (f (Additive.ofMul (γ i))) = 1
      rw [show f (Additive.ofMul (γ i)) = 0 from congrFun hc i, ofAdd_zero]
    exact AddMonoidHom.ext fun p =>
      congrArg Multiplicative.toAdd (DFunLike.congr_fun hF (Abelianization.of p.toMul))
  exact ⟨FiniteDimensional.of_injective L hL,
    (LinearMap.finrank_le_finrank_of_injective hL).trans_eq (by simp)⟩

/-- The class of the circle. -/
private def circleClass : singularCohomologyB ℚ Circle ℚ 1 :=
  (singularCohomologyOneCircle ℚ ℚ).symm 1

/-- Independent classes of maps to the circle pull independent classes back from the circle. -/
private theorem linearIndependent_map_circleClass {X : Type} [TopologicalSpace X]
    [PathConnectedSpace X] [LocallyPathConnectedSpace X] {ι : Type*} {u : ι → C(X, Circle)}
    (hu : LinearIndependent ℤ fun i => Bruschlinsky.cls (u i)) :
    LinearIndependent ℚ fun i => singularCohomologyB.map ℚ ℚ 1 (u i) circleClass := by
  obtain ⟨x⟩ := PathConnectedSpace.nonempty (X := X)
  -- windings as rational homomorphisms
  let Φ : Bruschlinsky.H1 X →+ (Additive (FundamentalGroup X x) →+ ℚ) :=
    AddMonoidHom.mk' (fun h => (Int.castAddHom ℚ).comp ((Bruschlinsky.loopPairing x h).comp
      (MonoidHom.toAdditive Abelianization.of)))
      fun h k => AddMonoidHom.ext fun p => by simp
  have hΦ : LinearMap.ker Φ.toIntLinearMap = ⊥ := LinearMap.ker_eq_bot'.2 fun h hh => by
    refine Bruschlinsky.eq_zero_of_loopPairing_eq_zero x h fun b => ?_
    obtain ⟨p, hp⟩ := QuotientGroup.mk_surjective b.toMul
    have h1 : ((Bruschlinsky.loopPairing x h (Additive.ofMul (Abelianization.of p)) : ℤ) : ℚ) =
        0 := DFunLike.congr_fun hh (Additive.ofMul p)
    rw [show b = Additive.ofMul (Abelianization.of p) from congrArg Additive.ofMul hp.symm]
    exact_mod_cast h1
  have hv : LinearIndependent ℚ fun i => Φ (Bruschlinsky.cls (u i)) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).1 (hu.map' Φ.toIntLinearMap hΦ)
  -- the constants
  let f : ∀ z : Circle, Additive (FundamentalGroup Circle z) →+ ℚ := fun z =>
    singularCohomologyOneEquivHom ℚ Circle ℚ z circleClass
  let w : Circle → ℚ := fun z =>
    f z (Additive.ofMul ((Circle.fundamentalGroupEquiv z).symm (Multiplicative.ofAdd 1)))
  have hf : ∀ z p, f z p =
      w z * ((Multiplicative.toAdd (Circle.fundamentalGroupEquiv z p.toMul) : ℤ) : ℚ) := by
    intro z p
    set m := Multiplicative.toAdd (Circle.fundamentalGroupEquiv z p.toMul) with hm
    have hp : p = m • Additive.ofMul
        ((Circle.fundamentalGroupEquiv z).symm (Multiplicative.ofAdd 1)) := by
      refine Additive.toMul.injective ((Circle.fundamentalGroupEquiv z).injective ?_)
      rw [toMul_zsmul, map_zpow, toMul_ofMul, MulEquiv.apply_symm_apply, ← ofAdd_zsmul, smul_eq_mul,
        mul_one, hm, ofAdd_toAdd]
    rw [hp, map_zsmul, zsmul_eq_mul]
    exact mul_comm _ _
  have hw : ∀ z, w z ≠ 0 := fun z hz => by
    have : f z = 0 := AddMonoidHom.ext fun p => by rw [hf, hz, zero_mul, AddMonoidHom.zero_apply]
    have h0 : circleClass = 0 :=
      (singularCohomologyOneEquivHom ℚ Circle ℚ z).map_eq_zero_iff.1 this
    exact one_ne_zero ((singularCohomologyOneCircle ℚ ℚ).symm.map_eq_zero_iff.1 h0)
  refine ((singularCohomologyOneEquivHom ℚ X ℚ x).toLinearMap.linearIndependent_iff
    (LinearEquiv.ker _)).1 ?_
  have hmap : ∀ i, singularCohomologyOneEquivHom ℚ X ℚ x
      (singularCohomologyB.map ℚ ℚ 1 (u i) circleClass) =
      w (u i x) • Φ (Bruschlinsky.cls (u i)) := fun i => AddMonoidHom.ext fun p => by
    rw [singularCohomologyOneEquivHom_map, AddMonoidHom.comp_apply, AddMonoidHom.smul_apply]
    exact hf _ _
  have h2 := hv.units_smul fun i => Units.mk0 (w (u i x)) (hw _)
  show LinearIndependent ℚ fun i => singularCohomologyOneEquivHom ℚ X ℚ x
    (singularCohomologyB.map ℚ ℚ 1 (u i) circleClass)
  rw [funext hmap]
  exact h2

/-! ### The boundary of a weak compression body -/

/-- The torus of a bordered structure. -/
private theorem exists_torus_embedding {M : Type*} [TopologicalSpace M] [T2Space M] {bd : Set M}
    {φ : ℝ × ℝ → M} (hφ : IsBorderedStructure bd φ) :
    ∃ T : Circle × Circle → M, IsEmbedding T ∧ range T = bd := by
  let s : ℝ → Circle := fun t => Circle.exp (2 * π * t)
  have hs : IsOpenQuotientMap s :=
    IsOpenQuotientMap.comp ⟨Circle.exp_surjective, Circle.exp.continuous,
      isLocalHomeomorph_circleExp.isOpenMap⟩
      (Homeomorph.mulLeft₀ (2 * π) Real.two_pi_pos.ne').isOpenQuotientMap
  have hse : ∀ a b, s a = s b ↔ ∃ i : ℤ, a = b + i := fun a b => by
    refine Circle.exp_eq_exp.trans (exists_congr fun i => ?_)
    rw [show 2 * π * b + (i : ℝ) * (2 * π) = 2 * π * (b + i) by ring]
    exact mul_right_inj' Real.two_pi_pos.ne'
  have hq : IsQuotientMap (Prod.map s s) := (hs.prodMap hs).isQuotientMap
  have hfac : FactorsThrough φ (Prod.map s s) := fun x y hxy => by
    obtain ⟨i, hi⟩ := (hse _ _).1 (congrArg Prod.fst hxy)
    obtain ⟨j, hj⟩ := (hse _ _).1 (congrArg Prod.snd hxy)
    exact (hφ.apply_eq_iff x y).2 ⟨i, j, Prod.ext hi hj⟩
  let q : C(ℝ × ℝ, Circle × Circle) := ⟨Prod.map s s, hq.continuous⟩
  have hq' : IsQuotientMap q := hq
  let T : C(Circle × Circle, M) := hq'.lift ⟨φ, hφ.continuous⟩ hfac
  have hT : ∀ x, T (Prod.map s s x) = φ x := fun x =>
    ContinuousMap.congr_fun (hq'.lift_comp ⟨φ, hφ.continuous⟩ hfac) x
  refine ⟨T, (T.continuous.isClosedEmbedding fun p q hpq => ?_).isEmbedding, ?_⟩
  · obtain ⟨x, rfl⟩ := hq.surjective p
    obtain ⟨y, rfl⟩ := hq.surjective q
    rw [hT, hT] at hpq
    obtain ⟨i, j, hij⟩ := (hφ.apply_eq_iff x y).1 hpq
    exact Prod.ext ((hse _ _).2 ⟨i, congrArg Prod.fst hij⟩)
      ((hse _ _).2 ⟨j, congrArg Prod.snd hij⟩)
  · rw [← hφ.range_eq, ← funext hT]
    exact (hq.surjective.range_comp T).symm

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {φ : ℝ × ℝ → M} {n : ℕ} {W S : Set M} {l : Fin 2 → Circle → M}

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- The interior of a weak compression body is oriented. -/
private theorem exists_isOrientation_interior {bd : Set M} {k : ℕ} {a : Fin k → Circle → M}
    (hφ : IsBorderedStructure bd φ) (h : IsWeakCompressionBody bd φ k W S a l) :
    ∃ O : singularChain ↥(TopManifold.boundary 3 W)ᶜ (2 + 1) →
      ↥(TopManifold.boundary 3 W)ᶜ → Prop, IsOrientation O := by
  obtain ⟨o⟩ := hφ.orientable
  obtain ⟨O, hO, -⟩ := TopManifold.Orientation.exists_isOrientation (d := 2)
    hφ.isTopologicalManifold o
  have hmem : ∀ x : ↥(TopManifold.boundary 3 W)ᶜ,
      ((x : W) : M) ∈ TopManifold.manifoldInterior 3 M := fun x => by
    intro _ hb
    rw [hφ.boundary_eq] at hb
    obtain ⟨y, hy, hyx⟩ := h.boundary_eq.ge (mem_union_right S hb)
    exact x.2 (Subtype.ext hyx ▸ hy)
  let p : C(↥(TopManifold.boundary 3 W)ᶜ, ↥(TopManifold.manifoldInterior 3 M)) :=
    ⟨fun x => ⟨_, hmem x⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  have hinj : Injective p := fun x y hxy =>
    Subtype.ext (Subtype.ext (congrArg Subtype.val hxy :))
  have heq : (TopManifold.boundary 3 W)ᶜ = TopManifold.manifoldInterior 3 W :=
    Set.ext fun x => ⟨fun hx _ => hx, fun hx => hx⟩
  have hcharts : ∀ x : ↥(TopManifold.boundary 3 W)ᶜ,
      ∃ e : OpenPartialHomeomorph ↥(TopManifold.boundary 3 W)ᶜ (EuclideanSpace ℝ (Fin 3)),
        x ∈ e.source := fun x => by
    obtain ⟨e, he⟩ := h.isTopologicalManifold.exists_chart_manifoldInterior
      (Homeomorph.setCongr heq x)
    exact ⟨(Homeomorph.setCongr heq).toOpenPartialHomeomorph.trans e, mem_univ _, he⟩
  have hopen := TopManifold.isOpenMap_of_injective_of_euclidean_charts hcharts
    hφ.isTopologicalManifold.exists_chart_manifoldInterior p.continuous hinj
  exact ⟨_, hO.pullback
    (IsOpenEmbedding.of_continuous_injective_isOpenMap p.continuous hinj hopen).isLocalHomeomorph⟩

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- **The first circle of a weak compression body does not separate the surface.** -/
theorem IsWeakCompressionBody.isConnected_compl {a : Fin (n + 1) → Circle → M}
    (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ)
    (h : IsWeakCompressionBody ((𝓡∂ 3).boundary M) φ (n + 1) W S a l) :
    IsConnected (S \ range (a 0)) := by
  refine ⟨⟨l 0 1, (h.curve_isEmbedding.2 0).2 (mem_range_self _),
    disjoint_right.1 (h.curve_disjoint.2.1 0 0) (mem_range_self _)⟩, ?_⟩
  by_contra hsep
  have hS := h.isOfType
  have := hS.compactSpace
  have := hS.pathConnectedSpace
  have := hS.locallyPathConnectedSpace
  let A : Fin (n + 1) → C(Circle, S) := fun i =>
    ⟨fun t => ⟨a i t, (h.curve_isEmbedding.1 i).2 (mem_range_self t)⟩,
      (h.curve_isEmbedding.1 i).1.continuous.subtype_mk _⟩
  have hsep' : ¬IsPreconnected (range (A 0))ᶜ := fun hp => hsep <| by
    have himg : Subtype.val '' (range (A 0))ᶜ = S \ range (a 0) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z.2, fun ⟨t, ht⟩ => hz ⟨t, Subtype.ext ht⟩⟩
      · rintro ⟨hy, hya⟩
        exact ⟨⟨y, hy⟩, fun ⟨t, ht⟩ => hya ⟨t, congrArg Subtype.val ht⟩, rfl⟩
    exact himg ▸ hp.image _ continuous_subtype_val.continuousOn
  -- `n + 4` classes of degree zero on all circles
  obtain ⟨hfin, -, hrank⟩ := hS.finrank_H1
  let D : Bruschlinsky.H1 S →ₗ[ℤ] (Fin n → ℤ) :=
    LinearMap.pi fun i => Bruschlinsky.degree (A i.succ)
  have hD : n + 4 ≤ finrank ℤ (LinearMap.ker D) := by
    have h1 := D.finite_and_finrank_eq_of_ker_of_range.2
    have h2 := Submodule.finrank_le (LinearMap.range D)
    rw [hrank rfl] at h1
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h2
    omega
  obtain ⟨c, hc⟩ := exists_linearIndependent_of_le_finrank hD
  choose u hu using fun j => Bruschlinsky.cls_surjective (c j : Bruschlinsky.H1 S)
  have hdeg : ∀ j i, Circle.degree ((u j).comp (A i)) = 0 := fun j i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · exact degree_comp_eq_zero_of_separating hS
        ((h.curve_isEmbedding.1 0).1.codRestrict S _) hsep' (u j)
    · have := congrFun (LinearMap.mem_ker.1 (c j).2) i
      rw [← hu j] at this
      exact this
  choose F hF using fun j => h.exists_extension (u j) fun i => by
    obtain ⟨θ, hθ⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero (hdeg j i)
    refine ⟨θ, fun t x hx => ?_⟩
    rw [show x = A i t from Subtype.ext hx]
    exact hθ t
  -- the boundary
  obtain ⟨T, hT, hTr⟩ := exists_torus_embedding hφ
  obtain ⟨e₁⟩ := FloerAnalysis.SmallGenus.nonempty_homeomorph_standard hS
  obtain ⟨e₂⟩ :=
    FloerAnalysis.SmallGenus.nonempty_homeomorph_standard Surface.isOfType_torus
  have : CompactSpace (Surface.standard (n + 1 + 1)) :=
    isCompact_iff_compactSpace.1 (Surface.isCompact_standard _)
  have : CompactSpace (Surface.standard 1) :=
    isCompact_iff_compactSpace.1 (Surface.isCompact_standard _)
  let P : BordismB.ClosedOrientedManifold 2 :=
    { carrier := Surface.standard (n + 1 + 1)
      orientation := Surface.standardOrientation (n + 1 + 1) }
  let Q : BordismB.ClosedOrientedManifold 2 :=
    { carrier := Surface.standard 1
      orientation := Surface.standardOrientation 1 }
  let f : (P.sum Q).carrier → M := Sum.elim (fun p => (e₁.symm p : M)) fun q => T (e₂.symm q)
  have hfc : Continuous f := (continuous_subtype_val.comp e₁.symm.continuous).sumElim
    (hT.continuous.comp e₂.symm.continuous)
  have hfd : ∀ p q, (e₁.symm p : M) ≠ T (e₂.symm q) := fun p q hpq =>
    disjoint_left.1 h.disjoint_boundary (e₁.symm p).2 (hTr.le (hpq ▸ mem_range_self _))
  have hfi : Injective f :=
    (Subtype.val_injective.comp e₁.symm.injective).sumElim (hT.injective.comp e₂.symm.injective)
      hfd
  have hfr : range f = Subtype.val '' TopManifold.boundary 3 W := by
    rw [h.boundary_eq]
    show range (Sum.elim _ _) = _
    rw [Sum.elim_range, range_comp' (g := T), e₂.symm.surjective.range_eq, image_univ, hTr,
      range_comp' (g := Subtype.val), e₁.symm.surjective.range_eq, image_univ, Subtype.range_coe]
  let e : (P.sum Q).carrier ≃ₜ ↥(TopManifold.boundary 3 W) :=
    ((hfc.isClosedEmbedding hfi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hfr)).trans
      (IsEmbedding.subtypeVal.homeomorphImage _).symm
  have he : ∀ v, ((e v : W) : M) = f v := fun v => by
    have := congrArg Subtype.val ((IsEmbedding.subtypeVal.homeomorphImage
      (TopManifold.boundary 3 W)).apply_symm_apply
      (Homeomorph.setCongr hfr ((hfc.isClosedEmbedding hfi).isEmbedding.toHomeomorph v)))
    exact this
  have : CompactSpace W := isCompact_iff_compactSpace.1 h.isCompact
  obtain ⟨β, s, hβ, hclosed, hcpt, hsβ, hid⟩ :=
    exists_end_interior h.isTopologicalManifold e
  obtain ⟨O', hO'⟩ := exists_isOrientation_interior hφ h
  have hhalf := two_mul_finrank_restrictionClasses_le_finrank (k := 1) hβ
    (P.sum Q).isOrientation_surface hO' two_ne_zero rfl hclosed hcpt
  -- the boundary has little cohomology
  obtain ⟨hfin₁, hle₁⟩ := finrank_singularCohomology_one_le (X := P.carrier)
    (Surface.IsOfType.of_homeomorph hS e₁)
  obtain ⟨hfin₂, hle₂⟩ := finrank_singularCohomology_one_le (X := Q.carrier)
    (Surface.IsOfType.of_homeomorph Surface.isOfType_torus e₂)
  let L := (singularCohomologyB.map ℚ ℚ 1
      (ContinuousMap.sumInl : C(P.carrier, P.carrier ⊕ Q.carrier))).prod
    (singularCohomologyB.map ℚ ℚ 1
      (ContinuousMap.sumInr : C(Q.carrier, P.carrier ⊕ Q.carrier)))
  have hL : Injective L := (injective_iff_map_eq_zero L).2 fun x hx =>
    singularCohomologyB.eq_zero_of_map_inl_eq_zero_of_map_inr_eq_zero ℚ ℚ 1 x
      (Prod.mk_eq_zero.1 hx).1 (Prod.mk_eq_zero.1 hx).2
  have hsum : finrank ℚ (singularCohomologyB ℚ (P.sum Q).carrier ℚ 1) ≤
      finrank ℚ (singularCohomologyB ℚ P.carrier ℚ 1) +
        finrank ℚ (singularCohomologyB ℚ Q.carrier ℚ 1) :=
    (LinearMap.finrank_le_finrank_of_injective hL).trans_eq Module.finrank_prod
  -- the classes which extend
  let ι : C((P.sum Q).carrier, W) := ⟨fun v => e v, continuous_subtype_val.comp e.continuous⟩
  have hmem : ∀ j, singularCohomologyB.map ℚ ℚ 1 ((F j).comp ι) circleClass ∈
      End.restrictionClasses β 1 := fun j => by
    refine ⟨singularCohomologyB.map ℚ ℚ 1
      ((F j).comp (⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(TopManifold.boundary 3 W)ᶜ, W))) circleClass, ?_⟩
    rw [singularCohomologyB.map_map,
      show End.slice β (-1) = s.comp ι from ContinuousMap.ext fun v => (hsβ v).symm]
    exact singularCohomologyB.map_apply_eq_of_homotopic 1
      ((ContinuousMap.Homotopic.refl (F j)).comp (hid.symm.comp (.refl ι))) _
  let j₀ : C(S, (P.sum Q).carrier) := ⟨fun x => Sum.inl (e₁ x), continuous_inl.comp e₁.continuous⟩
  have hj : ∀ j, ((F j).comp ι).comp j₀ = u j := fun j => ContinuousMap.ext fun x => by
    show F j (ι (j₀ x)) = u j x
    rw [← hF j x]
    refine congrArg (F j) (Subtype.ext ((he _).trans ?_))
    show (e₁.symm (e₁ x) : M) = x
    rw [e₁.symm_apply_apply]
  have hind : LinearIndependent ℚ fun j => singularCohomologyB.map ℚ ℚ 1 (u j) circleClass :=
    linearIndependent_map_circleClass
      ((funext hu).symm ▸ hc.map' (LinearMap.ker D).subtype (Submodule.ker_subtype _))
  have hind' : LinearIndependent ℚ fun j =>
      (⟨_, hmem j⟩ : End.restrictionClasses β 1) :=
    LinearIndependent.of_comp ((singularCohomologyB.map ℚ ℚ 1 j₀).comp
      (End.restrictionClasses β 1).subtype)
      (by
        convert hind using 1
        funext j
        exact (singularCohomologyB.map_map 1 ((F j).comp ι) j₀ circleClass).trans (by rw [hj]))
  have := (P.sum Q).finiteDimensional_rat
  have hlow := hind'.fintype_card_le_finrank
  rw [Fintype.card_fin] at hlow
  omega

end FloerTheory.BorderedUniqueness

end
