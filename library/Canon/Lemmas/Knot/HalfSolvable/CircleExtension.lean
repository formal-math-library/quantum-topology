import Canon.Lemmas.Covering.CircleMapRealisation
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.Surface.KernelCovering
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.TopManifold.BoundaryCollar
import Canon.Lemmas.TopManifold.LocalConnectivity
import Canon.Lemmas.TopManifold.OrientationChains
import Canon.Lemmas.Topology.BruschlinskyPairing
import Canon.TopManifold.FramedSurface
import Canon.TopManifold.Spin
import Mathlib.Topology.TietzeExtension

/-!
# Maps to the circle on a solution

Let `W` be a solution for `M`, so the inclusion of `M` as the boundary is bijective on the first
homology, and let surfaces of `W` have their loops in the commutator subgroup.  A map of `M` to
the circle extends over `W`, as the given map on a collar and with a prescribed constant value on
the surfaces: one extension up to homotopy comes from the abelianised fundamental group, it has
a logarithm on the boundary, relative to the given map, and on each surface, and the
logarithms extend by Tietze's theorem.

## Main results

* `TopManifold.exists_circleMap_comp`: the extension up to a null factor.
* `TopManifold.IsFramedDerivedSurface.isNull_comp`,
  `TopManifold.IsFramedSurface.disjoint_boundary`: facts on framed surfaces.
* `TopManifold.exists_circleExtension`: the collar and the extension.
* `TopManifold.IsSpinFourManifold.exists_isOrientation`: the interior is oriented on chains.
-/

open Set Topology CategoryTheory AlgebraicTopology
open scoped unitInterval

noncomputable section

namespace TopManifold

variable {M W : Type} [TopologicalSpace M] [TopologicalSpace W]

/-- A homomorphism of `H₁` bijective on homology turns every winding number homomorphism of `M`
into that of a map of `W`. -/
theorem exists_circleMap_comp [CompactSpace W] [T2Space W] [PathConnectedSpace W]
    [LocallyPathConnectedSpace W] (hW : SemilocallySimplyConnected W) [PathConnectedSpace M]
    [LocallyPathConnectedSpace M] (i : C(M, W))
    (hi : Function.Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom i)))
    (p : C(M, Circle)) : ∃ F : C(W, Circle), Bruschlinsky.IsNull (F.comp i / p) := by
  obtain ⟨m₀⟩ := (inferInstance : Nonempty M)
  let ψ : (ModuleCat.of ℤ (ULift.{0} ℤ) : ModuleCat ℤ) ≃ₗ[ℤ] ℤ := ULift.moduleEquiv
  let eM := Hurewicz.hurewiczAddEquiv ψ m₀
  let ei := AddEquiv.ofBijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom i)).hom.toAddMonoidHom hi
  let χ : Additive (FundamentalGroup W (i m₀)) →+ ℤ :=
    ((Bruschlinsky.loopDegreeAb m₀ p).comp (eM.symm.toAddMonoidHom.comp ei.symm.toAddMonoidHom)).comp
      (Hurewicz.loopClass ψ (i m₀))
  obtain ⟨F, hF⟩ := Circle.exists_fundamentalGroupEquiv_map_eq hW
    (AddMonoidHom.toMultiplicativeRight χ)
  refine ⟨F, Bruschlinsky.isNull_of_loopDegree_eq_one m₀ ?_⟩
  have h : Bruschlinsky.loopDegree m₀ (F.comp i) = Bruschlinsky.loopDegree m₀ p := by
    refine MonoidHom.ext fun a => ?_
    rw [Bruschlinsky.loopDegree_apply, FundamentalGroup.map_comp_apply]
    refine (hF _).trans ?_
    change Multiplicative.ofAdd (χ (Additive.ofMul (FundamentalGroup.map i m₀ a))) = _
    have hcls : ei.symm (Hurewicz.loopClass ψ (i m₀)
        (Additive.ofMul (FundamentalGroup.map i m₀ a))) =
        eM (Additive.ofMul (Abelianization.of a)) := by
      rw [AddEquiv.symm_apply_eq, Hurewicz.hurewiczAddEquiv_apply]
      exact (Hurewicz.loopClass_map ψ i m₀ (Additive.ofMul a)).symm
    have hval : χ (Additive.ofMul (FundamentalGroup.map i m₀ a)) =
        Multiplicative.toAdd (Bruschlinsky.loopDegree m₀ p a) := by
      change Bruschlinsky.loopDegreeAb m₀ p (eM.symm (ei.symm _)) = _
      rw [hcls, AddEquiv.symm_apply_apply]
      rfl
    rw [hval]
    rfl
  have h' := Bruschlinsky.loopDegree_mul m₀ (F.comp i / p) p
  rw [div_mul_cancel, h] at h'
  exact mul_eq_right.1 h'.symm

/-- The loops of a framed surface of depth at least one have winding number zero under every map
of the manifold to the circle. -/
theorem IsFramedDerivedSurface.isNull_comp {n : ℕ} (hn : n ≠ 0) {S : Set W}
    (hS : IsFramedDerivedSurface n S) (F : C(W, Circle)) :
    Bruschlinsky.IsNull (F.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(S, W))) := by
  obtain ⟨⟨g, hg⟩, -, hN⟩ := hS
  have := hg.pathConnectedSpace
  have := hg.locallyPathConnectedSpace
  obtain ⟨x⟩ := (inferInstance : Nonempty S)
  refine Bruschlinsky.isNull_of_loopDegree_eq_one x (MonoidHom.ext fun γ => ?_)
  have h : FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, W)) x γ ∈
      derivedSeries (FundamentalGroup W (x : W)) n := hN x ⟨γ, rfl⟩
  have h1 : derivedSeries (FundamentalGroup W (x : W)) n ≤
      commutator (FundamentalGroup W (x : W)) := by
    rw [← derivedSeries_one]
    exact derivedSeries_antitone _ (Nat.one_le_iff_ne_zero.2 hn)
  have h2 : Bruschlinsky.loopDegree (x : W) F
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, W)) x γ) = 1 :=
    Abelianization.commutator_subset_ker (Bruschlinsky.loopDegree (x : W) F) (h1 h)
  rw [Bruschlinsky.loopDegree_apply] at h2 ⊢
  rw [FundamentalGroup.map_comp_apply]
  exact h2

/-- A framed surface in a four-manifold misses the boundary. -/
theorem IsFramedSurface.disjoint_boundary {N : ∀ x : W, Subgroup (FundamentalGroup W x)}
    {S : Set W} (hS : IsFramedSurface N S) : Disjoint S (boundary 4 W) := by
  obtain ⟨⟨g, hg⟩, ⟨ν, hν, hν0⟩, -⟩ := hS
  refine disjoint_left.2 fun x hx => ?_
  obtain ⟨e, he⟩ : ∃ e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)),
      (⟨x, hx⟩ : S) ∈ e.source := by
    rcases hg.isTopologicalManifold.2.2 (⟨x, hx⟩ : S) with h | ⟨_, Φ, h, h0⟩
    · exact h
    · have hb : (⟨x, hx⟩ : S) ∈ boundary 2 S := ⟨Φ, h, h0⟩
      rw [hg.topManifold_boundary_eq_empty_iff.2 rfl] at hb
      exact absurd hb (notMem_empty _)
  let L : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  have : Nonempty (S × EuclideanSpace ℝ (Fin 2)) := ⟨(⟨x, hx⟩, 0)⟩
  let Ψ : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 4)) :=
    (hν.toOpenPartialHomeomorph ν).symm.trans
      ((e.prod (OpenPartialHomeomorph.refl _)).transHomeomorph L.toHomeomorph)
  refine notMem_boundary_of_mem_source Ψ ?_
  have hx' : ν (⟨x, hx⟩, 0) = x := hν0 _
  refine ⟨⟨(⟨x, hx⟩, 0), mem_univ _, hx'⟩, ?_⟩
  have h1 : (hν.toOpenPartialHomeomorph ν).symm x = (⟨x, hx⟩, 0) := by
    conv_lhs => rw [← hx']
    exact hν.toOpenPartialHomeomorph_left_inv ν
  change (hν.toOpenPartialHomeomorph ν).symm x ∈ e.source ×ˢ univ
  rw [h1]
  exact ⟨he, mem_univ _⟩

/-- A framed surface in a Hausdorff space is compact. -/
theorem IsFramedSurface.isCompact {N : ∀ x : W, Subgroup (FundamentalGroup W x)}
    {S : Set W} (hS : IsFramedSurface N S) : IsCompact S := by
  obtain ⟨⟨g, hg⟩, -, -⟩ := hS
  have := hg.compactSpace
  exact isCompact_iff_compactSpace.2 this

/-- A homeomorphism of the short half-open collar with the part of a product below the height
`s`. -/
private def collarPart {Y : Type*} [TopologicalSpace Y] (j : M ≃ₜ Y) {s : ℝ} (hs : 0 < s)
    (hs1 : s < 1) : (Ico (0 : ℝ) 1 × M) ≃ₜ {p : Y × I // (p.2 : ℝ) < s} where
  toFun p := ⟨(j p.2, ⟨s * p.1, mul_nonneg hs.le p.1.2.1,
    (mul_le_of_le_one_right hs.le p.1.2.2.le).trans hs1.le⟩),
    mul_lt_of_lt_one_right hs p.1.2.2⟩
  invFun p := (⟨(p.1.2 : ℝ) / s, div_nonneg p.1.2.2.1 hs.le, (div_lt_one hs).2 p.2⟩, j.symm p.1.1)
  left_inv p := Prod.ext (Subtype.ext (mul_div_cancel_left₀ _ hs.ne')) (j.symm_apply_apply _)
  right_inv p := Subtype.ext (Prod.ext (j.apply_symm_apply _)
    (Subtype.ext (mul_div_cancel₀ _ hs.ne')))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- **Extension of a map to the circle over a solution.**  If the boundary inclusion `i` of the
connected space `M` in the compact connected four-manifold `W` is bijective on the first
homology, and the pairwise disjoint framed surfaces `L j` lie at positive depth in the derived
series, then a map `p` of `M` to the circle extends over `W` by a map which is `p` on an open
collar missing the surfaces and constantly `q` on them. -/
theorem exists_circleExtension [CompactSpace W] [ConnectedSpace W] [ConnectedSpace M]
    (hW : IsTopologicalManifold 4 W) {i : C(M, W)} (hie : IsEmbedding i)
    (hir : range i = boundary 4 W)
    (hH : Function.Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom i)))
    {ι : Type} [Finite ι] {n : ι → ℕ} (hn : ∀ j, n j ≠ 0) {L : ι → Set W}
    (hL : ∀ j, IsFramedDerivedSurface (n j) (L j)) (hLd : Pairwise fun a b => Disjoint (L a) (L b))
    (p : C(M, Circle)) (q : Circle) :
    ∃ (c : C(Ico (0 : ℝ) 1 × M, W)) (f : C(W, Circle)), IsOpenEmbedding c ∧
      (∀ x, c (⟨0, left_mem_Ico.2 one_pos⟩, x) = i x) ∧
      (∀ t x, c (t, x) ∈ boundary 4 W → (t : ℝ) = 0) ∧
      (∀ j, Disjoint (range c) (L j)) ∧ (∀ t x, f (c (t, x)) = p x) ∧ ∀ j, ∀ y ∈ L j, f y = q := by
  classical
  have := hW.t2Space
  have := hW.pathConnectedSpace
  have := hW.locallyPathConnectedSpace
  have := Fintype.ofFinite ι
  have hY : IsClosed (boundary 4 W) :=
    isClosed_boundary_of_forall_exists_chart fun x => hW.exists_halfSpace_chart x
  let j : M ≃ₜ boundary 4 W := hie.toHomeomorph.trans (Homeomorph.setCongr hir)
  have hj : ∀ x, (j x : W) = i x := fun _ => rfl
  have hM : IsTopologicalManifold 3 M :=
    (hW.boundary (n := 3)).1.of_homeomorph j.symm
  have := hM.pathConnectedSpace
  have := hM.locallyPathConnectedSpace
  have : CompactSpace (boundary 4 W) := isCompact_iff_compactSpace.1 hY.isCompact
  have : CompactSpace M := j.symm.compactSpace
  obtain ⟨F, hF⟩ := exists_circleMap_comp hW.semilocallySimplyConnected i hH p
  -- a height below which the collar misses the surfaces
  obtain ⟨k, hk, hk0, hkY, hkop⟩ := exists_boundaryCollar hW
  have hLc : ∀ a, IsCompact (L a) := fun a => (hL a).isCompact
  let K : Set W := ⋃ a, L a
  have hKc : IsCompact K := isCompact_iUnion hLc
  have hT : IsCompact ((fun z : boundary 4 W × I => (z.2 : ℝ)) '' (k ⁻¹' K)) :=
    (hk.isCompact_preimage hKc).image (by fun_prop)
  have h0T : (0 : ℝ) ∉ (fun z : boundary 4 W × I => (z.2 : ℝ)) '' (k ⁻¹' K) := by
    rintro ⟨⟨y, t⟩, hz, ht⟩
    obtain rfl : t = 0 := Subtype.ext ht
    obtain ⟨a, ha⟩ := mem_iUnion.1 (hk0 y ▸ hz : (y : W) ∈ K)
    exact disjoint_left.1 (hL a).disjoint_boundary ha y.2
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hT.isClosed.isOpen_compl 0 h0T
  obtain ⟨s, hs, hs1, hsε⟩ : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ s < ε :=
    ⟨min ε 1 / 2, by positivity, by linarith [min_le_right ε 1],
      by linarith [min_le_left ε 1]⟩
  have hmiss : ∀ (y : boundary 4 W) (t : I), (t : ℝ) ≤ s → ∀ a, k (y, t) ∉ L a :=
    fun y t ht a ha => hball (show (t : ℝ) ∈ Metric.ball 0 ε by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg t.2.1]
      linarith) ⟨(y, t), mem_iUnion.2 ⟨a, ha⟩, rfl⟩
  -- the collar up to that height, and the surfaces
  let κ : C(M × I, W) := ⟨fun z => k (j z.1, ⟨s * z.2, mul_nonneg hs.le z.2.2.1,
    (mul_le_of_le_one_right hs.le z.2.2.2).trans hs1.le⟩), by fun_prop⟩
  have hκ0 : ∀ x, κ (x, 0) = i x := fun x =>
    ((congrArg (fun t => k (j x, t)) (Subtype.ext (mul_zero s))).trans (hk0 _)).trans (hj x)
  -- the logarithm on the collar
  obtain ⟨G₁, hG₁⟩ : Bruschlinsky.IsNull
      (p.comp ⟨Prod.fst, continuous_fst⟩ / F.comp κ) := by
    refine Bruschlinsky.IsNull.of_homotopy
      (u := ((F.comp i / p)⁻¹).comp ⟨Prod.fst, continuous_fst⟩)
      ⟨fun z => p z.2.1 / F (κ (z.2.1, z.1 * z.2.2)), by fun_prop⟩ (fun z => ?_) (fun z => ?_)
      (Bruschlinsky.IsNull.comp hF.inv _)
    · show p z.1 / F (κ (z.1, 0 * z.2)) = ((F (i z.1)) / p z.1)⁻¹
      rw [zero_mul, hκ0, inv_div]
    · show p z.1 / F (κ (z.1, 1 * z.2)) = p z.1 / F (κ z)
      rw [one_mul]
  have hG₂ : ∀ a, ∃ G : C(L a, ℝ), ∀ y : L a, q / F y = Circle.exp (G y) := fun a => by
    obtain ⟨G, hG⟩ := (Bruschlinsky.isNull_const q).mul ((hL a).isNull_comp (hn a) F).inv
    exact ⟨G, fun y => (div_eq_mul_inv q (F y)).trans (hG y)⟩
  choose G₂ hG₂ using hG₂
  have : ∀ a, CompactSpace (L a) := fun a => isCompact_iff_compactSpace.1 (hLc a)
  let e : C((M × I) ⊕ (Σ a, L a), W) := ⟨Sum.elim κ fun y => (y.2 : W),
    continuous_sum_dom.2 ⟨κ.continuous,
      continuous_sigma_iff.2 fun a => continuous_subtype_val⟩⟩
  have hdisj : ∀ (z : M × I) a (y : L a), κ z ≠ (y : W) := fun z a y h => by
    have hy : κ z ∈ L a := h.symm ▸ y.2
    exact hmiss _ _ (mul_le_of_le_one_right hs.le z.2.2.2) a hy
  have hκinj : Function.Injective κ := by
    intro z z' h
    have h' : (j z.1, _) = (j z'.1, _) := hk.injective h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
    exact Prod.ext (j.injective h1) (Subtype.ext (mul_left_cancel₀ hs.ne' (congrArg Subtype.val h2)))
  have heinj : Function.Injective e := by
    rintro (z | ⟨a, y⟩) (z' | ⟨a', y'⟩) h
    · exact congrArg Sum.inl (hκinj h)
    · exact absurd h (hdisj z a' y')
    · exact absurd (Eq.symm h) (hdisj z' a y)
    · have h' : (y : W) = (y' : W) := h
      obtain rfl : a = a' := by
        by_contra hne
        exact disjoint_left.1 (hLd hne) y.2 (h' ▸ y'.2)
      rw [show y = y' from Subtype.ext h']
  obtain ⟨G, hG⟩ := ContinuousMap.exists_extension' (e.continuous.isClosedEmbedding heinj)
    (⟨Sum.elim G₁ fun y => G₂ y.1 y.2, continuous_sum_dom.2 ⟨G₁.continuous,
      continuous_sigma_iff.2 fun a => (G₂ a).continuous⟩⟩ : C((M × I) ⊕ (Σ a, L a), ℝ))
  have hGe : ∀ z, G (e z) = Sum.elim G₁ (fun y => G₂ y.1 y.2) z := fun z => congrFun hG z
  -- the open collar
  let Φ := collarPart j hs hs1
  have hU : IsOpenEmbedding fun z : {p : boundary 4 W × I // (p.2 : ℝ) < s} => k z := by
    refine ⟨hk.isEmbedding.comp IsEmbedding.subtypeVal, ?_⟩
    obtain ⟨O, hO, hOU⟩ := hk.isInducing.isOpen_iff.1
      (isOpen_lt (by fun_prop) continuous_const : IsOpen {p : boundary 4 W × I | (p.2 : ℝ) < s})
    convert hkop.inter hO using 1
    ext w
    constructor
    · rintro ⟨⟨z, hz⟩, rfl⟩
      exact ⟨⟨z, hz.trans hs1, rfl⟩, (Set.ext_iff.1 hOU z).2 hz⟩
    · rintro ⟨⟨z, -, rfl⟩, hzO⟩
      exact ⟨⟨z, (Set.ext_iff.1 hOU z).1 hzO⟩, rfl⟩
  let c : C(Ico (0 : ℝ) 1 × M, W) :=
    ⟨fun z => k (Φ z).1, hk.continuous.comp (continuous_subtype_val.comp Φ.continuous)⟩
  have hcκ : ∀ (t : Ico (0 : ℝ) 1) (x : M), c (t, x) = κ (x, ⟨t, t.2.1, t.2.2.le⟩) :=
    fun t x => rfl
  refine ⟨c, F * Circle.exp.comp G, hU.comp Φ.isOpenEmbedding, fun x => ?_, fun t x ht => ?_,
    fun a => disjoint_left.2 ?_, fun t x => ?_, fun a y hy => ?_⟩
  · exact (hcκ _ x).trans (hκ0 x)
  · exact (mul_eq_zero.1 (congrArg Subtype.val (hkY _ _ ht))).resolve_left hs.ne'
  · rintro _ ⟨⟨t, x⟩, rfl⟩
    exact hmiss _ _ (mul_le_of_le_one_right hs.le t.2.2.le) a
  · show F (c (t, x)) * Circle.exp (G (c (t, x))) = p x
    rw [hcκ]
    rw [show G (κ (x, ⟨t, t.2.1, t.2.2.le⟩)) = G₁ (x, ⟨t, t.2.1, t.2.2.le⟩) from
      hGe (Sum.inl _), ← hG₁]
    exact mul_div_cancel _ _
  · show F y * Circle.exp (G y) = q
    rw [show G y = G₂ a ⟨y, hy⟩ from hGe (Sum.inr ⟨a, ⟨y, hy⟩⟩), ← hG₂ a ⟨y, hy⟩]
    exact mul_div_cancel _ _

/-- The interior of a spin four-manifold is oriented on chains. -/
theorem IsSpinFourManifold.exists_isOrientation (hW : IsSpinFourManifold W) :
    ∃ O : singularChain ↥(manifoldInterior 4 W) 4 → ↥(manifoldInterior 4 W) → Prop,
      IsOrientation O :=
  have := hW.1.t2Space
  let ⟨o⟩ := hW.2.2.1
  let ⟨O, hO, _⟩ := Orientation.exists_isOrientation (d := 3) hW.1 o
  ⟨O, hO⟩

end TopManifold
