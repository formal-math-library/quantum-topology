/-
The linking pairing of a closed 3-manifold by surfaces and intersection numbers.
-/
import Canon.Bridge.Proofs.Knot.CircleTube
import Canon.Bridge.Proofs.Manifold.LinkingForm
import Canon.Lemmas.Bordism.EuclideanPlane
import Canon.Lemmas.Duality.Oriented.ConvexChartTop
import Canon.Lemmas.Knot.TubeExistenceCompact
import Canon.Lemmas.Links2.Proofs.TubeExterior.Blowup
import Canon.Lemmas.Links3.Bordism.CircleLoop
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.IntersectionInterior
import Canon.Lemmas.Manifold.TubeIntersection.FibreClass
import Canon.Lemmas.Surface.CircleIntersection
import Canon.Manifold3.LinkingPairing

/-!
# The linking pairing by surfaces and intersection numbers

The linking pairing `Manifold3.IsLinkingPairing` is defined with singular chains: the curves are
cycles, the surface is a chain and its intersection number with a curve is the value of a cocycle
dual to the curve.  This file reads it on honest surfaces and curves.  Let `S` be a compact oriented
surface mapped smoothly to a closed oriented 3-manifold, and let `b` be a smoothly embedded circle
which is transverse to it.  Relative to the complement of `b` the surface is the intersection number
of `S` with `b` times a small disc across `b`, so the dual cocycle of `b` counts the crossings.

## Main results

* `Manifold3.homologousRel_push_disc`: the class of a surface that crosses a knot.
* `Manifold3.IsLinkingPairing.apply_eq_intersectionNumber_div`: if `n • a` bounds `S`, the linking
  pairing of `a` with `b` is `1 / n` times the intersection number of `S` with `b`.
-/

open scoped Manifold ContDiff Topology
open Module Function Set AlgebraicTopology CategoryTheory Canon

noncomputable section

namespace Manifold3

/-- The plane of a tube in real coordinates. -/
abbrev tubePlane : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr

/-- The triangle of a tube represents the orientation of the plane at the origin. -/
theorem isLocalCycleAt_corner : Manifold.IsLocalCycleAt (Manifold.Orientation.euclidean 2)
    (Finsupp.single (SingularSimplex.affineSimplex (ContinuousMap.id (EuclideanSpace ℝ (Fin 2)))
      fun k => tubePlane (TubeChain.corner k)) (1 : ℤ)) 0 := by
  let e₀ := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun j =>
    tubePlane (TubeChain.corner j.succ) - tubePlane (TubeChain.corner 0)
  have hdet : 0 < e₀.det v := by
    rw [Basis.det_apply, Matrix.det_fin_two]
    simp [e₀, v, Basis.toMatrix_apply, TubeChain.corner, Complex.orthonormalBasisOneI_repr_apply]
    norm_num
  obtain ⟨h1, h2⟩ := (Basis.is_basis_iff_det e₀).2 hdet.ne'.isUnit
  let b := (Basis.mk h1 h2.ge).reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)
  have hb : ∀ (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) (k : Fin 3), (k : ℕ) = i + 1 →
      b i = tubePlane (TubeChain.corner k) - tubePlane (TubeChain.corner 0) := by
    intro i k hk
    rw [Basis.reindex_apply, Basis.mk_apply]
    obtain rfl : k = ((finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm).symm i).succ :=
      Fin.ext (by simpa using hk)
    rfl
  have hbo : b.orientation = (Manifold.Orientation.euclidean 2).toFun 0 :=
    (Basis.orientation_reindex _ _).trans (congrArg _
      ((Basis.orientation_eq_iff_det_pos e₀ (Basis.mk h1 h2.ge)).2 (by
        rw [Basis.coe_mk]
        exact hdet)).symm)
  let t₀ : stdSimplex ℝ (Fin 3) := ⟨fun _ => 1 / 3, fun _ => by norm_num, by simp⟩
  refine ⟨fun k => tubePlane (TubeChain.corner k), b, t₀, SingularSimplex.affineSimplex
    (ContinuousMap.id (EuclideanSpace ℝ (Fin 2))) fun k => tubePlane (TubeChain.corner k), 0, 0, 1,
    hb, Or.inl ⟨hbo, rfl⟩, fun k => one_div_pos.2 three_pos, ?_, fun t => ⟨?_, ?_⟩,
    Submodule.zero_mem _, by simp⟩
  · rw [extChartAt_model_space_eq_id]
    ext i
    fin_cases i <;>
      simp [t₀, Fin.sum_univ_three, TubeChain.corner, Complex.orthonormalBasisOneI_repr_apply]
  · rw [extChartAt_model_space_eq_id]
    exact mem_univ _
  · rw [extChartAt_model_space_eq_id]
    rfl

variable {N : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o : Manifold.Orientation (𝓡 3) N}
  {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {oS : Manifold.Orientation (𝓡∂ 2) S}

/-- **A surface crossing a knot**: relative to the complement of the core of a tube, a compact
oriented surface transverse to the core is its intersection number with the core times the triangle
of the tube. -/
theorem homologousRel_push_disc {K : Set N} {τ : Circle × ℂ → N}
    (hτ : IsOrientedTube o.toOther K τ) {f : C(S, N)} (hf : ContMDiff (𝓡∂ 2) (𝓡 3) ∞ f)
    (ht : Manifold.Transverse (𝓡∂ 2) (𝓡 1) (𝓡 3) f hτ.core)
    (hd : ∀ x ∈ (𝓡∂ 2).boundary S, f x ∉ K) {w : singularChain S 2}
    (hw : Manifold.IsFundamentalCycle oS w) :
    HomologousRel Kᶜ (singularChainPush 2 f w)
      (Manifold.intersectionNumber oS Surface.circleOrientation o f hτ.core •
        Finsupp.single hτ.disc (1 : ℤ)) := by
  let J : Circle × EuclideanSpace ℝ (Fin 2) ≃ₜ Circle × ℂ :=
    (Homeomorph.refl Circle).prodCongr tubePlane.symm.toHomeomorph
  let G : C(Circle × EuclideanSpace ℝ (Fin 2), N) :=
    ⟨fun p => τ (J p), hτ.isOpenEmbedding.continuous.comp J.continuous⟩
  have hG : Topology.IsOpenEmbedding G := hτ.isOpenEmbedding.comp J.isOpenEmbedding
  have hG0 : (fun b => G (b, 0)) = hτ.core := funext fun b => congrArg τ
    (Prod.ext rfl (map_zero tubePlane.symm))
  have hK : (range fun b => G (b, (0 : EuclideanSpace ℝ (Fin 2)))) = K := by
    rw [hG0]
    exact hτ.range_core
  have hGd : ∀ b, IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (𝓡 3) ∞ G
      (b, 0) := fun b =>
    (((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph b).prodMap
      (tubePlane.symm.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph 0)).comp _ _
        (hτ.isLocalDiffeomorph _)
  have hGo : ∀ b, (Surface.circleOrientation.prod (Manifold.Orientation.euclidean 2)).PreservesAt
      o G (b, 0) := fun b => by
    have hid : MDifferentiableAt (𝓡 1) (𝓡 1) (id : Circle → Circle) b := mdifferentiableAt_id
    have hpl : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) tubePlane (0 : ℂ) :=
      tubePlane.toContinuousLinearEquiv.differentiableAt.mdifferentiableAt
    have h1 := (Surface.circleOrientation.preservesAt_id b).prodMap (p := (b, (0 : ℂ)))
      (BordismB.preserves_complexToEuclidean 0) hid hpl
    have h2 : (G ∘ Prod.map id tubePlane : Circle × ℂ → N) = τ := funext fun p => congrArg τ
      (Prod.ext rfl (tubePlane.symm_apply_apply p.2))
    have e : Prod.map id tubePlane (b, (0 : ℂ)) = (b, 0) := Prod.ext rfl (map_zero tubePlane)
    rw [← e]
    exact h1.of_comp_right (h2 ▸ Published2.Links.TubeBlowup.preserves_tube hτ (b, 0))
      (e ▸ (hGd b).mdifferentiableAt (by simp)) (hid.prodMap hpl)
  have hfin : (f ⁻¹' K).Finite := by
    have hcore : ContMDiff (𝓡 1) (𝓡 3) ∞ hτ.core :=
      hτ.isLocalDiffeomorph.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
    refine ((ht.symm.finite_inter_of_subset_interior (n := 2)
      (K := {p : Circle × S | hτ.core p.1 = f p.2}) (by simp) hcore hf
        (isClosed_eq (by fun_prop) (by fun_prop)).isCompact fun p hp => ?_).image
          Prod.snd).subset fun x hx => ?_
    · by_contra hcon
      refine hd p.2 ?_ (hτ.range_core ▸ ⟨p.1, hp⟩)
      rw [← ModelWithCorners.compl_interior]
      exact hcon
    · obtain ⟨z, hz⟩ := hτ.range_core.symm ▸ (show f x ∈ K from hx)
      exact ⟨(z, x), ⟨hz, hz⟩, rfl⟩
  have hint : ∀ x ∈ f ⁻¹' K, (𝓡∂ 2).IsInteriorPoint x := fun x hx =>
    ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint x).resolve_right fun hb => hd x hb hx
  have h := Manifold.homologousRel_push_intersectionNumber (oA := oS)
    (oB := Surface.circleOrientation) (oN := o) (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
    (m := ∞) (by simp) (f := f) hG hGd hGo (hG0 ▸ ht) (hK.symm ▸ hfin) (hK.symm ▸ hint)
    (fun x _ => hf.mdifferentiable (by simp) x) 1 isLocalCycleAt_corner (z := w)
    (hK.symm ▸ fun x hx => hw.2.2 x (hint x hx))
    (hK.symm ▸ singularChainsIn_mono (T := (f ⁻¹' K)ᶜ) (fun x hx => hd x hx) _ hw.2.1)
  rw [hK, hG0] at h
  have hdisc : singularChainPush 2 (G.comp ⟨fun v => ((1 : Circle), v), by fun_prop⟩)
      (Finsupp.single (SingularSimplex.affineSimplex (ContinuousMap.id (EuclideanSpace ℝ (Fin 2)))
        fun k => tubePlane (TubeChain.corner k)) (1 : ℤ)) = Finsupp.single hτ.disc 1 := by
    rw [singularChainPush_single]
    congr 1
    refine SingularSimplex.ext_toMap fun t => ?_
    change τ (1, tubePlane.symm
        (SingularSimplex.affine (fun k => tubePlane (TubeChain.corner k)) t)) =
      τ (solidTorusCoord (SingularSimplex.affine (fun k => tubePoint 0 (TubeChain.corner k)) t))
    refine congrArg τ (Prod.ext ?_ (Complex.ext ?_ ?_)) <;>
      simp [solidTorusCoord, SingularSimplex.affine_apply, Complex.re_sum, Complex.im_sum]
  rw [hdisc] at h
  simpa using h

/-- **The linking recipe with a surface and the core of a tube.** -/
theorem isValue_of_isOrientedTube [CompactSpace N] [ConnectedSpace N] {K : Set N}
    {τ : Circle × ℂ → N} (hτ : IsOrientedTube o.toOther K τ)
    (hcore : IsOfFinAddOrder (curveLoopClass hτ.core)) {f : C(S, N)}
    (hf : ContMDiff (𝓡∂ 2) (𝓡 3) ∞ f)
    (ht : Manifold.Transverse (𝓡∂ 2) (𝓡 1) (𝓡 3) f hτ.core)
    (hd : ∀ x ∈ (𝓡∂ 2).boundary S, f x ∉ K) {w : singularChain S 2}
    (hw : Manifold.IsFundamentalCycle oS w) {n : ℤ} (hn : n ≠ 0)
    (a : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)).cycles 1)
    (ha : singularChainBoundary N 2 (singularChainPush 2 f w) =
      n • singularChainLinearEquivFinsupp ℤ N 1
        (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)).iCycles 1).hom a)) :
    IsLinkingPairing.IsValue o (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)).homologyπ 1).hom a)
      (curveLoopClass hτ.core)
      ((Manifold.intersectionNumber oS Surface.circleOrientation o f hτ.core / n : ℚ) :
        AddCircle (1 : ℚ)) := by
  let B : BordismB.ClosedOrientedManifold 3 := { carrier := N, orientation := o }
  have : ConnectedSpace B.toOther.carrier := inferInstanceAs (ConnectedSpace N)
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have : PathConnectedSpace N := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  obtain ⟨μ, hμ⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace o
    (n := 1 + (1 + 1)) finrank_euclideanSpace_fin
  have : PathConnectedSpace ↥Kᶜ := IsOrientedTube.pathConnectedSpace_compl (M := B.toOther) hτ
  obtain ⟨ξ, χ, hξ, hχ⟩ := IsOrientedTube.exists_periods (M := B.toOther) hτ hcore
  obtain ⟨η, Γ, -, c, hΓ, -, hc, hcy, -, hηK, hη⟩ := hτ.exists_capProduct_eq_core hμ ξ χ hξ hχ
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hμ.isLocalCycleAt_univ
  let F := (singularChainLinearEquivFinsupp ℤ N 2).symm (singularChainPush 2 f w)
  have hF : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)).d 2 1).hom F =
        n • ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)).iCycles 1).hom a := by
    apply (singularChainLinearEquivFinsupp ℤ N 1).injective
    have h := congrArg (fun k => k F)
      (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := N) 1)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
    rw [← h, map_zsmul]
    exact (congrArg _ (LinearEquiv.apply_symm_apply _ _)).trans ha
  have hval : singularChainEval ℤ 2 η F =
      Manifold.intersectionNumber oS Surface.circleOrientation o f hτ.core := by
    have h := (homologousRel_push_disc hτ hf ht hd hw).linearCombination_eq (R := ℤ) hηK
      (mem_singularCocycles_iff.1 (mem_singularCocycles_of_singularCoboundary_eq η Γ hΓ))
    rw [singularChainEval_symm_apply, h]
    simp [hη]
  exact ⟨hμ.1, a, c, n, F, univ, μ, η, Γ, rfl, hcy, hn, hF, h₁, h₂, h₃, h₄, h₅ _ η, hc, hΓ,
    by rw [hval]⟩

/-- A smoothly embedded circle in a closed oriented 3-manifold is the core of an oriented tube. -/
theorem exists_isOrientedTube_core_eq [CompactSpace N] (o : Manifold.Orientation (𝓡 3) N)
    {b : C(Circle, N)} (hb : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ b) :
    ∃ (K : Set N) (τ : Circle × ℂ → N) (hτ : IsOrientedTube o.toOther K τ), hτ.core = b := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hb.comp_circleExp (by simp)
  let K : Knot.Link (𝓡 3) N 1 :=
    { toFun := fun _ => b ∘ Circle.exp
      contMDiff' := fun _ => h₁
      periodic' := fun _ => h₂
      mfderiv_ne_zero' := fun _ => h₃
      injective' := fun i j s t hst => ⟨Subsingleton.elim i j, h₄ s t hst⟩ }
  obtain ⟨T, hT⟩ := K.exists_tube_of_compactSpace o
  refine ⟨_, _, T.isOrientedTube_circleTube hT 0, ContinuousMap.ext fun z => ?_⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  exact (T.circleTube_exp 0 t 0).trans (T.core 0 t)

/-- The image of a fundamental cycle of the circle is in the class of the closed curve. -/
theorem homologyπ_eq_curveLoopClass {X : Type} [TopologicalSpace X] (b : C(Circle, X))
    {c : singularChain Circle 1} (hc : Manifold.IsFundamentalCycle Surface.circleOrientation c)
    (y : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).cycles 1)
    (hy : singularChainLinearEquivFinsupp ℤ X 1
      (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).iCycles 1).hom y) =
      singularChainPush 1 b c) :
    ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).homologyπ 1).hom y = curveLoopClass b := by
  obtain ⟨z, hz, hz'⟩ := exists_cycles_ofPath (circlePath.map b.continuous)
  obtain ⟨e, he⟩ :=
    Published3.Links.CircleFamily.isFundamentalCycle_circleLoop.exists_boundary_eq_sub hc
  have hloop : singularChainPush 1 b
      (Finsupp.single (SingularSimplex.ofMap Published3.Links.CircleFamily.circleLoop) 1) =
        Finsupp.single (SingularSimplex.ofPath (circlePath.map b.continuous)) 1 := by
    rw [singularChainPush_single]
    congr 1
    refine SingularSimplex.ext_toMap fun t => ?_
    have h : Published3.Links.CircleFamily.circleLoop t = Circle.exp (2 * Real.pi * t.1 1) := by
      rw [show Published3.Links.CircleFamily.circleLoop t =
        AddCircle.homeomorphCircle one_ne_zero ((t.1 1 : ℝ) : UnitAddCircle) from rfl,
        AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]
    exact (congrArg b h).trans
      (SingularSimplex.toMap_ofPath (circlePath.map b.continuous) t).symm
  have hclass : curveLoopClass b = Hurewicz.loopClass
      (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) (b 1) (Additive.ofMul (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (circlePath.map b.continuous)))) := by
    rw [curveLoopClass, curveClass_eq_fromPath]
  rw [hclass, ← hz', ← sub_eq_zero, ← map_sub]
  refine (Torsion.homologyπ_eq_zero_iff _ 1 _).2
    ⟨(singularChainLinearEquivFinsupp ℤ X 2).symm (singularChainPush 2 b e), ?_⟩
  apply (singularChainLinearEquivFinsupp ℤ X 1).injective
  have h1 := congrArg (fun k => k ((singularChainLinearEquivFinsupp ℤ X 2).symm
    (singularChainPush 2 b e)))
    (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := X) 1)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h1
  refine h1.symm.trans ?_
  rw [singularChainBoundary_singularChainPush, he, map_sub, map_sub, map_sub, hy, hz,
    singularChainLinearEquivFinsupp_singularSimplexChain]
  exact congrArg _ hloop

/-- **The linking pairing by surfaces and intersection numbers.**  Let `b` be a smoothly embedded
circle of a closed connected oriented 3-manifold, in the class `β`, and let the compact oriented
surface `S`, mapped smoothly to the manifold and transverse to `b`, have boundary `n • a` for a
`1`-cycle `a` in the class `α`, with `n` not zero and the boundary of `S` off `b`.  Then the linking
pairing of `α` and `β` is `1 / n` times the intersection number of `S` with `b`. -/
theorem IsLinkingPairing.apply_eq_intersectionNumber_div [CompactSpace N] [ConnectedSpace N]
    {l : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)) →+ AddCommGroup.torsion
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)) →+ AddCircle (1 : ℚ)}
    (hl : IsLinkingPairing o l) {b : C(Circle, N)}
    (hb : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ b) {c : singularChain Circle 1}
    (hc : Manifold.IsFundamentalCycle Surface.circleOrientation c) {f : C(S, N)}
    (hf : ContMDiff (𝓡∂ 2) (𝓡 3) ∞ f) (ht : Manifold.Transverse (𝓡∂ 2) (𝓡 1) (𝓡 3) f b)
    (hd : ∀ x ∈ (𝓡∂ 2).boundary S, f x ∉ range b) {w : singularChain S 2}
    (hw : Manifold.IsFundamentalCycle oS w) {n : ℤ} (hn : n ≠ 0)
    {x y : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)).cycles 1}
    (hx : singularChainBoundary N 2 (singularChainPush 2 f w) =
      n • singularChainLinearEquivFinsupp ℤ N 1
        (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)).iCycles 1).hom x))
    (hy : singularChainPush 1 b c = singularChainLinearEquivFinsupp ℤ N 1
        (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)).iCycles 1).hom y))
    (hα : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)).homologyπ 1).hom x ∈
          AddCommGroup.torsion _)
    (hβ : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)).homologyπ 1).hom y ∈
          AddCommGroup.torsion _) :
    l ⟨_, hα⟩ ⟨_, hβ⟩ = ((Manifold.intersectionNumber oS Surface.circleOrientation o f b / n : ℚ) :
      AddCircle (1 : ℚ)) := by
  obtain ⟨K, τ, hτ, rfl⟩ := exists_isOrientedTube_core_eq o hb
  have hβ' := homologyπ_eq_curveLoopClass _ hc y hy.symm
  have h := isValue_of_isOrientedTube hτ (hβ' ▸ hβ) hf ht
    (fun x hx hK => hd x hx (hτ.range_core.symm ▸ hK)) hw hn x hx
  rw [← hβ'] at h
  exact ((hl ⟨_, hα⟩ ⟨_, hβ⟩ _).1 h).symm

end Manifold3
