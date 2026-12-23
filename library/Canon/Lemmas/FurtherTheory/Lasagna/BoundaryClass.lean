/-
The boundary of the relative homology class of a lasagna filling.
-/
import Canon.Lemmas.Bordism.FlatTorusCircleProduct
import Canon.Lemmas.Bordism.OrientedBoundaryCollar
import Canon.Lemmas.FiniteGauge.CircleLoop
import Canon.Lemmas.FurtherTheory.Lasagna.CyclePieces
import Canon.Lemmas.FurtherTheory.Lasagna.OutwardVector
import Canon.Lemmas.FurtherTheory.Lasagna.RelativeClass
import Canon.Lemmas.Manifold.FlatTorusPiCircle
import Canon.Lemmas.Manifold.Orientation.BoundaryOrientation
import Canon.Lemmas.Manifold.Orientation.SphereFrame
import Canon.Lemmas.Manifold.Orientation.SphereFrame.Basic
import Canon.Lemmas.SingularHomology.LoopChain
import Canon.Lemmas.SingularHomology.Pair

/-!
# The boundary of the class of a filling

The class of a filling relative to its boundary link has the class of the link for boundary: the
sum of the classes of its components, each run once in its direction.

## Main results

* `AlgebraicTopology.boundary_relChainClass`: the connecting map on the class of a chain.
* `Lasagna.Filling.preservesAt_of_mem_tangents`: the direction of the boundary link is positive for
  the boundary orientation of the surface.
* `Lasagna.Filling.exists_boundary_eq_sum_loopChain`: a chain whose boundary is the link.
* `Lasagna.Filling.HasRelativeClass.boundary_eq`: the boundary of the class.
-/

open scoped Manifold ContDiff
open CategoryTheory Simplicial Opposite AlgebraicTopology Module Function Metric Set

noncomputable section

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X]

/-- The connecting map sends the class of a chain to the class of its boundary. -/
theorem boundary_relChainClass {S : Set X} {n : ℕ} {y : singularChain X (n + 1)}
    {b : singularChain S n} (h : singularChainBoundary X (n + 1) y =
      singularChainPush n ⟨Subtype.val, continuous_subtype_val⟩ b) :
    (relativeHomology.boundary ℤ univ S (subset_univ S) n).hom (relChainClass S (n + 1) y) =
      cycleClass ℤ (singularChainComplexB ℤ S) n
        ((singularChainLinearEquivFinsupp ℤ S n).symm b) := by
  refine relativeHomology.boundary_cycleClass ℤ univ S (subset_univ S) n
    (((singularChainMap ℤ (toUniv X)).f (n + 1)).hom
      ((singularChainLinearEquivFinsupp ℤ X (n + 1)).symm y)) _ ?_
  have h1 := congrArg (fun g => g.hom ((singularChainLinearEquivFinsupp ℤ X (n + 1)).symm y))
    ((singularChainMap ℤ (toUniv X)).comm (n + 1) n)
  refine Eq.trans ?_ h1.symm
  show _ = ((singularChainMap ℤ (toUniv X)).f n).hom (((singularChainComplexB ℤ X).d (n + 1) n).hom
    ((singularChainLinearEquivFinsupp ℤ X (n + 1)).symm y))
  have h2 := singularChainLinearEquivFinsupp_symm_lmapDomain
    (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X)) n b
  have h3 : inclusionChainMap ℤ univ S (subset_univ S) = singularChainMap ℤ
      (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X)) ≫ singularChainMap ℤ (toUniv X) := by
    rw [← singularChainMap_comp]
    rfl
  rw [← singularChainLinearEquivFinsupp_symm_singularChainBoundary, h, h3]
  exact congrArg ((singularChainMap ℤ (toUniv X)).f n).hom h2.symm

end AlgebraicTopology

namespace Manifold.FlatTorus

variable {X : Type} [TopologicalSpace X]

/-- The point of the unit circle under a point of the torus of dimension one. -/
def toUnitCircle : C(FlatTorus 1, Circle) :=
  ⟨fun q => toPiCircle q 0, (continuous_apply 0).comp contMDiff_toPiCircle.continuous⟩

/-- The point of the unit circle under the class of a real number. -/
theorem toUnitCircle_proj (x : EuclideanSpace ℝ (Fin 1)) :
    toUnitCircle (proj x) = Circle.exp (2 * Real.pi * x 0) :=
  congrFun (toPiCircle_proj x) 0

/-- The torus of dimension one is the unit circle. -/
theorem injective_toUnitCircle : Injective toUnitCircle := fun q q' h =>
  bijective_toPiCircle.1 (funext fun i => by
    rw [Subsingleton.elim i 0]
    exact h)

/-- The image of the standard cycle of the torus of dimension one under a closed curve is the chain
of the curve. -/
theorem push_cubeCycle_one (c : C(Circle, X)) :
    singularChainPush 1 (c.comp toUnitCircle) (cubeCycle 1) = loopChain c := by
  rw [cubeCycle_one_eq_single, singularChainPush_single, loopChain]
  congr 1
  refine SingularSimplex.ext_toMap fun t => ?_
  rw [toMap_singularSimplexMap, SingularSimplex.toMap_ofMap]
  show c (AddCircle.toCircle ((t.1 1 : ℝ) : AddCircle (1 : ℝ))) = c (Circle.loopSimplex t)
  rw [AddCircle.toCircle_apply_mk, div_one]
  rfl

end Manifold.FlatTorus

namespace Lasagna

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W]
  [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W}
  {ι : Type} [Finite ι] {L : ι → SphereLink} {bd : OrientedFramedLink I W}

/-- A curve of the oriented boundary of the surface of a filling that runs along the boundary link
in its direction preserves orientation. -/
theorem Filling.preservesAt_of_mem_tangents (F : Filling o bd L) {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {oS : Manifold.Orientation (𝓡∂ 2) S} {i : S → W} (hi : ContMDiff (𝓡∂ 2) I ∞ i)
    (hinj : Injective i) (hd : ∀ s, Injective (mfderiv (𝓡∂ 2) I i s))
    (hframes : F.surface.frames = {p | ∃ (s : S) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)),
      b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oS.toFun s) ∧
      p = (⟨i s, mfderiv (𝓡∂ 2) I i s (b 0)⟩, ⟨i s, mfderiv (𝓡∂ 2) I i s (b 1)⟩)})
    {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N]
    [IsManifold (𝓡 1) ∞ N] {oN : Manifold.Orientation (𝓡 1) N} {b : N → S}
    (hb : oN.IsBoundary b oS) {γ : EuclideanSpace ℝ (Fin 1) → N} {x : EuclideanSpace ℝ (Fin 1)}
    (hv : (⟨i (b (γ x)), mfderiv (𝓡∂ 2) I i (b (γ x)) (mfderiv (𝓡 1) (𝓡∂ 2) b (γ x)
      (mfderiv (𝓡 1) (𝓡 1) γ x (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))))⟩ :
        TangentBundle I W) ∈ bd.tangents) :
    (Manifold.Orientation.euclidean 1).PreservesAt oN γ x := by
  obtain ⟨a, ha, hfr⟩ := F.crosses_boundary' _ hv
  rw [hframes] at hfr
  obtain ⟨s, c, hc, he⟩ := hfr
  obtain rfl : s = b (γ x) := hinj
    (congrArg (fun p : TangentBundle I W × TangentBundle I W => p.1.proj) he).symm
  have h0 : a = (mfderiv (𝓡∂ 2) I i (b (γ x)) (c 0) : E) :=
    congrArg (fun p : TangentBundle I W × TangentBundle I W => (p.1.2 : E)) he
  have h1 : mfderiv (𝓡 1) (𝓡∂ 2) b (γ x)
      (mfderiv (𝓡 1) (𝓡 1) γ x (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) = c 1 :=
    hd _ (congrArg (fun p : TangentBundle I W × TangentBundle I W => (p.2.2 : E)) he)
  obtain ⟨-, -, hrange, -, hfin, hor⟩ := hb
  have hbd : (𝓡∂ 2).IsBoundaryPoint (b (γ x)) :=
    show b (γ x) ∈ (𝓡∂ 2).boundary S from hrange ▸ mem_range_self (γ x)
  have hbW : I.IsBoundaryPoint (i (b (γ x))) :=
    (F.inter_boundary'.symm.subset ⟨_, hv, rfl⟩).2
  have hout : Manifold.IsOutwardPointing (𝓡∂ 2) (b (γ x)) (c 0) :=
    Manifold.isOutwardPointing_of_neg_mfderiv_mem_interior ((hi _).mdifferentiableAt (by simp)) hbd
      hbW (u := c 0) (h0 ▸ ha)
  have f1 : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  have f2 : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have : Unique (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) := (finCongr f1).unique
  let v : EuclideanSpace ℝ (Fin 1) :=
    mfderiv (𝓡 1) (𝓡 1) γ x (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hv0 : v ≠ 0 := fun h => c.ne_zero 1 (h1.symm.trans ((congrArg _ h).trans (map_zero _)))
  let bN₀ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)) :=
    basisOfLinearIndependentOfCardEqFinrank (b := fun _ => v) (linearIndependent_unique_iff.2 hv0)
      (Fintype.card_fin _)
  let bN : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (TangentSpace (𝓡 1) (γ x)) := bN₀
  have hbN : ⇑bN = fun _ => v := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have hiff := hor (γ x) bN (c.reindex (finCongr f2.symm)) (by
    rw [Basis.reindex_apply, show (finCongr f2.symm).symm (Fin.cast hfin 0) = 0 from Fin.ext rfl]
    exact hout) fun k => by
    rw [Basis.reindex_apply, hbN, show (finCongr f2.symm).symm (Fin.cast hfin k.succ) = 1 from
      Fin.ext (by simp [Unique.eq_default k])]
    exact h1.symm
  have hcor : (c.reindex (finCongr f2.symm)).orientation = oS.toFun (b (γ x)) := by
    rw [Basis.orientation_reindex, hc]
    have hre : ∀ {n n' : ℕ} (e : n = n') (e' : n' = n)
        (w : _root_.Orientation ℝ (TangentSpace (𝓡∂ 2) (b (γ x))) (Fin n)),
        _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) (b (γ x))) (finCongr e')
          (_root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) (b (γ x))) (finCongr e) w) = w := by
      rintro n _ rfl e' w
      simp
    exact hre _ _ _
  let bE : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)) :=
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex (finCongr f1.symm)
  refine Manifold.Orientation.preservesAt_of_basis rfl
    (bE : Basis _ ℝ (TangentSpace (𝓡 1) x)) (Basis.orientation_reindex _ _) bN (hiff.2 hcor)
    fun k => ?_
  rw [hbN]
  have hk : bE k = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    simp only [bE, Basis.reindex_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    rw [Subsingleton.elim ((finCongr f1.symm).symm k) 0]
  exact congrArg (mfderiv (𝓡 1) (𝓡 1) γ x) hk

/-- **A chain whose boundary is the link.**  Every filling has a relative class represented by a
chain whose boundary is the sum of the components of the boundary link, each run once in its
direction. -/
theorem Filling.exists_boundary_eq_sum_loopChain [FiniteDimensional ℝ E] (F : Filling o bd L)
    {n : ℕ} {K : Knot.Link I W n}
    (hK : bd.tangents = {v | ∃ i t, ∃ a : ℝ, 0 < a ∧
      v = ⟨K i t, a • mfderiv 𝓘(ℝ, ℝ) I (K i) t (1 : ℝ)⟩})
    {c : Fin n → C(Circle, bd.carrier)} (hc : ∀ i t, (c i (Circle.exp t) : W) = K i t) :
    ∃ y : singularChain W 2, F.HasRelativeClass (relativeClass bd.carrier y) ∧
      singularChainBoundary W 2 y =
        singularChainPush 1 ⟨Subtype.val, continuous_subtype_val⟩ (∑ i, loopChain (c i)) := by
  obtain ⟨S₀, _, _, _, _, _, o₀, i₀, ν, hi₀, hinj₀, hd₀, -, -, -, hcar, hbdy, hframes, -⟩ :=
    F.surface.exists_parametrization'
  -- the oriented boundary of the surface
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary S₀) :=
    Manifold.BoundaryChart.boundaryChartedSpace 2 S₀
  have : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary S₀) :=
    Manifold.BoundaryChart.isManifold_boundary 2 S₀
  have hcs := Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 2 S₀
  obtain ⟨oY, hoY⟩ := Manifold.Orientation.exists_isBoundary_subtypeVal (m := 1) hcs o₀
  have : CompactSpace ((𝓡∂ 2).boundary S₀) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := S₀) (n := ∞) (by simp)).isCompact
  have hval : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ (Subtype.val : (𝓡∂ 2).boundary S₀ → S₀) :=
    Manifold.BoundaryChart.contMDiff_subtypeVal (n := 2) _ hcs
  let P : C((𝓡∂ 2).boundary S₀, W) := ⟨fun y => i₀ y, hi₀.continuous.comp continuous_subtype_val⟩
  have hP : ContMDiff (𝓡 1) I ∞ P := hi₀.comp hval
  have hPinj : Injective P := hinj₀.comp Subtype.val_injective
  have hPd : ∀ y v, mfderiv (𝓡 1) I P y v =
      mfderiv (𝓡∂ 2) I i₀ (y : S₀) (mfderiv (𝓡 1) (𝓡∂ 2) Subtype.val y v) := fun y v =>
    congrArg (fun T => T v) (mfderiv_comp (g := i₀) (f := Subtype.val) y
      ((hi₀ _).mdifferentiableAt (by simp)) ((hval y).mdifferentiableAt (by simp)))
  have hPdi : ∀ y, Injective (mfderiv (𝓡 1) I P y) := fun y v w h => by
    rw [hPd, hPd] at h
    exact hoY.2.2.2.1 y (hd₀ _ h)
  -- the components of the link as curves of the boundary
  have hmem : ∀ w : bd.carrier, ∃ y, P y = w := fun w => by
    have h : (w : W) ∈ F.surface.boundary := F.boundary_eq' ▸ Or.inl w.2
    rw [hbdy] at h
    obtain ⟨s, hs, hsw⟩ := h
    exact ⟨⟨s, hs⟩, hsw⟩
  choose lift hlift using hmem
  have hliftc : Continuous lift := by
    rw [(P.continuous.isClosedEmbedding hPinj).isEmbedding.continuous_iff,
      show (P : _ → W) ∘ lift = Subtype.val from funext hlift]
    exact continuous_subtype_val
  let κ : Fin n → C(Manifold.FlatTorus 1, (𝓡∂ 2).boundary S₀) := fun i =>
    (⟨lift, hliftc⟩ : C(bd.carrier, (𝓡∂ 2).boundary S₀)).comp
      ((c i).comp Manifold.FlatTorus.toUnitCircle)
  have hκ : ∀ i x, P (κ i (Manifold.FlatTorus.proj x)) = K i (2 * Real.pi * x 0) := fun i x => by
    rw [← hc, ← Manifold.FlatTorus.toUnitCircle_proj]
    exact hlift _
  let ℓ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := (2 * Real.pi) • EuclideanSpace.proj (0 : Fin 1)
  have hκp : ∀ i, (P ∘ κ i) ∘ Manifold.FlatTorus.proj = K i ∘ ℓ := fun i => funext (hκ i)
  have hκs : ∀ i, ContMDiff (𝓡 1) I ∞ (P ∘ κ i) := fun i =>
    Manifold.FlatTorus.contMDiff_of_comp_proj
      (hκp i ▸ (K.contMDiff i).comp ℓ.contDiff.contMDiff)
  have hκm : ∀ i q, MDifferentiableAt (𝓡 1) (𝓡 1) (κ i) q := fun i q =>
    (Manifold.mdifferentiableAt_of_comp_eventuallyEq (Φ := κ i) (j' := P)
      (κ i).continuous.continuousAt ((hP _).mdifferentiableAt (by simp))
      ((hκs i q).mdifferentiableAt (by simp)) (hPdi _) (Filter.Eventually.of_forall fun _ => rfl)).1
  have hκd : ∀ i q, MDifferentiableAt (𝓡 1) (𝓡 1) (κ i) q ∧
      (Manifold.FlatTorus.orientation 1).PreservesAt oY (κ i) q := fun i q => by
    refine ⟨hκm i q, ?_⟩
    obtain ⟨x, rfl⟩ := Manifold.FlatTorus.proj_surjective q
    have hpr : MDifferentiableAt (𝓡 1) (𝓡 1)
        (Manifold.FlatTorus.proj : EuclideanSpace ℝ (Fin 1) → Manifold.FlatTorus 1) x :=
      (Manifold.FlatTorus.isLocalDiffeomorph_proj ∞ x).mdifferentiableAt (by simp)
    refine (Manifold.FlatTorus.preserves_proj 1 x).of_comp_right
      (F.preservesAt_of_mem_tangents hi₀ hinj₀ hd₀ hframes hoY ?_) (hκm i _) hpr
    rw [hK]
    refine ⟨i, ℓ x, 2 * Real.pi, Real.two_pi_pos, ?_⟩
    have hext : ∀ {p q : W} {u v : E}, p = q → u = v →
        (⟨p, u⟩ : TangentBundle I W) = ⟨q, v⟩ := by
      rintro p _ u _ rfl rfl
      rfl
    refine hext (hκ i x) ?_
    have h1 : MDifferentiableAt (𝓡 1) (𝓡 1) (κ i ∘ Manifold.FlatTorus.proj) x :=
      (hκm i _).comp x hpr
    have h2 := congrArg (fun T => T (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))
      (mfderiv_comp (g := P) x ((hP _).mdifferentiableAt (by simp)) h1)
    have h3 := congrArg (fun T => T (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))
      (mfderiv_comp (I := 𝓡 1) (I' := 𝓘(ℝ, ℝ)) (I'' := I) (g := K i) (f := ℓ) x
        ((K.contMDiff i _).mdifferentiableAt (by simp)) ℓ.mdifferentiableAt)
    have h4 : (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) ℓ x (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) : ℝ) =
        (2 * Real.pi) • (1 : ℝ) := by
      rw [ℓ.mfderiv_eq]
      show (2 * Real.pi) • (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = _
      rw [PiLp.single_apply, if_pos rfl]
    refine (hPd _ _).symm.trans (h2.symm.trans ((congrArg (fun f : EuclideanSpace ℝ (Fin 1) → W =>
      (mfderiv (𝓡 1) I f x (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) : E)) (hκp i)).trans
        (h3.trans ?_)))
    exact (congrArg (mfderiv 𝓘(ℝ, ℝ) I (K i) (ℓ x)) h4).trans (map_smul _ _ _)
  have hκi : ∀ i j s t, κ i s = κ j t → i = j ∧ s = t := fun i j s t h => by
    obtain ⟨x, rfl⟩ := Manifold.FlatTorus.proj_surjective s
    obtain ⟨y, rfl⟩ := Manifold.FlatTorus.proj_surjective t
    have h1 := congrArg P h
    rw [hκ, hκ] at h1
    obtain ⟨hij, k, hk⟩ := K.injective h1
    refine ⟨hij, Manifold.FlatTorus.injective_toUnitCircle ?_⟩
    rw [Manifold.FlatTorus.toUnitCircle_proj, Manifold.FlatTorus.toUnitCircle_proj,
      Circle.exp_eq_exp]
    exact ⟨k, by linarith⟩
  have hκr : ⋃ i, range (κ i) = P ⁻¹' bd.carrier := by
    refine Subset.antisymm (iUnion_subset fun i => ?_) fun y hy => ?_
    · rintro _ ⟨q, rfl⟩
      show P (lift _) ∈ bd.carrier
      rw [hlift]
      exact Subtype.prop _
    · obtain ⟨v, hv, hvy⟩ := hy
      rw [hK] at hv
      obtain ⟨i, t, a, -, rfl⟩ := hv
      refine mem_iUnion.2 ⟨i, Manifold.FlatTorus.proj
        (EuclideanSpace.single (0 : Fin 1) (t / (2 * Real.pi))), hPinj ?_⟩
      rw [hκ, PiLp.single_apply, if_pos rfl, mul_div_cancel₀ _ Real.two_pi_pos.ne']
      exact hvy
  -- a fundamental cycle of the boundary bounds one of the surface
  obtain ⟨u, hu⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace oY (n := 1)
    finrank_euclideanSpace_fin
  obtain ⟨w, hw, hbw⟩ := (hoY.exists_bordism_fundamentalCycle hval).1 u hu
  -- its parts on the link and in the balls
  have hUc : IsClosed (P ⁻¹' ⋃ i, (F.ball i).image) := IsClosed.preimage P.continuous
    (isClosed_iUnion_of_finite fun i => (F.ball i).isCompact_image.isClosed)
  have hLc : IsClosed (P ⁻¹' bd.carrier) := F.isClosed_carrier_boundary.preimage P.continuous
  have hcov : P ⁻¹' bd.carrier ∪ P ⁻¹' (⋃ i, (F.ball i).image) = univ :=
    eq_univ_of_forall fun y => F.boundary_subset (hbdy.symm.subset ⟨y, y.2, rfl⟩)
  have hdis : Disjoint (P ⁻¹' bd.carrier) (P ⁻¹' ⋃ i, (F.ball i).image) :=
    F.disjoint_carrier_boundary.preimage P
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_add_of_mem_singularChainsIn_union_of_isClosed hLc hUc hdis
    (c := u) (by
      rw [hcov]
      simp [mem_singularChainsIn_iff])
  obtain ⟨e, he, hbe⟩ := Manifold.IsFundamentalCycle.exists_boundary_eq_sum_push_sub hLc hUc hdis
    hcov (Manifold.FlatTorus.isFundamentalCycle_cubeCycle 0) hκd hκi hκr ha hb hu
  have hPb : singularChainPush 1 P b ∈ singularChainsIn W (⋃ i, (F.ball i).image) 1 :=
    singularChainPush_mem_singularChainsIn _ P (mapsTo_preimage P _) hb
  have hb0 : singularChainBoundary ((𝓡∂ 2).boundary S₀) 1 b = 0 := by
    have h := hu.singularChainBoundary_eq_zero
    rw [map_add] at h
    refine eq_zero_of_mem_singularChainsIn_of_disjoint hdis ?_
      (singularChainBoundary_mem_singularChainsIn (n := 1) hb)
    rw [eq_neg_of_add_eq_zero_right h]
    exact Submodule.neg_mem _ (singularChainBoundary_mem_singularChainsIn (n := 1) ha)
  obtain ⟨f, hf, hf'⟩ := exists_boundary_eq_of_mem_iUnion (k := 0) F.disjoint'
    (Or.inr fun i => (F.ball i).isCompact_image.isClosed)
    (fun i => (F.ball i).contractibleSpace_image) hPb (by
      rw [singularChainBoundary_singularChainPush]
      exact (congrArg _ hb0).trans (map_zero _))
  let j : C(S₀, W) := ⟨i₀, hi₀.continuous⟩
  have h1 : singularChainBoundary W 2 (singularChainPush 2 j w + -f) = singularChainPush 1 P a := by
    rw [map_add, map_neg, hf', singularChainBoundary_singularChainPush]
    refine (congrArg (fun t => singularChainPush 1 j t + -singularChainPush 1 P b) hbw).trans ?_
    rw [← singularChainPush_comp]
    show singularChainPush 1 P (a + b) + -singularChainPush 1 P b = _
    rw [map_add, add_neg_cancel_right]
  have hPa : singularChainPush 1 P a ∈ singularChainsIn W bd.carrier 1 :=
    singularChainPush_mem_singularChainsIn _ P (mapsTo_preimage P _) ha
  have hPe : singularChainPush 2 P e ∈ singularChainsIn W bd.carrier 2 :=
    singularChainPush_mem_singularChainsIn _ P (mapsTo_preimage P _) he
  refine ⟨singularChainPush 2 j w + -f + singularChainPush 2 P e, ⟨S₀, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, o₀, j, w, -f, hi₀, hinj₀, hcar.symm,
    fun s b hb => ?_, hw, Submodule.neg_mem _ hf, ?_, ?_⟩, ?_⟩
  · rw [hframes]
    exact ⟨s, b, hb, rfl⟩
  · change singularChainBoundary W 2 (singularChainPush 2 j w + -f) ∈ _
    exact h1 ▸ hPa
  · change relativeClass _ _ = relativeClass _ (singularChainPush 2 j w + -f)
    rw [relativeClass_eq, relativeClass_eq]
    refine (relChainClass_eq_of_homologousRel (h1.symm ▸ hPa)
      ⟨0, singularChainPush 2 P e, hPe, ?_⟩).symm
    rw [map_zero]
    abel
  · rw [map_add, h1, singularChainBoundary_singularChainPush]
    refine (congrArg (fun t => singularChainPush 1 P a + singularChainPush 1 P t) hbe).trans ?_
    rw [map_sub, add_sub_cancel, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Manifold.FlatTorus.push_cubeCycle_one, ← singularChainPush_comp, ← singularChainPush_comp]
    refine congrArg (fun g => singularChainPush 1 g _) (ContinuousMap.ext fun q => ?_)
    exact hlift _

/-- **The boundary of the class is the boundary link.**  The connecting map sends the class of a
filling relative to its boundary link to the sum of the classes of the components of the link, each
run once in its direction. -/
theorem Filling.HasRelativeClass.boundary_eq [FiniteDimensional ℝ E] {F : Filling o bd L}
    {x : relativeHomology ℤ (univ : Set W) bd.carrier (subset_univ _) 2} (hx : F.HasRelativeClass x)
    {n : ℕ} {K : Knot.Link I W n}
    (hK : bd.tangents = {v | ∃ i t, ∃ a : ℝ, 0 < a ∧
      v = ⟨K i t, a • mfderiv 𝓘(ℝ, ℝ) I (K i) t (1 : ℝ)⟩})
    {c : Fin n → C(Circle, bd.carrier)} (hc : ∀ i t, (c i (Circle.exp t) : W) = K i t) :
    (relativeHomology.boundary ℤ univ bd.carrier (subset_univ _) 1).hom x =
      ∑ i, cycleClass ℤ (singularChainComplexB ℤ bd.carrier) 1
        ((singularChainLinearEquivFinsupp ℤ bd.carrier 1).symm (loopChain (c i))) := by
  obtain ⟨y, hy, hby⟩ := F.exists_boundary_eq_sum_loopChain hK hc
  rw [hx.unique hy, relativeClass_eq, boundary_relChainClass hby, map_sum]
  exact cycleClass_sum ℤ 1 _ _ fun i _ =>
    isCycle_singularChainLinearEquivFinsupp_symm _ (singularChainBoundary_loopChain (c i))

end Lasagna

end
