import Canon.InstantonFloer.Closed.Connection
import Canon.Lemmas.Bordism.CollarGerm
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Domain.EndClass
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.SpinTQFT.Rigid.BordismGluing
import Canon.Lemmas.Skein.SurfaceChart

/-!
# Frames of collars

A positive frame of a three-manifold is completed along an incoming collar by the velocity with
`t` the opposite of the coordinate of the half line, along an outgoing collar by the coordinate,
and along a bicollar by the opposite of the coordinate of the line; the pieces of a gluing carry
their frames to the last one.

## Main definitions

* `FloerAnalysis.frameMap F`, `FloerAnalysis.collarFrame σ c e`,
  `FloerAnalysis.bicollarFrame W₁ W₂ j₁ j₂ e`.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.isTubeReading_inCollar`,
  `FurtherProofs.DInvariant.FloerAnalysis.isTubeReading_outCollar`,
  `FurtherProofs.DInvariant.FloerAnalysis.isTubeReading_bicollar`: they are positive frames.
* `FurtherProofs.DInvariant.FloerAnalysis.isEndFrame_inEnd`,
  `FurtherProofs.DInvariant.FloerAnalysis.isEndFrame_outEnd`: the frames of the ends. -/

open Set Function Module Bundle

open scoped Manifold ContDiff

open FloerAnalysis.LoopSurgery

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis

open _root_.FloerAnalysis

open FurtherProofs.DInvariant

@[reducible] private def E3 : Type := EuclideanSpace ℝ (Fin 3)

@[reducible] private def E1 : Type := EuclideanSpace ℝ (Fin 1)

@[reducible] private def E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The frame `e` is a positive continuous frame of `Y`. -/
structure IsPositiveFrame {Y : Type} [TopologicalSpace Y] [ChartedSpace E3 Y]
    [IsManifold (𝓡 3) ∞ Y] (oY : Manifold.Orientation (𝓡 3) Y)
    (e : ∀ y : Y, E3 →L[ℝ] TangentSpace (𝓡 3) y) : Prop where
  continuous : Continuous fun p : Y × E3 => (⟨p.1, e p.1 p.2⟩ : TangentBundle (𝓡 3) Y)
  bijective : ∀ y, Bijective (e y)
  positive : ∀ y (B : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) y)),
    (∀ i, B i = e y (EuclideanSpace.basisFun (Fin 3) ℝ i)) →
      (B.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = oY.toFun y

section Frame

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y}

/-- The combinations of the fields of an oriented frame. -/
def frameMap (F : InstantonFloer.Closed.OrientedFrame oY) (y : Y) :
    E3 →L[ℝ] TangentSpace (𝓡 3) y :=
  ∑ i, (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).smulRight (F.toFun i y)

/-- **An oriented frame is a positive frame.** -/
theorem isPositiveFrame_frameMap (F : InstantonFloer.Closed.OrientedFrame oY) :
    IsPositiveFrame oY (frameMap F) := by
  have happ : ∀ y (x : E3), frameMap F y x =
      (1 : ℝ) • (x 0 • F.toFun 0 y + x 1 • F.toFun 1 y) + x 2 • F.toFun 2 y := fun y x => by
    simp [frameMap, Fin.sum_univ_three]
  have hb : ∀ y i, frameMap F y (EuclideanSpace.basisFun (Fin 3) ℝ i) =
      F.isFrame.toBasisAt (mem_univ y) i := fun y i => by
    rw [happ, IsLocalFrameOn.toBasisAt_coe]
    fin_cases i <;> simp
  refine ⟨?_, fun y => ?_, fun y B hB => ?_⟩
  · simp only [happ]
    have hc : ∀ i, Continuous fun p : Y × E3 =>
        (⟨p.1, F.toFun i p.1⟩ : TangentBundle (𝓡 3) Y) := fun i =>
      ((contMDiffOn_univ.1 (F.isFrame.contMDiffOn i)).continuous).comp continuous_fst
    exact Manifold.continuous_tangent_smul_add_smul
      (σ := fun p : Y × E3 => p.2 0 • F.toFun 0 p.1 + p.2 1 • F.toFun 1 p.1)
      (τ := fun p : Y × E3 => F.toFun 2 p.1)
      (Manifold.continuous_tangent_smul_add_smul (σ := fun p : Y × E3 => F.toFun 0 p.1)
        (τ := fun p : Y × E3 => F.toFun 1 p.1) (hc 0) (hc 1) (by fun_prop) (by fun_prop))
      (hc 2) continuous_const (by fun_prop)
  · let L : E3 ≃ₗ[ℝ] TangentSpace (𝓡 3) y :=
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.equiv (F.isFrame.toBasisAt (mem_univ y))
        (Equiv.refl _)
    have e : ⇑(frameMap F y) = L := by
      have : (frameMap F y).toLinearMap = L.toLinearMap :=
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun i =>
          (show _ = L ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i) by
            rw [Basis.equiv_apply]; simpa using hb y i)
      exact funext fun x => LinearMap.congr_fun this x
    rw [e]
    exact L.bijective
  · rw [Basis.eq_of_apply_eq (b₁ := B) (b₂ := F.isFrame.toBasisAt (mem_univ y))
      fun i => (hB i).trans (hb y i)]
    exact F.positive y

end Frame

section Collar

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {Y : Type} [TopologicalSpace Y] [ChartedSpace E3 Y]
  [IsManifold (𝓡 3) ∞ Y] {oX : Manifold.Orientation (𝓡∂ 4) X}
  {oY : Manifold.Orientation (𝓡 3) Y}

/-- The pair `(x, t)` as a vector of a collar: `x` in the frame and `σ t` along the half line. -/
def collarVector (σ : ℝ) (e : ∀ y : Y, E3 →L[ℝ] TangentSpace (𝓡 3) y) (y : Y) :
    TubeVector →L[ℝ] E1 × E3 :=
  ((ContinuousLinearMap.snd ℝ E3 ℝ).smulRight (σ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).prod
    ((e y : E3 →L[ℝ] E3).comp (ContinuousLinearMap.fst ℝ E3 ℝ))

/-- The frame of `X` along a collar `c`. -/
def collarFrame (σ : ℝ) (c : EuclideanHalfSpace 1 × Y → X)
    (e : ∀ y : Y, E3 →L[ℝ] TangentSpace (𝓡 3) y) (p : EuclideanHalfSpace 1 × Y) :
    TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) (c p) :=
  (mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) c p : E1 × E3 →L[ℝ] E4).comp (collarVector σ e p.2)

variable {σ : ℝ} {c : EuclideanHalfSpace 1 × Y → X}
  {e : ∀ y : Y, E3 →L[ℝ] TangentSpace (𝓡 3) y}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The vector of a collar of a pair. -/
theorem collarVector_apply (y : Y) (v : TubeVector) :
    collarVector σ e y v = (v.2 • (σ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)), e y v.1) :=
  rfl

omit [IsManifold (𝓡∂ 4) ∞ X] [IsManifold (𝓡 3) ∞ Y] in
/-- The frame of a collar on a pair. -/
theorem collarFrame_apply (p : EuclideanHalfSpace 1 × Y) (x : E3) (t : ℝ) :
    collarFrame σ c e p (x, t) = mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) c p
      (t • (σ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)), e p.2 x) :=
  rfl

/-- The frame of a collar is continuous. -/
theorem continuous_collarFrame (he : IsPositiveFrame oY e)
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ c) :
    Continuous fun p : (EuclideanHalfSpace 1 × Y) × TubeVector =>
      (⟨c p.1, collarFrame σ c e p.1 p.2⟩ : TangentBundle (𝓡∂ 4) X) := by
  have h1 : Continuous fun p : (EuclideanHalfSpace 1 × Y) × TubeVector =>
      (⟨p.1.1, p.2.2 • (σ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))⟩ :
        TangentBundle (𝓡∂ 1) (EuclideanHalfSpace 1)) := by
    rw [← continuousOn_univ]
    exact Manifold.continuousOn_tangent_modelSpace_iff.2
      ⟨(continuous_fst.comp continuous_fst).continuousOn, by fun_prop⟩
  have h2 : Continuous fun p : (EuclideanHalfSpace 1 × Y) × TubeVector =>
      (⟨p.1.2, e p.1.2 p.2.1⟩ : TangentBundle (𝓡 3) Y) :=
    he.continuous.comp ((continuous_snd.comp continuous_fst).prodMk
      (continuous_fst.comp continuous_snd))
  exact (hc.contMDiff.continuous_tangentMap (by simp)).comp
    ((contMDiff_equivTangentBundleProd_symm (n := ∞)).continuous.comp (h1.prodMk h2))

omit [IsManifold (𝓡∂ 4) ∞ X] in
/-- The frame of a collar is bijective. -/
theorem bijective_collarFrame (he : IsPositiveFrame oY e) (hσ : σ ≠ 0)
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ c) (p : EuclideanHalfSpace 1 × Y) :
    Bijective (collarFrame σ c e p) := by
  have hv : Bijective (collarVector σ e p.2) := by
    refine ⟨fun v w hvw => ?_, fun u => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hvw
      refine Prod.ext ((he.bijective p.2).1 h2) ?_
      have h3 := congrArg (fun u : E1 => u 0) h1
      simpa [collarVector_apply, hσ] using h3
    · obtain ⟨x, hx⟩ := (he.bijective p.2).2 u.2
      refine ⟨(x, u.1 0 / σ), Prod.ext ?_ hx⟩
      ext i
      fin_cases i
      simp [collarVector_apply, hσ]
  exact ((hc p).mfderivToContinuousLinearEquiv (by simp)).bijective.comp hv

/-- The sign of the frame of a collar. -/
theorem orientation_collarFrame (he : IsPositiveFrame oY e)
    {o' : Manifold.Orientation (𝓡∂ 4) X} {p : EuclideanHalfSpace 1 × Y}
    (hp : (BordismB.halfLine.prod oY).PreservesAt o' c p)
    (B : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) (c p)))
    (hB : ∀ i, B i = collarFrame σ c e p (tubeBasis i)) :
    o'.toFun (c p) = (B.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation ↔
      σ < 0 := by
  obtain ⟨T, hT, hTo⟩ := hp
  let b₃ : Basis (Fin 3) ℝ E3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map
    (LinearEquiv.ofBijective (e p.2).toLinearMap (he.bijective p.2))
  let b₁ : Basis (Fin 1) ℝ E1 := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
  let b : Basis (Fin 4) ℝ (E1 × E3) := (b₁.prod b₃).reindex finSumFinEquiv
  have hn : finrank ℝ (E1 × E3) = 4 := by simp
  have hb₃ : (b₃.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
      oY.toFun p.2 := he.positive p.2 b₃ fun i => rfl
  have ho : (BordismB.halfLine.prod oY).toFun p =
      (b.reindex (finCongr hn.symm)).orientation := by
    refine Eq.trans ?_ (Orientation.prod_orientation_reindex_finSumFinEquiv
      finrank_euclideanSpace_fin finrank_euclideanSpace_fin hn b₁ b₃)
    rw [hb₃]
    rfl
  let c' : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) (c p)) := b.map T
  have key := Manifold.reindex_map_orientation_eq_iff hn finrank_euclideanSpace_fin
    T.finrank_eq b B T
  rw [← ho] at key
  rw [← hTo]
  refine key.trans ?_
  have hprod : B.det c' * c'.det B = 1 := by
    rw [← smul_eq_mul]
    refine Eq.trans ?_ B.det_self
    conv_rhs => rw [AlternatingMap.eq_smul_basis_det c' B.det]
    rfl
  have hdet : c'.det B = -σ := by
    show (b.map T).det B = -σ
    refine (Basis.det_map b T B).trans ?_
    have hv : (fun i => T.symm (B i)) = fun i => collarVector σ e p.2 (tubeBasis i) := funext fun i => by
      exact T.symm_apply_eq.2 ((hB i).trans (hT (collarVector σ e p.2 (tubeBasis i))).symm)
    show b.det (fun i => T.symm (B i)) = -σ
    rw [hv]
    have hrepr : ∀ (v : TubeVector) (i : Fin 4), b.repr (collarVector σ e p.2 v) i =
        ![v.2 * σ, v.1 0, v.1 1, v.1 2] i := fun v i => by
      obtain ⟨k, rfl⟩ := (finSumFinEquiv (m := 1) (n := 3)).surjective i
      rw [show b.repr (collarVector σ e p.2 v) (finSumFinEquiv k) =
          (b₁.prod b₃).repr (collarVector σ e p.2 v) k by
        rw [Basis.repr_reindex_apply, Equiv.symm_apply_apply]]
      rcases k with k | k
      · fin_cases k
        refine (Basis.prod_repr_inl b₁ b₃ _ _).trans ?_
        simp [b₁, collarVector_apply]
        rfl
      · refine (Basis.prod_repr_inr b₁ b₃ _ _).trans ?_
        have h3 : b₃.repr (collarVector σ e p.2 v).2 k = v.1 k := by
          exact congrArg (fun x : E3 => x k)
            ((LinearEquiv.ofBijective (e p.2).toLinearMap (he.bijective p.2)).symm_apply_apply v.1)
        rw [h3]
        fin_cases k <;> rfl
    have htb : ∀ i, tubeBasis i = ![(EuclideanSpace.single (0 : Fin 3) (1 : ℝ), (0 : ℝ)),
        (EuclideanSpace.single 1 1, 0), (EuclideanSpace.single 2 1, 0), (0, 1)] i := fun i => by
      obtain ⟨k, rfl⟩ := (finSumFinEquiv (m := 3) (n := 1)).surjective i
      rw [tubeBasis, Basis.reindex_apply, Equiv.symm_apply_apply, Basis.prod_apply]
      rcases k with k | k <;> fin_cases k <;> simp <;> rfl
    rw [Basis.det_apply, Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.det_fin_three, Basis.toMatrix_apply, hrepr, htb,
      Fin.succAbove]
    ring
  show 0 < B.det c' ↔ σ < 0
  rw [hdet] at hprod
  constructor <;> intro h <;> nlinarith

end Collar

section Bordism

variable {M N P : BordismB.ClosedOrientedManifold 3}

/-- **The frame along an incoming collar.** -/
theorem isTubeReading_inCollar (W : BordismB M N)
    {e : ∀ y : M.carrier, E3 →L[ℝ] TangentSpace (𝓡 3) y}
    (he : IsPositiveFrame M.orientation e) :
    IsTubeReading W.orientation W.inCollar (collarFrame (-1) W.inCollar e) :=
  ⟨continuous_collarFrame he W.isLocalDiffeomorph_inCollar,
    bijective_collarFrame he (by norm_num) W.isLocalDiffeomorph_inCollar, fun p B hB =>
      ((orientation_collarFrame he (W.preserves_inCollar p) B hB).2
        (by norm_num)).symm⟩

/-- **The frame along an outgoing collar.** -/
theorem isTubeReading_outCollar (W : BordismB M N)
    {e : ∀ y : N.carrier, E3 →L[ℝ] TangentSpace (𝓡 3) y}
    (he : IsPositiveFrame N.orientation e) :
    IsTubeReading W.orientation W.outCollar (collarFrame 1 W.outCollar e) := by
  refine ⟨continuous_collarFrame he W.isLocalDiffeomorph_outCollar,
    bijective_collarFrame he one_ne_zero W.isLocalDiffeomorph_outCollar, fun p B hB => ?_⟩
  have h := orientation_collarFrame he (W.reverses_outCollar p) B hB
  have : FiniteDimensional ℝ (TangentSpace (𝓡∂ 4) (W.outCollar p)) :=
    inferInstanceAs (FiniteDimensional ℝ E4)
  refine (Orientation.eq_or_eq_neg _ (W.orientation.toFun (W.outCollar p))
    (Fintype.card_fin _)).resolve_right fun hneg => ?_
  have := h.1 hneg.symm
  norm_num at this

/-- The differential of an end. -/
private theorem mfderiv_end {W : BordismB M N} {K : BordismB.ClosedOrientedManifold 3}
    {c : EuclideanHalfSpace 1 × K.carrier → W.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ c) (τ : EuclideanHalfSpace 1)
    (y : K.carrier) :
    HasMFDerivAt (𝓡 3) (𝓡∂ 4) (fun y => c (τ, y)) y
      ((mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) c (τ, y)).comp
        ((0 : E3 →L[ℝ] E1).prod (ContinuousLinearMap.id ℝ E3))) :=
  ((hc _).mdifferentiableAt (by simp)).hasMFDerivAt.comp y
    ((hasMFDerivAt_const τ y).prodMk (hasMFDerivAt_id y))

/-- An end with its frame. -/
private theorem isEndFrame_of_collar {W : BordismB M N} {K : BordismB.ClosedOrientedManifold 3}
    {σ : ℝ} {c : EuclideanHalfSpace 1 × K.carrier → W.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ c)
    {e : ∀ y : K.carrier, E3 →L[ℝ] TangentSpace (𝓡 3) y}
    (he : IsPositiveFrame K.orientation e)
    (hA : IsTubeReading W.orientation c (collarFrame σ c e)) (τ : EuclideanHalfSpace 1) :
    IsEndFrame W.orientation K.orientation (fun y => c (τ, y)) e
      fun y => collarFrame σ c e (τ, y) :=
  ⟨hA.comp (continuous_const.prodMk continuous_id), he.continuous, he.bijective, he.positive,
    fun y x => by
      rw [(mfderiv_end hc τ y).mfderiv, collarFrame_apply, zero_smul]
      rfl⟩

/-- **The frame of the incoming end.** -/
theorem isEndFrame_inEnd (W : BordismB M N) (τ : EuclideanHalfSpace 1)
    {e : ∀ y : M.carrier, E3 →L[ℝ] TangentSpace (𝓡 3) y}
    (he : IsPositiveFrame M.orientation e) :
    IsEndFrame W.orientation M.orientation (fun y => W.inCollar (τ, y)) e
      fun y => collarFrame (-1) W.inCollar e (τ, y) :=
  isEndFrame_of_collar W.isLocalDiffeomorph_inCollar he (isTubeReading_inCollar W he) τ

/-- **The frame of the outgoing end.** -/
theorem isEndFrame_outEnd (W : BordismB M N) (τ : EuclideanHalfSpace 1)
    {e : ∀ y : N.carrier, E3 →L[ℝ] TangentSpace (𝓡 3) y}
    (he : IsPositiveFrame N.orientation e) :
    IsEndFrame W.orientation N.orientation (fun y => W.outCollar (τ, y)) e
      fun y => collarFrame 1 W.outCollar e (τ, y) :=
  isEndFrame_of_collar W.isLocalDiffeomorph_outCollar he (isTubeReading_outCollar W he) τ

/-- A slice of a collar at the end of the half line is a piece of the boundary. -/
theorem isBoundaryPiece_inEnd (W : BordismB M N) {τ : EuclideanHalfSpace 1} (hτ : τ.1 0 = 0) :
    IsBoundaryPiece fun y => W.inCollar (τ, y) := by
  have hs : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ fun y => W.inCollar (τ, y) :=
    W.isLocalDiffeomorph_inCollar.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨hs, hs.continuous.isClosedEmbedding fun y y' hyy =>
    (Prod.mk.inj (W.injective_inCollar hyy)).2, fun y => ?_, fun y => ?_⟩
  · rw [(mfderiv_end W.isLocalDiffeomorph_inCollar τ y).mfderiv]
    exact (((W.isLocalDiffeomorph_inCollar _).mfderivToContinuousLinearEquiv
      (by simp)).injective.comp
        (f := fun u : E3 => ((0 : E1), u)) (fun u v huv => (Prod.mk.inj huv).2) :)
  · rw [W.boundary_eq]
    exact Or.inl ⟨(τ, y), hτ, rfl⟩

/-- A slice of an outgoing collar at the end of the half line is a piece of the boundary. -/
theorem isBoundaryPiece_outEnd (W : BordismB M N) {τ : EuclideanHalfSpace 1} (hτ : τ.1 0 = 0) :
    IsBoundaryPiece fun y => W.outCollar (τ, y) := by
  have hs : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ fun y => W.outCollar (τ, y) :=
    W.isLocalDiffeomorph_outCollar.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨hs, hs.continuous.isClosedEmbedding fun y y' hyy =>
    (Prod.mk.inj (W.injective_outCollar hyy)).2, fun y => ?_, fun y => ?_⟩
  · rw [(mfderiv_end W.isLocalDiffeomorph_outCollar τ y).mfderiv]
    exact (((W.isLocalDiffeomorph_outCollar _).mfderivToContinuousLinearEquiv
      (by simp)).injective.comp
        (f := fun u : E3 => ((0 : E1), u)) (fun u v huv => (Prod.mk.inj huv).2) :)
  · rw [W.boundary_eq]
    exact Or.inr ⟨(τ, y), hτ, rfl⟩

end Bordism

section Bicollar

variable {A B C : BordismB.ClosedOrientedManifold 3} {W₁ : BordismB A B} {W₂ : BordismB B C}
  {W : BordismB A C} {j₁ : W₁.carrier → W.carrier} {j₂ : W₂.carrier → W.carrier}

/-- The frame of a gluing along the bicollar. -/
def bicollarFrame (W₁ : BordismB A B) (W₂ : BordismB B C) (j₁ : W₁.carrier → W.carrier)
    (j₂ : W₂.carrier → W.carrier) (e : ∀ y : B.carrier, E3 →L[ℝ] TangentSpace (𝓡 3) y)
    (p : ℝ × B.carrier) :
    TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) (BordismB.bicollar W₁ W₂ j₁ j₂ p) :=
  (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) (BordismB.bicollar W₁ W₂ j₁ j₂) p :
    ℝ × E3 →L[ℝ] E4).comp
      ((-(ContinuousLinearMap.snd ℝ E3 ℝ)).prod
        ((e p.2 : E3 →L[ℝ] E3).comp (ContinuousLinearMap.fst ℝ E3 ℝ)))

variable (h : BordismB.IsGluing W₁ W₂ W j₁ j₂)
  {e : ∀ y : B.carrier, E3 →L[ℝ] TangentSpace (𝓡 3) y}

include h

/-- The second piece carries its frame to that of the bicollar. -/
theorem mfderiv_right_collarFrame (p : EuclideanHalfSpace 1 × B.carrier) (v : TubeVector) :
    (mfderiv (𝓡∂ 4) (𝓡∂ 4) j₂ (W₂.inCollar p) (collarFrame (-1) W₂.inCollar e p v) : E4) =
      bicollarFrame W₁ W₂ j₁ j₂ e (Manifold.halfLineCoord p.1, p.2) v := by
  let ρ : EuclideanHalfSpace 1 × B.carrier → ℝ × B.carrier := fun q =>
    (Manifold.halfLineCoord q.1, q.2)
  have h1 : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ρ p
      (((EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ E1 E3)).prod
        (ContinuousLinearMap.snd ℝ E1 E3)) :=
    ((Manifold.hasMFDerivAt_halfLineCoord p.1).comp p (hasMFDerivAt_fst p)).prodMk
      (hasMFDerivAt_snd p)
  have h2 : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) (j₂ ∘ W₂.inCollar) p
      ((mfderiv (𝓡∂ 4) (𝓡∂ 4) j₂ (W₂.inCollar p)).comp
        (mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) W₂.inCollar p)) :=
    (h.contMDiff_right.mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      ((W₂.isLocalDiffeomorph_inCollar p).mdifferentiableAt (by simp)).hasMFDerivAt
  rw [h.comp_inCollar_eq] at h2
  have h3 := ((h.contMDiff_bicollar.mdifferentiableAt (by simp)).hasMFDerivAt.comp p h1).mfderiv
  have key := congrArg (fun L => L (collarVector (-1) e p.2 v)) (h2.mfderiv.symm.trans h3)
  refine key.trans (congrArg (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4)
    (BordismB.bicollar W₁ W₂ j₁ j₂) (ρ p)) (Prod.ext (α := ℝ) (β := E3) ?_ rfl))
  show (v.2 • ((-1 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) 0 = -v.2
  simp

/-- The first piece carries its frame to that of the bicollar. -/
theorem mfderiv_left_collarFrame (p : EuclideanHalfSpace 1 × B.carrier) (v : TubeVector) :
    (mfderiv (𝓡∂ 4) (𝓡∂ 4) j₁ (W₁.outCollar p) (collarFrame 1 W₁.outCollar e p v) : E4) =
      bicollarFrame W₁ W₂ j₁ j₂ e (-Manifold.halfLineCoord p.1, p.2) v := by
  let ρ : EuclideanHalfSpace 1 × B.carrier → ℝ × B.carrier := fun q =>
    (-Manifold.halfLineCoord q.1, q.2)
  have h1 : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ρ p
      ((-((EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ).comp
          (ContinuousLinearMap.fst ℝ E1 E3))).prod (ContinuousLinearMap.snd ℝ E1 E3)) :=
    ((Manifold.hasMFDerivAt_halfLineCoord p.1).comp p (hasMFDerivAt_fst p)).neg.prodMk
      (hasMFDerivAt_snd p)
  have h2 : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) (j₁ ∘ W₁.outCollar) p
      ((mfderiv (𝓡∂ 4) (𝓡∂ 4) j₁ (W₁.outCollar p)).comp
        (mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) W₁.outCollar p)) :=
    (h.contMDiff_left.mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      ((W₁.isLocalDiffeomorph_outCollar p).mdifferentiableAt (by simp)).hasMFDerivAt
  rw [BordismB.IsGluing.comp_outCollar_eq (W₂ := W₂) (j₂ := j₂)] at h2
  have h3 := ((h.contMDiff_bicollar.mdifferentiableAt (by simp)).hasMFDerivAt.comp p h1).mfderiv
  have key := congrArg (fun L => L (collarVector 1 e p.2 v)) (h2.mfderiv.symm.trans h3)
  refine key.trans (congrArg (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4)
    (BordismB.bicollar W₁ W₂ j₁ j₂) (ρ p)) (Prod.ext (α := ℝ) (β := E3) ?_ rfl))
  show -((v.2 • ((1 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) 0) = -v.2
  simp

omit h in
/-- A positive frame is carried to a positive frame by a map which preserves orientation. -/
private theorem isPositive_of_preservesAt {X Z : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X] [TopologicalSpace Z]
    [ChartedSpace (EuclideanHalfSpace 4) Z] [IsManifold (𝓡∂ 4) ∞ Z]
    {oX : Manifold.Orientation (𝓡∂ 4) X} {oZ : Manifold.Orientation (𝓡∂ 4) Z} {f : Z → X} {z : Z}
    (hf : oZ.PreservesAt oX f z) {A : TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) z}
    (hA : Bijective A)
    (hpos : ∀ B : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) z), (∀ i, B i = A (tubeBasis i)) →
      (B.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = oZ.toFun z)
    {x : X} (hx : f z = x) {A' : TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) x}
    (hAA : ∀ v, (mfderiv (𝓡∂ 4) (𝓡∂ 4) f z (A v) : E4) = A' v) :
    Bijective A' ∧ ∀ B : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) x),
      (∀ i, B i = A' (tubeBasis i)) →
      (B.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = oX.toFun x := by
  subst hx
  obtain ⟨T, hT, hTo⟩ := hf
  have e : ⇑A' = T ∘ A := funext fun v => (hAA v).symm.trans (hT _).symm
  refine ⟨e ▸ T.bijective.comp hA, fun B hB => ?_⟩
  let B₀ : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) z) :=
    tubeBasis.map (LinearEquiv.ofBijective A.toLinearMap hA)
  rw [← hTo, ← hpos B₀ fun i => rfl]
  refine ((Manifold.reindex_map_orientation_eq_iff finrank_euclideanSpace_fin
    finrank_euclideanSpace_fin T.finrank_eq B₀ B T).2 ?_).symm
  have : (fun i => T (B₀ i)) = B := funext fun i => by rw [hB, e]; rfl
  rw [this, B.det_self]
  exact one_pos

/-- **The frame along the bicollar.** -/
theorem isTubeReading_bicollar (he : IsPositiveFrame B.orientation e) :
    IsTubeReading W.orientation (BordismB.bicollar W₁ W₂ j₁ j₂)
      (bicollarFrame W₁ W₂ j₁ j₂ e) := by
  have key : ∀ p : ℝ × B.carrier, Bijective (bicollarFrame W₁ W₂ j₁ j₂ e p) ∧
      ∀ Bs : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) (BordismB.bicollar W₁ W₂ j₁ j₂ p)),
        (∀ i, Bs i = bicollarFrame W₁ W₂ j₁ j₂ e p (tubeBasis i)) →
        (Bs.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
          W.orientation.toFun (BordismB.bicollar W₁ W₂ j₁ j₂ p) := by
    rintro ⟨s, y⟩
    rcases le_total 0 s with hs | hs
    · have hA := isTubeReading_inCollar W₂ he
      refine isPositive_of_preservesAt (h.preserves_right _)
        (hA.bijective (Manifold.halfLineMk s, y)) (hA.positive _) (h.bicollar_of_nonneg hs y).symm
        fun v => (mfderiv_right_collarFrame h _ v).trans ?_
      rw [Manifold.halfLineCoord_mk_of_nonneg hs]
    · have hA := isTubeReading_outCollar W₁ he
      refine isPositive_of_preservesAt (h.preserves_left _)
        (hA.bijective (Manifold.halfLineMk (-s), y)) (hA.positive _)
        (BordismB.IsGluing.bicollar_of_nonpos hs y).symm
        fun v => (mfderiv_left_collarFrame h _ v).trans ?_
      rw [Manifold.halfLineCoord_mk_of_nonneg (neg_nonneg.2 hs), neg_neg]
  refine ⟨?_, fun p => (key p).1, fun p => (key p).2⟩
  have h1 : Continuous fun p : (ℝ × B.carrier) × TubeVector =>
      (⟨p.1.1, -p.2.2⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) := by
    rw [← continuousOn_univ]
    exact Manifold.continuousOn_tangent_modelSpace_iff.2
      ⟨(continuous_fst.comp continuous_fst).continuousOn, by fun_prop⟩
  have h2 : Continuous fun p : (ℝ × B.carrier) × TubeVector =>
      (⟨p.1.2, e p.1.2 p.2.1⟩ : TangentBundle (𝓡 3) B.carrier) :=
    he.continuous.comp ((continuous_snd.comp continuous_fst).prodMk
      (continuous_fst.comp continuous_snd))
  exact (h.contMDiff_bicollar.continuous_tangentMap (by simp)).comp
    ((contMDiff_equivTangentBundleProd_symm (n := ∞)).continuous.comp (h1.prodMk h2))

end Bicollar

end FurtherProofs.DInvariant.FloerAnalysis

end
