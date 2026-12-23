/-
Maps of the thickened annulus, and of half-lines over it, in its coordinates as a solid torus.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.TorusPoint
import Canon.Lemmas.FurtherProofs.SkeinCount.UpwardField
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Walls over the thickened annulus

Let `L` be the thickened annulus, with its coordinates `torusPoint`.  Maps of `L` and `[0, ∞) × L`
to a manifold that is embedded in a vector space are given by smooth functions of the coordinates
which are periodic in the angle.

## Main results

* `SkeinCount.contMDiff_of_torusPoint`: maps of `L`.
* `SkeinCount.exists_wallMap`, `SkeinCount.isProperMap_wall`: maps of `[0, ∞) × L`.
* `SkeinCount.contMDiff_mfderiv_turnedField`: the field `J ∂/∂x₃` in the vector space.
-/

open Homfly Real Set SkeinsOnBranes.Flat TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

namespace SkeinCount

/-- The projection `(t, x) ↦ x` of `ℝ⁴` on `ℝ³`. -/
def floor : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun k => EuclideanSpace.proj k.succ)

/-- On the half-space the projection is the one to the edge. -/
theorem floor_val (p : EuclideanHalfSpace 4) : floor p.1 = edgeInv p :=
  PiLp.ext fun k => by fin_cases k <;> rfl

/-- The projection forgets the first coordinate. -/
theorem floor_single : floor (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) = 0 :=
  PiLp.ext fun k => by simp [floor]

/-- The point `(|t|, x)` of `[0, ∞) × ℝ³`. -/
def aboveEdge (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanHalfSpace 4 :=
  ⟨edgeLinear x + |t| • EuclideanSpace.single 0 1, by simp [edgeLinear_apply]⟩

/-- The point `(|t|, x)` lies over `x`. -/
theorem edgeInv_aboveEdge (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    edgeInv (aboveEdge t x) = x := by
  rw [← floor_val, aboveEdge, map_add, map_smul, floor_single, smul_zero, add_zero]
  exact (floor_val (edge x)).trans (edgeInv_edge x)

/-- A point of the half-space is given by its height and its projection. -/
theorem aboveEdge_edgeInv (p : EuclideanHalfSpace 4) : aboveEdge (p.1 0) (edgeInv p) = p := by
  refine Subtype.ext (PiLp.ext fun k => ?_)
  have h := edgeLinear_apply (edgeInv p)
  simp only [aboveEdge, abs_of_nonneg p.2, PiLp.add_apply, PiLp.smul_apply, h]
  fin_cases k <;> simp [edgeInv]

/-- The points of `[0, ∞) × L` with bounded coordinates lie in a compact set. -/
theorem exists_isCompact_wall (R : ℝ) : ∃ C : Set (wall (thickening Annulus.region)), IsCompact C ∧
    ∀ p x, edgeInv p.1 = torusPoint x → p.1.1 0 ≤ R → ‖x.2‖ ≤ R → p ∈ C := by
  let w : ℝ × ℝ × ℂ → wall (thickening Annulus.region) := fun q =>
    ⟨aboveEdge q.1 (torusPoint q.2), by
      show edgeInv _ ∈ thickening _
      rw [edgeInv_aboveEdge]
      exact (torusPoint q.2).2⟩
  have hw : Continuous w := Continuous.subtype_mk (Continuous.subtype_mk
    ((edgeLinear.continuous.comp (contDiff_coe_torusPoint.continuous.comp continuous_snd)).add
      (continuous_fst.abs.smul continuous_const)) _) _
  refine ⟨w '' (Icc 0 R ×ˢ Icc 0 (2 * π) ×ˢ Metric.closedBall 0 R),
    (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))).image hw,
    fun p x hx hp hR => ⟨(p.1.1 0, toIcoMod two_pi_pos 0 x.1, x.2), ⟨⟨p.1.2, hp⟩, ?_, ?_⟩, ?_⟩⟩
  · simpa using Ico_subset_Icc_self (toIcoMod_mem_Ico two_pi_pos 0 x.1)
  · simpa using hR
  · have h : torusPoint (toIcoMod two_pi_pos 0 x.1, x.2) = torusPoint x :=
      torusPoint_eq_iff.2 ⟨toIcoDiv two_pi_pos 0 x.1, Prod.ext (by
        simp) (by simp)⟩
    exact Subtype.ext ((congrArg (aboveEdge _) ((congrArg Subtype.val h).trans hx.symm)).trans
      (aboveEdge_edgeInv p.1))

/-- A map of `[0, ∞) × L` is proper if the coordinates are bounded on the preimages of bounded
sets. -/
theorem isProperMap_wall {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {X : Type*} [TopologicalSpace X] {e : X → V}
    {f : wall (thickening Annulus.region) → X} (hf : Continuous f) (he : Topology.IsEmbedding e)
    (hb : ∀ r, ∃ R, ∀ p x, edgeInv p.1 = torusPoint x → ‖e (f p)‖ ≤ r →
      p.1.1 0 ≤ R ∧ ‖x.2‖ ≤ R) : IsProperMap f := by
  have := FiniteDimensional.proper_real V
  refine isProperMap_of_comp_of_inj hf he.continuous (isProperMap_iff_isCompact_preimage.2
    ⟨he.continuous.comp hf, fun K hK => ?_⟩) he.injective
  obtain ⟨r, hr⟩ := hK.isBounded.exists_norm_le
  obtain ⟨R, hR⟩ := hb r
  obtain ⟨C, hC, hCR⟩ := exists_isCompact_wall R
  refine hC.of_isClosed_subset (hK.isClosed.preimage (he.continuous.comp hf)) fun p hp => ?_
  obtain ⟨x, hx⟩ := torusPoint_surjective ⟨edgeInv p.1, p.2⟩
  obtain ⟨h1, h2⟩ := hR p x (congrArg Subtype.val hx).symm (hr _ hp)
  exact hCR p x (congrArg Subtype.val hx).symm h1 h2

/-- Functions of the coordinates that are periodic in the angle are functions on `[0, ∞) × L`. -/
theorem apply_eq_of_periodic {V : Type*} {G : ℝ × ℝ × ℂ → V}
    (hG : ∀ q, G (q + (0, 2 * π, 0)) = G q) (t : ℝ) {x x' : ℝ × ℂ}
    (h : torusPoint x = torusPoint x') : G (t, x') = G (t, x) := by
  obtain ⟨k, rfl⟩ := torusPoint_eq_iff.1 h
  have h1 := Function.Periodic.zsmul (f := G) (c := ((0, 2 * π, 0) : ℝ × ℝ × ℂ)) hG k (t, x)
  rw [← h1]
  simp [Prod.add_def]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {e : X → V}

/-- **Maps of the thickened annulus** from maps of its coordinates, and their derivative along the
vertical field. -/
theorem contMDiff_of_torusPoint (he : Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ e)
    {i : thickening Annulus.region → X} {g : ℝ × ℂ → V} (hg : ContDiff ℝ ∞ g)
    (hi : ∀ x, e (i (torusPoint x)) = g x) :
    ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ i ∧ ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e (i (torusPoint x))
      (mfderiv (𝓡 3) 𝓘(ℝ, E) i (torusPoint x) (upward _ (torusPoint x))) =
        fderiv ℝ g x (0, 1) := by
  have h1 : ∀ a, (fun m => e (i m)) = fun m : thickening Annulus.region => g (torusCoord a m) :=
    fun a => funext fun m => by rw [← hi, torusPoint_torusCoord]
  have h2 : ∀ x, ContDiffAt ℝ ∞ (fun p => g (torusCoord x.1 p)) (torusPoint x) := fun x =>
    hg.contDiffAt.comp _ (contDiffAt_torusCoord x)
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ fun m => e (i m) := fun m => by
    obtain ⟨x, rfl⟩ := torusPoint_surjective m
    rw [h1 x.1]
    exact ContMDiffAt.comp (g := fun p => g (torusCoord x.1 p)) _ (h2 x).contMDiffAt
      contMDiff_subtype_val.contMDiffAt
  have his : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ i := (ContMDiff.iff_comp_isImmersion he.isImmersion).2
    ⟨he.isEmbedding.continuous_iff.2 hs.continuous, hs⟩
  refine ⟨his, fun x => ?_⟩
  have h3 := mfderiv_comp (torusPoint x) (he.contMDiff.mdifferentiableAt (by simp))
    (his.mdifferentiableAt (by simp) (x := torusPoint x))
  have h4 := mfderiv_comp (torusPoint x) (I' := 𝓡 3) (g := fun p => g (torusCoord x.1 p))
    (f := Subtype.val) ((h2 x).contMDiffAt.mdifferentiableAt (by simp))
    (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
  rw [Manifold.mfderiv_opens_subtype_val, mfderiv_eq_fderiv] at h4
  rw [show e ∘ i = (fun p => g (torusCoord x.1 p)) ∘ Subtype.val from h1 x.1, h4] at h3
  refine (DFunLike.congr_fun h3 (EuclideanSpace.single 2 1)).symm.trans ?_
  -- the derivative along the height
  refine HasDerivAt.unique (F := V)
    (((h2 x).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt _)
    (HasDerivAt.congr_of_eventuallyEq
      ((hg.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt (0, 1)) (.of_forall fun s => ?_))
  have h5 := torusCoord_torusPoint (x + s • (0, 1))
  rw [coe_torusPoint_add, Prod.fst_add, Prod.smul_fst, smul_zero, add_zero] at h5
  exact congrArg g h5

/-- **Maps of `[0, ∞) × L`** from maps of the coordinates, and their derivatives along the
half-lines at the edge. -/
theorem exists_wallMap (he : Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ e) {G : ℝ × ℝ × ℂ → V}
    (hG : ContDiff ℝ ∞ G) (hper : ∀ q, G (q + (0, 2 * π, 0)) = G q) (hr : ∀ q, G q ∈ range e) :
    ∃ f : wall (thickening Annulus.region) → X, ContMDiff (𝓡∂ 4) 𝓘(ℝ, E) ∞ f ∧
      (∀ p x, edgeInv p.1 = torusPoint x → e (f p) = G (p.1.1 0, x)) ∧
      ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e (f (wallEdge _ (torusPoint x)))
        (mfderiv (𝓡∂ 4) 𝓘(ℝ, E) f (wallEdge _ (torusPoint x)) (EuclideanSpace.single 0 1)) =
          fderiv ℝ G (0, x) (1, 0) := by
  choose f hf using fun p : wall (thickening Annulus.region) =>
    hr (p.1.1 0, torusCoord 0 (edgeInv p.1))
  have hfx : ∀ p x, edgeInv p.1 = torusPoint x → e (f p) = G (p.1.1 0, x) := fun p x hx =>
    (hf p).trans (apply_eq_of_periodic hper _ (Subtype.ext
      (hx.symm.trans (congrArg Subtype.val (torusPoint_torusCoord 0 ⟨_, p.2⟩)).symm)))
  -- near a point the map is smooth in the coordinates of the half-space
  set g : ℝ → EuclideanSpace ℝ (Fin 4) → V := fun a y => G (y 0, torusCoord a (floor y)) with hg
  have hfg : ∀ a, (fun p => e (f p)) = fun p => g a p.1.1 := fun a => funext fun p => by
    rw [hg]
    simp only [floor_val]
    exact hfx p _ (congrArg Subtype.val (torusPoint_torusCoord a ⟨_, p.2⟩)).symm
  have hgs : ∀ (x : ℝ × ℂ) (y : EuclideanSpace ℝ (Fin 4)), floor y = torusPoint x →
      ContDiffAt ℝ ∞ (g x.1) y := fun x y hy =>
    hG.contDiffAt.comp y ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffAt.prodMk
      (ContDiffAt.comp (g := torusCoord x.1) y (hy ▸ contDiffAt_torusCoord x)
        floor.contDiff.contDiffAt))
  have hs : ContMDiff (𝓡∂ 4) 𝓘(ℝ, V) ∞ fun p => e (f p) := fun p => by
    obtain ⟨x, hx⟩ := torusPoint_surjective ⟨edgeInv p.1, p.2⟩
    rw [hfg x.1]
    exact ContMDiffAt.comp (g := g x.1) p
      (hgs x p.1.1 ((floor_val _).trans (congrArg Subtype.val hx).symm)).contMDiffAt
      ((ModelWithCorners.contMDiff (I := 𝓡∂ 4) (n := ∞)).comp contMDiff_subtype_val p)
  have hfs : ContMDiff (𝓡∂ 4) 𝓘(ℝ, E) ∞ f := (ContMDiff.iff_comp_isImmersion he.isImmersion).2
    ⟨he.isEmbedding.continuous_iff.2 hs.continuous, hs⟩
  refine ⟨f, hfs, hfx, fun x => ?_⟩
  set p := wallEdge _ (torusPoint x)
  have hp : floor p.1.1 = torusPoint x := (floor_val _).trans (edgeInv_edge _)
  have hp0 : p.1.1 0 = 0 := congrFun (edgeLinear_apply _) 0
  have h1 := ((hgs x _ hp).differentiableAt (by simp)).hasFDerivAt
  have h2 := mfderiv_comp p (he.contMDiff.mdifferentiableAt (by simp))
    (hfs.mdifferentiableAt (by simp) (x := p))
  rw [show e ∘ f = fun q => g x.1 q.1.1 from hfg x.1, (hasMFDerivAt_wall h1).mfderiv] at h2
  refine (DFunLike.congr_fun h2 (EuclideanSpace.single 0 1)).symm.trans
    (HasDerivAt.unique (F := V) (h1.hasLineDerivAt _) (HasDerivAt.congr_of_eventuallyEq
      ((hG.differentiable (by simp) (0, x)).hasFDerivAt.hasLineDerivAt (1, 0))
        (.of_forall fun s => ?_)))
  simp [g, hp0, hp, floor_single, torusCoord_torusPoint]

/-- The field `J ∂/∂x₃` along a smooth threefold is smooth in an ambient vector space. -/
theorem contMDiff_mfderiv_turnedField [IsManifold 𝓘(ℝ, E) ∞ X]
    {U : Opens (EuclideanSpace ℝ (Fin 3))} {i : U → X}
    {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : IsAlmostComplexStructure J) (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ e)
    (hi : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ i) :
    ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ fun m =>
      (show V from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e (i m) (turnedField J i (upward U) m : E)) := by
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, E).tangent ∞ fun m =>
      (⟨i m, (turnedField J i (upward U) m : E)⟩ : TangentBundle 𝓘(ℝ, E) X) :=
    ContMDiff.clm_bundle_apply (F₁ := E) (F₂ := E) (E₁ := (TangentSpace 𝓘(ℝ, E) : X → Type))
      (E₂ := (TangentSpace 𝓘(ℝ, E) : X → Type)) (b := i) (ϕ := fun m => J (i m))
      (v := fun m => mfderiv (𝓡 3) 𝓘(ℝ, E) i m (upward U m)) (hJ.contMDiff.comp hi)
      ((hi.contMDiff_tangentMap (m := ∞) (by simp)).comp (contMDiff_upward U))
  exact (contMDiff_snd_tangentBundle_modelSpace V 𝓘(ℝ, V)).comp
    ((he.contMDiff_tangentMap (m := ∞) (by simp)).comp h1)

end SkeinCount
