import Canon.Lemmas.HigherFusion.Ribbon.Framings.FrameValues
import Canon.Lemmas.HigherFusion.Ribbon.Framings.ParallelTransport

/-!
# Frames of the tangent spaces of the walls

The tangent spaces of the walls of a family of manifolds are planes, which locally have continuous
frames.  The link maps of a constructible bundle take them isomorphically to each other, and a
framing of the spaces of frames embeds them into `ℝ³` by a continuous family of matrices.

## Main results

* `HigherFusion.WalledFamily.IsManifold.exists_wallMatrix`: the continuous frames.
* `HigherFusion.WalledFamily.IsLinkMap.injOn_wall`,
  `HigherFusion.WalledBundle.exists_isImage_of_mem_wall`: the link maps on the walls.
* `HigherFusion.WalledBundle.exists_wallFraming`: the matrices of a framing.
-/

open Set Filter Topology
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion

open ParameterSpace (cube)
open Region (face lower)

/-- The left inverses of injective matrices that vanish on the orthogonal complements of the ranges
depend continuously on the matrices. -/
theorem continuousWithinAt_leftInverse {X : Type*} [TopologicalSpace X] {D : Set X} {x : X}
    {a b : ℕ} {K : X → Matrix (Fin a) (Fin b) ℝ} (hK : ContinuousWithinAt K D x)
    (hx : Function.Injective (K x *ᵥ ·)) :
    ContinuousWithinAt (fun z => ((K z)ᵀ * K z)⁻¹ * (K z)ᵀ) D x := by
  have hm {a b c : ℕ} : Continuous fun z : Matrix (Fin a) (Fin b) ℝ × Matrix (Fin b) (Fin c) ℝ =>
    z.1 * z.2 := continuous_fst.matrix_mul continuous_snd
  have ht : ContinuousWithinAt (fun z => (K z)ᵀ) D x := (Continuous.matrix_transpose
    continuous_id).continuousAt.comp_continuousWithinAt hK
  refine hm.continuousAt.comp_continuousWithinAt (.prodMk (ContinuousAt.comp_continuousWithinAt
    (g := Inv.inv) (continuousAt_matrix_inv _ ?_)
      (hm.continuousAt.comp_continuousWithinAt (ht.prodMk hK))) ht)
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ (isProjectionMatrix_range hx).1

namespace WalledFamily

variable {Q : ParameterSpace} {W : WalledFamily Q} {B : Set Q.Point} {w : Q.Points W.dim}

/-- Near every point of a wall the tangent spaces of the walls are the ranges of a continuous family
of injective matrices with two columns. -/
theorem IsManifold.exists_wallMatrix (hW : W.IsManifold B) (hw : w ∈ W.wall) :
    ∃ K : Q.Points W.dim → Matrix (Fin W.dim) (Fin 2) ℝ, ContinuousAt K w ∧
      ∀ᶠ z in 𝓝[W.wall] w, Function.Injective (K z *ᵥ ·) ∧ range (K z *ᵥ ·) = W.tangent z := by
  obtain ⟨m, φ, κ, h⟩ := hW.exists_isChartAt w (hW.subset hw)
  have h' := h.walls hw
  let D : Q.Points W.dim → (Fin 3 → ℝ) →L[ℝ] (Fin W.dim → ℝ) := fun z =>
    (fderiv ℝ κ (φ (Q.toVec z), Q.vec z.2)).comp (.inl ℝ _ _)
  have hD : ContinuousAt D w :=
    (ContinuousAt.comp (f := fun w : Q.Points W.dim => (φ (Q.toVec w), Q.vec w.2))
      (h.contDiffAt_symm.self_of_nhds.fderiv_right (m := 0) (by simp)).continuousAt
        h.continuousAt).clm_comp continuousAt_const
  let ι : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := .pi ![.proj 0, .proj 1, 0]
  have hι : Function.Injective ι := fun x y e => by
    ext i
    fin_cases i
    exacts [congrFun e 0, congrFun e 1]
  have hr : range ι = {v | v 2 = 0} := by
    refine Set.ext fun v => ⟨?_, fun hv => ⟨![v 0, v 1], ?_⟩⟩
    · rintro ⟨x, rfl⟩
      rfl
    · ext i
      fin_cases i
      exacts [rfl, rfl, hv.symm]
  refine ⟨fun z => LinearMap.toMatrix' ((D z).toLinearMap ∘ₗ ι), continuousAt_pi.2 fun i =>
    continuousAt_pi.2 fun k => ?_, ?_⟩
  · simp only [LinearMap.toMatrix'_apply]
    exact continuousAt_pi.1 (hD.clm_apply continuousAt_const) i
  · filter_upwards [h'.tangent_eq, eventually_mem_nhdsWithin] with z ⟨hi, ht⟩ hz
    have h1 : (LinearMap.toMatrix' ((D z).toLinearMap ∘ₗ ι) *ᵥ ·) = D z ∘ ι :=
      funext fun v => LinearMap.toMatrix'_mulVec _ v
    rw [h1]
    refine ⟨Function.Injective.comp hi hι, ?_⟩
    rw [range_comp, hr]
    exact (ht.trans (congrArg _ (Set.ext fun v => ⟨fun h => h rfl, fun h _ => h⟩))).symm.trans
      (hW.tangent_of_mem hz).symm

/-- The derivative of a link map takes the tangent spaces of the walls injectively to those of the
walls. -/
theorem IsLinkMap.injOn_wall {Q' : ParameterSpace} {W' : WalledFamily Q'} {B' : Set Q'.Point}
    {ρ : Q.Point → Q'.Point} {C : Set Q.Point} {f : Q.Points W.dim → Fin W'.dim → ℝ}
    (hf : W.IsLinkMap W' ρ C f) (hW : W.IsManifold B) (hW' : W'.IsManifold B') (hw : w ∈ W.wall)
    (hC : w.2 ∈ C) {L : (Fin W.dim → ℝ) →L[ℝ] (Fin W'.dim → ℝ)}
    (hL : HasFDerivWithinAt (fun y => f (y, w.2)) L {y | (y, w.2) ∈ W.space} w.1) :
    MapsTo L (W.tangent w) (W'.tangent (f w, ρ w.2)) ∧ InjOn L (W.tangent w) := by
  have hw' := hf.mapsTo_wall w hw hC
  obtain ⟨L', hL', hs⟩ := hf.submersion w (hW.subset hw) hC
  obtain ⟨K, -, hK⟩ := hW.exists_wallMatrix hw
  obtain ⟨K', -, hK'⟩ := hW'.exists_wallMatrix hw'
  obtain ⟨-, hr⟩ := hK.self_of_nhdsWithin hw
  obtain ⟨hi', hr'⟩ := hK'.self_of_nhdsWithin hw'
  have hLL (v) (hv : v ∈ W.tangent w) : L' v = L v :=
    hL'.unique_on hL (tangentConeAt_mono (fun _ h => h.1) hv)
  refine ⟨fun v hv => ?_, ?_⟩
  · rw [hW.tangent_of_mem hw] at hv
    rw [hW'.tangent_of_mem hw']
    refine tangentConeAt_mono ?_ ((hL.mono fun y hy => hW.subset hy).mapsTo_tangent_cone hv)
    rintro _ ⟨y, hy, rfl⟩
    exact hf.mapsTo_wall (y, w.2) hy hC
  · let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin W'.dim → ℝ) := L.toLinearMap ∘ₗ (K w).mulVecLin
    have hle : LinearMap.range (K' (f w, ρ w.2)).mulVecLin ≤ LinearMap.range T := by
      rintro _ ⟨u, rfl⟩
      obtain ⟨v, hv, e⟩ := hs (hr'.le ⟨u, rfl⟩)
      obtain ⟨u', rfl⟩ := hr.ge hv
      exact ⟨u', (hLL _ hv).symm.trans e⟩
    have h2 := LinearMap.finrank_range_add_finrank_ker T
    have h3 := Submodule.finrank_mono hle
    rw [LinearMap.finrank_range_of_inj hi'] at h3
    have hT : Function.Injective T :=
      LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 (by omega))
    rw [← hr]
    rintro _ ⟨u, rfl⟩ _ ⟨u', rfl⟩ e
    exact congrArg (K w *ᵥ ·) (hT e)

end WalledFamily

namespace WalledBundle

variable {P : ParameterSpace} {n m : ℕ} {B : WalledBundle P n} {j : Fin (n + 1)}

/-- Every frame of a wall of an unzip has an image. -/
theorem exists_isImage_of_mem_wall (x : (B.unzip j).TangentFrame m)
    (hx : x.1.1 ∈ (B.unzip j).wall) : ∃ y, B.IsImage x y := by
  obtain ⟨i, h, hg⟩ := exists_toUnzip (X := B) ⟨x.1.1, x.2.1⟩
  obtain ⟨L, hL, -⟩ := (B.isLinkMap i j h.1).submersion x.1.1 x.2.1 h.2
  obtain ⟨hm, hi⟩ := (B.isLinkMap i j h.1).injOn_wall (B.isManifold j) (B.isManifold i) hx h.2 hL
  exact ⟨⟨i, ⟨(_, L.comp x.1.2), (B.isLinkMap i j h.1).mapsTo x.1.1 x.2.1 h.2,
    fun v v' e => x.2.2.1 (hi (x.2.2.2 v) (x.2.2.2 v') e), fun v => hm (x.2.2.2 v)⟩, hg⟩,
      h.1, h.2, rfl, L, hL, rfl⟩

/-- On the tangent spaces of the walls of an unzip a framing of the spaces of frames is given by a
continuous family of matrices. -/
theorem exists_wallFraming (φ : B.frames.Framing 3) (j : Fin (n + 1)) :
    ∃ (q : (P.prod (cube j)).Points (B.unzip j).dim →
        Matrix (Fin (B.unzip j).dim) (Fin (B.unzip j).dim) ℝ)
      (Φ : (P.prod (cube j)).Points (B.unzip j).dim → Matrix (Fin 3) (Fin (B.unzip j).dim) ℝ),
      ContinuousOn q (B.unzip j).wall ∧ ContinuousOn Φ (B.unzip j).wall ∧
        ∀ w ∈ (B.unzip j).wall, IsProjectionMatrix ((B.unzip j).tangent w) (q w) ∧
          Φ w * q w = Φ w ∧ ∀ m (x : (B.unzip j).TangentFrame m) y, x.1.1 = w → B.IsImage x y →
            ∀ u, (φ.map m y).1 u = WithLp.toLp 2 (Φ w *ᵥ x.1.2 u) := by
  have hW := B.isManifold j
  obtain ⟨V, hV⟩ := exists_isFramingMatrix φ
  obtain ⟨q, hq, hqT⟩ := hW.walls.exists_projection
  have hqT (z) (hz : z ∈ (B.unzip j).wall) : IsProjectionMatrix ((B.unzip j).tangent z) (q z) :=
    hW.tangent_of_mem hz ▸ hqT z hz
  refine ⟨q, fun z => V j z * q z, hq, fun w hw => ?_, fun w hw => ⟨hqT w hw, ?_,
    fun m x y hx hy u => ?_⟩⟩
  · obtain ⟨K, hKc, hK⟩ := hW.exists_wallMatrix hw
    have hx (z) (hz : z ∈ (B.unzip j).wall) (hK : Function.Injective (K z *ᵥ ·) ∧
        range (K z *ᵥ ·) = (B.unzip j).tangent z) :
        ∃ x : (B.unzip j).TangentFrame 2, x.1 = (z, columns (K z)) ∧ ∃ y, B.IsImage x y :=
      ⟨⟨(z, columns (K z)), hW.subset hz, hK.1.comp (EuclideanSpace.equiv (Fin 2) ℝ).injective,
        fun v => hK.2.le ⟨_, rfl⟩⟩, rfl, exists_isImage_of_mem_wall _ hz⟩
    obtain ⟨x₀, hx₀, hy₀⟩ := hx w hw (hK.self_of_nhdsWithin hw)
    -- the matrices of the framing in terms of the frames `K`
    have hA : ContinuousWithinAt (fun z => V j z * K z) (B.unzip j).wall w := by
      refine continuousWithinAt_pi.2 fun a => continuousWithinAt_pi.2 fun k => ?_
      have h1 := hV.tendsto hy₀ (l := 𝓝[(B.unzip j).wall] w) (f := fun z => (z, columns (K z)))
        (by
          rw [hx₀]
          exact (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds
            ((continuous_columns.continuousAt.comp hKc).mono_left nhdsWithin_le_nhds)) (by
          filter_upwards [hK, eventually_mem_nhdsWithin] with z h hz using hx z hz h)
        (WithLp.toLp 2 (Pi.single k 1))
      simp only [hx₀, columns_toLp, Matrix.mulVec_single_one] at h1
      exact (tendsto_pi_nhds.1 h1) a
    have hm {a b c : ℕ} : Continuous fun z : Matrix (Fin a) (Fin b) ℝ × Matrix (Fin b) (Fin c) ℝ =>
      z.1 * z.2 := continuous_fst.matrix_mul continuous_snd
    refine (hm.continuousAt.comp_continuousWithinAt (hA.prodMk (continuousWithinAt_leftInverse
      hKc.continuousWithinAt (hK.self_of_nhdsWithin hw).1))).congr_of_eventuallyEq_of_mem ?_ hw
    filter_upwards [hK, eventually_mem_nhdsWithin] with z h hz
    rw [(hqT z hz).unique (h.2 ▸ (isProjectionMatrix_range h.1).2)]
    simp only [Function.comp_apply, Matrix.mul_assoc]
  · have hqq : q w * q w = q w := Matrix.toLin'.injective (LinearMap.ext fun u => by
      simpa using (hqT w hw).2.1 _ ((hqT w hw).2.2 u))
    exact (Matrix.mul_assoc ..).trans (congrArg _ hqq)
  · rw [← (isImage_image ⟨j, x, y, hy⟩).unique hy, hV m ⟨j, x, y, hy⟩ u, ← hx,
      ← Matrix.mulVec_mulVec, (hqT _ (hx ▸ hw)).2.1 _ (x.2.2.2 u)]

end WalledBundle

end HigherFusion

end
