import Canon.Lemmas.HigherFusion.Ribbon.Framings.FramingSegments
import Canon.Lemmas.HigherFusion.Ribbon.Framings.SingularPart
import Canon.Lemmas.HigherFusion.Ribbon.Framings.SolidBending
import Canon.Lemmas.HigherFusion.Ribbon.Framings.WallData

/-!
# Framings with wall data are joined to solid framings

Wall data of a framing of the spaces of frames of a constructible bundle bend it to exactly one
solid framing, along a straight segment.

## Main results

* `HigherFusion.WalledBundle.IsWallData.isBend`: wall data bend a framing.
* `HigherFusion.WalledBundle.IsBent.isJoined`
-/

open Set Filter Topology
open scoped Matrix

noncomputable section

namespace HigherFusion

open ParameterSpace (cube)
open Region (face lower)

variable {P : ParameterSpace} {n m : ℕ}

namespace WalledBundle

variable {B : WalledBundle P n} {i j : Fin (n + 1)} {φ : B.frames.Framing 3}

section

variable {κ : ∀ j : Fin (n + 1), (P.prod (cube j)).Points (B.unzip j).dim ×
    (Fin (B.unzip j).dim → ℝ) → Fin 3 → ℝ} {h : B.TotalSpace → ℝ} {F F' : B.SolidFraming}

/-- The values of the bent framings over the open strata. -/
theorem IsBend.exists_eq (H : IsBend φ κ h) {V : ∀ j : Fin (n + 1),
      (P.prod (cube j)).Points (B.unzip j).dim → Matrix (Fin 3) (Fin (B.unzip j).dim) ℝ}
    (hV : IsFramingMatrix φ V) {w : (P.prod (cube j)).Points (B.unzip j).dim}
    (hw : w ∈ (B.unzip j).space) (hP : w.2 ∈ overStratum P j) : ∃ D : Matrix (Fin 3) (Fin 3) ℝ,
      (w ∉ (B.unzip j).wall → D.det = 0) ∧ ∀ v ∈ (B.unzip j).tangent w,
        κ j (w, v) = D *ᵥ (V j w *ᵥ v) ∧ ∀ F, IsBent φ κ h F → F.map j (w, v) =
          V j w *ᵥ v - bending D (h ⟨j, w, hw, hP⟩) *ᵥ (V j w *ᵥ v - κ j (w, v)) := by
  obtain ⟨m, x, rfl, hT⟩ := (B.isManifold j).exists_tangentFrame hw
  let y : B.TangentFrame m := ⟨j, x, hP⟩
  have hz : toTotal ⟨x.1.1, hw⟩ = y.point := toTotal_eq_totalPoint (x := ⟨x.1.1, hw⟩) hP
  have hy (u) : ((φ.map m y).1 u : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 (V j x.1.1 *ᵥ x.1.2 u) := hV.apply y u
  have key (D : Matrix (Fin 3) (Fin 3) ℝ)
      (hD : ∀ v ∈ (B.unzip j).tangent x.1.1, κ j (x.1.1, v) = D *ᵥ (V j x.1.1 *ᵥ v)) (v)
      (hv : v ∈ (B.unzip j).tangent x.1.1) (F) (hF : IsBent φ κ h F) : F.map j (x.1.1, v) =
        V j x.1.1 *ᵥ v - bending D (h y.point) *ᵥ (V j x.1.1 *ᵥ v - κ j (x.1.1, v)) := by
    obtain ⟨u, rfl⟩ := hT v hv
    have h1 := hF y hT D (fun u => by rw [hy u]; exact hD _ (x.2.2.2 u)) u
    rwa [hy u] at h1
  by_cases hw' : x.1.1 ∈ (B.unzip j).wall
  · have hD (v) (hv : v ∈ (B.unzip j).tangent x.1.1) :
        κ j (x.1.1, v) = (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (V j x.1.1 *ᵥ v) := by
      obtain ⟨u, rfl⟩ := hT v hv
      rw [Matrix.one_mulVec]
      exact WithLp.toLp_injective 2 ((H.wall y hw' u).symm.trans (hy u))
    exact ⟨1, fun h => absurd hw' h, fun v hv => ⟨hD v hv, key 1 hD v hv⟩⟩
  · obtain ⟨D, hd, hD⟩ := H.exists_mul hV (w := ⟨x.1.1, hw⟩) (hz ▸ hw')
    have hD' (v) (hv : v ∈ (B.unzip j).tangent x.1.1) :=
      hD v ⟨hw, WalledFamily.tangent_subset _ hv⟩
    exact ⟨D, fun _ => hd, fun v hv => ⟨hD' v hv, key D hD' v hv⟩⟩

/-- A framing is bent to one solid framing only. -/
theorem IsBent.toFraming_eq (H : IsBend φ κ h) (hF : IsBent φ κ h F) (hF' : IsBent φ κ h F') :
    F.toFraming = F'.toFraming := by
  obtain ⟨V, hV⟩ := exists_isFramingMatrix φ
  refine VectInj.FrameSpace.Framing.ext fun m y => Subtype.ext (ContinuousLinearMap.ext fun u => ?_)
  obtain ⟨D, -, hD⟩ := H.exists_eq hV y.frame.2.1 y.mem_overStratum
  have h1 := (hD _ (y.frame.2.2.2 u)).2
  exact (F.toFraming_apply y u).trans ((congrArg (WithLp.toLp 2) ((h1 F hF).trans
    (h1 F' hF').symm)).trans (F'.toFraming_apply y u).symm)

/-- **A framing is joined by a straight segment to the solid framing to which it is bent.** -/
theorem IsBent.isJoined (H : IsBend φ κ h) (hF : IsBent φ κ h F) : IsJoined φ F.toFraming := by
  obtain ⟨V, hV⟩ := exists_isFramingMatrix φ
  refine fun m y t => (injective_iff_map_eq_zero _).2 fun u hu => ?_
  obtain ⟨D, hd, hD⟩ := H.exists_eq hV y.frame.2.1 y.mem_overStratum
  obtain ⟨hκ, hF'⟩ := hD _ (y.frame.2.2.2 u)
  have hy := hV.apply y u
  have e : V y.stratum y.frame.1.1 *ᵥ y.frame.1.2 u - (t : ℝ) • (bending D (h y.point) *ᵥ
      (V y.stratum y.frame.1.1 *ᵥ y.frame.1.2 u -
        κ y.stratum (y.frame.1.1, y.frame.1.2 u))) = 0 := by
    have h1 : (1 - (t : ℝ)) • (V y.stratum y.frame.1.1 *ᵥ y.frame.1.2 u) +
        (t : ℝ) • F.map y.stratum (y.frame.1.1, y.frame.1.2 u) = 0 :=
      WithLp.toLp_injective 2 ((congrArg₂ (fun a b => (1 - (t : ℝ)) • a + (t : ℝ) • b) hy
        (F.toFraming_apply y u)).symm.trans hu)
    rw [hF' F hF] at h1
    refine Eq.trans ?_ h1
    change _ - (t : ℝ) • (bending D (h y.point) *ᵥ _) =
      _ + (t : ℝ) • (_ - bending D (h y.point) *ᵥ _)
    module
  suffices h0 : V y.stratum y.frame.1.1 *ᵥ y.frame.1.2 u = 0 by
    rw [h0] at hy
    exact (φ.map m y).2 (hy.trans (map_zero _).symm)
  by_cases hw : y.frame.1.1 ∈ (B.unzip y.stratum).wall
  · have h1 := WithLp.toLp_injective 2 (hy.symm.trans (H.wall y hw u))
    rwa [h1, sub_self, Matrix.mulVec_zero, smul_zero, sub_zero, ← h1] at e
  · rw [hκ] at e
    exact eq_zero_of_bending (hd hw) ((H.nonneg _).lt_of_ne' fun e => hw ((H.eq_zero_iff _).1 e))
      t.2 e

end

/-- Functions on the unzips that are one function on the total space. -/
theorem IsTotalMap.apply_toTotal {Y : Type*} [TopologicalSpace Y]
    {f : ∀ j : Fin (n + 1), (P.prod (cube j)).Points (B.unzip j).dim → Y} (hf : IsTotalMap univ f)
    (w : (B.unzip j).space) : f (toTotal w).1 (toTotal w).2.1 = f j w := by
  obtain ⟨i, h, hg⟩ := exists_toUnzip w
  rw [toTotal_eq h hg]
  exact hf.link i j h.1 w w.2 trivial h.2

/-- This function is continuous. -/
theorem IsTotalMap.continuous {Y : Type*} [TopologicalSpace Y]
    {f : ∀ j : Fin (n + 1), (P.prod (cube j)).Points (B.unzip j).dim → Y} (hf : IsTotalMap univ f) :
    Continuous fun z : B.TotalSpace => f z.1 z.2.1 :=
  continuous_totalSpace_iff.2 fun j => ((hf.continuousOn j).comp_continuous continuous_subtype_val
    fun w => ⟨w.2, trivial⟩).congr fun w => (hf.apply_toTotal w).symm

variable {E : ∀ j : Fin (n + 1), (P.prod (cube j)).Points (B.unzip j).dim ×
    (Fin (B.unzip j).dim → ℝ) → Fin 3 → ℝ}
  {S : ∀ j : Fin (n + 1), (P.prod (cube j)).Points (B.unzip j).dim → Matrix (Fin 3) (Fin 3) ℝ}
  {h : ∀ j : Fin (n + 1), (P.prod (cube j)).Points (B.unzip j).dim → ℝ}

/-- On the walls the projections are singular. -/
theorem IsWallData.singularPart_eq (H : IsWallData φ univ E S h)
    {w : (P.prod (cube j)).Points (B.unzip j).dim} (hw : w ∈ (B.unzip j).wall) :
    singularPart (S j w) = S j w := by
  obtain ⟨ht, hp, hT⟩ := H.isProjectionMatrix j w hw trivial
  have hS : (S j w).PosSemidef := by
    have e : S j w = (S j w)ᴴ * S j w := by
      refine Matrix.toLin'.injective (LinearMap.ext fun u => ?_)
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec,
        Matrix.conjTranspose_eq_transpose_of_trivial, ht, hp _ (hT u)]
    rw [e]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  refine singularPart_of_det_eq_zero hS ?_
  by_contra hd
  obtain ⟨M, hM⟩ := (H.isWallExtensionAt j).exists_matrix w trivial
  obtain ⟨K, -, hK⟩ := (B.isManifold j).exists_wallMatrix hw
  have hKT := (hK.self_of_nhdsWithin hw).2
  have hs : Function.Surjective (M * K w).mulVecLin := fun x => by
    obtain ⟨v, hv, e⟩ := hT ((S j w)⁻¹ *ᵥ x)
    obtain ⟨u, rfl⟩ := hKT.ge hv
    refine ⟨u, ?_⟩
    have e := (hM _ ⟨(B.isManifold j).subset hw, WalledFamily.tangent_subset w hv⟩).symm.trans e
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Ne.isUnit hd), Matrix.one_mulVec] at e
    exact (Matrix.mulVec_mulVec u M (K w)).symm.trans e
  have := LinearMap.finrank_le_finrank_of_surjective hs
  simp at this

/-- Wall data bend the framing. -/
theorem IsWallData.isBend (H : IsWallData φ univ E S h)
    (hE : ∀ j, ∀ x ∉ (B.unzip j).tangents, E j x = 0) :
    IsBend φ (fun j x => singularPart (S j x.1) *ᵥ E j x) fun z => h z.1 z.2.1 where
  isTangentMap j :=
    { eq_zero := fun x hx => by rw [hE j x hx, Matrix.mulVec_zero]
      continuousOn := by
        have hm : Continuous fun z : Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) => z.1 *ᵥ z.2 :=
          continuous_fst.matrix_mulVec continuous_snd
        have hS := (H.isTotalMap_proj.continuousOn j).comp
          (continuousOn_fst (s := (B.unzip j).tangents)) fun x hx => ⟨hx.1, trivial⟩
        exact hm.comp_continuousOn ((continuous_singularPart.comp_continuousOn hS).prodMk
          ((H.isWallExtensionAt j).continuousOn.mono fun x hx => ⟨hx, trivial⟩))
      exists_matrix := fun w => by
        obtain ⟨M, hM⟩ := (H.isWallExtensionAt j).exists_matrix w trivial
        exact ⟨singularPart (S j w) * M, fun v hv => by rw [hM v hv, Matrix.mulVec_mulVec]⟩ }
  link i j h x hx hi L hL := by
    rw [(H.isWallExtensionAt j).link i h x hx trivial hi L hL,
      H.isTotalMap_proj.link i j h x.1 hx.1 trivial hi]
  exists_normal j w hw := by
    obtain ⟨q, hq, hq'⟩ := Matrix.exists_vecMul_eq_zero_iff.2 (det_singularPart (S j w))
    exact ⟨q, hq, fun v _ => by rw [Matrix.dotProduct_mulVec, hq', zero_dotProduct]⟩
  wall := by
    rintro m ⟨j, x, hP⟩ hw u
    refine ((H.isWallExtensionAt j).wall m x hP hw trivial u).trans (congrArg (WithLp.toLp 2) ?_)
    dsimp only
    rw [H.singularPart_eq hw]
    exact ((H.isProjectionMatrix j _ hw trivial).2.1 _ ⟨_, x.2.2.2 u, rfl⟩).symm
  continuous := H.isTotalMap_dist.continuous
  nonneg z := H.nonneg z.1 z.2.1 z.2.2.1 trivial
  eq_zero_iff z := H.eq_zero_iff z.1 z.2.1 z.2.2.1 z.2.2.2 trivial

end WalledBundle

end HigherFusion
