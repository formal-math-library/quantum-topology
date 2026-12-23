/-
Sutures on the ball with a handle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.Proofs.Piece
import Canon.Lemmas.Manifold.OutwardTransfer
import Canon.Sutured.Basic

/-!
# Sutures on the ball with a handle

The ball with a handle agrees with the ball near the boundary, so it takes over the sutures.

## Main definition

* `FurtherProofs.InstantonKnot.Handle.sutures`
-/

open Set Filter Topology Function Manifold Sutured
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot.Handle

/-- The orientation of the ball with a handle. -/
def orientation : Manifold.Orientation (𝓡∂ 3) piece := exists_orientation.choose

theorem preservesAt_toBall {x : piece} (hx : 3 / 4 < ‖x.1.2‖) :
    orientation.PreservesAt (ClosedBall.orientation 3) toBall x :=
  exists_orientation.choose_spec x (fderiv_level_pos x.2.1 hx)

/-- The points of the plane away from the tube. -/
def ofBall (x : ClosedBall 3) (hx : 3 / 4 < ‖x.val‖) : piece :=
  ⟨(0, x.val), (level_eq_zero_iff (p := (0, x.val)) hx).2 rfl,
    by simpa [abs_le] using x.norm_val_le⟩

theorem ofBall_toBall {x : piece} (hx : 3 / 4 < ‖x.1.2‖) : ofBall (toBall x) hx = x :=
  Subtype.ext (Prod.ext ((level_eq_zero_iff hx).1 x.2.1).symm rfl)

theorem isPositiveFrame_of_preservesAt {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
    {o : Manifold.Orientation (𝓡∂ 3) M} {o' : Manifold.Orientation (𝓡∂ 3) N} {f : M → N} {x : M}
    (hf : o.PreservesAt o' f x) {v : Fin 3 → TangentSpace (𝓡∂ 3) x}
    (h : IsPositiveFrame o' (f x) fun i => mfderiv (𝓡∂ 3) (𝓡∂ 3) f x (v i)) :
    IsPositiveFrame o x v := by
  obtain ⟨A, hA, hAo⟩ := hf
  obtain ⟨b, hb, hbo⟩ := h
  refine ⟨b.map A.symm, fun i => ?_, ?_⟩
  · rw [Module.Basis.map_apply, hb]
    exact (congrArg A.symm (hA _).symm).trans (A.symm_apply_apply _)
  · rw [Module.Basis.orientation_map, hbo, ← (Orientation.reindex_finCongr_self _ _).symm.trans hAo]
    exact (_root_.Orientation.map _ A).symm_apply_apply _

variable {γ : SuturedManifold (ClosedBall.orientation 3)} {i : Fin γ.numAnnuli}

theorem norm_collar (p : Circle × ℝ) : ‖(γ.collar i p).val‖ = 1 :=
  (ClosedBall.isBoundaryPoint_iff _).1 (γ.collar_subset i ⟨p, rfl⟩)

variable (γ i) in
/-- The collars of the annuli. -/
def collar : C^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), Circle × ℝ; 𝓡∂ 3, piece⟯ :=
  ⟨fun p => ofBall (γ.collar i p) (by rw [norm_collar]; norm_num), fun p =>
    DomainChart.contMDiffAt_of_comp_val exists_mem_source _ _ p (contMDiffAt_const.prodMk_space
      (ClosedBall.contMDiff_val.comp (γ.collar i).contMDiff).contMDiffAt)⟩

theorem toBall_collar (p : Circle × ℝ) : toBall (collar γ i p) = γ.collar i p := rfl

theorem preimage_toBall_boundary :
    toBall ⁻¹' (𝓡∂ 3).boundary (ClosedBall 3) = (𝓡∂ 3).boundary piece := by
  rw [boundary_eq, ClosedBall.boundary_eq]
  rfl

theorem lt_norm_of_mem_boundary {x : piece} (hx : x ∈ (𝓡∂ 3).boundary piece) : 3 / 4 < ‖x.1.2‖ := by
  rw [boundary_eq] at hx
  rw [show ‖x.1.2‖ = 1 from hx]
  norm_num

theorem preimage_toBall_image_collar (s : Set (Circle × ℝ)) :
    toBall ⁻¹' (γ.collar i '' s) = collar γ i '' s := by
  refine subset_antisymm ?_ (image_subset_iff.2 fun p hp => ⟨p, hp, rfl⟩)
  rintro x ⟨p, hp, hx⟩
  have h := lt_norm_of_mem_boundary (preimage_toBall_boundary.le
    (show toBall x ∈ _ from hx ▸ γ.collar_subset i ⟨p, rfl⟩))
  have h1 : collar γ i p = ofBall (toBall x) h :=
    Subtype.ext (Prod.ext rfl (congrArg ClosedBall.val hx))
  exact ⟨p, hp, h1.trans (ofBall_toBall h)⟩

/-- **The sutures of the ball with a handle** are those of the ball. -/
def sutures (γ : SuturedManifold (ClosedBall.orientation 3)) (hγ : γ.tori = ∅) :
    SuturedManifold orientation where
  numAnnuli := γ.numAnnuli
  collar := collar γ
  collar_isEmbedding i := .of_comp (collar γ i).contMDiff.continuous contMDiff_toBall.continuous
    (γ.collar_isEmbedding i)
  collar_subset i := by
    rintro _ ⟨p, rfl⟩
    rw [boundary_eq]
    exact norm_collar p
  collar_disjoint i j h := .of_image (f := toBall) (by
    rw [← range_comp, ← range_comp]
    exact γ.collar_disjoint h)
  tori := ∅
  rPlus := toBall ⁻¹' γ.rPlus
  rMinus := toBall ⁻¹' γ.rMinus
  isClosed_tori := isClosed_empty
  isClosed_rPlus := γ.isClosed_rPlus.preimage contMDiff_toBall.continuous
  isClosed_rMinus := γ.isClosed_rMinus.preimage contMDiff_toBall.continuous
  disjoint_rPlus_rMinus := γ.disjoint_rPlus_rMinus.preimage _
  disjoint_tori := empty_disjoint _
  disjoint_tori_collar _ := empty_disjoint _
  tori_torus _ h := h.elim
  boundary_eq := by
    rw [← preimage_toBall_boundary, γ.boundary_eq, hγ, preimage_union, preimage_union,
      preimage_union, preimage_empty, preimage_iUnion]
    simp only [preimage_toBall_image_collar]
  mem_rPlus_iff i := γ.mem_rPlus_iff i
  mem_rMinus_iff i := γ.mem_rMinus_iff i
  positive i z t ν hν := by
    have hx := lt_norm_of_mem_boundary (preimage_toBall_boundary.le
      (show toBall (collar γ i (z, t)) ∈ _ from γ.collar_subset i ⟨_, rfl⟩))
    have hd := contMDiff_toBall.mdifferentiable (by simp) (collar γ i (z, t))
    have hp := preservesAt_toBall hx
    have hb : (𝓡∂ 3).IsBoundaryPoint (toBall (collar γ i (z, t))) := γ.collar_subset i ⟨_, rfl⟩
    have hc (q : Circle × ℝ) := (collar γ i).contMDiff.mdifferentiable (by simp) q
    have hbij : Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) toBall (collar γ i (z, t))) := by
      obtain ⟨A, hA, -⟩ := id hp
      exact (funext hA : ⇑A = _) ▸ A.bijective
    refine isPositiveFrame_of_preservesAt hp ?_
    refine (congrArg (IsPositiveFrame _ _) (funext fun j => ?_)).mpr
      (γ.positive i z t _ (hν.map_mfderiv hd hbij hb))
    fin_cases j
    · rfl
    · have h1 : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ fun s : ℝ => (z * Circle.exp s, t) :=
        (contMDiff_mul_left.comp contMDiff_circleExp).prodMk contMDiff_const
      exact (mfderiv_comp_apply_of_eq 0 hd ((hc _).comp 0 (h1.mdifferentiable (by simp) 0))
        (by simp) _).symm
    · have h1 : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ fun s : ℝ => (z, s) :=
        contMDiff_const.prodMk contMDiff_id
      exact (mfderiv_comp_apply_of_eq t hd ((hc _).comp t (h1.mdifferentiable (by simp) t)) rfl
        _).symm

end FurtherProofs.InstantonKnot.Handle

end
