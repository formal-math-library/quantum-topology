/-
Webs with a link added, and the ball of the link in a glued manifold.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.FurtherProofs.TightWeb.GluingSymm
import Canon.Lemmas.FurtherProofs.WebHomology.HopfBall

/-!
# A link off the glued spheres

A link off the charts of two vertices, or a ball, does not change when the spheres round the
vertices are glued.

## Main results

* `FurtherProofs.TightWeb.IsGluing.union`: webs with a link added.
* `FurtherProofs.TightWeb.IsGluing.det_eq_neg_one`: the spheres are glued by an isometry which
  reverses orientations.
* `FurtherProofs.WebHomology.IsHopfBall.exists_of_isGluing`: the ball.
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

namespace FurtherProofs

open TightWeb

variable {N N' : Type*} [TopologicalSpace N] [ChartedSpace Space N] [TopologicalSpace N']
  [ChartedSpace Space N'] {K V : Set N} {K' V' : Set N'} {b : Bool → Space → N}
  {A : Space ≃ₗᵢ[ℝ] Space} {q : N → N'}

namespace TightWeb.IsGluing

variable (h : IsGluing K V K' V' b A q)
include h

/-- Off the charts of the vertices nothing is identified. -/
theorem eq_of_notMem_range {x y : N} (hx : ∀ s, x ∉ range (b s)) (hy : y ∈ outside b)
    (e : q x = q y) : x = y := by
  have hx' : x ∈ outside b := fun hx' ↦ by
    obtain ⟨s, z, -, hz⟩ := mem_iUnion.1 hx'
    exact hx s ⟨z, hz⟩
  rcases (h.eq_iff x hx' y hy).1 e with e | ⟨z, -, ⟨rfl, -⟩ | ⟨-, rfl⟩⟩
  · exact e
  · exact absurd (mem_range_self _) (hx _)
  · exact absurd (mem_range_self _) (hx _)

/-- **A link is added** to the web. -/
theorem union {H : Set N} (hH : ∀ s, Disjoint (range (b s)) H) :
    IsGluing (K ∪ H) V (K' ∪ q '' H) V' b A q where
  isConeChart s :=
    { isOpenEmbedding := (h.isConeChart s).isOpenEmbedding
      isLocalDiffeomorphOn := (h.isConeChart s).isLocalDiffeomorphOn
      preimage_web := by
        rw [preimage_union, (h.isConeChart s).preimage_web, preimage_eq_empty (hH s).symm,
          union_empty]
      preimage_vertices := (h.isConeChart s).preimage_vertices }
  disjoint := h.disjoint
  image_tripod := h.image_tripod
  isLocalDiffeomorphOn := h.isLocalDiffeomorphOn
  image_outside := h.image_outside
  eq_iff := h.eq_iff
  mem_web x hx := or_congr (h.mem_web x hx) ⟨fun ⟨_, hy, e⟩ ↦
    h.eq_of_notMem_range (fun s hs ↦ disjoint_left.1 (hH s) hs hy) hx e ▸ hy, mem_image_of_mem q⟩
  mem_vertices := h.mem_vertices

variable [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 3) ∞ N'] {o : Manifold.Orientation (𝓡 3) N}
  {o' : Manifold.Orientation (𝓡 3) N'}

/-- **The spheres are glued by an isometry** which reverses orientations. -/
theorem det_eq_neg_one (hb : ∀ s, ∀ x ≠ 0, (Manifold.Orientation.euclidean 3).PreservesAt o (b s) x)
    (hq : ∀ x ∈ outside b, o.PreservesAt o' q x) :
    LinearMap.det (A.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 := by
  have hdet : LinearMap.det (A.toLinearEquiv : Space →ₗ[ℝ] Space) = 1 ∨
      LinearMap.det (A.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 := by
    let e := EuclideanSpace.basisFun (Fin 3) ℝ
    have h1 := e.toBasis.det_comp (A.toLinearEquiv : Space →ₗ[ℝ] Space) e.toBasis
    rw [Module.Basis.det_self, mul_one] at h1
    rw [← h1]
    exact e.det_to_matrix_orthonormalBasis_real (e.map A)
  refine hdet.resolve_left fun h1 ↦ ?_
  obtain ⟨z, hz⟩ : ∃ z : Space, ‖z‖ = 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have h0 : ∀ {w : Space}, ‖w‖ = 1 → w ≠ 0 := fun hw e ↦ by simp [e] at hw
  have ho : ∀ s {w : Space}, ‖w‖ = 1 → b s w ∈ outside b := fun s w hw ↦
    (h.mem_outside_iff s w).2 (by rw [hw]; norm_num)
  have hbd : ∀ s {w : Space}, ‖w‖ = 1 → MDifferentiableAt (𝓡 3) (𝓡 3) (b s) w := fun s w hw ↦
    ((h.isConeChart s).isLocalDiffeomorphOn ⟨w, h0 hw⟩).mdifferentiableAt (by simp)
  have hqd : ∀ s {w : Space}, ‖w‖ = 1 → MDifferentiableAt (𝓡 3) (𝓡 3) q (b s w) := fun s w hw ↦
    (h.isLocalDiffeomorphOn ⟨_, ho s hw⟩).mdifferentiableAt (by simp)
  have hqb : ∀ s {w : Space}, ‖w‖ = 1 →
      (Manifold.Orientation.euclidean 3).PreservesAt o' (q ∘ b s) w := fun s w hw ↦
    (hq _ (ho s hw)).comp (hb s w (h0 hw)) (hqd s hw) (hbd s hw)
  have hi : EuclideanGeometry.inversion (0 : Space) 1 z = z := by
    simp [EuclideanGeometry.inversion, hz]
  have hAz : ‖A z‖ = 1 := (A.norm_map z).trans hz
  refine Manifold.Orientation.PreservesAt.not_eventuallyEq_comp_inversion
    (f := q ∘ b false) (g := (q ∘ b true) ∘ A) (h0 hz) (hqb false hz) ?_ ?_ ?_
  · rw [hi]
    exact (hqb true hAz).comp ((Manifold.Orientation.euclidean_preserves_continuousLinearEquiv_iff
      A.toContinuousLinearEquiv).2 (h1.symm ▸ one_pos) z)
      ((hqd true hAz).comp _ (hbd true hAz)) A.toContinuousLinearEquiv.mdifferentiableAt
  · rw [hi]
    exact ((hqd true hAz).comp _ (hbd true hAz)).comp _ A.toContinuousLinearEquiv.mdifferentiableAt
  · filter_upwards [continuous_norm.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (by rw [hz]; norm_num : (1 / 2 : ℝ) < ‖z‖) (by rw [hz]; norm_num : ‖z‖ < 2))]
      with w hw
    have e : turn A w = A (EuclideanGeometry.inversion 0 1 w) := by
      simp [turn, EuclideanGeometry.inversion]
    exact (h.map_turn hw).symm.trans (congrArg (fun y ↦ q (b true y)) e)

end TightWeb.IsGluing

namespace WebHomology

variable [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 3) ∞ N'] {o : Manifold.Orientation (𝓡 3) N}
  {o' : Manifold.Orientation (𝓡 3) N'}

/-- **The ball of the Hopf link** in the glued manifold. -/
theorem IsHopfBall.exists_of_isGluing {φ : OpenPartialHomeomorph N Space} (hφ : IsHopfBall o K φ)
    (h : IsGluing K V K' V' b A q) (hq : ∀ x ∈ outside b, o.PreservesAt o' q x) {O : Set N}
    (hO : IsOpen O) (hφO : φ.symm '' closedBall 0 1 ⊆ O) (hb : ∀ s, Disjoint (range (b s)) O) :
    ∃ φ' : OpenPartialHomeomorph N' Space, IsHopfBall o' K' φ' ∧
      (∀ x ∈ closedBall (0 : Space) 1, φ'.symm x = q (φ.symm x)) ∧
      ∀ x ∈ φ.source ∩ O, q x ∈ φ'.source ∧ φ' (q x) = φ x := by
  have hOb : ∀ x ∈ O, ∀ s, x ∉ range (b s) := fun x hx s hs ↦ disjoint_left.1 (hb s) hs hx
  have hOo : O ⊆ outside b := fun x hx hx' ↦ by
    obtain ⟨s, z, -, hz⟩ := mem_iUnion.1 hx'
    exact hOb x hx s ⟨z, hz⟩
  have : Nonempty N := ⟨b false 0⟩
  obtain ⟨Q, hQs, hQt, hQ, hQd, hQd'⟩ := Manifold.exists_openPartialHomeomorph_of_injOn
    (I := 𝓡 3) (J := 𝓡 3) (n := ∞) hO
    (fun x hx y hy e ↦ h.eq_of_notMem_range (hOb x hx) (hOo hy) e)
    fun x hx ↦ h.isLocalDiffeomorphOn ⟨x, hOo hx⟩
  subst hQ
  have hs : ∀ x ∈ closedBall (0 : Space) 1, φ.symm x ∈ O := fun x hx ↦ hφO ⟨x, hx, rfl⟩
  have ht : ∀ {x}, x ∈ (Q.symm.trans φ).target ↔ x ∈ φ.target ∧ φ.symm x ∈ O := by
    intro x
    rw [← hQs]
    exact Iff.rfl
  refine ⟨Q.symm.trans φ, ⟨?_, ?_, fun hx ↦ ?_, fun x hx ↦ ?_, ?_⟩, fun x _ ↦ rfl, fun x hx ↦ ?_⟩
  · exact hφ.contMDiffOn.comp (hQd'.mono inter_subset_left) fun x hx ↦ hx.2
  · exact hQd.comp (hφ.contMDiffOn_symm.mono inter_subset_left) fun x hx ↦ hx.2
  · have hx' := ht.1 hx
    exact (hq _ (hOo hx'.2)).comp (hφ.preservesAt hx'.1)
      ((h.isLocalDiffeomorphOn ⟨_, hOo hx'.2⟩).mdifferentiableAt (by simp))
      ((hφ.contMDiffOn_symm.contMDiffAt (φ.open_target.mem_nhds hx'.1)).mdifferentiableAt (by simp))
  · exact ht.2 ⟨hφ.closedBall_subset hx, hs x hx⟩
  · rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hK
    exact disjoint_left.1 hφ.disjoint ⟨x, hx, rfl⟩ ((h.mem_web _ (hOo (hs x hx))).1 hK)
  · have hx' : x ∈ Q.source := hQs ▸ hx.2
    have e : Q.symm (Q x) = x := Q.left_inv hx'
    exact ⟨⟨Q.map_source hx', mem_preimage.2 (e.symm ▸ hx.1)⟩, congrArg φ e⟩

end WebHomology

end FurtherProofs
