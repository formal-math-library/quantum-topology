/-
The cone over the complement of a link with an arc in the three-sphere.
-/
import Canon.Lemmas.InstantonFloer.Admissible
import Canon.Lemmas.InstantonFloer.CylinderData
import Canon.Lemmas.FurtherProofs.InstantonKnot.Model.Coordinates
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# The cone over the complement of a link with an arc

A link with an arc in the sphere of unit quaternions has dimension one, so that the cone over it has
codimension two.  The cone over the complement is dense, and its part in a ball is connected.

## Main definitions

* `FurtherProofs.InstantonKnot.Model.cone`, `FurtherProofs.InstantonKnot.Model.conePart`: the
  cone over the complement, and its part in a ball.

## Main results

* `FurtherProofs.InstantonKnot.Model.isPreconnected_sdiff_of_images`: smooth images of codimension
  two do not separate a convex open set.
* `FurtherProofs.InstantonKnot.Model.isPreconnected_conePart`: the case of the cone.
-/

open scoped ContDiff Quaternion Topology
open Metric Module Set SingularInstanton

noncomputable section

namespace FurtherProofs.InstantonKnot.Model

/-- **Countably many smooth images of codimension two** do not separate a convex open set. -/
theorem isPreconnected_sdiff_of_images {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Countable ι] {c : ι → P → E} (hc : ∀ i, ContDiff ℝ 1 (c i))
    (hdim : finrank ℝ P + 1 < finrank ℝ E) {B G : Set E} (hB : Convex ℝ B) (hBo : IsOpen B)
    (hG : G ⊆ ⋃ i, range (c i)) : IsPreconnected (B \ G) := by
  refine isPreconnected_of_forall_pair fun p hp q hq => ?_
  -- the points that are hidden by the images
  let D (p : E) : Set E := ⋃ i, range fun v : ℝ × P => p + v.1 • (c i v.2 - p)
  have hD (p : E) : dimH (D p) < finrank ℝ E := by
    refine lt_of_le_of_lt ?_ (Nat.cast_lt.2 hdim)
    rw [dimH_iUnion]
    refine iSup_le fun i => (ContDiff.dimH_range_le (by fun_prop)).trans ?_
    rw [finrank_prod, finrank_self, add_comm]
  obtain ⟨z, hz, hzD⟩ := (dense_compl_of_dimH_lt_finrank (s := D p ∪ D q) (by
    rw [dimH_union]; exact max_lt (hD p) (hD q))).inter_open_nonempty B hBo ⟨p, hp.1⟩
  rw [mem_compl_iff, mem_union, not_or] at hzD
  have key {p : E} (hp : p ∈ B \ G) (hz' : z ∉ D p) : segment ℝ p z ⊆ B \ G := fun y hy => by
    refine ⟨hB.segment_subset hp.1 hz hy, fun hyG => ?_⟩
    obtain ⟨i, v, hv⟩ := mem_iUnion.1 (hG hyG)
    rw [segment_eq_image'] at hy
    obtain ⟨a, -, rfl⟩ := hy
    rcases eq_or_ne a 0 with rfl | ha
    · exact hp.2 (by simpa using hyG)
    · exact hz' (mem_iUnion.2 ⟨i, (a⁻¹, v), by simp [hv, inv_smul_smul₀ ha]⟩)
  exact ⟨segment ℝ p z ∪ segment ℝ q z, union_subset (key hp hzD.1) (key hq hzD.2),
    .inl (left_mem_segment ℝ p z), .inr (left_mem_segment ℝ q z),
    (convex_segment p z).isPreconnected.union z (right_mem_segment ℝ p z)
      (right_mem_segment ℝ q z) (convex_segment q z).isPreconnected⟩

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {x y : ℍ[ℝ]} {R : ℝ}

/-- The components of the link, and the arc. -/
def curve (Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (i : Option (Fin n)) (t : ℝ) :
    ℍ[ℝ] :=
  toQuaternion (i.elim (Γ.arcCoe t) fun i => Γ.link i t)

theorem contDiff_curve (i : Option (Fin n)) : ContDiff ℝ ∞ (curve Γ i) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine contDiff_toQuaternion.comp ?_
  cases i with
  | none => exact Γ.contDiff_arcCoe
  | some i => exact contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp (Γ.link.contMDiff i))

theorem singularSet_subset : Γ.singularSet ⊆ ⋃ i, range (curve Γ i) := by
  rintro x (⟨i, t, rfl⟩ | ⟨s, -, rfl⟩)
  exacts [mem_iUnion.2 ⟨some i, t, rfl⟩, mem_iUnion.2 ⟨none, s, rfl⟩]

/-- The link and the arc have dimension one. -/
theorem dimH_singularSet_le : dimH Γ.singularSet ≤ 1 := by
  refine (dimH_mono singularSet_subset).trans ?_
  rw [dimH_iUnion]
  refine iSup_le fun i => (((contDiff_curve i).of_le (by simp)).dimH_range_le).trans ?_
  simp

/-- The cone over the complement of the link and the arc. -/
def cone (Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : Set ℍ[ℝ] :=
  {y | ‖y‖⁻¹ • y ∈ Γ.complement}

/-- The cone over an open part of the complement is open. -/
theorem isOpen_cone_inter (Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) {U : Set ℍ[ℝ]}
    (hU : IsOpen U) : IsOpen {y : ℍ[ℝ] | ‖y‖⁻¹ • y ∈ Γ.complement ∩ U} := by
  have h : {y : ℍ[ℝ] | ‖y‖⁻¹ • y ∈ Γ.complement ∩ U} =
      {0}ᶜ ∩ (fun y : ℍ[ℝ] => ‖y‖⁻¹ • y) ⁻¹' (Γ.singularSetᶜ ∩ U) := by
    ext y
    constructor
    · exact fun hy => ⟨ne_zero_of_mem_cone (fun x hx => hx.1) hy.1, hy.1.2, hy.2⟩
    · exact fun hy => ⟨⟨norm_inv_norm_smul hy.1, hy.2.1⟩, hy.2.2⟩
  rw [h]
  exact ContinuousOn.isOpen_inter_preimage (fun y hy =>
    (contDiffAt_inv_norm_smul hy).continuousAt.continuousWithinAt) isOpen_compl_singleton
      (Γ.isClosed_singularSet.isOpen_compl.inter hU)

theorem compl_cone_subset : (cone Γ)ᶜ ⊆ ⋃ i, range fun v : ℝ × ℝ => v.1 • curve Γ i v.2 := by
  intro y hy
  rcases eq_or_ne y 0 with rfl | h0
  · exact mem_iUnion.2 ⟨none, 0, zero_smul _ _⟩
  · have h1 : ‖y‖⁻¹ • y ∈ Γ.singularSet := by
      by_contra h
      exact hy ⟨norm_inv_norm_smul h0, h⟩
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 (singularSet_subset h1)
    exact mem_iUnion.2 ⟨i, (‖y‖, t), by simp [ht, smul_inv_smul₀ (norm_ne_zero_iff.2 h0)]⟩

theorem contDiff_surface (i : Option (Fin n)) :
    ContDiff ℝ 1 fun v : ℝ × ℝ => v.1 • curve Γ i v.2 :=
  contDiff_fst.smul (((contDiff_curve i).of_le (by simp)).comp contDiff_snd)

/-- The cone over the complement is dense. -/
theorem dense_cone : Dense (cone Γ) := by
  refine (dense_compl_of_dimH_lt_finrank ?_).mono (compl_subset_comm.1 compl_cone_subset)
  rw [dimH_iUnion]
  refine (iSup_le fun i => (contDiff_surface i).dimH_range_le).trans_lt ?_
  rw [finrank_prod, finrank_self, Quaternion.finrank_eq_four]
  norm_num

/-- The part of a ball in the cone over the complement. -/
def conePart (Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (x : ℍ[ℝ]) (R : ℝ) :
    Set ℍ[ℝ] :=
  ball x R ∩ cone Γ

theorem isOpen_conePart : IsOpen (conePart Γ x R) := by
  have h := isOpen_cone_inter Γ isOpen_univ
  simp only [inter_univ] at h
  exact isOpen_ball.inter h

theorem ne_zero_of_mem_conePart (hy : y ∈ conePart Γ x R) : y ≠ 0 :=
  ne_zero_of_mem_cone (fun _ hx => hx.1) hy.2

theorem mem_conePart (hy : y ∈ Γ.complement) (hyx : y ∈ ball x R) : y ∈ conePart Γ x R :=
  ⟨hyx, mem_cone (fun _ hx => hx.1) hy⟩

theorem conePart_mono {x' : ℍ[ℝ]} {R' : ℝ} (h : ball x' R' ⊆ ball x R) :
    conePart Γ x' R' ⊆ conePart Γ x R :=
  inter_subset_inter_left _ h

theorem mem_nhdsWithin_cone (hy : y ∈ ball x R) : conePart Γ x R ∈ 𝓝[cone Γ] y :=
  Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hy)) self_mem_nhdsWithin

/-- The link and the arc do not separate a ball. -/
theorem isPreconnected_conePart : IsPreconnected (conePart Γ x R) := by
  have h := isPreconnected_sdiff_of_images (contDiff_surface (Γ := Γ)) (by
    rw [finrank_prod, finrank_self, Quaternion.finrank_eq_four]
    norm_num) (convex_ball x R) isOpen_ball compl_cone_subset
  rwa [sdiff_compl] at h

end FurtherProofs.InstantonKnot.Model
