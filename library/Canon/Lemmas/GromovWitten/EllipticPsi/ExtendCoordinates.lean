/-
Extending a system of coordinates by further points.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.CoordinateSystem

/-!
# Further points of a coordinate system

Coordinates at finitely many points with disjoint closed unit discs are extended to any further
points off these discs.

## Main results

* `GromovWitten.exists_isCoordinateSystem_sumElim`.
-/

open Set Function Filter Topology Metric StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

variable {X σ κ : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X]

omit [T2Space X] in
/-- A coordinate multiplied by a large number has its unit disc in a given neighbourhood. -/
theorem exists_coordinate_subset {p : X} {z : OpenPartialHomeomorph X ℂ}
    (hz : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X ∧ p ∈ z.source ∧ z p = 0 ∧
      closedBall 0 1 ⊆ z.target) {O : Set X} (hO : O ∈ 𝓝 p) :
    ∃ w : OpenPartialHomeomorph X ℂ, (w ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X ∧ p ∈ w.source ∧
      w p = 0 ∧ closedBall 0 1 ⊆ w.target) ∧
        w.symm '' closedBall 0 1 ⊆ O ∩ z.symm '' closedBall 0 1 := by
  have h1 := z.tendsto_symm hz.2.1 hO
  rw [hz.2.2.1] at h1
  obtain ⟨R, hR, hsub⟩ := nhds_basis_closedBall.mem_iff.1 h1
  have hr : 0 < min R 1 := lt_min hR one_pos
  have hr' : (((min R 1 : ℝ) : ℂ))⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.2 hr.ne')
  have hu : ∀ u ∈ closedBall (0 : ℂ) 1,
      (affineHomeomorph 0 hr').symm u ∈ closedBall (0 : ℂ) (min R 1) := fun u hu => by
    show (((min R 1 : ℝ) : ℂ))⁻¹⁻¹ * (-0 + u) ∈ closedBall (0 : ℂ) (min R 1)
    rw [inv_inv, neg_zero, zero_add, mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 hu)
  refine ⟨z.transHomeomorph (affineHomeomorph 0 hr'),
    ⟨transHomeomorph_affine_mem_maximalAtlas hz.1 _ _, hz.2.1, ?_, fun u hu' => hz.2.2.2
      (closedBall_subset_closedBall (min_le_right _ _) (hu u hu'))⟩, ?_⟩
  · show 0 + (((min R 1 : ℝ) : ℂ))⁻¹ * z p = 0
    rw [hz.2.2.1, mul_zero, add_zero]
  · rintro _ ⟨u, hu', rfl⟩
    exact ⟨hsub (closedBall_subset_closedBall (min_le_left _ _) (hu u hu')), _,
      closedBall_subset_closedBall (min_le_right _ _) (hu u hu'), rfl⟩

/-- **Coordinates at further points.** -/
theorem exists_isCoordinateSystem_sumElim [Finite σ] [Finite κ] {p : σ → X}
    {z : σ → OpenPartialHomeomorph X ℂ} (hz : IsCoordinateSystem p z) {q : κ → X}
    (hq : Injective q) (hpq : ∀ k s, q k ∉ (z s).symm '' closedBall 0 1) :
    ∃ w : κ → OpenPartialHomeomorph X ℂ,
      IsCoordinateSystem (Sum.elim p q) (Sum.elim z w) := by
  obtain ⟨w₀, hw₀⟩ := exists_isCoordinateSystem hq
  have hO : ∀ k, (⋃ s, (z s).symm '' closedBall 0 1)ᶜ ∈ 𝓝 (q k) := fun k =>
    (isClosed_iUnion_of_finite fun s =>
      (hz.isCompact_closedDisc le_rfl s).isClosed).isOpen_compl.mem_nhds
        fun h => by simpa using (mem_iUnion.1 h).imp fun s hs => hpq k s hs
  choose w hw hsub using fun k => exists_coordinate_subset (hw₀.1 k) (hO k)
  have hd : ∀ s k, Disjoint ((z s).symm '' closedBall 0 1) ((w k).symm '' closedBall 0 1) :=
    fun s k => disjoint_right.2 fun x hx hx' => (hsub k hx).1 (mem_iUnion.2 ⟨s, hx'⟩)
  refine ⟨w, ?_, ?_⟩
  · rintro (s | k)
    exacts [hz.1 s, hw k]
  · rintro (s | k) (t | l) hne
    · exact hz.2 fun h => hne (congrArg _ h)
    · exact hd s l
    · exact (hd t k).symm
    · exact (hw₀.2 fun h => hne (congrArg _ h)).mono ((hsub k).trans inter_subset_right)
        ((hsub l).trans inter_subset_right)

end GromovWitten
