import Canon.Other.Proofs.Lemmas.Manifold.PL.Cells
import Canon.Analysis.Convex.Polyhedron
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Convex polyhedra cut out by continuous affine maps

The proofs on piecewise-linear maps write a convex polyhedron as `Canon.halfSpaceInter L`, the
points at which finitely many continuous affine functions are nonnegative.  These sets are exactly
the closed convex polyhedra, so in finite dimension they are all convex polyhedra.
-/

namespace Published3.Links

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A set cut out by finitely many continuous affine functions is a convex polyhedron. -/
theorem isConvexPolyhedron_halfSpaceInter (L : Finset (E →ᴬ[ℝ] ℝ)) :
    IsConvexPolyhedron (Canon.halfSpaceInter L) := by
  classical
  refine ⟨L.image fun ℓ => (-(ℓ.contLinear : E →ₗ[ℝ] ℝ), ℓ 0), ?_⟩
  ext x
  have h (ℓ : E →ᴬ[ℝ] ℝ) : ℓ x = ℓ.contLinear x + ℓ 0 := by
    have := ℓ.toAffineMap.map_vadd 0 x
    simpa using this
  simp only [Canon.halfSpaceInter, Set.mem_ofPred_eq, Finset.mem_image, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun ℓ _ => ?_
  rw [h]
  simp [neg_le_iff_add_nonneg']

/-- If a nonempty convex polyhedron is closed, then the functionals that cut it out are
continuous. -/
theorem continuous_of_isClosed_polyhedron {F : Finset ((E →ₗ[ℝ] ℝ) × ℝ)}
    (hF : IsClosed {x : E | ∀ q ∈ F, q.1 x ≤ q.2}) {x₀ : E} (hx₀ : ∀ q ∈ F, q.1 x₀ ≤ q.2)
    {q : (E →ₗ[ℝ] ℝ) × ℝ} (hq : q ∈ F) : Continuous q.1 := by
  let T : E →ₗ[ℝ] (F → ℝ) := LinearMap.pi fun p => p.1.1
  have hT {x : E} : x ∈ T.ker ↔ ∀ p ∈ F, p.1 x = 0 := by
    simp [T, funext_iff]
  have hfin : FiniteDimensional ℝ (E ⧸ T.ker) := T.quotKerEquivRange.symm.finiteDimensional
  have hcl : IsClosed (T.ker : Set E) := by
    refine isClosed_of_closure_subset fun k hk => hT.2 fun p hp => ?_
    have hmem (t : ℝ) : p.1 x₀ + t * p.1 k ≤ p.2 := by
      have hmaps : Set.MapsTo (fun y => x₀ + t • y) (T.ker : Set E)
          {x : E | ∀ q ∈ F, q.1 x ≤ q.2} := fun y hy r hr => by
        simpa [hT.1 hy r hr] using hx₀ r hr
      have := hmaps.closure (by fun_prop) hk
      rw [hF.closure_eq] at this
      simpa using this p hp
    by_contra hne
    have := hmem ((p.2 - p.1 x₀ + 1) / p.1 k)
    rw [div_mul_cancel₀ _ hne] at this
    linarith
  refine (LinearMap.continuous_iff_isClosed_ker q.1).2 ?_
  exact Submodule.isClosed_mono_of_finiteDimensional_quotient hcl fun x hx => hT.1 hx q hq

/-- The sets `Canon.halfSpaceInter L` of the proofs are exactly the closed convex polyhedra. -/
theorem exists_halfSpaceInter_eq_iff {s : Set E} :
    (∃ L : Finset (E →ᴬ[ℝ] ℝ), Canon.halfSpaceInter L = s) ↔
      IsConvexPolyhedron s ∧ IsClosed s := by
  classical
  constructor
  · rintro ⟨L, rfl⟩
    exact ⟨isConvexPolyhedron_halfSpaceInter L, Canon.isClosed_halfSpaceInter L⟩
  · rintro ⟨⟨F, rfl⟩, hF⟩
    by_cases hne : ∃ x₀ : E, ∀ q ∈ F, q.1 x₀ ≤ q.2
    · obtain ⟨x₀, hx₀⟩ := hne
      let ℓ (q : F) : E →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ E q.1.2 -
        (⟨q.1.1, continuous_of_isClosed_polyhedron hF hx₀ q.2⟩ : E →L[ℝ] ℝ).toContinuousAffineMap
      refine ⟨Finset.univ.image ℓ, ?_⟩
      ext x
      simp only [Canon.halfSpaceInter, Set.mem_ofPred_eq, Finset.forall_mem_image,
        Finset.mem_univ, forall_const, Subtype.forall]
      exact forall₂_congr fun q hq => by simp [ℓ]
    · push Not at hne
      refine ⟨{ContinuousAffineMap.const ℝ E (-1)}, ?_⟩
      ext x
      obtain ⟨q, hq, hlt⟩ := hne x
      simp only [Canon.halfSpaceInter, Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq,
        ContinuousAffineMap.coe_const, Function.const_apply]
      constructor
      · intro h
        norm_num at h
      · exact fun h => absurd (h q hq) (not_le.2 hlt)

/-- In finite dimension the sets `Canon.halfSpaceInter L` of the proofs are exactly the convex
polyhedra. -/
theorem exists_halfSpaceInter_eq_iff_isConvexPolyhedron [FiniteDimensional ℝ E] {s : Set E} :
    (∃ L : Finset (E →ᴬ[ℝ] ℝ), Canon.halfSpaceInter L = s) ↔ IsConvexPolyhedron s := by
  rw [exists_halfSpaceInter_eq_iff, and_iff_left_iff_imp]
  rintro ⟨F, rfl⟩
  have : {x : E | ∀ q ∈ F, q.1 x ≤ q.2} = ⋂ q ∈ F, {x | q.1 x ≤ q.2} := by ext; simp
  rw [this]
  exact isClosed_biInter fun q _ =>
    isClosed_le q.1.continuous_of_finiteDimensional continuous_const

end Published3.Links
