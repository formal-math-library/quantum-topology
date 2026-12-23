/-
The morphisms between round curves are combinations of surfaces of revolution with dots.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.HalfPlane
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Independence
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Paraboloid

/-!
# Morphisms between round curves

Every morphism between round curves in the Bar-Natan category of the annulus is a combination of
surfaces of revolution of pictures without closed components, with dots.  The surfaces with a given
slice along a half-plane span a space of dimension at most `2 ^ N`, where `N` is the number of
components of the slice; the surface of revolution of the slice gives `2 ^ N` linearly independent
elements of this space, according to the components with a dot.

## Main results

* `FurtherNotions.AnnularCobordism.cls_mem_span_of_slice`
* `FurtherNotions.AnnularCobordism.span_revolve_eq_top`
-/

open Set TopologicalSpace Function Manifold Jordan
open scoped ContDiff Topology Real

noncomputable section

namespace FurtherNotions.AnnularCobordism

/-- Linearly independent elements of the span of at most as many elements span it. -/
theorem mem_span_range_of_linearIndependent {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V]
    [Fintype ι] {b : ι → V} (hb : LinearIndependent k b) {a : Set V} (ha : a.Finite)
    (hcard : a.ncard ≤ Fintype.card ι) (hba : ∀ i, b i ∈ Submodule.span k a) {x : V}
    (hx : x ∈ Submodule.span k a) : x ∈ Submodule.span k (range b) := by
  have := ha.fintype
  have : FiniteDimensional k (Submodule.span k a) := .span_of_finite k ha
  have h1 : Submodule.span k (range b) ≤ Submodule.span k a :=
    Submodule.span_le.2 (range_subset_iff.2 hba)
  rwa [Submodule.eq_of_le_of_finrank_le h1 ?_]
  rw [finrank_span_eq_card hb]
  refine (finrank_span_le_card a).trans ?_
  rwa [← ncard_eq_toFinset_card']

variable {n m : ℕ} {k : Type*} [Field k]

/-- The window around a half-plane misses the opposite half-plane. -/
theorem ray_add_pi_notMem_range (θ : ℝ) {p : ℂ} (hp : p ∈ halfSlab) :
    ray (θ + π) p ∉ range (polarWindow θ) := by
  rintro ⟨⟨x, s⟩, h⟩
  rw [← halfPlane_halfPlaneInv hp, ray_halfPlane, polarWindow_zero] at h
  obtain ⟨-, i, hi⟩ := polar_eq_polar_iff.1 h
  have h1 := Real.arctan_lt_pi_div_two s
  have h2 := Real.neg_pi_div_two_lt_arctan s
  have h3 := Real.pi_pos
  have h4 : (i : ℝ) < 0 := by
    by_contra! h5
    nlinarith
  have h5 : (-1 : ℝ) < i := by
    by_contra! h5
    nlinarith
  have h6 : i < 0 := by exact_mod_cast h4
  have h7 : -1 < i := by exact_mod_cast h5
  omega

/-- **A surface with a given slice** along a half-plane is a combination of surfaces of revolution
of the slice, with dots. -/
theorem cls_mem_span_of_slice {α : Picture n m}
    (hα : ∀ p ∈ α.carrier, ¬ IsCompact (connectedComponentIn α.carrier p))
    {θ δ : ℝ} (hδ : 0 < δ) {W : DottedSurface (roundCurve n) (roundCurve m)}
    (hW : IsProductNear (polarWindow θ) (halfPlane ⁻¹' α.carrier) δ W) :
    cls k W ∈ Submodule.span k (cls k '' {V : DottedSurface (roundCurve n) (roundCurve m) |
      V.carrier = revolve α.carrier}) := by
  classical
  set T := connectedComponentIn α.carrier '' α.carrier with hT
  have : Fintype T := α.finite_components.fintype
  -- a point on each component, off the half-plane
  have hp : ∀ B : T, ∃ p ∈ (B : Set ℂ), p ∈ α.carrier ∧ p ∈ halfSlab ∧
      connectedComponentIn α.carrier p = B := by
    rintro ⟨_, q, hq, rfl⟩
    obtain ⟨p, hp, hps⟩ := α.exists_mem_halfSlab hq
    exact ⟨p, hp, connectedComponentIn_subset _ _ hp, hps, (connectedComponentIn_eq hp).symm⟩
  choose p hpB hpα hps hpc using hp
  have hprof : ∀ B, profile (ray (θ + π) (p B)) = p B := fun B =>
    Complex.ext (norm_ray _ (hps B).1.le) rfl
  let V : Set T → DottedSurface (roundCurve n) (roundCurve m) := fun S =>
    { α.surface with
      dots := (fun B => ray (θ + π) (p B)) '' S
      finite_dots := S.toFinite.image _
      dots_subset := by
        rintro _ ⟨B, -, rfl⟩
        exact ⟨by
          show profile _ ∈ α.carrier
          rw [hprof]
          exact hpα B, mem_univ _, (hps B).2⟩ }
  have hcomp : ∀ B B', profile (ray (θ + π) (p B')) ∈ connectedComponentIn α.carrier
      (profile (ray (θ + π) (p B))) → B = B' := fun B B' h => by
    rw [hprof, hprof] at h
    exact Subtype.ext ((hpc B).symm.trans ((connectedComponentIn_eq h).trans (hpc B')))
  have hind : LinearIndependent k fun S => cls k (V S) := by
    refine linearIndependent_cls (α := α) (fun _ => rfl) hα ?_ ?_
    · rintro S _ ⟨B, -, rfl⟩ _ ⟨B', -, rfl⟩ h
      rw [hcomp B B' h]
    · intro S S' h h'
      refine Subset.antisymm (fun B hB => ?_) fun B hB => ?_
      · obtain ⟨_, ⟨B', hB', rfl⟩, h1⟩ := h _ ⟨B, hB, rfl⟩
        rwa [hcomp B B' h1]
      · obtain ⟨_, ⟨B', hB', rfl⟩, h1⟩ := h' _ ⟨B, hB, rfl⟩
        rwa [hcomp B B' h1]
  obtain ⟨a, ha, hac, has⟩ := exists_span_of_slices (k := k) α hα (θ := θ)
    (𝒱 := insert W (range V)) ((finite_range V).insert W) (by
      rintro _ (rfl | ⟨S, rfl⟩)
      · exact ⟨δ, hδ, hW⟩
      · refine ⟨1, one_pos, fun x s _ => ⟨polarWindow_mem_revolve, ?_⟩⟩
        rintro ⟨B, -, hB⟩
        exact ray_add_pi_notMem_range θ (hps B) ⟨_, hB.symm⟩)
  refine Submodule.span_mono (range_subset_iff.2 fun S => ?_)
    (mem_span_range_of_linearIndependent hind ha ?_ (fun S => has _ (Or.inr ⟨S, rfl⟩))
      (has W (mem_insert W _)))
  · exact mem_image_of_mem _ (show (V S).carrier = revolve α.carrier from rfl)
  · rwa [Fintype.card_set, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- **The morphisms between round curves** are combinations of surfaces of revolution of pictures
without compact components, with dots. -/
theorem span_revolve_eq_top :
    Submodule.span k (cls k '' {V : DottedSurface (roundCurve n) (roundCurve m) |
      ∃ α : Picture n m, (∀ p ∈ α.carrier, ¬ IsCompact (connectedComponentIn α.carrier p)) ∧
        V.carrier = revolve α.carrier}) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun f => ?_
  induction f using mor_induction with
  | zero => exact Submodule.zero_mem _
  | add f g hf hg => exact Submodule.add_mem _ hf hg
  | smul c f hf => exact Submodule.smul_mem _ c hf
  | cls W =>
    refine cls_mem_of_slices _ (fun W α θ δ hδ hα hW => ?_) W
    refine Submodule.span_mono (image_mono fun V hV => ?_) (cls_mem_span_of_slice hα hδ hW)
    exact ⟨α, hα, hV⟩

end FurtherNotions.AnnularCobordism
