/-
The components with boundary on which a function of modulus one on the boundary can be rotated.
-/
import Canon.Lemmas.BareCurves.Regluing.DoubleMap
import Canon.Lemmas.GromovWitten.FixedMaps.BorderedFunctions
import Canon.Lemmas.GromovWitten.FixedMaps.Components
import Canon.Lemmas.FurtherProofs.SkeinCount.HolomorphicRestrict

/-!
# Components with boundary that are discs

Let a holomorphic function on a compact Riemann surface with boundary have modulus one on the
boundary, and let every rotation of its values come from an automorphism of the surface.  If it has
a zero on a component with boundary, this component is a disc, and the function is a power there.

## Main result

* `GromovWitten.FixedMaps.exists_discCoordinate`
-/

open BareCurves BareCurves.Double BorderedRiemannSurface EuclideanHalfSpace Filter Metric OnePoint
open Set StableMappingClass.Moduli Topology
open Canon.Models.RiemannSphereOnePoint
open scoped ComplexConjugate Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

/-- A map that is holomorphic on some components of a surface and constant on the others. -/
theorem mdifferentiable_of_isClosed {X Z : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Z] [ChartedSpace ℂ Z] {U : TopologicalSpace.Opens X}
    (hU : IsClosed (U : Set X)) {f : X → Z} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun x : U => f x)
    {z : Z} (hz : ∀ x ∉ U, f x = z) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := by
  intro x
  by_cases hx : x ∈ U
  · exact ((differentiableWithinAt_localInvariantProp (I := 𝓘(ℂ))
      (I' := 𝓘(ℂ))).liftPropAt_iff_comp_subtype_val f (⟨x, hx⟩ : U)).2 (hf ⟨x, hx⟩)
  · refine (mdifferentiableAt_const (c := z)).congr_of_eventuallyEq ?_
    filter_upwards [hU.isOpen_compl.mem_nhds hx] with y hy using hz y hy

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S]

/-- The double of a biholomorphism is holomorphic. -/
theorem mdifferentiable_map {e : S ≃ₘ^(⊤ : ℕ∞)⟮𝓡∂ 2, 𝓡∂ 2⟯ S} (he : IsHolomorphic e) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Double.map e) :=
  mdifferentiableOn_univ.1 (mdifferentiableOn_map (O := ⊤)
    (e.toHomeomorph.isOpenEmbedding.comp (⊤ : TopologicalSpace.Opens S).isOpenEmbedding')
    (SkeinCount.isHolomorphic_comp_coe he ⊤))

/-- A biholomorphism of surfaces with boundary gives one of their doubles. -/
def doubleBiholomorph {e : S ≃ₘ^(⊤ : ℕ∞)⟮𝓡∂ 2, 𝓡∂ 2⟯ S} (he : IsBiholomorphism e) :
    RiemannSurface.Biholomorph (Double S) (Double S) where
  toFun := Double.map e
  invFun := Double.map e.symm
  left_inv p := by
    obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := upper_or_lower p
    · rw [map_upper, map_upper, e.symm_apply_apply]
    · rw [map_lower (apply_mem_boundary_iff e s).2, map_lower (apply_mem_boundary_iff e.symm _).2,
        e.symm_apply_apply]
  right_inv p := by
    obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := upper_or_lower p
    · rw [map_upper, map_upper, e.apply_symm_apply]
    · rw [map_lower (apply_mem_boundary_iff e.symm s).2, map_lower (apply_mem_boundary_iff e _).2,
        e.apply_symm_apply]
  mdifferentiable_toFun := mdifferentiable_map he.1
  mdifferentiable_invFun := mdifferentiable_map he.2

/-- **A component with boundary is a disc** if it has a holomorphic function of modulus one on the
boundary with a zero, and all rotations of this function come from automorphisms: in a coordinate
the function is `t ↦ t ^ k`. -/
theorem exists_discCoordinate [CompactSpace S] {y : S → ℂ} (hy : IsHolomorphicMap ℂ y)
    (hb : ∀ s ∈ (𝓡∂ 2).boundary S, ‖y s‖ = 1)
    (haut : ∀ c : Circle, ∃ e : S ≃ₘ^(⊤ : ℕ∞)⟮𝓡∂ 2, 𝓡∂ 2⟯ S, IsBiholomorphism e ∧
      ∀ s, y (e s) = c * y s)
    {b p₀ : S} (hbb : b ∈ (𝓡∂ 2).boundary S) (hp₀ : p₀ ∈ connectedComponent b) (h0 : y p₀ = 0) :
    ∃ k : ℕ, 0 < k ∧ ∃ a : S → ℂ, IsHolomorphicMap ℂ a ∧
      BijOn a (connectedComponent b) (closedBall 0 1) ∧
        ∀ s ∈ connectedComponent b, y s = a s ^ k ∧ (‖a s‖ = 1 ↔ s ∈ (𝓡∂ 2).boundary S) := by
  classical
  obtain ⟨T, hT, hTu, hTl⟩ := exists_double_map hy hb
  have hu : Continuous (upper : S → Double S) := isClosedEmbedding_upper.continuous
  have hcomp (s) (hs : s ∈ connectedComponent b) : upper s ∈ connectedComponent (upper b) :=
    hu.image_connectedComponent_subset b ⟨s, hs, rfl⟩
  have hTc (c : Circle) : ∃ e : RiemannSurface.Biholomorph (Double S) (Double S),
      ∀ p, T (e.toEquiv p) = turn c (T p) := by
    obtain ⟨e, he, hey⟩ := haut c
    refine ⟨doubleBiholomorph he, fun p => ?_⟩
    show T (Double.map e p) = turn c (T p)
    obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := upper_or_lower p
    · rw [map_upper, hTu, hTu, hey, turn_coe]
    · rw [map_lower (apply_mem_boundary_iff e s).2, hTl, hTl, hey]
      by_cases hs : y s = 0
      · simp [hs]
      · have h1 : conj (y s) ≠ 0 := (map_ne_zero _).2 hs
        have h2 : (c : ℂ) ≠ 0 := c.coe_ne_zero
        rw [sphereInv_coe_of_ne ((map_ne_zero _).2 (mul_ne_zero h2 hs)), sphereInv_coe_of_ne h1,
          turn_coe, map_mul, mul_inv, ← Circle.coe_inv_eq_conj, ← Circle.coe_inv, inv_inv]
  obtain ⟨k, hk, U, hU, E, hE⟩ := exists_biholomorph_component hT
    (fun _ => exists_injOn_of_turn hT hTc) (x := upper b) ⟨upper p₀, hcomp p₀ hp₀, fun h => by
      rw [hTu, hTu, OnePoint.coe_eq_coe, h0] at h
      simpa [← h] using hb b hbb⟩
  -- the coordinate
  have hUc : IsClosed (U : Set (Double S)) := hU ▸ isClosed_connectedComponent
  let q (p : Double S) : OnePoint ℂ := if h : p ∈ U then E.toEquiv.symm ⟨p, h⟩ else (0 : ℂ)
  have hqU (p : U) : q p = E.toEquiv.symm p := dif_pos p.2
  have hq : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) q := mdifferentiable_of_isClosed hUc
    ((funext hqU : (fun p : U => q p) = E.invFun) ▸ E.mdifferentiable_invFun) fun x hx => dif_neg hx
  have hqT (p) (hp : p ∈ U) : T p = (q p).map (· ^ k) := by
    rw [← hE, hqU ⟨p, hp⟩, E.toEquiv.apply_symm_apply]
  have hqu (s) : q (upper s) ≠ (∞ : OnePoint ℂ) := by
    by_cases hs : upper s ∈ U
    · intro h
      have h1 := hqT _ hs
      rw [h, OnePoint.map_infty, hTu] at h1
      exact OnePoint.coe_ne_infty _ h1
    · exact (show q (upper s) = (0 : ℂ) from dif_neg hs) ▸ OnePoint.coe_ne_infty _
  let a (s : S) : ℂ := coordinate (q (upper s))
  have ha (s) : (a s : OnePoint ℂ) = q (upper s) := coe_coordinate (hqu s)
  have hKU (s) (hs : s ∈ connectedComponent b) : upper s ∈ U := hU.ge (hcomp s hs)
  have hya (s) (hs : s ∈ connectedComponent b) : y s = a s ^ k := by
    rw [← OnePoint.coe_eq_coe, ← hTu, hqT _ (hKU s hs), ← ha, OnePoint.map_some]
  have haE (s) (hs : s ∈ connectedComponent b) : (E.toEquiv (a s) : Double S) = upper s := by
    rw [ha, hqU ⟨_, hKU s hs⟩, E.toEquiv.apply_symm_apply]
  have haH : IsHolomorphicMap ℂ a := by
    refine ⟨continuous_iff_continuousAt.2 fun s => (mdifferentiableAt_coordinate (hq _)
      (hqu s)).continuousAt.comp hu.continuousAt, fun e he z hz => ?_⟩
    exact (mdifferentiableAt_coordinate (((isHolomorphicMap_comp_upper hq).2 e he z hz
      ).mdifferentiableAt ((isOpen_insideTarget e).mem_nhds hz))
        (hqu _)).mdifferentiableWithinAt
  -- the two halves of the sphere
  have hEc : Continuous fun t => (E.toEquiv t : Double S) :=
    continuous_subtype_val.comp E.mdifferentiable_toFun.continuous
  let A : Set (OnePoint ℂ) := {t | (E.toEquiv t : Double S) ∈ range upper}
  let B : Set (OnePoint ℂ) := {t | (E.toEquiv t : Double S) ∈ range lower}
  have hA : IsClosed A := isClosedEmbedding_upper.isClosed_range.preimage hEc
  have hB : IsClosed B := isClosedEmbedding_lower.isClosed_range.preimage hEc
  have hAB (t) : t ∈ A ∪ B := by
    obtain ⟨s, hs⟩ | ⟨s, hs⟩ := upper_or_lower (E.toEquiv t : Double S)
    exacts [.inl ⟨s, hs.symm⟩, .inr ⟨s, hs.symm⟩]
  have hAB' (t) (ht : t ∈ A ∩ B) : ∃ z : ℂ, t = z ∧ ‖z‖ = 1 := by
    obtain ⟨⟨s, hs⟩, s', hs'⟩ := ht
    obtain ⟨rfl, hsb⟩ := upper_eq_lower_iff.1 (hs.trans hs'.symm)
    have h1 := hE t
    rw [← hs, hTu] at h1
    induction t using OnePoint.rec with
    | infty => exact (OnePoint.coe_ne_infty _ h1).elim
    | coe z =>
      refine ⟨z, rfl, ?_⟩
      rw [OnePoint.map_some, OnePoint.coe_eq_coe] at h1
      have h2 := hb s hsb
      rw [h1, norm_pow] at h2
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) hk.ne').1 h2
  have hzero : ((0 : ℂ) : OnePoint ℂ) ∈ A := (hAB _).resolve_right fun ⟨s, hs⟩ => by
    have h1 := hE ((0 : ℂ) : OnePoint ℂ)
    rw [← hs, hTl, OnePoint.map_some, zero_pow hk.ne'] at h1
    by_cases h2 : y s = 0
    · rw [h2, map_zero, sphereInv_zero] at h1
      exact OnePoint.infty_ne_coe _ h1
    · have h3 : conj (y s) ≠ 0 := (map_ne_zero _).2 h2
      rw [sphereInv_coe_of_ne h3, OnePoint.coe_eq_coe] at h1
      exact inv_ne_zero h3 h1
  have hinf : (∞ : OnePoint ℂ) ∈ B := (hAB _).resolve_left fun ⟨s, hs⟩ => by
    have h1 := hE ∞
    rw [← hs, hTu, OnePoint.map_infty] at h1
    exact OnePoint.coe_ne_infty _ h1
  have hball : IsPreconnected (((↑) : ℂ → OnePoint ℂ) '' ball 0 1) :=
    (convex_ball _ _).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
  have hsplit {V : Set (OnePoint ℂ)} (hV : IsPreconnected V)
      (h1 : ∀ z : ℂ, ‖z‖ = 1 → (z : OnePoint ℂ) ∉ V) : V ⊆ A ∨ V ⊆ B :=
    isPreconnected_iff_subset_of_disjoint_closed.1 hV A B hA hB (fun t _ => hAB t)
      (eq_empty_of_forall_notMem fun t ht => by
        obtain ⟨z, rfl, hz⟩ := hAB' t ht.2
        exact h1 z hz ht.1)
  have hcl {V : Set (OnePoint ℂ)} (hV : IsClosed V) {f : ℂ → OnePoint ℂ} (hf : Continuous f)
      (h : MapsTo f (ball 0 1) V) (z : ℂ) (hz : ‖z‖ ≤ 1) : f z ∈ V := by
    rw [← hV.closure_eq]
    refine map_mem_closure hf ?_ h
    rwa [closure_ball _ one_ne_zero, mem_closedBall_zero_iff]
  have hin (z : ℂ) (hz : ‖z‖ ≤ 1) : (z : OnePoint ℂ) ∈ A := by
    refine hcl hA OnePoint.continuous_coe (mapsTo_iff_image_subset.2 ?_) z hz
    refine (hsplit hball ?_).resolve_right fun h => ?_
    · rintro w hw ⟨z, hz, h⟩
      rw [OnePoint.coe_eq_coe.1 h, mem_ball_zero_iff, hw] at hz
      exact lt_irrefl _ hz
    · obtain ⟨w, h1, hw⟩ := hAB' _ ⟨hzero, h ⟨0, mem_ball_self one_pos, rfl⟩⟩
      rw [← OnePoint.coe_eq_coe.1 h1, norm_zero] at hw
      exact zero_ne_one hw
  have hout (z : ℂ) (hz : 1 ≤ ‖z‖) : (z : OnePoint ℂ) ∈ B := by
    have hz0 : z ≠ 0 := fun h => by
      rw [h, norm_zero] at hz
      exact not_lt_of_ge hz one_pos
    have h1 := hcl hB (continuous_sphereInv.comp OnePoint.continuous_coe)
      (mapsTo_iff_image_subset.2 ?_) z⁻¹ (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hz)
    · rwa [Function.comp_apply, sphereInv_coe_of_ne (inv_ne_zero hz0), inv_inv] at h1
    rw [image_comp]
    refine (hsplit (hball.image _ continuous_sphereInv.continuousOn) ?_).resolve_left fun h => ?_
    · rintro w hw ⟨_, ⟨z, hz, rfl⟩, h⟩
      have hw0 : w ≠ 0 := fun h => by simp [h] at hw
      have h1 := congrArg sphereInv h
      rw [sphereInv_sphereInv, sphereInv_coe_of_ne hw0, OnePoint.coe_eq_coe] at h1
      rw [h1, mem_ball_zero_iff, norm_inv, hw, inv_one] at hz
      exact lt_irrefl _ hz
    · obtain ⟨w, h1, -⟩ := hAB' _ ⟨h ⟨_, ⟨0, mem_ball_self one_pos, rfl⟩, sphereInv_zero⟩, hinf⟩
      exact OnePoint.infty_ne_coe _ h1
  have haA (s) (hs : s ∈ connectedComponent b) : (a s : OnePoint ℂ) ∈ A := ⟨s, (haE s hs).symm⟩
  have hle (s) (hs : s ∈ connectedComponent b) : ‖a s‖ ≤ 1 := by
    by_contra! h
    obtain ⟨z, h1, hz⟩ := hAB' _ ⟨haA s hs, hout _ h.le⟩
    rw [OnePoint.coe_eq_coe.1 h1, hz] at h
    exact lt_irrefl _ h
  refine ⟨k, hk, a, haH, ⟨fun s hs => mem_closedBall_zero_iff.2 (hle s hs), fun s hs s' hs' h => ?_,
    fun z hz => ?_⟩, fun s hs => ⟨hya s hs, fun h => ?_, fun h => ?_⟩⟩
  · exact isClosedEmbedding_upper.injective ((haE s hs).symm.trans (h ▸ haE s' hs'))
  · obtain ⟨s, hs⟩ := hin z (mem_closedBall_zero_iff.1 hz)
    have h1 : s ∈ connectedComponent b := by
      have h2 := continuous_fold.image_connectedComponent_subset (upper b)
        ⟨upper s, hU ▸ hs ▸ (E.toEquiv z).2, rfl⟩
      exact h2
    refine ⟨s, h1, ?_⟩
    rw [← OnePoint.coe_eq_coe]
    exact E.toEquiv.injective (Subtype.ext ((haE s h1).trans hs))
  · obtain ⟨s', hs'⟩ := hout _ h.ge
    obtain ⟨-, h1⟩ := upper_eq_lower_iff.1 ((haE s hs).symm.trans hs'.symm)
    exact h1
  · have h1 := hb s h
    rw [hya s hs, norm_pow] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hk.ne').1 h1

end GromovWitten.FixedMaps
