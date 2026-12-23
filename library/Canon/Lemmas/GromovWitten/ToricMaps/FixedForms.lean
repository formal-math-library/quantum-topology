/-
For generic parameters the torus fixes no obstruction of a stable map to a toric threefold.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.MovingDeformations
import Canon.Lemmas.GromovWitten.ToricMaps.FixedSections
import Canon.Lemmas.GromovWitten.ToricMaps.FormParts

/-!
# The obstructions of weight zero

Let `f` be a map from a nodal curve `C` to the toric threefold `X` of a triangulation that the torus
fixes.  For generic parameters the torus fixes no regular differential of `C` with values in
`f^*T^*X`, as the coefficients on the covers of invariant curves are homogeneous functions.  So it
fixes no element of the dual space `H¹(C, f^*TX)`.

## Main results

* `GromovWitten.ToricTriangulation.ker_tangentFormAction`
* `GromovWitten.ToricTriangulation.ker_tangentObstructionAction`
-/

open Filter Function Set RiemannSurface Canon.Models.RiemannSphereOnePoint
open GromovWitten.FixedMaps
open scoped Manifold OnePoint Topology

noncomputable section

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

namespace GromovWitten

variable {Y ι : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {S U : Set Y}
  {j : ι → OnePoint ℂ → Y} {ξ : atlas ℂ Y → ℂ → ℂ}

/-- A differential with a simple pole at most at the point `0` of a sphere, on which a rotation of
speed `c` has the weight `-w`, is zero on the sphere if `w` is no integral multiple of `c`, or a
positive one. -/
theorem FixedMaps.IsRotation.form_eq_zero [RiemannSurface Y] {c : ι → ℂ}
    (hr : IsRotation S j c ξ) {θ : atlas ℂ Y → ℂ → ℂ} (hU : IsOpen U) (hθ : θ ∈ formsOn U) {k : ι}
    (hk : ∀ z : ℂ, z ≠ 0 → j k z ∈ U) (hc : c k ≠ 0) {w r : ℂ}
    (hw : ∀ m : ℤ, w = m * c k → 0 < m)
    (hL : ∀ (E : atlas ℂ Y), ∀ z ∈ E.1.target ∩ E.1.symm ⁻¹' U,
      lieDerivative 1 ξ θ E z = -w * θ E z)
    (h0 : HasSimpleResidue θ (j k (0 : ℂ)) r) {z : ℂ} (hz : z ≠ 0) {E : atlas ℂ Y}
    (hE : j k z ∈ E.1.source) : θ E (E.1 (j k z)) = 0 := by
  have hjk := hr.mdifferentiable k
  have ho := hr.isOpenEmbedding k
  set E₀ : atlas ℂ (OnePoint ℂ) := ⟨chartZero, chartZero_mem_atlas⟩
  have hE₀ : E₀.1.target = univ := chartZero_target
  -- the coefficient `T` of the differential in the coordinate of the sphere
  set J : ℂ → Y := fun z => j k z
  have hJ (z : ℂ) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) J z :=
    (hjk _).comp z (CFT.mdifferentiable_coe_onePoint z)
  set T : ℂ → ℂ := tensorAlong 1 J θ
  have hT : pullForm (j k) θ E₀ = T := (pullForm_apply E₀).trans (by rw [hE₀, indicator_univ]; rfl)
  have hξ : tensorAlong (-1) J ξ = fun w => c k * w := by
    have h := congrFun (hr.tensorMap_eq k) E₀
    rw [tensorMap, eq_univ_of_forall (s := E₀.1.target ∩ _) fun w => ⟨hE₀ ▸ mem_univ w, by simp⟩,
      indicator_univ] at h
    exact h.trans (funext fun w => (sphereField_zero _ w).trans (by ring))
  have hd (z : ℂ) (hz : z ≠ 0) : DifferentiableAt ℂ T z := hT ▸ (pullForm_mem_formsOn ho hjk hU hθ
    E₀ E₀).1.differentiableAt ((E₀.1.isOpen_inter_preimage_symm
      (hU.preimage hjk.continuous)).mem_nhds ⟨hE₀ ▸ mem_univ z, hk z hz⟩)
  have hode (z : ℂ) (hz : z ≠ 0) : z * deriv T z = (-(w / c k) - 1) * T z := by
    set F : atlas ℂ Y := ⟨chartAt ℂ (J z), chart_mem_atlas ℂ (J z)⟩
    have hF : J z ∈ F.1.source := mem_chart_source ℂ (J z)
    have hm : F.1 (J z) ∈ F.1.target ∩ F.1.symm ⁻¹' U :=
      ⟨F.1.map_source hF, by rw [mem_preimage, F.1.left_inv hF]; exact hk z hz⟩
    have h := tensorAlong_lieDerivative (k := 1) (J := J) (t := θ) (z := z) hr.mem.1
      (.of_forall fun x => isTensorAt_of_mem_formsOn hθ x) (.of_forall hJ)
      (deriv_chart_comp_ne_zero (e := F) isOpen_univ (mem_univ z) (fun w _ => hJ w)
        (fun w _ w' _ h => OnePoint.coe_injective (ho.injective h)) hF)
      ((hθ F F).1.differentiableAt ((F.1.isOpen_inter_preimage_symm hU).mem_nhds hm))
    have h2 : tensorAlong 1 J (lieDerivative 1 ξ θ) z = -w * T z :=
      (congrArg (· * _) (hL F _ hm)).trans (mul_assoc ..)
    rw [h2, hξ, deriv_const_mul_id'] at h
    push_cast at h
    field_simp
    linear_combination -h
  obtain ⟨D, hD, h1⟩ := exists_pullForm_apply ho hjk (e := E₀) (e' := E) (x := (z : OnePoint ℂ))
    (chartZero_source ▸ mem_range_self z) hE
  refine (mul_eq_zero.1 ((h1 hθ).symm.trans ?_)).resolve_right hD
  rw [hT, show E₀.1 (z : OnePoint ℂ) = z from chartZero_coe z]
  by_cases hm : ∃ m : ℤ, w = m * c k
  · obtain ⟨m, rfl⟩ := hm
    lift m to ℕ using (hw m rfl).le
    have h2 (z : ℂ) (hz : z ≠ 0) : T z = T 1 * z ^ (-(m : ℤ) - 1) :=
      Complex.eq_mul_zpow_of_mul_deriv hd (fun z hz => (hode z hz).trans (by
        rw [mul_div_cancel_right₀ _ hc]; push_cast; rfl)) hz
    have h3 := h0.pullForm ho hjk hθ
    rw [HasSimpleResidue, show chartAt ℂ ((0 : ℂ) : OnePoint ℂ) (0 : ℂ) = 0 from chartZero_coe 0]
      at h3
    have h4 : Tendsto (fun _ : ℂ => T 1) (𝓝[≠] 0) (𝓝 (0 ^ m * r)) :=
      (((continuous_pow m).tendsto 0).mono_left nhdsWithin_le_nhds |>.mul h3).congr' (by
        filter_upwards [self_mem_nhdsWithin] with w hw
        have hw' : w ≠ 0 := hw
        change w ^ m * ((w - 0) * pullForm (j k) θ E₀ w) = T 1
        rw [hT, h2 w hw', sub_zero, zpow_sub_one₀ hw', zpow_neg, zpow_natCast]
        field_simp)
    have h5 : m ≠ 0 := fun h => (hw m rfl).ne' (by simp [h])
    rw [h2 z hz, tendsto_nhds_unique tendsto_const_nhds h4, zero_pow h5, zero_mul, zero_mul]
  · refine Complex.eq_zero_of_mul_deriv hd hode (fun m h => hm ⟨-(m + 1), ?_⟩) hz
    push_cast
    field_simp at h
    linear_combination -h

namespace ToricTriangulation

variable {X : ToricTriangulation} {κ : Type*} {node : κ → Y × Y} {f : Y → X.ComplexPoints}
  {θ : Fin X.numTriangles → Fin 3 → atlas ℂ Y → ℂ → ℂ}

/-- A differential that is zero at a point in one frame is zero there in all frames. -/
theorem form_eq_zero_of_frame (hθ : θ ∈ tangentForms node f) {σ : Fin X.numTriangles}
    {E : atlas ℂ Y} {z : ℂ} (hσ : f (E.1.symm z) ∈ (chart σ).source) (h : ∀ i, θ σ i E z = 0)
    (τ : Fin X.numTriangles) (i : Fin 3) : θ τ i E z = 0 := by
  by_cases hz : z ∈ E.1.target ∧ f (E.1.symm z) ∈ (chart τ).source
  · have h1 := hθ.1.2.1 τ σ E z hz.1 hz.2 hσ (Pi.single i 1)
    simpa [h, Pi.single_apply] using h1
  · exact (hθ.1.1 τ i E E).2.1 fun h => hz ⟨h.1, h.2.1⟩

variable [RiemannSurface Y] [Finite κ]

/-- The zeros of a regular differential, together with the nodes, form a closed set. -/
theorem isClosed_zeros_form (hf : Continuous f) (hθ : θ ∈ tangentForms node f) :
    IsClosed {y | ∀ σ i (E : atlas ℂ Y), y ∈ E.1.source → θ σ i E (E.1 y) = 0} := by
  refine isClosed_of_closure_subset fun y hy σ i E hE => ?_
  have h2 := E.1.left_inv hE
  by_cases hs : f y ∈ (chart σ).source ∧ y ∉ branches node
  · have h1 : ContinuousAt (fun x => θ σ i E (E.1 x)) y :=
      ((hθ.1.1 σ i E E).1.differentiableAt ((E.1.isOpen_inter_preimage_symm
        (isOpen_preimage_source_diff hf σ)).mem_nhds ⟨E.1.map_source hE, by
          rwa [mem_preimage, h2]⟩)).continuousAt.comp (E.1.continuousAt hE)
    exact tendsto_nhds_unique_of_frequently_eq h1.tendsto tendsto_const_nhds
      (((mem_closure_iff_frequently.1 hy).and_eventually (E.1.open_source.mem_nhds hE)).mono
        fun x hx => hx.1 σ i E hx.2)
  · exact (hθ.1.1 σ i E E).2.1 fun h => hs (h2 ▸ h.2)

variable {u : Fin 3 → ℂ} {e : ι → X.InteriorSide} {d : ι → ℕ} [Finite ι]
  (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f) (hn : ∀ k, f (node k).1 = f (node k).2)
  (hξ : IsTorusField node f u ξ) (hS : branches node ⊆ S)
  (hr : IsRotation S j (fun k => X.torusWeight u (e k).source.1 (e k).source.2 / d k) ξ)
  (hu : X.IsGeneric u) (hd : ∀ k, d k ≠ 0)
  (hj : ∀ k z, f (j k z) = (e k).line (z.map (· ^ d k)))
include hS hr hu hd hj

/-- **For generic parameters the torus fixes no differential.** -/
theorem ker_tangentFormAction : LinearMap.ker (tangentFormAction hf hn hξ) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun θ hθ => Subtype.ext ?_
  have hk (σ : Fin X.numTriangles) (i : Fin 3) (E : atlas ℂ Y) (z : ℂ)
      (hz : z ∈ E.1.target ∩ E.1.symm ⁻¹' (f ⁻¹' (chart σ).source \ branches node)) :
      lieDerivative 1 ξ (θ.1 σ i) E z = -X.torusWeight u σ (i + 1) * θ.1 σ i E z := by
    have h := tangentFormAction_apply hf hn hξ θ i hz
    rw [LinearMap.mem_ker.1 hθ] at h
    exact (sub_eq_zero.1 h.symm).symm
  suffices h : ∀ y σ i (E : atlas ℂ Y), y ∈ E.1.source → θ.1 σ i E (E.1 y) = 0 from
    funext₂ fun σ i => funext₂ fun E z => by
      by_cases hz : z ∈ E.1.target
      · rw [← E.1.right_inv hz]
        exact h _ σ i E (E.1.map_target hz)
      · exact (θ.2.1.1 σ i E E).2.1 fun h => hz h.1
  intro y
  by_cases hy : ∃ k, y ∈ range (j k)
  · obtain ⟨k, z, rfl⟩ := hy
    refine (((isClosed_zeros_form hf.continuous θ.2).preimage
      (hr.mdifferentiable k).continuous).closure_subset_iff.2 ?_) (dense_image_coe z)
    rintro _ ⟨z, hz, rfl⟩ τ l E hE
    have hs (z : ℂ) := mem_source_cover hj k z
    refine form_eq_zero_of_frame θ.2 (by rw [E.1.left_inv hE]; exact hs z) (fun i => ?_) τ l
    obtain ⟨r, hr', -⟩ := exists_hasSimpleResidue_of_mem_tangentForms θ.2 hf.continuous (hs 0) i
    have h4 := hu.torusWeight_ne_zero (e k).source.1 (e k).source.2
    have h5 : (d k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hd k)
    refine hr.form_eq_zero (isOpen_preimage_source_diff hf.continuous _) (θ.2.1.1 _ i)
      (fun z hz => ⟨hs z, fun h => ?_⟩) (div_ne_zero h4 h5) (fun m hm => ?_) (hk _ i) hr' hz hE
    · rcases hr.preimage_subset k (hS h) with h | h
      exacts [hz (OnePoint.coe_injective h), OnePoint.coe_ne_infty z h]
    · by_cases hi : i + 1 = (e k).source.2
      · have h6 : (d k : ℂ) = m := by
          rw [hi] at hm
          field_simp at hm
          exact hm
        have h7 : (d k : ℤ) = m := by exact_mod_cast h6
        exact h7 ▸ Int.natCast_pos.2 (hd k).pos
      · refine absurd ?_ (hu.ne_ratCast_mul (e k).source.1 hi (m / d k))
        push_cast
        exact hm.trans (by ring)
  · obtain ⟨σ, hσ⟩ := exists_mem_piece (f y)
    rw [← chart_source] at hσ
    intro τ l E hE
    have hEy := E.1.left_inv hE
    refine form_eq_zero_of_frame θ.2 (by rwa [hEy]) (fun i => ?_) τ l
    by_cases hb : y ∈ branches node
    · exact (θ.2.1.1 σ i E E).2.1 fun h => h.2.2 (by rwa [hEy])
    have h1 := hr.eventuallyEq_zero (E.1.map_source hE) fun k hk => hy ⟨k, by rwa [hEy] at hk⟩
    have h2 := hk σ i E (E.1 y) ⟨E.1.map_source hE, by rw [mem_preimage, hEy]; exact ⟨hσ, hb⟩⟩
    rw [lieDerivative, h1.deriv_eq, h1.self_of_nhds, deriv_const, zero_mul, mul_zero, zero_mul,
      add_zero, eq_comm] at h2
    exact (mul_eq_zero.1 h2).resolve_left (neg_ne_zero.2 (hu.torusWeight_ne_zero _ _))

/-- **For generic parameters the torus fixes no obstruction.** -/
theorem ker_tangentObstructionAction [Module.Finite ℂ (tangentForms node f)] :
    LinearMap.ker (tangentObstructionAction hf hn hξ) = ⊥ := by
  have h := LinearMap.injective_iff_surjective.1 (LinearMap.ker_eq_bot.1
    (ker_tangentFormAction hf hn hξ hS hr hu hd hj))
  exact LinearMap.ker_eq_bot.2 (neg_injective.comp (LinearMap.dualMap_injective_of_surjective h))

end ToricTriangulation

end GromovWitten
