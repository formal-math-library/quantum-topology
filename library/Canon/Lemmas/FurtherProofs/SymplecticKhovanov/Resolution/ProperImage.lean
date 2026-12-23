/-
Images of closed submanifolds under proper embeddings.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Images
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.LeftInverse

/-!
# Images of closed submanifolds

A smooth map that is injective, immersive and proper on a submanifold carries it to a closed
submanifold, and has a smooth left inverse there.

## Main results

* `SymplecticKhovanov.isSubmanifold_image_of_isCompact_preimage`
-/

open Set Metric EmbeddedKahler Filter Topology Function Module
open scoped ContDiff Manifold

noncomputable section

namespace SymplecticKhovanov

variable {F : Type*} [NormedAddCommGroup F] {E : Type*} [NormedAddCommGroup E] {V : Set F}
  {g : F → E}

/-- A map that is proper on `V` carries closed parts of `V` to closed sets. -/
theorem isClosed_image_of_isCompact_preimage (hg : Continuous g)
    (hc : ∀ R, IsCompact (V ∩ g ⁻¹' closedBall 0 R)) {C : Set F} (hC : IsClosed C) :
    IsClosed (g '' (V ∩ C)) := by
  refine isClosed_of_closure_subset fun z hz => ?_
  have h1 : z ∈ closure (ball 0 (‖z‖ + 1) ∩ g '' (V ∩ C)) :=
    isOpen_ball.inter_closure ⟨by simp, hz⟩
  obtain ⟨x, hx, rfl⟩ := closure_minimal (t := g '' (V ∩ g ⁻¹' closedBall 0 (‖z‖ + 1) ∩ C))
    (by
      rintro _ ⟨hy, x, hx, rfl⟩
      exact ⟨x, ⟨⟨hx.1, ball_subset_closedBall hy⟩, hx.2⟩, rfl⟩)
    (((hc _).inter_right hC).image hg).isClosed h1
  exact ⟨x, ⟨hx.1.1, hx.2⟩, rfl⟩

/-- The points of `V` that a proper injective map carries near the image of `x` are near `x`. -/
theorem eventually_forall_mem_of_isCompact_preimage (hg : Continuous g) (hi : InjOn g V)
    (hc : ∀ R, IsCompact (V ∩ g ⁻¹' closedBall 0 R)) {x : F} (hx : x ∈ V) {W : Set F}
    (hW : W ∈ 𝓝 x) : ∀ᶠ z in 𝓝 (g x), ∀ y ∈ V, g y = z → y ∈ W := by
  have h1 := isClosed_image_of_isCompact_preimage hg hc (isOpen_interior (s := W)).isClosed_compl
  have h2 : g x ∉ g '' (V ∩ (interior W)ᶜ) := by
    rintro ⟨y, hy, hyx⟩
    exact hy.2 (hi hy.1 hx hyx ▸ mem_interior_iff_mem_nhds.2 hW)
  filter_upwards [h1.isOpen_compl.mem_nhds h2] with z hz y hy hyz
  by_contra h
  exact hz ⟨y, ⟨hy, fun h' => h (interior_subset h')⟩, hyz⟩

/-- A continuous map with a continuous left inverse on a set keeps it simply connected. -/
theorem simplyConnectedSpace_image [SimplyConnectedSpace V] (hg : Continuous g) {g' : E → F}
    (hg' : Continuous g') (h : ∀ x ∈ V, g' (g x) = x) : SimplyConnectedSpace (g '' V) := by
  have h1 (w) (hw : w ∈ g '' V) : g' w ∈ V ∧ g (g' w) = w := by
    obtain ⟨x, hx, rfl⟩ := hw
    rw [h x hx]
    exact ⟨hx, rfl⟩
  let e : g '' V ≃ₜ V :=
    { toFun w := ⟨g' w, (h1 w w.2).1⟩
      invFun x := ⟨g x, mem_image_of_mem g x.2⟩
      left_inv w := Subtype.ext (h1 w w.2).2
      right_inv x := Subtype.ext (h x x.2) }
  exact e.toHomotopyEquiv.simplyConnectedSpace

variable [NormedSpace ℝ F] [FiniteDimensional ℝ F] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {m : ℕ}

/-- **Images of closed submanifolds under proper embeddings.** -/
theorem isSubmanifold_image_of_isCompact_preimage (hV : HigherBord.IsSubmanifold m V)
    (hg : ContDiff ℝ ∞ g) (hi : InjOn g V)
    (him : ∀ x ∈ V, ∀ v ∈ Submodule.span ℝ (tangentConeAt ℝ V x), fderiv ℝ g x v = 0 → v = 0)
    (hc : ∀ R, IsCompact (V ∩ g ⁻¹' closedBall 0 R)) :
    HigherBord.IsSubmanifold m (g '' V) ∧ IsClosed (g '' V) ∧
      (∀ x ∈ V, tangent (g '' V) (g x) =
        (Submodule.span ℝ (tangentConeAt ℝ V x)).map (fderiv ℝ g x : F →ₗ[ℝ] E)) ∧
      ∃ g' : E → F, ContDiff ℝ ∞ g' ∧ ∀ x ∈ V, g' (g x) = x := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hcl : IsClosed (g '' V) := by
    simpa using isClosed_image_of_isCompact_preimage hg.continuous hc isClosed_univ
  have key : ∀ x ∈ V, (∃ (c : ℕ) (G : E → Fin c → ℝ), c + m = finrank ℝ E ∧
      HigherBord.IsLocalEquation (g '' V) (g x) G ∧ tangent (g '' V) (g x) =
        (Submodule.span ℝ (tangentConeAt ℝ V x)).map (fderiv ℝ g x : F →ₗ[ℝ] E)) ∧
      ∃ (U : Set E) (σ : E → F), IsOpen U ∧ g x ∈ U ∧ ContDiffOn ℝ ∞ σ U ∧
        ∀ y ∈ V, g y ∈ U → σ (g y) = y := fun x hx => by
    obtain ⟨C⟩ := hV.exists_graphChart hx
    obtain ⟨c, G, -, hG⟩ := hV x hx
    have ht : Submodule.span ℝ (tangentConeAt ℝ V x) = LinearMap.range
        (fderiv ℝ C.param 0 : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] F) := by
      rw [← HigherBord.coe_tangentSpace_eq_tangentConeAt hG hx, Submodule.span_eq,
        ← C.tangentSpace_eq_range (mem_ball_self C.radius_pos), C.param_zero]
    have hp : ContDiff ℝ ∞ (g ∘ C.param) := hg.comp C.contDiff_param
    have hd : fderiv ℝ (g ∘ C.param) 0 = (fderiv ℝ g x).comp (fderiv ℝ C.param 0) := by
      rw [fderiv_comp 0 (hg.differentiable (by simp) _)
        (C.contDiff_param.differentiable (by simp) _), C.param_zero]
    have hinj : Injective (fderiv ℝ (g ∘ C.param) 0) := fun u v huv => by
      rw [hd] at huv
      have h1 := him x hx (fderiv ℝ C.param 0 (u - v)) (ht ▸ ⟨u - v, rfl⟩) (by
        rw [map_sub, map_sub, sub_eq_zero]
        exact huv)
      have h2 := C.proj_fderiv_param 0 (u - v)
      rw [h1, map_zero] at h2
      exact sub_eq_zero.1 h2.symm
    -- the points of the image near `g x` are the values of the chart near the origin
    have hnear : ∀ W ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin m)), ∀ᶠ z in 𝓝 (g x), ∀ y ∈ V, g y = z →
        ∃ u ∈ W, C.param u = y := fun W hW => by
      obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.1 hW
      let C' := C.restrict (min r C.radius) (lt_min hr C.radius_pos) (min_le_right _ _) univ
        isOpen_univ (subset_univ _)
      filter_upwards [eventually_forall_mem_of_isCompact_preimage hg.continuous hi hc hx
        (C'.isOpen_nhd.mem_nhds C'.mem_nhd)] with z hz y hy hyz
      obtain ⟨h1, h2⟩ := C'.param_proj hy (hz y hy hyz)
      exact ⟨_, hrW (ball_subset_ball (min_le_left _ _) h1), h2⟩
    constructor
    · have huniv : HigherBord.IsLocalEquation univ (0 : EuclideanSpace ℝ (Fin m))
          (fun _ => (0 : Fin 0 → ℝ)) :=
        ⟨contDiff_const, fun _ => ⟨0, Subsingleton.elim _ _⟩, univ, isOpen_univ, trivial, by
          ext; simp⟩
      obtain ⟨c', G', hc', hG', hker⟩ := huniv.exists_image (M' := g '' V) hp hinj
        (by
          filter_upwards [ball_mem_nhds 0 C.radius_pos] with u hu _
          exact mem_image_of_mem g (C.param_mem hu).1)
        fun W hW => by
          rw [comp_apply, C.param_zero]
          filter_upwards [hnear W hW] with z hz hzV
          obtain ⟨y, hy, rfl⟩ := hzV
          obtain ⟨u, hu, rfl⟩ := hz y hy rfl
          exact ⟨u, ⟨trivial, hu⟩, rfl⟩
      rw [comp_apply, C.param_zero] at hG' hker
      refine ⟨c', G', by simpa using hc', hG', ?_⟩
      rw [FurtherTheory.SymplecticKhovanov.tangent_eq_ker (mem_image_of_mem g hx) hG', ht]
      ext v
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hker, hd]
      simp
    · obtain ⟨U, σ, hU, hxU, hσ, hσp⟩ := SeidelSmith.exists_local_leftInverse hp hinj
      rw [comp_apply, C.param_zero] at hxU
      obtain ⟨U', hU', hU'o, hxU'⟩ := _root_.mem_nhds_iff.1 (hnear _ hσp)
      refine ⟨U ∩ U', C.param ∘ σ, hU.inter hU'o, ⟨hxU, hxU'⟩,
        C.contDiff_param.comp_contDiffOn (hσ.mono inter_subset_left), fun y hy hyU => ?_⟩
      obtain ⟨u, hu, rfl⟩ := hU' hyU.2 y hy rfl
      exact congrArg C.param hu
  refine ⟨?_, hcl, fun x hx => ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨⟨c, G, h1, h2, -⟩, -⟩ := key x hx
    exact ⟨c, G, h1, h2⟩
  · obtain ⟨⟨-, -, -, -, h⟩, -⟩ := key x hx
    exact h
  · have hconv : ∀ z : E, Convex ℝ {y | ∀ x ∈ V, g x = z → y = x} :=
      fun z y hy y' hy' a b _ _ hab x hx hz => by
        rw [hy x hx hz, hy' x hx hz, ← add_smul, hab, one_smul]
    obtain ⟨ρ, hρ⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, E) (n := ⊤) hconv
      fun z => by
        by_cases hz : z ∈ g '' V
        · obtain ⟨x, hx, rfl⟩ := hz
          obtain ⟨-, U, σ, hU, hxU, hσ, h⟩ := key x hx
          exact ⟨U, hU.mem_nhds hxU, σ, hσ.contMDiffOn, fun w hw y hy hyw => by
            subst hyw
            exact h y hy hw⟩
        · exact ⟨(g '' V)ᶜ, hcl.isOpen_compl.mem_nhds hz, 0, contMDiffOn_const,
            fun w hw y hy hyw => (hw ⟨y, hy, hyw⟩).elim⟩
    exact ⟨ρ, ρ.contMDiff.contDiff, fun x hx => hρ (g x) x hx rfl⟩

end SymplecticKhovanov
