/-
The gluing of two punctured surfaces on the annulus.
-/
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Trisection.Diagram
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The gluing of two punctured surfaces

* `HandleCalculus.DiagramModels.connectedSpace_surface`: the surface of a diagram is connected.
* `HandleCalculus.DiagramModels.eq_on_annulus`: two open injective maps of punctured surfaces
  that cover a connected surface and meet only at corresponding points of the annuli agree on the
  whole annulus.
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.DiagramModels

/-- The surface of a trisection diagram is connected, as it is a Heegaard surface. -/
theorem connectedSpace_surface (T : Trisection.Diagram) : ConnectedSpace T.surface.carrier := by
  obtain ⟨j, H₁, H₂, hj, hr, hH⟩ := T.isTrisectionDiagram 0
  have h := hH.isHeegaardSplitting.isConnected_inter
  rw [← hr, ← image_univ] at h
  exact connectedSpace_iff_univ.2 ⟨image_nonempty.1 h.1, hj.isInducing.isPreconnected_image.1 h.2⟩

variable {X Y Z : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [TopologicalSpace Z] [T2Space Z] [ConnectedSpace Z]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Z]
  {e : ℂ → X} {e₀ : ℂ → Y} {f : X → Z} {f₀ : Y → Z}

/-- Two punctured surfaces that cover a connected surface and meet only at corresponding points
of the annuli are glued by the inverse on the whole annulus. -/
theorem eq_on_annulus (he : IsOpenEmbedding e) (he₀ : IsOpenEmbedding e₀)
    (hf : IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ f (e '' closedBall 0 (1 / 2))ᶜ)
    (hf₀ : IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ f₀ (e₀ '' closedBall 0 (1 / 2))ᶜ)
    (hcov : f '' (e '' closedBall 0 (1 / 2))ᶜ ∪ f₀ '' (e₀ '' closedBall 0 (1 / 2))ᶜ = univ)
    (hov : ∀ x ∉ e '' closedBall 0 (1 / 2), ∀ y ∉ e₀ '' closedBall 0 (1 / 2), f x = f₀ y →
      ∃ z : ℂ, 1 / 2 < ‖z‖ ∧ ‖z‖ < 2 ∧ e z = x ∧ e₀ z⁻¹ = y)
    {z : ℂ} (h1 : 1 / 2 < ‖z‖) (h2 : ‖z‖ < 2) : f (e z) = f₀ (e₀ z⁻¹) := by
  set U : Set X := (e '' closedBall 0 (1 / 2))ᶜ
  set V : Set Y := (e₀ '' closedBall 0 (1 / 2))ᶜ
  have hU : IsOpen U := ((isCompact_closedBall _ _).image he.continuous).isClosed.isOpen_compl
  have hV : IsOpen V := ((isCompact_closedBall _ _).image he₀.continuous).isClosed.isOpen_compl
  have hF : IsOpen (f '' U) := isOpen_iff_mem_nhds.2 fun _ ⟨x, hx, e'⟩ =>
    e' ▸ hf.isLocalHomeomorphOn.map_nhds_eq hx ▸ Filter.image_mem_map (hU.mem_nhds hx)
  have hF₀ : IsOpen (f₀ '' V) := isOpen_iff_mem_nhds.2 fun _ ⟨x, hx, e'⟩ =>
    e' ▸ hf₀.isLocalHomeomorphOn.map_nhds_eq hx ▸ Filter.image_mem_map (hV.mem_nhds hx)
  let A : Set ℂ := {w | 1 / 2 < ‖w‖ ∧ ‖w‖ < 2}
  have hAo : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have mU : ∀ w : ℂ, 1 / 2 < ‖w‖ → e w ∈ U ∧ e₀ w ∈ V := fun w hw =>
    ⟨fun m => (mem_closedBall_zero_iff.1 (he.injective.mem_set_image.1 m)).not_gt hw,
      fun m => (mem_closedBall_zero_iff.1 (he₀.injective.mem_set_image.1 m)).not_gt hw⟩
  have hinv : ∀ w ∈ A, w ≠ 0 ∧ 1 / 2 < ‖w⁻¹‖ := fun w hw => by
    refine ⟨norm_ne_zero_iff.1 (by linarith [hw.1]), ?_⟩
    rw [norm_inv, one_div]
    exact inv_strictAnti₀ (by linarith [hw.1]) hw.2
  have hfc : ContinuousOn f U := hf.isLocalHomeomorphOn.continuousOn
  have hf₀c : ContinuousOn f₀ V := hf₀.isLocalHomeomorphOn.continuousOn
  have hu : ContinuousOn (fun w => f (e w)) A :=
    hfc.comp he.continuous.continuousOn fun w hw => (mU w hw.1).1
  have hv : ContinuousOn (fun w => f₀ (e₀ w⁻¹)) A :=
    hf₀c.comp (he₀.continuous.comp_continuousOn
      (continuousOn_inv₀.mono fun w hw => (hinv w hw).1)) fun w hw => (mU _ (hinv w hw).2).2
  have hcA : IsPreconnected A := by
    have : A = (fun p : ℝ × ℂ => p.1 • p.2) '' (Ioo (1 / 2) 2 ×ˢ sphere 0 1) := by
      ext w
      constructor
      · intro hw
        have : 0 < ‖w‖ := lt_trans (by norm_num) hw.1
        exact ⟨(‖w‖, ‖w‖⁻¹ • w), ⟨hw, by simp [this.ne']⟩, by simp [this.ne']⟩
      · rintro ⟨⟨r, w'⟩, ⟨hr, hw⟩, rfl⟩
        have : 0 < r := lt_trans (by norm_num) hr.1
        simpa [A, norm_smul, mem_sphere_zero_iff_norm.1 hw, abs_of_pos this] using hr
    rw [this]
    exact (isPreconnected_Ioo.prod (isPreconnected_sphere
      (by rw [Complex.rank_real_complex]; norm_num) 0 1)).image _ (by fun_prop)
  obtain ⟨p, -, ⟨a, ha, hap⟩, ⟨b, hb, hbp⟩⟩ := isPreconnected_univ _ _ hF hF₀
    (fun p _ => hcov.ge (mem_univ p))
    ⟨_, mem_univ _, mem_image_of_mem f (mU 1 (by norm_num)).1⟩
    ⟨_, mem_univ _, mem_image_of_mem f₀ (mU 1 (by norm_num)).2⟩
  obtain ⟨w₀, g1, g2, rfl, rfl⟩ := hov a ha b hb (hap.trans hbp.symm)
  let K := A ∩ (fun w => f (e w)) ⁻¹' (f₀ '' V)
  let L := A ∩ (fun w => (f (e w), f₀ (e₀ w⁻¹))) ⁻¹' (diagonal Z)ᶜ
  have key : ∀ w ∈ A, (fun w => f (e w)) w ∈ f₀ '' V ↔ f (e w) = f₀ (e₀ w⁻¹) := fun w hw => by
    refine ⟨fun ⟨y, hy, hye⟩ => ?_, fun h => ⟨_, (mU _ (hinv w hw).2).2, h.symm⟩⟩
    obtain ⟨w', -, -, e1, rfl⟩ := hov _ (mU w hw.1).1 y hy hye.symm
    obtain rfl := he.injective e1
    exact hye.symm
  have hK : IsOpen K := hu.isOpen_inter_preimage hAo hF₀
  have hL : IsOpen L := (hu.prodMk hv).isOpen_inter_preimage hAo isClosed_diagonal.isOpen_compl
  by_contra hne
  obtain ⟨w, hw, ⟨-, hw1⟩, ⟨-, hw2⟩⟩ := hcA K L hK hL (fun w hw => by
      by_cases h : f (e w) = f₀ (e₀ w⁻¹)
      · exact Or.inl ⟨hw, (key w hw).2 h⟩
      · exact Or.inr ⟨hw, h⟩)
    ⟨w₀, ⟨g1, g2⟩, ⟨g1, g2⟩, (key _ ⟨g1, g2⟩).2 (hap.trans hbp.symm)⟩
    ⟨z, ⟨h1, h2⟩, ⟨h1, h2⟩, hne⟩
  exact hw2 ((key w hw).1 hw1)

end HandleCalculus.DiagramModels
