/-
The Heegaard diagrams of the boundary of the model given by the curves of a handle slide.
-/
import Canon.Lemmas.HandleCalculus.DiagramModels.Flip
import Canon.Lemmas.HandleCalculus.DiagramModels.SlideEscape

/-!
# Two colours of a handle slide form a Heegaard diagram

After the flip of the surface every curve of a slide is the double of an arc with both ends on the
rim, so it bounds a disc in either half of the boundary of the four-dimensional model, and the
curves of one colour do not separate the surface.

## Main results

* `HandleCalculus.DiagramModels.exists_isHeegaardDiagram_slide`: two consecutive colours form a
  Heegaard diagram of the boundary of the model of genus two.
-/

open Set Metric Topology Function
open Surface.StandardModel
open HandleCalculus.Model (half)
open scoped ComplexConjugate

noncomputable section

namespace HandleCalculus.DiagramModels

open Surface (standard)

variable {γ : Fin 3 → Fin 2 → Circle → standard 2}

/-- Every curve is continuous, simple, on the upper sheet and symmetric in `y`. -/
theorem slide_curve_symm (hγ : γ = slideCurve ∨ γ = slidCurve) (c : Fin 3) (i : Fin 2) :
    Continuous (γ c i) ∧ Injective (γ c i) ∧
      (∀ u, 0 < (γ c i u : EuclideanSpace ℝ (Fin 3)) 2) ∧
      (∀ u, (γ c i u⁻¹ : EuclideanSpace ℝ (Fin 3)) 0 = (γ c i u : EuclideanSpace ℝ (Fin 3)) 0 ∧
        (γ c i u⁻¹ : EuclideanSpace ℝ (Fin 3)) 1 = -(γ c i u : EuclideanSpace ℝ (Fin 3)) 1) ∧
      ∀ u, 0 ≤ (γ c i u : EuclideanSpace ℝ (Fin 3)) 1 ↔ 0 ≤ (u : ℂ).im := by
  obtain ⟨k, r, hr, e⟩ := exists_slide_circle hγ c i
  have hr0 : 0 < r := by rcases hr with h | ⟨-, rfl⟩ <;> [linarith [h.1]; norm_num]
  have hv := fun u : Circle => profile_pos_of_mem_discWithHoles (circle_mem_discWithHoles hr u)
  have hval : ∀ u, ((γ c i u : standard 2) : EuclideanSpace ℝ (Fin 3)) =
      sheet 2 1 (pantsPoint (((k : ℕ) : ℂ) + (r : ℂ) * u)) := fun u => by
    rw [e, pantsSheet_val (hv u).le]
  refine ⟨?_, fun u u' h => ?_, fun u => ?_, fun u => ?_, fun u => ?_⟩
  · refine IsInducing.subtypeVal.continuous_iff.2 ?_
    rw [show Subtype.val ∘ γ c i = _ from funext hval]
    exact (continuous_sheet 2 1).comp (continuous_pantsPoint.comp (by fun_prop))
  · rw [e] at h
    have h' := injOn_pantsSheet (circle_mem_discWithHoles hr u) (circle_mem_discWithHoles hr u') h
    exact Circle.ext (mul_left_cancel₀ (by exact_mod_cast hr0.ne') (add_left_cancel h'))
  · simpa [hval u, sheet] using hv u
  · have hconj : (((k : ℕ) : ℂ) + (r : ℂ) * ((u⁻¹ : Circle) : ℂ)) =
        conj (((k : ℕ) : ℂ) + (r : ℂ) * u) := by
      rw [Circle.coe_inv_eq_conj, map_add, map_mul, Complex.conj_natCast, Complex.conj_ofReal]
    rw [hval, hval, hconj, pantsPoint_conj]
    simp [sheet]
  · have : (((k : ℕ) : ℂ) + (r : ℂ) * u).im = r * (u : ℂ).im := by simp
    simpa [hval u, sheet, pantsPoint_im_nonneg_iff, this] using mul_nonneg_iff_of_pos_left hr0

/-- **Two consecutive colours of a slide form a Heegaard diagram** of the boundary of the model of
genus two, on the image of the standard surface. -/
theorem exists_isHeegaardDiagram_slide (γ : Fin 3 → Fin 2 → Circle → standard 2)
    (hγ : γ = slideCurve ∨ γ = slidCurve) (c : Fin 3) :
    ∃ (j : standard 2 → frontier (Trisection.model 2))
      (H₁ H₂ : Set (frontier (Trisection.model 2))),
      IsEmbedding j ∧ range j = H₁ ∩ H₂ ∧
        Manifold3.IsHeegaardDiagram 2 H₁ H₂ (fun i => j ∘ γ c i) (fun i => j ∘ γ (c + 1) i) := by
  obtain ⟨h, hh⟩ := exists_hexFlip
  have hh : IsHexFlip h := hh
  let j : standard 2 → frontier (Trisection.model 2) := toModel 2 ∘ flipHomeomorph hh
  have hj : IsEmbedding j := (isEmbedding_toModel 2).comp (flipHomeomorph hh).isEmbedding
  have hrange : range j = half 2 1 ∩ half 2 (-1) := by
    rw [← range_toModel]
    exact (flipHomeomorph hh).surjective.range_comp _
  have hemb : ∀ c i, IsEmbedding (j ∘ γ c i) := fun c i => by
    obtain ⟨h1, h2, -⟩ := slide_curve_symm hγ c i
    exact hj.comp (h1.isClosedEmbedding h2).isEmbedding
  have hdisc : ∀ c i (s : ℝ), s ^ 2 = 1 → ∃ F : closedBall (0 : ℂ) 1 →
      frontier (Trisection.model 2), IsEmbedding F ∧ range F ⊆ half 2 s ∧
      (∀ z : closedBall (0 : ℂ) 1, F z ∈ half 2 (-s) ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = j (γ c i u) :=
    fun c i s hs => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := slide_curve_symm hγ c i
      exact exists_disc_of_symm hh h1 h2 h3 h4 h5 hs
  have hdisj : ∀ c, Pairwise fun i i' => Disjoint (range (j ∘ γ c i)) (range (j ∘ γ c i')) :=
    fun c i i' hne => by
      show Disjoint _ _
      rw [range_comp, range_comp]
      exact disjoint_image_of_injective hj.injective (disjoint_slide hγ (Or.inr hne))
  have hconn : ∀ c, IsConnected ((half 2 1 ∩ half 2 (-1)) \ ⋃ i, range (j ∘ γ c i)) := fun c => by
    have : (half 2 1 ∩ half 2 (-1)) \ ⋃ i, range (j ∘ γ c i) =
        j '' (⋃ i, range (γ c i))ᶜ := by
      rw [image_compl_eq_range_sdiff_image hj.injective, image_iUnion, hrange]
      simp only [range_comp]
    rw [this]
    exact ((isPathConnected_compl_slide hγ c).image hj.continuous).isConnected
  refine ⟨j, half 2 1, half 2 (-1), hj, hrange,
    { isHeegaardSplitting := (Model.isHeegaardSplitting_halves 2).1
      lower_isEmbedding := hemb c
      upper_isEmbedding := hemb (c + 1)
      lower_subset := fun i => hrange ▸ range_comp_subset_range _ _
      upper_subset := fun i => hrange ▸ range_comp_subset_range _ _
      lower_disjoint := hdisj c
      upper_disjoint := hdisj (c + 1)
      lower_bounds := fun i => hdisc c i 1 (one_pow 2)
      upper_bounds := fun i => by
        obtain ⟨F, h1, h2, h3, h4⟩ := hdisc (c + 1) i (-1) (by norm_num)
        exact ⟨F, h1, h2, fun z => by simpa using h3 z, h4⟩
      lower_connected := hconn c
      upper_connected := hconn (c + 1) }⟩

end HandleCalculus.DiagramModels

end
