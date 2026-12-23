/-
Fibres of a family of maps to the circle.
-/
import Canon.Lemmas.Manifold.LevelFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.TurnRate
import Mathlib.Topology.Separation.Connected

/-!
# Fibres of a family of maps to the circle

If `1` and `i` stay regular values of a family of maps of a closed three-manifold to the circle, the
fibres over `1` are homeomorphic.

## Main results

* `MonopoleKnot.Sides.nonempty_homeomorph_fibre`
-/

open Set Filter Function Topology
open scoped Manifold ContDiff Real
open Canon.Sutured (turnRate)
open Complex (exp I)

noncomputable section

namespace FurtherProofs.MonopoleKnot.Sides

open PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- On the circle the line through `1` and `i` meets only these points. -/
private theorem re_add_im_eq_one_iff {z : ℂ} (hz : ‖z‖ = 1) : z.re + z.im - 1 = 0 ↔ z = 1 ∨ z = I := by
  refine ⟨fun h => ?_, by rintro (rfl | rfl) <;> simp⟩
  have h2 : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
  rcases mul_eq_zero.1 (by nlinarith : z.re * z.im = 0) with h3 | h3
  · exact Or.inr (Complex.ext (by simpa using h3) (by simp; linarith))
  · exact Or.inl (Complex.ext (by simp; linarith) (by simpa using h3))

/-- **The fibres are homeomorphic.** -/
theorem nonempty_homeomorph_fibre [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
    {F : ℝ → N → ℂ} (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (uncurry F))
    (hn : ∀ t x, ‖F t x‖ = 1) (hr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, F t x = 1 ∨ F t x = I →
      ∃ v : EuclideanSpace ℝ (Fin 3), turnRate (fun _ => v) (F t) x ≠ 0) :
    Nonempty ({x | F 0 x = 1} ≃ₜ {x | F 1 x = 1}) := by
  have hFt : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (F t) := fun t =>
    hF.comp (contMDiff_const.prodMk contMDiff_id)
  let f : ℂ → ℝ := fun z => z.re + z.im - 1
  have hf : ContDiff ℝ ∞ f :=
    (Complex.reCLM.contDiff.add Complex.imCLM.contDiff).sub contDiff_const
  obtain ⟨ψ, hψ, h0, -, h1⟩ := Manifold.exists_diffeomorph_family_keeping_levels (I := 𝓡 3)
    (H := fun t x => f (F t x)) (hf.contMDiff.comp hF) (C := {0}) isClosed_singleton
    (fun _ _ _ _ => BoundarylessManifold.isInteriorPoint) fun t ht x hx h => by
      have hx' := (re_add_im_eq_one_iff (hn t x)).1 hx
      obtain ⟨v, hv⟩ := hr t ht x hx'
      have hd := (hFt t).mdifferentiableAt (x := x) (by simp)
      have h2 : (complexRate (fun _ => v) (F t) x).re +
          (complexRate (fun _ => v) (F t) x).im = 0 := by
        have h3 := (((Complex.reCLM + Complex.imCLM).hasFDerivAt (x := F t x)).sub_const 1
          |>.hasMFDerivAt.comp x hd.hasMFDerivAt).mfderiv
        exact (DFunLike.congr_fun (h3.symm.trans h) v :)
      rw [complexRate_eq hd (.of_forall (hn t))] at h2
      apply hv
      rcases hx' with h5 | h5 <;> rw [h5] at h2 <;> simpa using h2
  have key : ∀ x, f (F 0 x) = 0 → (F 1 (ψ 1 x) = 1 ↔ F 0 x = 1) := fun x hx => by
    have h2 : ∀ t ∈ Icc (0 : ℝ) 1, F t (ψ t x) ∈ ({1, I} : Set ℂ) := fun t ht =>
      (re_add_im_eq_one_iff (hn t _)).1 ((h1 t ht 0 rfl x).1.2 hx)
    have h3 : Continuous fun t => F t (ψ t x) := hF.continuous.comp
      (continuous_id.prodMk (hψ.continuous.comp (continuous_id.prodMk continuous_const)))
    have h4 : ((fun t => F t (ψ t x)) '' Icc 0 1).Subsingleton := not_nontrivial_iff.1 fun h =>
      (isPreconnected_Icc.image _ h3.continuousOn).infinite_of_nontrivial h
        ((toFinite {1, I}).subset (image_subset_iff.2 h2))
    have h5 := h4 ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    simp only [h0] at h5
    rw [h5]
  refine ⟨(ψ 1).toHomeomorph.subtype fun x =>
    ⟨fun h2 => (key x ?_).2 h2, fun h2 => (key x ?_).1 h2⟩⟩
  · exact (re_add_im_eq_one_iff (hn 0 x)).2 (Or.inl h2)
  · exact (h1 1 ⟨zero_le_one, le_rfl⟩ 0 rfl x).1.1 ((re_add_im_eq_one_iff (hn 1 _)).2 (Or.inl h2))

end FurtherProofs.MonopoleKnot.Sides
