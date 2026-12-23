/-
Plane isotopies made of small Lipschitz displacements.
-/
import Canon.FoamCategories.Lasagna.MoveFoams
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Displacing a set of the plane by a small Lipschitz displacement

If the displacements of the points of a family differ by at most `K` times the distance of the
points, `K < 1`, the map sending each point to its displaced one extends to a homeomorphism of the
plane isotopic to the identity.

## Main results

* `FloerLinks.Picture.exists_planeIsotopy_of_lipschitz`: the identity plus a displacement.
* `FloerLinks.Picture.exists_displacement`, `exists_planeIsotopy_extension`: the extension.
-/

open Set FoamCat

open scoped NNReal

namespace FloerLinks.Picture

/-- The identity plus a Lipschitz displacement with constant below one ends an isotopy. -/
theorem exists_planeIsotopy_of_lipschitz {u : ℝ × ℝ → ℝ × ℝ} {K : ℝ≥0} (hu : LipschitzWith K u)
    (hK : K < 1) : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = x + u x := by
  set s : ℝ → ℝ := fun t => (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) with hs
  have hs01 : ∀ t, |s t| ≤ 1 := fun t =>
    abs_le.2 ⟨by linarith [(projIcc (0 : ℝ) 1 zero_le_one t).2.1],
      (projIcc (0 : ℝ) 1 zero_le_one t).2.2⟩
  have happ : ∀ t, ApproximatesLinearOn (fun x => x + s t • u x)
      ((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) univ K := fun t x _ y _ => by
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.refl_apply]
    rw [show x + s t • u x - (y + s t • u y) - (x - y) = s t • (u x - u y) by module, norm_smul,
      Real.norm_eq_abs]
    calc |s t| * ‖u x - u y‖ ≤ 1 * ‖u x - u y‖ :=
          mul_le_mul_of_nonneg_right (hs01 t) (norm_nonneg _)
      _ ≤ K * ‖x - y‖ := by
          rw [one_mul, ← dist_eq_norm, ← dist_eq_norm]
          exact hu.dist_le_mul x y
  have hc : Subsingleton (ℝ × ℝ) ∨
      K < ‖((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)).symm : (ℝ × ℝ) →L[ℝ] ℝ × ℝ)‖₊⁻¹ := by
    refine Or.inr (lt_of_lt_of_le hK ?_)
    simp
  refine ⟨⟨fun t => ApproximatesLinearOn.toHomeomorph _ (happ t) hc, ?_, fun x => ?_⟩, fun x => ?_⟩
  · show Continuous fun p : ℝ × (ℝ × ℝ) => p.2 + s p.1 • u p.2
    exact continuous_snd.add ((((continuous_subtype_val.comp continuous_projIcc)).comp
      continuous_fst).smul (hu.continuous.comp continuous_snd))
  · show x + s 0 • u x = x
    simp [hs]
  · show x + s 1 • u x = x + u x
    simp [hs]

/-- Displacements of a family of points that differ by at most `K` times the distance of the
points extend to the plane with that Lipschitz constant. -/
theorem exists_displacement {ι : Type*} (q f : ι → ℝ × ℝ) {K : ℝ≥0}
    (h : ∀ a b, ‖(f a - q a) - (f b - q b)‖ ≤ K * ‖q a - q b‖) :
    ∃ u : ℝ × ℝ → ℝ × ℝ, LipschitzWith K u ∧ ∀ a, u (q a) = f a - q a := by
  classical
  set g : ℝ × ℝ → ℝ × ℝ := fun x => if hx : ∃ a, q a = x then f hx.choose - q hx.choose else 0
  have hg : ∀ a, g (q a) = f a - q a := fun a => by
    have hx : ∃ b, q b = q a := ⟨a, rfl⟩
    simp only [g, dif_pos hx]
    have h1 := h hx.choose a
    have e := hx.choose_spec
    rw [e, sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at h1
    simpa only [e] using h1
  have hlip : LipschitzOnWith K g (range q) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [hg, hg, dist_eq_norm, dist_eq_norm]
    exact h a b
  have h1 : LipschitzOnWith K (fun x => (g x).1) (range q) := by
    simpa [one_mul, Function.comp_def] using LipschitzWith.prod_fst.comp_lipschitzOnWith hlip
  have h2 : LipschitzOnWith K (fun x => (g x).2) (range q) := by
    simpa [one_mul, Function.comp_def] using LipschitzWith.prod_snd.comp_lipschitzOnWith hlip
  obtain ⟨g₁, hl₁, he₁⟩ := h1.extend_real
  obtain ⟨g₂, hl₂, he₂⟩ := h2.extend_real
  have hl : LipschitzWith K fun x => (g₁ x, g₂ x) := by simpa using hl₁.prodMk hl₂
  refine ⟨_, hl, fun a => ?_⟩
  have e1 := he₁ (mem_range_self a)
  have e2 := he₂ (mem_range_self a)
  simp only [hg] at e1 e2
  rw [← e1, ← e2]

/-- Displacements of a family of points that differ by at most `K` times the distance of the
points, `K < 1`, are made by a homeomorphism of the plane isotopic to the identity. -/
theorem exists_planeIsotopy_extension {ι : Type*} (q f : ι → ℝ × ℝ) {K : ℝ≥0} (hK : K < 1)
    (h : ∀ a b, ‖(f a - q a) - (f b - q b)‖ ≤ K * ‖q a - q b‖) :
    ∃ ψ : PlaneIsotopy, ∀ a, ψ.toFun 1 (q a) = f a := by
  obtain ⟨u, hu, hua⟩ := exists_displacement q f h
  obtain ⟨ψ, hψ⟩ := exists_planeIsotopy_of_lipschitz hu hK
  exact ⟨ψ, fun a => by rw [hψ, hua, add_sub_cancel]⟩

end FloerLinks.Picture
