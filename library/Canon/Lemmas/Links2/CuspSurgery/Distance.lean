/-
The distance of a deformed cusp, when the holonomy of the deformation is a group that acts without
fixed points.
-/
import Canon.Hyperbolic.Completion
import Canon.Lemmas.Hyperbolic.CuspDeformationPath
import Canon.Lemmas.Links2.CuspSurgery.Detour

/-!
# The distance of a deformed cusp

Let `S` be a complete structure whose group consists of horizontal translations, the model of a
cusp. The model deformation with parameter `w ≠ 0` has the developing map `cuspDev w`, the universal
covering of the complement of the vertical geodesic over `-1 / w`, with the translation by `2 π i /
w` as covering transformation.

## Main results

* `Hyperbolic.cuspDev_eq_cuspDev_iff`: the fibres of the developing map.
* `Hyperbolic.exists_lift_cuspDev`: the paths that avoid the geodesic lift.
* `Hyperbolic.DevelopingPair.hyperbolicEDist_cuspDeformation`: if the group contains the translation
  by `2 π i / w`, the distance of the deformed structure is that of the orbits of the developed
  points under the holonomy.
-/

open Set Matrix
open scoped ENNReal unitInterval

namespace Hyperbolic

/-- Two points have the same developed image exactly when they differ by a translation by a multiple
of `2 π i / w`. -/
theorem cuspDev_eq_cuspDev_iff {w : ℂ} (hw : w ≠ 0) {p q : UpperHalfSpace} :
    cuspDev w p = cuspDev w q ↔ ∃ n : ℤ, p = translation (n * (2 * Real.pi * Complex.I / w)) q := by
  constructor
  · intro h
    have ht : p.t = q.t := by
      have h1 := cuspDev_t_eq w p
      rw [h, cuspDev_t_eq w q] at h1
      exact (mul_left_cancel₀ (norm_ne_zero_iff.2 (mul_cuspDev_z_add_one_ne w q)) h1).symm
    have hr : ((√(1 + ‖w‖ ^ 2 * q.t ^ 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
    have hz : Complex.exp (w * p.z) = Complex.exp (w * q.z) := by
      have h1 := mul_cuspDev_z_add_one w p
      rw [h, mul_cuspDev_z_add_one w q, ht, div_left_inj' hr] at h1
      exact h1.symm
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hz
    refine ⟨n, UpperHalfSpace.ext ?_ ht⟩
    rw [translation_apply_z]
    field_simp
    linear_combination hn
  · rintro ⟨n, rfl⟩
    have hexp : Complex.exp (w * (translation (n * (2 * Real.pi * Complex.I / w)) q).z) =
        Complex.exp (w * q.z) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨n, ?_⟩
      rw [translation_apply_z]
      field_simp
    have hz : (cuspDev w (translation (n * (2 * Real.pi * Complex.I / w)) q)).z =
        (cuspDev w q).z := by
      refine mul_left_cancel₀ hw (add_right_cancel (b := 1) ?_)
      rw [mul_cuspDev_z_add_one, mul_cuspDev_z_add_one, hexp, translation_apply_t]
    exact UpperHalfSpace.ext hz (by rw [cuspDev_t_eq, cuspDev_t_eq, hz, translation_apply_t])

/-- The paths that avoid the vertical geodesic over `-1 / w` lift through the developing map. -/
theorem exists_lift_cuspDev {w : ℂ} (hw : w ≠ 0) {a b : UpperHalfSpace} (c : Path a b)
    (hc : ∀ t, (c t).z ≠ -1 / w) {p : UpperHalfSpace} (hp : cuspDev w p = a) :
    ∃ d : C(I, UpperHalfSpace), d 0 = p ∧ ∀ t, cuspDev w (d t) = c t := by
  have hcov := (isCoveringMapOn_domRestrict_cuspDev hw 0).isCoveringMap_restrictPreimage
  have hmem : ∀ t, c t ∈ {q : UpperHalfSpace | w * q.z + 1 ≠ 0 ∧ ‖w * q.z + 1‖ * 0 < q.t} :=
    fun t => ⟨fun h => hc t (by rw [eq_div_iff hw]; linear_combination h), by
      rw [mul_zero]; exact (c t).t_pos⟩
  obtain ⟨d, hd, hd0⟩ := hcov.exists_path_lifts ⟨fun t => ⟨c t, hmem t⟩, by fun_prop⟩
    ⟨⟨p, p.t_pos⟩, by
      have h := hmem 0
      rw [c.source, ← hp] at h
      exact h⟩ (Subtype.ext (c.source.trans hp.symm))
  refine ⟨⟨fun t => (d t).1.1, by fun_prop⟩, congrArg (fun x => x.1.1) hd0, fun t => ?_⟩
  exact congrArg Subtype.val (congrFun hd t)

namespace DevelopingPair

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
  (hΓ : ∀ γ ∈ S.Γ, ∃ c : ℂ, ∀ p : UpperHalfSpace, γ p = UpperHalfSpace.mk (p.z + c) p.t p.t_pos)

/-- If the group of the cusp contains the translation by `2 π i / w`, the distance of two points for
the deformed structure with the parameter `w` is the distance of the orbits of the developed points
under the holonomy group. -/
theorem hyperbolicEDist_cuspDeformation {w : ℂ} (hw : w ≠ 0)
    (h2π : translation (2 * Real.pi * Complex.I / w) ∈ S.Γ) (p q : UpperHalfSpace) :
    (cuspDeformation hΓ w).hyperbolicEDist (S.proj p) (S.proj q) =
      ⨅ γ : S.Γ, edist (cuspDev w p) ((cuspDeformation hΓ w).hol γ (cuspDev w q)) := by
  refine le_antisymm (le_iInf fun γ => ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_)
    (le_iInf fun a => le_iInf fun h0 => le_iInf fun h1 => ?_)
  · -- a path of the complement of the geodesic, lifted to `H³`
    have hq : (cuspDeformation hΓ w).hol γ (cuspDev w q) =
        cuspDev w ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) q) := (cuspDev_apply hΓ w γ q).symm
    rw [hq]
    obtain ⟨c, hc, hcv⟩ := exists_path_forall_z_ne_eVariationOn_lt (-1 / w) (cuspDev_z_ne hw p)
      (cuspDev_z_ne hw ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) q)) (NNReal.coe_pos.2 hε)
    obtain ⟨d, hd0, hd⟩ := exists_lift_cuspDev hw c hc rfl
    obtain ⟨n, hn⟩ := (cuspDev_eq_cuspDev_iff hw).1 ((hd 1).trans c.target)
    have h1 : S.proj (d 1) = S.proj q := by
      rw [hn]
      have h2 := S.Γ.zpow_mem h2π n
      rw [translation_zpow] at h2
      exact (S.proj_apply_of_mem h2 _).trans (S.proj_apply_of_mem γ.2 q)
    refine (iInf_le_of_le d (iInf_le_of_le (congrArg S.proj hd0) (iInf_le_of_le h1 ?_))).trans
      (hcv.le.trans (by rw [ENNReal.ofReal_coe_nnreal]))
    exact (eVariationOn.congr fun t _ => hd t).le
  · -- the end points of a path of `H³` over the two points
    obtain ⟨γ₀, hγ₀, hp⟩ := S.proj_eq_iff_exists_mem.1 h0.symm
    obtain ⟨γ₁, hγ₁, hq⟩ := S.proj_eq_iff_exists_mem.1 h1.symm
    refine (iInf_le _ ((⟨γ₀, hγ₀⟩ : S.Γ)⁻¹ * ⟨γ₁, hγ₁⟩)).trans (le_trans (le_of_eq ?_)
      (eVariationOn.edist_le _ (mem_univ (0 : I)) (mem_univ (1 : I))))
    have h2 : (cuspDeformation hΓ w).dev (a 0) =
        (cuspDeformation hΓ w).hol ⟨γ₀, hγ₀⟩ (cuspDev w p) := hp ▸ cuspDev_apply hΓ w ⟨γ₀, hγ₀⟩ p
    have h3 : (cuspDeformation hΓ w).dev (a 1) =
        (cuspDeformation hΓ w).hol ⟨γ₁, hγ₁⟩ (cuspDev w q) := hq ▸ cuspDev_apply hΓ w ⟨γ₁, hγ₁⟩ q
    rw [h2, h3, map_mul, map_inv,
      ← ((cuspDeformation hΓ w).hol ⟨γ₀, hγ₀⟩).isometry.edist_eq (cuspDev w p)]
    exact congrArg (edist _) (IsometryEquiv.apply_symm_apply _ _)

end DevelopingPair

end Hyperbolic
