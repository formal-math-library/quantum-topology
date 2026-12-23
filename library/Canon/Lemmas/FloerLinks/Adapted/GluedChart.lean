/-
Charts of the plane glued along the boundary of a convex disc.
-/
import Canon.FoamCategories.Lasagna.MoveFoams
import Canon.Lemmas.Topology.AlexanderStar
import Mathlib.Analysis.Convex.Topology

/-!
# Glued charts

Two homeomorphisms of the plane that agree on the frontier of a compact convex disc and take it
onto the same set are glued to one that is the first off the disc and the second in it.  By the
Alexander trick the glued homeomorphism is the end of an isotopy when the first one is.

## Main results

* `FloerLinks.Adapted.exists_gluedChart`: the glued homeomorphism and its isotopy.
-/

open Set FoamCat

noncomputable section

namespace FloerLinks.Adapted

/-- Isotopies of the plane compose. -/
theorem exists_planeIsotopy_trans {h g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hh : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = h x)
    (hg : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = g x) :
    ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = h.trans g x := by
  obtain ⟨ψ, hψ⟩ := hh
  obtain ⟨φ, hφ⟩ := hg
  refine ⟨⟨fun t => (ψ.toFun t).trans (φ.toFun t),
    φ.2.1.comp (continuous_fst.prodMk ψ.2.1), fun x => ?_⟩, fun x => ?_⟩
  · show φ.toFun 0 (ψ.toFun 0 x) = x
    rw [show ψ.toFun 0 x = x from ψ.2.2 x]
    exact φ.2.2 x
  · show φ.toFun 1 (ψ.toFun 1 x) = g (h x)
    rw [hψ, hφ]

/-- **Glued charts.**  A chart that ends an isotopy may be changed in a compact convex disc by any
homeomorphism that agrees with it on the frontier and takes the disc onto the same set. -/
theorem exists_gluedChart {U : Set (ℝ × ℝ)} (hU : IsCompact U) (hconv : Convex ℝ U)
    (hint : (interior U).Nonempty) {H g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hH : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = H x) (heq : EqOn g H (frontier U))
    (himg : g '' U = H '' U) :
    ∃ h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), (∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = h x) ∧
      EqOn h g U ∧ EqOn h H (interior U)ᶜ ∧ h '' U = H '' U := by
  classical
  have hg : ∀ x, (H.symm (g x) ∈ U ↔ x ∈ U) ∧ (g.symm (H x) ∈ U ↔ x ∈ U) := fun x => by
    constructor
    · rw [← H.injective.mem_set_image, H.apply_symm_apply, ← himg, g.injective.mem_set_image]
    · rw [← g.injective.mem_set_image, g.apply_symm_apply, himg, H.injective.mem_set_image]
  have hfix : ∀ x, x ∈ frontier U → H.symm (g x) = x ∧ g.symm (H x) = x := fun x hx => by
    rw [H.symm_apply_eq, g.symm_apply_eq]
    exact ⟨heq hx, (heq hx).symm⟩
  let e₁ : ℝ × ℝ → ℝ × ℝ := U.piecewise (fun x => H.symm (g x)) id
  let e₂ : ℝ × ℝ → ℝ × ℝ := U.piecewise (fun x => g.symm (H x)) id
  have hc₁ : Continuous e₁ := continuous_piecewise (fun x hx => (hfix x hx).1)
    (H.symm.continuous.comp g.continuous).continuousOn continuousOn_id
  have hc₂ : Continuous e₂ := continuous_piecewise (fun x hx => (hfix x hx).2)
    (g.symm.continuous.comp H.continuous).continuousOn continuousOn_id
  let k : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := e₁
      invFun := e₂
      left_inv := fun x => by
        by_cases hx : x ∈ U
        · simp [e₁, e₂, piecewise_eq_of_mem _ _ _ hx, piecewise_eq_of_mem _ _ _ ((hg x).1.2 hx)]
        · simp [e₁, e₂, piecewise_eq_of_notMem _ _ _ hx]
      right_inv := fun x => by
        by_cases hx : x ∈ U
        · simp [e₁, e₂, piecewise_eq_of_mem _ _ _ hx, piecewise_eq_of_mem _ _ _ ((hg x).2.2 hx)]
        · simp [e₁, e₂, piecewise_eq_of_notMem _ _ _ hx]
      continuous_toFun := hc₁
      continuous_invFun := hc₂ }
  have hk : ∀ z, z ∉ interior U → k z = z := fun z hz => by
    show e₁ z = z
    by_cases hzU : z ∈ U
    · rw [show e₁ z = H.symm (g z) from piecewise_eq_of_mem _ _ _ hzU]
      exact (hfix z (hU.isClosed.frontier_eq ▸ ⟨hzU, hz⟩)).1
    · exact piecewise_eq_of_notMem _ _ _ hzU
  obtain ⟨c, hc⟩ := hint
  obtain ⟨F, hF0, hF1, hF, -⟩ := Homeomorph.exists_isotopy_of_starConvex
    (hconv.interior.starConvex hc) (hU.isBounded.subset interior_subset) k hk
  have hcont : Continuous fun p : ℝ × (ℝ × ℝ) =>
      F (projIcc 0 1 zero_le_one p.1, p.2) :=
    F.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd)
  have hkiso : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = k x :=
    ⟨⟨fun t => (hF (projIcc 0 1 zero_le_one t)).homeomorph, hcont, fun x => by
      show F (projIcc (0 : ℝ) 1 zero_le_one 0, x) = x
      rw [projIcc_left]
      exact hF0 x⟩, fun x => by
      show F (projIcc (0 : ℝ) 1 zero_le_one 1, x) = k x
      rw [projIcc_right]
      exact hF1 x⟩
  have hon : EqOn (k.trans H) g U := fun x hx => by
    show H (e₁ x) = g x
    rw [show e₁ x = H.symm (g x) from piecewise_eq_of_mem _ _ _ hx, H.apply_symm_apply]
  refine ⟨k.trans H, exists_planeIsotopy_trans hkiso hH, hon, fun x hx => ?_, ?_⟩
  · show H (k x) = H x
    rw [hk x hx]
  · rw [hon.image_eq, himg]

end FloerLinks.Adapted

end
