/-
Isotopies of the cube along the direction of view.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.RegularLevels
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.SupportedFamilyFibre
import Canon.Lemmas.Manifold.SupportedTranslation

/-!
# Moving a point to the plane of the diagram

The points near a point of the cube are translated along the direction of view, so that it comes to
lie in the plane of the diagram, by an isotopy that keeps this direction everywhere.

## Main results

* `Kirby.exists_isSupportedFamily_depth`
-/

open Set Manifold Filter TangleB
open scoped ContDiff Topology

noncomputable section

namespace Kirby

/-- **Moving a point to the plane of the diagram** by an isotopy of the cube that keeps the
direction of view, along which it is a translation near the point. -/
theorem exists_isSupportedFamily_depth {q₀ : ℝ × ℝ × ℝ} (h : q₀ ∈ openBox 1 1) :
    ∃ Ψ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, IsSupportedFamily (openBox 1 1) Ψ ∧
      (∀ q, ∃ r : ℝ, 0 < r ∧ fderiv ℝ (Ψ 1) q (0, 1, 0) = (0, r, 0)) ∧
        ∀ᶠ q in 𝓝 q₀, Ψ 1 q = q - (0, q₀.2.1, 0) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨Φ, hΦ, hΦ0⟩ := exists_isSupportedFamily_translation (isOpen_Ioo (a := (-1 : ℝ)) (b := 1))
    isPreconnected_Ioo ⟨h3, h4⟩ (show (0 : ℝ) ∈ Ioo (-1) 1 by simp)
  obtain ⟨β, hβ, -, hβ1, C, hC, hCV, hβ0⟩ := exists_contDiff_eq_one_near
    (isCompact_singleton (x := (q₀.1, q₀.2.2)))
    ((isOpen_Ioo (a := (0 : ℝ)) (b := 1)).prod (isOpen_Ioo (a := (0 : ℝ)) (b := 1)))
    (singleton_subset_iff.2 ⟨⟨h1, h2⟩, h5, h6⟩)
  rw [nhdsSet_singleton] at hβ1
  let e : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).symm.trans
    (((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).prodCongr (.refl ℝ ℝ)).trans (.prodAssoc ℝ ℝ ℝ ℝ))
  have hΨ := isSupportedFamily_conj e (hΦ.fibre_fst hβ hC hCV hβ0)
  set Ψ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun t q =>
    e (Φ (t * β (e.symm q).2) (e.symm q).1, (e.symm q).2) with hΨe
  have hΨ1 (q : ℝ × ℝ × ℝ) : Ψ 1 q = (q.1, Φ (β (q.1, q.2.2)) q.2.1, q.2.2) := by
    simp only [hΨe, one_mul]
    rfl
  refine ⟨Ψ, hΨ.mono ?_, fun q => ⟨(fderiv ℝ (Φ (β (q.1, q.2.2))) q.2.1).det,
    hΦ.det_fderiv_pos _ _, ?_⟩, ?_⟩
  · rintro _ ⟨p, ⟨hp1, hp2, hp3⟩, rfl⟩
    exact ⟨hp2.1, hp2.2, hp1.1, hp1.2, hp3.1, hp3.2⟩
  · have h7 : HasDerivAt (fun y : ℝ => (q.1, y, q.2.2)) ((0, 1, 0) : ℝ × ℝ × ℝ) q.2.1 :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
    have h8 : HasFDerivAt (Ψ 1) (fderiv ℝ (Ψ 1) q) (q.1, q.2.1, q.2.2) :=
      ((hΨ.contDiff 1).differentiable (by simp) q).hasFDerivAt
    have h9 : HasDerivAt (Φ (β (q.1, q.2.2))) (fderiv ℝ (Φ (β (q.1, q.2.2))) q.2.1).det q.2.1 := by
      rw [ContinuousLinearMap.det, LinearMap.det_ring]
      exact ((hΦ.contDiff _).differentiable (by simp) q.2.1).hasFDerivAt.hasDerivAt
    refine (h8.comp_hasDerivAt q.2.1 h7).unique ?_
    exact ((hasDerivAt_const _ q.1).prodMk (h9.prodMk
      (hasDerivAt_const _ q.2.2))).congr_of_eventuallyEq (.of_forall fun y => hΨ1 _)
  · have h7 : Tendsto (fun q : ℝ × ℝ × ℝ => (q.1, q.2.2)) (𝓝 q₀) (𝓝 (q₀.1, q₀.2.2)) :=
      (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => (q.1, q.2.2)).tendsto q₀
    have h8 : Tendsto (fun q : ℝ × ℝ × ℝ => q.2.1) (𝓝 q₀) (𝓝 q₀.2.1) :=
      (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => q.2.1).tendsto q₀
    filter_upwards [h7.eventually hβ1, h8.eventually hΦ0] with q hq hq'
    rw [hΨ1, hq, hq']
    ext <;> simp [sub_eq_add_neg]

end Kirby

end
