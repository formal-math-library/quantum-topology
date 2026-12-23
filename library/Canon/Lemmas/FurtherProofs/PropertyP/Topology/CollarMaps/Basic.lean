/-
Maps to the circle on the complement of a fibre, changed in a collar of the fibre.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Laws
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The projection of a collar

* `FurtherProofs.PropertyP.IsCollar.mono`: a smaller collar.
* `FurtherProofs.PropertyP.IsCollar.arg_apply`: the angle at a point of the collar.
* `FurtherProofs.PropertyP.IsCollar.exists_projection`: the projection of a collar to the surface.
* `FurtherProofs.PropertyP.IsCollar.nonempty_homeomorph`: the fibre is the surface of its collar.
-/

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear

noncomputable section

open Set Filter Function Topology Complex
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {E Φ : N → ℂ} {J : S × ℝ → N} {ρ ρ' : ℝ} {η : S → ℝ}

namespace IsCollar

/-- A smaller collar. -/
theorem mono (hJ : IsCollar E J ρ) (h0 : 0 < ρ') (h : ρ' ≤ ρ) : IsCollar E J ρ' := by
  have h1 : Ioo (-ρ') ρ' ⊆ Ioo (-ρ) ρ := Ioo_subset_Ioo (neg_le_neg h) h
  exact ⟨h0, hJ.contMDiff, hJ.injOn.mono (prod_mono_right h1),
    fun s t ht => hJ.isLocalDiffeomorphAt s t (h1 ht), fun s t ht => hJ.apply_eq s t (h1 ht),
    fun x hx => hJ.exists_eq x (hx.trans_le h)⟩

/-- The angle at a point of the collar. -/
theorem arg_apply (hJ : IsCollar E J ρ) (hρ : ρ ≤ Real.pi) (s : S) {t : ℝ} (ht : t ∈ Ioo (-ρ) ρ) :
    arg (E (J (s, t))) = t := by
  rw [hJ.apply_eq s t ht, arg_exp_mul_I, toIocMod_eq_self Real.two_pi_pos]
  exact ⟨(neg_le_neg hρ).trans_lt ht.1, by linarith [ht.2]⟩

/-- **The projection of a collar to the surface.** -/
theorem exists_projection [Nonempty S] (hJ : IsCollar E J ρ) (hρ : ρ ≤ Real.pi) :
    ∃ r : N → S, (∀ s, ∀ t ∈ Ioo (-ρ) ρ, r (J (s, t)) = s) ∧ ∀ x, |arg (E x)| < ρ →
      J (r x, arg (E x)) = x ∧ ContMDiffAt (𝓡 3) (𝓡 2) ∞ r x := by
  classical
  let r : N → S := fun x =>
    if h : |arg (E x)| < ρ then (hJ.exists_eq x h).choose else Classical.arbitrary S
  have h1 : ∀ x, |arg (E x)| < ρ → J (r x, arg (E x)) = x := fun x hx => by
    simp only [r, dif_pos hx]
    exact (hJ.exists_eq x hx).choose_spec
  have h2 : ∀ s, ∀ t ∈ Ioo (-ρ) ρ, r (J (s, t)) = s := fun s t ht => by
    have h3 := hJ.arg_apply hρ s ht
    have h4 := h1 (J (s, t)) (by rw [h3]; exact abs_lt.2 ht)
    rw [h3] at h4
    exact congrArg Prod.fst (hJ.injOn ⟨mem_univ _, ht⟩ ⟨mem_univ _, ht⟩ h4)
  refine ⟨r, h2, fun x hx => ⟨h1 x hx, ?_⟩⟩
  have ht : arg (E x) ∈ Ioo (-ρ) ρ := abs_lt.1 hx
  obtain ⟨Ψ, hΨ, hJΨ⟩ := hJ.isLocalDiffeomorphAt (r x) _ ht
  have hx' : Ψ (r x, arg (E x)) = x := (hJΨ hΨ).symm.trans (h1 x hx)
  have hxt : x ∈ Ψ.target := hx' ▸ Ψ.map_source hΨ
  have hs : ContMDiffAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ Ψ.symm x :=
    Ψ.symm.contMDiffOn.contMDiffAt (Ψ.open_target.mem_nhds hxt)
  refine (contMDiffAt_fst.comp x hs).congr_of_eventuallyEq ?_
  have h5 : Ψ.symm x = (r x, arg (E x)) := (congrArg Ψ.symm hx'.symm).trans (Ψ.left_inv hΨ)
  have h6 : ∀ᶠ y in 𝓝 x, (Ψ.symm y).2 ∈ Ioo (-ρ) ρ := by
    refine (continuous_snd.continuousAt.comp hs.continuousAt).eventually_mem
      (isOpen_Ioo.mem_nhds ?_)
    show (Ψ.symm x).2 ∈ _
    rwa [h5]
  filter_upwards [Ψ.open_target.mem_nhds hxt, h6] with y hy hyt
  have h7 : J (Ψ.symm y) = y := (hJΨ (Ψ.map_target hy)).trans (Ψ.right_inv hy)
  calc r y = r (J ((Ψ.symm y).1, (Ψ.symm y).2)) := by rw [Prod.mk.eta, h7]
    _ = _ := h2 _ _ hyt

/-- The fibre is the surface of its collar. -/
theorem nonempty_homeomorph [T2Space N] [CompactSpace S] (hJ : IsCollar E J ρ) :
    Nonempty (S ≃ₜ {x | E x = 1}) := by
  have h0 : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨neg_lt_zero.2 hJ.pos, hJ.pos⟩
  have hemb : IsClosedEmbedding fun s => J (s, 0) :=
    (hJ.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)).isClosedEmbedding
      fun s s' h => congrArg Prod.fst (hJ.injOn ⟨mem_univ _, h0⟩ ⟨mem_univ _, h0⟩ h)
  refine ⟨hemb.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (Set.ext fun x => ⟨?_, fun hx => ?_⟩))⟩
  · rintro ⟨s, rfl⟩
    simp [hJ.apply_eq s 0 h0]
  · have h1 : arg (E x) = 0 := by rw [show E x = 1 from hx, arg_one]
    obtain ⟨s, hs⟩ := hJ.exists_eq x (by rw [h1, abs_zero]; exact hJ.pos)
    exact ⟨s, by rwa [h1] at hs⟩

end IsCollar

end FurtherProofs.PropertyP

end
