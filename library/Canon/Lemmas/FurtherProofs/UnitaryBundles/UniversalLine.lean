import Canon.Lemmas.FurtherProofs.BundleQuotient.Lines
import Canon.Lemmas.FurtherProofs.BundleQuotient.ThetaAtlas

/-!
# Lines of bundles in the universal family

A family of bundles on the affine line is a rational line in the parameters of the universal bundle.

## Main results

* `UnitaryBundles.exists_rational_line`
-/

noncomputable section

open Polynomial BundleQuotient ClassicalLanglands
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

namespace UnitaryBundles

/-- **A line of bundles is a rational line in the parameters of the universal bundle.** -/
theorem exists_rational_line {C : TwoChartCurve ℂ} {A : Type} [CommRing A] [HopfAlgebra ℂ A]
    {D : Setting C A} {l : Fin (D.r * D.e) → Fin D.r → ℂ} {B : Type} [CommRing B] [Algebra ℂ B]
    {T : TwoChartTorsor A C B} {v : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c}
    (hT : D.IsUniversal l T v) (F : TwoChartTorsor A C ℂ[X]) {s₀ : ℂ} {x₀ : B →ₐ[ℂ] ℂ}
    {T₀ : TwoChartTorsor A C ℂ} (h₀ : Nonempty (TwoChartTorsor.Hom (aeval s₀) F T₀))
    (hx₀ : Nonempty (TwoChartTorsor.Hom x₀ T T₀)) :
    ∃ (S : Set ℂ) (f : ℂ → B →ₐ[ℂ] ℂ), S.Finite ∧ s₀ ∉ S ∧
      (∀ b, ∃ p q : ℂ[X], ∀ z ∉ S, q.eval z ≠ 0 ∧ f z b = p.eval z / q.eval z) ∧
      ∀ z ∉ S, ∀ T' : TwoChartTorsor A C ℂ, Nonempty (TwoChartTorsor.Hom (aeval z) F T') →
        Nonempty (TwoChartTorsor.Hom (f z) T T') := by
  obtain ⟨hx₀⟩ := hx₀
  obtain ⟨q, F', φ, w, hw, hq⟩ := D.exists_isThetaFrame_away l F
  obtain ⟨f, ψ, -⟩ := (hT.existsUnique _ F' w hw).exists
  have hq₀ : q.eval s₀ ≠ 0 := hq s₀ T₀ _ h₀ (hT.isThetaFrame.map hx₀)
  have he (z : ℂ) : ∃ e : B →ₐ[ℂ] ℂ, q.eval z ≠ 0 → ∃ e' : Localization.Away q →ₐ[ℂ] ℂ,
      (∀ p, e' (algebraMap ℂ[X] _ p) = p.eval z) ∧ e = e'.comp f := by
    by_cases hz : q.eval z = 0
    · exact ⟨x₀, fun h ↦ (h hz).elim⟩
    let e' : Localization.Away q →ₐ[ℂ] ℂ :=
      IsLocalization.liftAlgHom (M := Submonoid.powers q) (f := aeval z) <| by
        rintro ⟨_, i, rfl⟩
        rw [map_pow]
        exact (isUnit_iff_ne_zero.2 hz).pow i
    exact ⟨e'.comp f, fun _ ↦ ⟨e', fun p ↦ by simp [e', IsLocalization.liftAlgHom_apply], rfl⟩⟩
  choose e he using he
  refine ⟨{z | q.IsRoot z}, e, finite_setOfPred_isRoot fun h ↦ hq₀ (by simp [h]), hq₀,
    fun b ↦ ?_, fun z hz T' ⟨h'⟩ ↦ ?_⟩
  · obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj q (f b)
    refine ⟨p, q ^ n, fun z hz ↦ ?_⟩
    obtain ⟨e', he', h⟩ := he z hz
    have hn : (q ^ n).eval z ≠ 0 := by
      rw [eval_pow]
      exact pow_ne_zero n hz
    refine ⟨hn, (eq_div_iff hn).2 ?_⟩
    rw [h, ← he', ← he', ← hp, map_mul, map_pow]
    rfl
  · obtain ⟨e', he', h⟩ := he z hz
    obtain ⟨h'', -⟩ := φ.existsUnique_factor (χ := e') (fun p ↦ (he' p).symm) h'
    exact h ▸ ⟨h''.comp ψ⟩

end UnitaryBundles

end
