import Canon.Lemmas.LanglandsSatake.Exact.ProductDimension
import Canon.Lemmas.FurtherProofs.BundleQuotient.Lines
import Canon.Lemmas.FurtherProofs.BundleQuotient.SmoothDomain
import Canon.Lemmas.FurtherProofs.BundleQuotient.ThetaAtlas

/-!
# The charts of the moduli space are irreducible

A line of bundles with an invertible determinant is a rational line in the parameters of the
universal bundle, up to the action of the invertible matrices in blocks. So if any two bundles are
members of a family over the line the parameters are a domain.

## Main results

* `BundleQuotient.Setting.IsUniversal.exists_line`: lines of bundles are rational lines.
* `BundleQuotient.Setting.IsUniversal.isDomain`: the parameters are a domain.
-/

noncomputable section

open Polynomial TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG (TwoChartTorsor)

universe u

namespace BundleQuotient.Setting

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {D : Setting C H} {l : Fin (D.r * D.e) → Fin D.r → k} {B : Type u} [CommRing B] [Algebra k B]
  {U : TwoChartTorsor H C B} {v : Fin D.a → U.P₀.rows D.c × U.P₁.rows D.c}

/-- A line of bundles maps to the universal family on an open part that contains all members with
an invertible determinant. -/
theorem IsUniversal.exists_hom_line (hU : D.IsUniversal l U v) (F : TwoChartTorsor H C k[X]) :
    ∃ (q : k[X]) (f : B →ₐ[k] Localization.Away q), ∀ (s : k) (x : B →ₐ[k] k)
      (T : TwoChartTorsor H C k), Nonempty (TwoChartTorsor.Hom (aeval s) F T) →
        Nonempty (TwoChartTorsor.Hom x U T) → q.eval s ≠ 0 ∧ ∀ e : Localization.Away q →ₐ[k] k,
          e (algebraMap k[X] _ X) = s → Nonempty (TwoChartTorsor.Hom (e.comp f) U T) := by
  obtain ⟨q, F', h, w, hw, hq⟩ := D.exists_isThetaFrame_away l F
  obtain ⟨f, ψ, -⟩ := (hU.existsUnique _ F' w hw).exists
  refine ⟨q, f, fun s x T ⟨hs⟩ ⟨hx⟩ ↦ ⟨hq s T _ ⟨hs⟩ (hU.isThetaFrame.map hx), fun e he ↦ ?_⟩⟩
  have h1 : e.comp (IsScalarTower.toAlgHom k k[X] (Localization.Away q)) = aeval s :=
    Polynomial.algHom_ext (by simpa using he)
  obtain ⟨h', -⟩ := h.existsUnique_factor (χ := e) (fun r ↦ (DFunLike.congr_fun h1 r).symm) hs
  exact ⟨h'.comp ψ⟩

variable {L : Type u} [CommRing L] [HopfAlgebra k L] {g : Fin D.a → Fin D.a → L}
  {P : RightComodule k L B} {hP : P.IsAlgebraCoaction}

/-- **A line of bundles is a rational line in the chart**, up to the action of the group. -/
theorem IsUniversal.exists_line (hU : D.IsUniversal l U v) (hg : IsBlockLinear k D.frameBlock g)
    (hv : D.IsFrameAction U v g hP) (F : TwoChartTorsor H C k[X]) :
    ∃ (q : k[X]) (f : B →ₐ[k] Localization.Away q), ∀ (s : k) (x : B →ₐ[k] k)
      (T : TwoChartTorsor H C k), Nonempty (TwoChartTorsor.Hom (aeval s) F T) →
        Nonempty (TwoChartTorsor.Hom x U T) → q.eval s ≠ 0 ∧ ∀ e : Localization.Away q →ₐ[k] k,
          e (algebraMap k[X] _ X) = s → ∃ γ : L →ₐ[k] k, e.comp f = hP.translate x γ := by
  obtain ⟨q, f, h⟩ := hU.exists_hom_line F
  refine ⟨q, f, fun s x T hs ⟨hx⟩ ↦ ⟨(h s x T hs ⟨hx⟩).1, fun e he ↦ ?_⟩⟩
  obtain ⟨h'⟩ := (h s x T hs ⟨hx⟩).2 e he
  exact hU.exists_eq_translate hg hv hx h'

/-- **The charts are domains.** -/
theorem IsUniversal.isDomain [IsAlgClosed k] [Algebra.Smooth k B] [Nontrivial B] [IsDomain L]
    (hU : D.IsUniversal l U v) (hg : IsBlockLinear k D.frameBlock g) (hv : D.IsFrameAction U v g hP)
    (hline : ∀ T T' : TwoChartTorsor H C k, ∃ F : TwoChartTorsor H C k[X],
      Nonempty (TwoChartTorsor.Hom (aeval (0 : k)) F T) ∧
        Nonempty (TwoChartTorsor.Hom (aeval (1 : k)) F T')) : IsDomain B := by
  refine Algebra.isDomain_of_smooth_of_joined k fun x y ↦ ?_
  obtain ⟨T, hx⟩ := U.exists_hom x
  obtain ⟨T', hy⟩ := U.exists_hom y
  obtain ⟨F, h₀, h₁⟩ := hline T T'
  obtain ⟨q, f, h⟩ := hU.exists_hom_line F
  have key : ∀ (s : k) (x : B →ₐ[k] k) (T : TwoChartTorsor H C k),
      Nonempty (TwoChartTorsor.Hom (aeval s) F T) → Nonempty (TwoChartTorsor.Hom x U T) →
        ∃ e : Localization.Away q ⊗[k] L →ₐ[k] k,
          e.comp ((Algebra.TensorProduct.map f (AlgHom.id k L)).comp hP.algHom) = x := by
    intro s x T hs hx
    obtain ⟨hq, he⟩ := h s x T hs hx
    let e : Localization.Away q →ₐ[k] k :=
      IsLocalization.liftAlgHom (M := Submonoid.powers q) (f := aeval s) <| by
        rintro ⟨_, i, rfl⟩
        rw [map_pow]
        exact (isUnit_iff_ne_zero.2 hq).pow i
    obtain ⟨h'⟩ := he e (by simp [e, IsLocalization.liftAlgHom_apply])
    obtain ⟨h''⟩ := hx
    obtain ⟨γ, hγ⟩ := hU.exists_eq_translate hg hv h' h''
    refine ⟨Algebra.TensorProduct.lift e γ fun _ _ ↦ Commute.all _ _, hγ ▸ ?_⟩
    rw [← AlgHom.comp_assoc]
    exact congrArg (AlgHom.comp · hP.algHom) (by ext <;> simp)
  obtain ⟨s, hs⟩ := key 0 x T h₀ hx
  obtain ⟨t, ht⟩ := key 1 y T' h₁ hy
  have : IsDomain (Localization.Away q) := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors fun h' ↦ (h 0 x T h₀ hx).1 (by simp [h']))
  exact ⟨_, _, LanglandsSatake.isDomain_tensorProduct (Localization.Away q) L, _, _, s, t, hs, ht⟩

end BundleQuotient.Setting
