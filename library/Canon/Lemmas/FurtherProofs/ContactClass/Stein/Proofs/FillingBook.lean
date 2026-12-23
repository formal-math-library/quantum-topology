/-
The open book of a Stein fillable contact structure.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.FillingPlanes
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.Function
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.LefschetzExistence
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.Proofs.Monodromy
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.SupportingBook

/-!
# The open book of a Stein filling

A Stein domain carries a Lefschetz function whose argument on the boundary is the projection of an
open book that supports the contact structure of the complex tangent lines.  The monodromy of the
book is a product of positive twists.

## Main result

* `FurtherProofs.ContactClass.exists_hasPositiveMonodromy_of_isSteinFillable`
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Module Manifold3

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- **A Stein fillable contact structure has a supporting open book with positive monodromy.** -/
theorem exists_hasPositiveMonodromy_of_isSteinFillable [Nonempty M] (h : IsSteinFillable o α) :
    ∃ (n : ℕ) (L : Knot.Link (𝓡 3) M n) (π : M → ℂ) (T : Knot.Tube L)
      (H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M), IsSupportingOpenBook o α L π ∧ T.PreservesOrientation o ∧
      (∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M => H p.1 p.2) ∧
      (∀ s t x, H (s + t) x = H s (H t x)) ∧
      HeegaardFloer.IsContactDiagram.IsPageTurn L π (fun t => (H t).toHomeomorph) ∧
      (∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → ∀ u : ℝ,
        H u (T i p) = T i (p.1, (Circle.exp u : ℂ) * p.2)) ∧
      HasPositiveMonodromy o L π (fun t => (H t).toHomeomorph) := by
  obtain ⟨hα, V, _, _, _, _, ρ, c, ι, hρ, hι, hιs, hιi, hrange, hframe, htan⟩ := h
  have hιc : ∀ x, ρ (ι x) = c := fun x => by
    have : ι x ∈ range ι := mem_range_self x
    rwa [hrange] at this
  -- derivatives along the boundary
  have hcomp : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : V → W},
      ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, W) ∞ f → ∀ (x : M) (v : TangentSpace (𝓡 3) x),
        (show W from mfderiv (𝓡 3) 𝓘(ℝ, W) (fun y => f (ι y)) x v) =
          Stein.realDeriv f (ι x) (mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ι x v) := fun hf x v =>
    mfderiv_comp_apply x ((hf (ι x)).mdifferentiableAt (by simp))
      ((hιs x).mdifferentiableAt (by simp)) v
  have hρι : ∀ (x : M) (v : TangentSpace (𝓡 3) x),
      Stein.realDeriv ρ (ι x) (mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ι x v) = 0 := fun x v => by
    rw [← hcomp hρ.1, funext hιc, mfderiv_const]
    rfl
  have hone : ∀ (x : M) (v : TangentSpace (𝓡 3) x), (fun _ : Fin 1 => v) = ![v] := fun x v => by
    funext k
    fin_cases k
    rfl
  have htan' : ∀ (x : M) (v : TangentSpace (𝓡 3) x), 0 < α x ![v] ↔ Stein.realDeriv ρ (ι x)
      (Complex.I • (show ℂ × ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ι x v)) < 0 := fun x v => by
    rw [← hone]
    exact htan x v
  -- the function is regular on the image of the Reeb field
  obtain ⟨R, hR, hR1, hRd⟩ := exists_reebField hα
  have hRι : Continuous fun x => tangentMap (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ι ⟨x, R x⟩ :=
    (hιs.continuous_tangentMap (by simp)).comp hR.continuous
  obtain ⟨F, η, hη, hFs, hcrit, hout, hmax, hplane, hreeb⟩ := Stein.exists_function hρ
    (isCompact_range hRι) (by
      rintro _ ⟨x, rfl⟩
      exact ⟨hιc x, hρι x _, (htan' x (R x)).1 (by rw [hR1]; exact one_pos)⟩)
  obtain ⟨F', C, hF', heq⟩ := exists_isLefschetzFunction hρ hFs hcrit hout hmax
  -- the open book
  have hp : ∀ x, ‖F (ι x)‖ < η → ∀ u v, α x ![u] = 0 → α x ![v] = 0 →
      0 < Manifold.extDeriv (𝓡 3) α x ![u, v] →
      0 < (conj (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun x => F (ι x)) x u) *
        (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun x => F (ι x)) x v)).im := by
    intro x hx u v hu hv huv
    obtain ⟨hu0, μ, hμ, hμv⟩ := Stein.exists_smul_eq_of_extDeriv_pos
      (φ := Stein.realDeriv ρ (ι x)) (Λ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ι x) hα (hιi x) (hρι x)
      (hframe x) (htan' x) hu hv huv
    have h1 := hplane (ι x) (hιc x) hx _ hu0 (hρι x u) (Stein.apply_smul_eq_zero (htan' x) hu)
    rw [hcomp hFs, hcomp hFs]
    exact Stein.im_conj_mul_pos hμ hμv h1
  have hr : ∀ x, η / 2 ≤ ‖F (ι x)‖ → ∀ v, 0 < α x ![v] →
      (∀ u, Manifold.extDeriv (𝓡 3) α x ![v, u] = 0) →
      0 < (conj (F (ι x)) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun x => F (ι x)) x v)).im := by
    intro x hx v hv hvd
    have h1 : (α x ![v])⁻¹ • v = R x := by
      obtain ⟨A, B, hA, hB, -⟩ :=
        ContactOpenBook.exists_linear_bilinear (α x) (Manifold.extDeriv (𝓡 3) α x)
      refine (Reeb.existsUnique_isReebVector hα x).unique ⟨?_, fun u => ?_⟩
        ⟨by rw [hone]; exact hR1 x, hRd x⟩
      · rw [hone, hA, map_smul, ← hA, smul_eq_mul, inv_mul_cancel₀ hv.ne']
      · rw [hB, map_smul, LinearMap.smul_apply, ← hB, hvd, smul_zero]
    have h2 : 0 < (conj (F (ι x)) * Stein.realDeriv F (ι x)
        (mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ι x (R x))).im := hreeb _ (mem_range_self x) hx
    have h3 : (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun x => F (ι x)) x v) =
        α x ![v] • Stein.realDeriv F (ι x) (mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ι x (R x)) := by
      rw [← hcomp hFs, ← h1, map_smul]
      exact (smul_inv_smul₀ hv.ne' _).symm
    rw [h3, mul_smul_comm, Complex.smul_im]
    exact mul_pos hv h2
  obtain ⟨n, L, hL, hbook⟩ := exists_isSupportingOpenBook_of_section hα (hFs.comp hιs) hη hp hr
  have hF'ι : ∀ x, F' (ι x) = F (ι x) := fun x => (heq _ (hιc x)).self_of_nhds
  obtain ⟨T, H, h1, h2, h3, h4, h5, h6, h7⟩ := hF'.exists_hasPositiveMonodromy hρ
    ⟨hι, hιs, hιi, hrange⟩ hframe (L := L) (π := fun x => F (ι x) / (‖F (ι x)‖ : ℂ))
    (fun x => by rw [hF'ι]) (by simpa only [hF'ι, Function.comp_apply] using hL) hbook.2.1
  exact ⟨n, L, _, T, H, hbook, h1, h2, h3, h4, h5, h6, h7⟩

end FurtherProofs.ContactClass
