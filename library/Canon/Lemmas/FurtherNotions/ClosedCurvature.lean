/-
The curvature form of a connection form is closed.
-/
import Canon.Lemmas.Manifold.DerivativeAlongField
import Canon.Lemmas.Manifold.FrameCommutator

/-!
# The curvature form is closed

Let `θ` be a smooth one-form whose exterior derivative is `c F`, in the sense that
`X (θ Y) - Y (θ X) - θ [X, Y] = c F (X, Y)` for smooth vector fields.  Then `F` is closed: the
cyclic sum of `X (F (Y, Z)) - F ([X, Y], Z)` vanishes (`FurtherNotions.closed_of_curvature`).
-/

open VectorField
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]

/-- **The curvature form is closed.** -/
theorem closed_of_curvature {θ : Π p : M, TangentSpace I p →L[ℝ] ℝ}
    (hθ : ∀ X : Π p : M, TangentSpace I p,
      ContMDiff I I.tangent ∞ (fun p => (⟨p, X p⟩ : TangentBundle I M)) →
        ContMDiff I 𝓘(ℝ) ∞ fun p => θ p (X p))
    {F : Π p : M, TangentSpace I p → TangentSpace I p → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hF : ∀ X Y : Π p : M, TangentSpace I p,
      ContMDiff I I.tangent ∞ (fun p => (⟨p, X p⟩ : TangentBundle I M)) →
      ContMDiff I I.tangent ∞ (fun p => (⟨p, Y p⟩ : TangentBundle I M)) →
      ∀ p : M, (id (mfderiv I 𝓘(ℝ) (fun q => θ q (Y q)) p (X p)) : ℝ) -
        (id (mfderiv I 𝓘(ℝ) (fun q => θ q (X q)) p (Y p)) : ℝ) - θ p (mlieBracket I X Y p) =
          c * F p (X p) (Y p))
    {X Y Z : Π p : M, TangentSpace I p}
    (hX : ContMDiff I I.tangent ∞ fun p => (⟨p, X p⟩ : TangentBundle I M))
    (hY : ContMDiff I I.tangent ∞ fun p => (⟨p, Y p⟩ : TangentBundle I M))
    (hZ : ContMDiff I I.tangent ∞ fun p => (⟨p, Z p⟩ : TangentBundle I M)) (p : M) :
    (id (mfderiv I 𝓘(ℝ) (fun q => F q (Y q) (Z q)) p (X p)) : ℝ) +
      (id (mfderiv I 𝓘(ℝ) (fun q => F q (Z q) (X q)) p (Y p)) : ℝ) +
      (id (mfderiv I 𝓘(ℝ) (fun q => F q (X q) (Y q)) p (Z p)) : ℝ) =
        F p (mlieBracket I X Y p) (Z p) + F p (mlieBracket I Y Z p) (X p) +
          F p (mlieBracket I Z X p) (Y p) := by
  let D (V : Π p : M, TangentSpace I p) (f : M → ℝ) (p : M) : ℝ := mfderiv I 𝓘(ℝ) f p (V p)
  have hb {V W : Π p : M, TangentSpace I p}
      (hV : ContMDiff I I.tangent ∞ fun p => (⟨p, V p⟩ : TangentBundle I M))
      (hW : ContMDiff I I.tangent ∞ fun p => (⟨p, W p⟩ : TangentBundle I M)) :
      ContMDiff I I.tangent ∞ fun p => (⟨p, mlieBracket I V W p⟩ : TangentBundle I M) :=
    Manifold.contMDiff_mlieBracket hV hW
  have hD {V : Π p : M, TangentSpace I p}
      (hV : ContMDiff I I.tangent ∞ fun p => (⟨p, V p⟩ : TangentBundle I M)) {f : M → ℝ}
      (hf : ContMDiff I 𝓘(ℝ) ∞ f) : ContMDiff I 𝓘(ℝ) ∞ (D V f) :=
    fun p => Manifold.contMDiffAt_mfderiv_apply (hf p) (hV p)
  have hsub (U : Π p : M, TangentSpace I p) {f f' : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
      (hf' : ContMDiff I 𝓘(ℝ) ∞ f') : D U (fun q => f q - f' q) p = D U f p - D U f' p :=
    DFunLike.congr_fun ((hf.mdifferentiableAt (by simp) (x := p)).hasMFDerivAt.sub
      (hf'.mdifferentiableAt (by simp) (x := p)).hasMFDerivAt).mfderiv (U p)
  -- the derivative along a bracket
  have hcomm {V W : Π p : M, TangentSpace I p}
      (hV : ContMDiff I I.tangent ∞ fun p => (⟨p, V p⟩ : TangentBundle I M))
      (hW : ContMDiff I I.tangent ∞ fun p => (⟨p, W p⟩ : TangentBundle I M)) {f : M → ℝ}
      (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
      D (mlieBracket I V W) f p = D V (D W f) p - D W (D V f) p :=
    Manifold.mfderiv_mlieBracket_apply (X := ![V, W]) (fun i => by fin_cases i <;> assumption) 0 1
      hf p
  -- the derivative of `c F (V, W)` along `U`
  have key (U : Π p : M, TangentSpace I p) {V W : Π p : M, TangentSpace I p}
      (hV : ContMDiff I I.tangent ∞ fun p => (⟨p, V p⟩ : TangentBundle I M))
      (hW : ContMDiff I I.tangent ∞ fun p => (⟨p, W p⟩ : TangentBundle I M)) :
      c * D U (fun q => F q (V q) (W q)) p = D U (D V fun q => θ q (W q)) p -
        D U (D W fun q => θ q (V q)) p - D U (fun q => θ q (mlieBracket I V W q)) p := by
    have h1 := hD hV (hθ W hW)
    have h2 := hD hW (hθ V hV)
    have h3 := hθ _ (hb hV hW)
    rw [← hsub U h1 h2, ← hsub U (h1.sub h2) h3, eq_comm, ← inv_mul_eq_iff_eq_mul₀ hc]
    have h := (((h1.sub h2).sub h3).mdifferentiableAt (by simp) (x := p)).hasMFDerivAt.const_smul
      c⁻¹ |>.mfderiv
    refine (DFunLike.congr_fun h (U p)).symm.trans ?_
    exact congrArg (D U · p) (funext fun q =>
      (congrArg (c⁻¹ * ·) (hF V W hV hW q)).trans (inv_mul_cancel_left₀ hc _))
  have h2 : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out
  have h3 : IsManifold I (minSmoothness ℝ 3) M := IsManifold.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)
  have hJ := congrArg (θ p) (leibniz_identity_mlieBracket_apply ((hX p).of_le h2) ((hY p).of_le h2)
    ((hZ p).of_le h2))
  have hs : mlieBracket I Y (mlieBracket I X Z) p = mlieBracket I (mlieBracket I Z X) Y p := by
    have h := mlieBracket_const_smul_right (c := (-1 : ℝ)) (V := Y)
      ((hb hZ hX).mdifferentiableAt (by simp) (x := p))
    rw [neg_one_smul, neg_one_smul, ← mlieBracket_swap_apply] at h
    rw [mlieBracket_swap (V := X)]
    exact h
  rw [hs, mlieBracket_swap_apply, map_neg, map_add] at hJ
  have hF' {V W : Π p : M, TangentSpace I p}
      (hV : ContMDiff I I.tangent ∞ fun p => (⟨p, V p⟩ : TangentBundle I M))
      (hW : ContMDiff I I.tangent ∞ fun p => (⟨p, W p⟩ : TangentBundle I M)) :
      D V (fun q => θ q (W q)) p - D W (fun q => θ q (V q)) p - θ p (mlieBracket I V W p) =
        c * F p (V p) (W p) := hF V W hV hW p
  change D X (fun q => F q (Y q) (Z q)) p + D Y (fun q => F q (Z q) (X q)) p +
    D Z (fun q => F q (X q) (Y q)) p = _
  refine mul_left_cancel₀ hc ?_
  linear_combination key X hY hZ + key Y hZ hX + key Z hX hY + hF' (hb hX hY) hZ +
    hF' (hb hY hZ) hX + hF' (hb hZ hX) hY - hcomm hX hY (hθ Z hZ) - hcomm hY hZ (hθ X hX) -
    hcomm hZ hX (hθ Y hY) - hJ

end FurtherNotions

end
