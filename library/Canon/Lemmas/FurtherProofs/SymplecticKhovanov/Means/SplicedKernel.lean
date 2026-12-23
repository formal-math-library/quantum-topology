/-
Functionals on the kernels of the linearised equation near two spliced pieces.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.SplicedBall
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Functional
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.LocalSign
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.SegmentSign

/-!
# Functionals on the kernels near two spliced pieces

Let two pairs of functionals agree on the kernels of the linearised equations of two pieces, and let
them be coordinates there.  For long necks each combination of them that moves from the one pair to
the other is injective on the kernels at all sections near the spliced section.

## Main results

* `SeidelSmith.norm_le_of_isControlledBall`: the kernel in a controlled ball.
* `SeidelSmith.exists_forall_eq_zero_of_isJoined`: the combinations.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.TR (StripSections)

noncomputable section

namespace SeidelSmith

/-- A property that holds near each parameter for small radii and late times holds for small radii
and late times at all parameters of a compact set. -/
theorem exists_forall_eventually_of_isCompact {A : Type*} [TopologicalSpace A] {S : Set A}
    (hS : IsCompact S) {P : A → ℝ → ℝ → Prop}
    (hmono : ∀ s δ δ' T, δ ≤ δ' → P s δ' T → P s δ T)
    (hloc : ∀ s ∈ S, ∃ N ∈ 𝓝 s, ∃ δ > 0, ∀ᶠ T in atTop, ∀ s' ∈ N, P s' δ T) :
    ∃ δ > 0, ∀ᶠ T in atTop, ∀ s ∈ S, P s δ T := by
  refine hS.induction_on (p := fun S => ∃ δ > 0, ∀ᶠ T in atTop, ∀ s ∈ S, P s δ T)
    ⟨1, one_pos, .of_forall fun _ _ h => h.elim⟩ ?_ ?_ fun s hs => ?_
  · exact fun S S' hS ⟨δ, hδ, h⟩ => ⟨δ, hδ, h.mono fun T hT s hs => hT s (hS hs)⟩
  · rintro S S' ⟨δ, hδ, h⟩ ⟨δ', hδ', h'⟩
    exact ⟨min δ δ', lt_min hδ hδ', (h.and h').mono fun T hT s hs => hs.elim
      (fun hs => hmono _ _ _ _ (min_le_left _ _) (hT.1 s hs))
      fun hs => hmono _ _ _ _ (min_le_right _ _) (hT.2 s hs)⟩
  · obtain ⟨N, hN, h⟩ := hloc s hs
    exact ⟨N, mem_nhdsWithin_of_mem_nhds hN, h⟩

section Ball

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {V W G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {J : GLUB.Jets μ p V W} {c : GLUB.Coefficients μ p V}
  {ℓ : W →L[ℝ] G} {ξ ζ v : W} {δ δ' m M : ℝ} (h : GLUA.IsControlledBall J c ℓ ξ δ m M)
include h

/-- A smaller ball is controlled alike. -/
theorem isControlledBall_mono (hδ : δ' ≤ δ) : GLUA.IsControlledBall J c ℓ ξ δ' m M where
  inBall y hy := h.inBall y (closedBall_subset_closedBall hδ hy)
  hasFDerivAt y hy := h.hasFDerivAt y (closedBall_subset_closedBall hδ hy)
  norm_deriv_sub_le y hy := h.norm_deriv_sub_le y (closedBall_subset_closedBall hδ hy)
  bijective y hy := h.bijective y (closedBall_subset_closedBall hδ hy)
  norm_sub_le y hy y' hy' := h.norm_sub_le y (closedBall_subset_closedBall hδ hy) y'
    (closedBall_subset_closedBall hδ hy')
  norm_sub_le_of_op_eq_zero := h.norm_sub_le_of_op_eq_zero

variable (hζ : ζ ∈ ball ξ δ) {hc : c.InBall J ζ} (hv : c.deriv J hc v = 0)
include hζ hv

/-- In a controlled ball the functionals bound the kernel of the derivative. -/
theorem norm_le_of_isControlledBall : ‖v‖ ≤ 2 * M * ‖ℓ v‖ := by
  have h0 := hasDerivAt_iff_tendsto_slope_zero.1
    ((h.hasFDerivAt ζ (ball_subset_closedBall hζ)).hasLineDerivAt v)
  rw [hv] at h0
  have hin : ∀ᶠ t : ℝ in 𝓝[≠] 0, ζ + t • v ∈ closedBall ξ δ := by
    refine eventually_nhdsWithin_of_eventually_nhds ((by fun_prop : ContinuousAt (fun t : ℝ =>
      ζ + t • v) 0).eventually_mem ?_)
    simpa using closedBall_mem_nhds_of_mem hζ
  have h1 : ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖v‖ ≤ 2 * M *
      (‖t⁻¹ • (c.op J (ζ + (0 + t) • v) - c.op J (ζ + (0 : ℝ) • v))‖ + ‖ℓ v‖) := by
    filter_upwards [hin, self_mem_nhdsWithin] with t ht (ht0 : t ≠ 0)
    have h2 := h.norm_sub_le _ ht ζ (ball_subset_closedBall hζ)
    rw [add_sub_cancel_left, map_smul, norm_smul, norm_smul] at h2
    rw [zero_add, zero_smul, add_zero, norm_smul, norm_inv]
    have ht' : 0 < ‖t‖ := norm_pos_iff.2 ht0
    refine le_of_mul_le_mul_left (h2.trans_eq ?_) ht'
    field_simp
  simpa using ge_of_tendsto ((h0.norm.add_const ‖ℓ v‖).const_mul (2 * M)) h1

/-- A vector of the kernel on which the functionals are small is zero. -/
theorem eq_zero_of_isControlledBall {C : ℝ} (hC : 2 * |M| * C < 1) (hℓ : ‖ℓ v‖ ≤ C * ‖v‖) :
    v = 0 := by
  by_contra hv0
  have h0 := norm_le_of_isControlledBall h hζ hv
  have h1 : 2 * M * ‖ℓ v‖ ≤ 2 * |M| * (C * ‖v‖) :=
    mul_le_mul (by linarith [le_abs_self M]) hℓ (norm_nonneg _) (by positivity)
  nlinarith [norm_pos_iff.2 hv0]

end Ball

variable {d k l : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {K R : ℝ}
  {hW : GLUA.IsJetSpace (StripSections d p) GLUA.isTimeInvariant_strip K}

/-- A piece normalised by functionals that see a window in time. -/
def windowPiece (P : GLUA.Piece hW) {f : StripSections d p →L[ℝ] Fin k → ℝ} (hf : IsWindowForm f)
    (hb : Function.Bijective fun v => (P.coeff.deriv hW.jets P.inBall v, f v)) : GLUA.Piece hW :=
  P.withFunctional f hf.exists_window.choose hf.exists_window.choose_spec hb

/-- Functionals that agree on the kernel of a map complete it alike. -/
theorem bijective_add_smul_sub {V L F : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup L]
    [Module ℝ L] [AddCommGroup F] [Module ℝ F] {D : V →ₗ[ℝ] L} {f g : V →ₗ[ℝ] F}
    (hb : Function.Bijective fun v => (D v, f v)) (he : ∀ v, D v = 0 → g v = f v) (s : ℝ) :
    Function.Bijective fun v => (D v, f v + s • (g v - f v)) := by
  have hD : Function.Surjective D := fun z => (hb.2 (z, 0)).imp fun _ h => congrArg Prod.fst h
  refine (bijective_prod_iff_ker hD (f + s • (g - f))).2 ?_
  convert (bijective_prod_iff_ker hD f).1 hb using 2 with v
  simp [he v.1 v.2]

/-- Two pairs of linear maps that on the kernel of `D` are joined by a segment of coordinates differ
there by a matrix; its determinant has the sign of that of the two matrices together. -/
theorem exists_matrix_append_eq {V L : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup L]
    [Module ℝ L] {D : V →ₗ[ℝ] L} {f₁ g₁ : V →ₗ[ℝ] Fin k → ℝ} {f₂ g₂ : V →ₗ[ℝ] Fin l → ℝ}
    {A₁ : Matrix (Fin k) (Fin k) ℝ} {A₂ : Matrix (Fin l) (Fin l) ℝ}
    (hb : Function.Bijective fun v => (D v, Fin.append (f₁ v) (f₂ v)))
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, D v = 0 → g₁ v + s • (A₁.mulVec (f₁ v) - g₁ v) = 0 →
      g₂ v + s • (A₂.mulVec (f₂ v) - g₂ v) = 0 → v = 0) :
    ∃ B : Matrix (Fin (k + l)) (Fin (k + l)) ℝ,
      (∀ v, D v = 0 → Fin.append (g₁ v) (g₂ v) = B.mulVec (Fin.append (f₁ v) (f₂ v))) ∧
      SignType.sign B.det = SignType.sign (A₁.det * A₂.det) := by
  let app (a : V →ₗ[ℝ] Fin k → ℝ) (b : V →ₗ[ℝ] Fin l → ℝ) : V →ₗ[ℝ] Fin (k + l) → ℝ :=
    LinearMap.pi <| Fin.addCases (fun i => (LinearMap.proj i).comp a)
      fun i => (LinearMap.proj i).comp b
  have happ a b v : app a b v = Fin.append (a v) (b v) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [app]
  have hD : Function.Surjective D := fun z => (hb.2 (z, 0)).imp fun _ h => congrArg Prod.fst h
  simp only [← happ] at hb ⊢
  obtain ⟨C, hC, hCm⟩ := exists_matrix_append A₁ A₂
  obtain ⟨B, hB, hBC⟩ := exists_matrix_sign_det_eq (f := (app f₁ f₂).domRestrict D.ker)
    (L := (app g₁ g₂).domRestrict D.ker) (C := C) ((bijective_prod_iff_ker hD _).1 hb)
    fun s hs v hv => by
      refine Subtype.ext (h s hs v.1 v.2 (funext fun i => ?_) (funext fun i => ?_))
      · simpa [happ, hCm] using congrFun hv (Fin.castAdd l i)
      · simpa [happ, hCm] using congrFun hv (Fin.natAdd k i)
  exact ⟨B, fun v hv => hB ⟨v, hv⟩, by rw [hBC, hC]⟩

/-- Combinations of functionals that see a window see a window. -/
theorem IsWindowForm.add_smul_sub {f g : StripSections d p →L[ℝ] Fin k → ℝ} (hf : IsWindowForm f)
    (hg : IsWindowForm g) (s : ℝ) : IsWindowForm (f + s • (g - f)) := by
  convert hf.add ((hg.comp (s • .id ℝ _)).add (hf.comp (-s • .id ℝ _))) using 1
  ext v i
  simp
  ring

/-- Near a combination of two functionals another one is small where it vanishes. -/
theorem norm_add_smul_sub_le {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : V →L[ℝ] F} {v : V} {s s' C : ℝ}
    (h : f v + s' • (g v - f v) = 0) (hC : ‖g - f‖ ≤ C) :
    ‖(f + s • (g - f)) v‖ ≤ |s - s'| * C * ‖v‖ := by
  have h1 : (f + s • (g - f)) v = (s - s') • (g - f) v := by
    simp only [add_apply, smul_apply, sub_apply]
    linear_combination (norm := module) h
  rw [h1, norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((g - f).le_of_opNorm_le hC v) (abs_nonneg _)

variable {P₁ P₂ : GLUA.Piece hW} {f₁ g₁ : StripSections d p →L[ℝ] Fin k → ℝ}
  {f₂ g₂ : StripSections d p →L[ℝ] Fin l → ℝ}

set_option maxHeartbeats 400000 in
/-- **Combinations of functionals** that agree on the kernels at two pieces. -/
theorem exists_forall_eq_zero_of_isJoined (hp' : p ≠ ⊤) (hP : GLUA.IsJoined P₁ P₂ R)
    (hf₁ : IsWindowForm f₁) (hg₁ : IsWindowForm g₁) (hf₂ : IsWindowForm f₂) (hg₂ : IsWindowForm g₂)
    (hb₁ : Function.Bijective fun v => (P₁.coeff.deriv hW.jets P₁.inBall v, f₁ v))
    (hb₂ : Function.Bijective fun v => (P₂.coeff.deriv hW.jets P₂.inBall v, f₂ v))
    (he₁ : ∀ v, P₁.coeff.deriv hW.jets P₁.inBall v = 0 → g₁ v = f₁ v)
    (he₂ : ∀ v, P₂.coeff.deriv hW.jets P₂.inBall v = 0 → g₂ v = f₂ v) :
    ∃ δ > 0, ∀ᶠ T in atTop, ∀ s ∈ Icc (0 : ℝ) 1, ∀ ζ ∈ ball (GLUA.splicedSection P₁ P₂ T) δ,
      ∀ (h : (GLUA.spliceCoefficients GLUA.isTimeInvariant_strip P₁.coeff P₂.coeff T).InBall
        hW.jets ζ) (v : StripSections d p),
      (GLUA.spliceCoefficients GLUA.isTimeInvariant_strip P₁.coeff P₂.coeff T).deriv hW.jets h v =
        0 → f₁ (hW.shift (-T) v) + s • (g₁ (hW.shift (-T) v) - f₁ (hW.shift (-T) v)) = 0 →
      f₂ (hW.shift T v) + s • (g₂ (hW.shift T v) - f₂ (hW.shift T v)) = 0 → v = 0 := by
  refine exists_forall_eventually_of_isCompact isCompact_Icc (fun s δ δ' T hδ h ζ hζ =>
    h ζ (ball_subset_ball hδ hζ)) fun s _ => ?_
  let Q₁ := windowPiece P₁ (hf₁.add_smul_sub hg₁ s)
    (bijective_add_smul_sub (f := f₁.toLinearMap) (g := g₁.toLinearMap) hb₁ he₁ s)
  let Q₂ := windowPiece P₂ (hf₂.add_smul_sub hg₂ s)
    (bijective_add_smul_sub (f := f₂.toLinearMap) (g := g₂.toLinearMap) hb₂ he₂ s)
  obtain ⟨δ, hδ, m, -, M, hball⟩ := GLUA.exists_isControlledBall_splicedSection hp'
    (hP.congr (Q₁ := Q₁) (Q₂ := Q₂) rfl rfl rfl rfl)
  set C := max ‖g₁ - f₁‖ ‖g₂ - f₂‖
  have hev : ∀ᶠ s' in 𝓝 s, 2 * |M| * (|s - s'| * C) < 1 :=
    (by fun_prop : ContinuousAt (fun s' => 2 * |M| * (|s - s'| * C)) s).eventually_lt
      continuousAt_const (by simp)
  refine ⟨_, hev, δ, hδ, hball.mono fun T hT s' hs' ζ hζ h v hv h₁ h₂ =>
    eq_zero_of_isControlledBall hT hζ (hc := h) hv hs' (norm_prod_le_iff.2 ⟨?_, ?_⟩)⟩
  · rw [← hW.norm_shift (-T) v]
    exact norm_add_smul_sub_le h₁ (le_max_left _ _)
  · rw [← hW.norm_shift T v]
    exact norm_add_smul_sub_le h₂ (le_max_right _ _)

end SeidelSmith
