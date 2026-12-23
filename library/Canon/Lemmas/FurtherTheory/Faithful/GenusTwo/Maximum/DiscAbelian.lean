/-
Discs around the reducible classes of the moduli space of genus two that are not central.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Maximum.AbelianCoordinates
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Maximum.AbelianNorm
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Maximum.DiscCentral
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Maximum.Slice

/-!
# Discs at the reducible classes that are not central

Near a reducible class that is not central the classes of the moduli space of genus two are those of
a family with four angles and two heights.  The homogeneous coordinates are an immersion in the four
angles and stationary in the heights.  So along a line in general position among the affine lines
through the class, the angles are bounded by the coordinates, and the logarithm of the norm of the
coordinates grows at most linearly beyond the kink of the moduli space.

## Main result

* `FurtherTheory.Faithful.hasDisc_of_abelian`: discs around a reducible class that is not central.
-/

open Complex FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge Filter Function Set Topology
open scoped ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator Quaternion

noncomputable section

namespace FurtherTheory.Faithful

variable {h : SurfaceGroupExtension 2 →* SL(2, ℝ)} {x : Fin 3 → ℂ} {m : Fin 3 → ℂ → ℂ}
  {ε c s : Fin 2 × Fin 2 → ℝ} {hε : ∀ x, ε x * ε x = 1} {x₀ : Fin 2 × Fin 2}

open Tip in
/-- The size of the imaginary parts is stationary in the directions that leave the reducible
classes. -/
theorem exists_hasFDerivAt_norm_imaginaryParts {r : ℝ} (hr : 0 < r) {G : AbelianCoord → Rep}
    (hG : ∀ y ∈ Metric.ball (0 : AbelianCoord) r, IsRegularCoord c s y ∧
      IsSlit (abelianFamily c s y) ∧ quad (G y) = shift hε x₀ (toRep (abelianFamily c s y)))
    (h0 : imaginaryParts (quad (G 0)) ≠ 0) : ∃ φ' : AbelianCoord →L[ℝ] ℝ,
      HasFDerivAt (fun y => ‖imaginaryParts (quad (G y))‖) φ' 0 ∧ ∀ η, φ' (0, η) = 0 := by
  have h1 : DifferentiableAt ℝ (fun y => ‖imaginaryParts (quad (G y))‖) 0 :=
    ((ContDiffAt.comp (g := imaginaryParts) (f := fun y => quad (G y)) 0
      contDiff_imaginaryParts.contDiffAt (contDiffAt_quad_abelianRep hG
        (Metric.mem_ball_self hr))).norm ℝ h0).differentiableAt (by simp)
  refine ⟨_, h1.hasFDerivAt, fun η => apply_eq_zero_of_even h1.hasFDerivAt ?_⟩
  have h2 : ∀ η : Fin 2 → ℝ, ∀ᶠ u : ℝ in 𝓝 0, (0, u • η) ∈ Metric.ball (0 : AbelianCoord) r :=
    fun η => ContinuousAt.eventually_mem (by fun_prop) (Metric.isOpen_ball.mem_nhds (by simpa))
  filter_upwards [h2 η, h2 (-η)] with u h3 h4
  rw [smul_neg] at h4
  obtain ⟨k, hk, hkq⟩ := mk_eq_iff.1 (mk_abelianRep_neg hG h3 h4)
  simp only [Prod.smul_mk, Prod.neg_mk, smul_neg, neg_zero, smul_zero]
  rw [← hkq, norm_imaginaryParts_conjQuad hk]

open Tip in
/-- **The discs around the reducible classes that are not central** for the homogeneous coordinates
of the moduli space of genus two. -/
theorem hasDisc_of_abelian {Q : QuantumModuli 2 2 0} (hh : IsTeichmullerPoint h)
    (hx : Szego.IsTriple (markingHom h) x m)
    {β : irreducibleModuli 2 2 0 → EuclideanSpace ℝ (Fin (moduliDim 2 2)) →L[ℝ] ℂ}
    (hβ : IsHiggsForm Q h (Subtype.val ⁻¹' (spinorLocus h)ᶜ)
      (fun ρ => szegoDiagonal (szegoKernel (markingHom h) (surfaceHom ρ.1))) β)
    {f : Q.Total → Fin 4 → ℂ}
    (hf : ∀ y, IsSolutionAt Q 0 (spinorLocus h) (szegoCoordinates h x) (fun m => β m) f y)
    (hfs : ContMDiff (𝓡 (moduliDim 2 2 + 1)) 𝓘(ℝ, Fin 4 → ℂ) ∞ fun q : IrrTotal Q => f q.1)
    {ρ₀ : Rep} (hc : IsCommuting (quad ρ₀)) (h₀ : imaginaryParts (quad ρ₀) ≠ 0) {p₀ : Q.Total}
    (hp₀ : Q.proj p₀ = Quotient.mk'' ρ₀) (hD : Q.proj p₀ ∉ spinorLocus h) : HasDisc Q f p₀ := by
  -- the family of representations
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, dotIm (quad ρ₀ x₀) (quad ρ₀ x₀) ≠ 0 := by
    by_contra! h1
    refine h₀ ?_
    ext1 x
    have h2 := h1 x
    rw [dotIm, add_eq_zero_iff_of_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
      (mul_self_nonneg _), add_eq_zero_iff_of_nonneg (mul_self_nonneg _) (mul_self_nonneg _)] at h2
    simp only [mul_self_eq_zero] at h2
    exact sub_eq_zero.2 (by ext <;> simp [h2])
  obtain ⟨ε, c, s, hε, ρ', hρ', hcs, hs, hsl, hq⟩ := exists_quad_eq_shift hc hx₀
  obtain ⟨r, hr, G, hG0, hG, hGm⟩ := exists_abelianRep hcs hs hsl hq
  have hp₀' : Q.proj p₀ = Quotient.mk'' (G 0) := by rw [hp₀, hG0, hρ']
  rw [hp₀'] at hD
  obtain ⟨F', hF, hF₀, hFη, hFt⟩ := exists_hasFDerivAt_szegoCoordinates hG hh hx hcs hs hr hD
  obtain ⟨ψ, ψ', hψ, hψη, hψf⟩ := exists_hasFDerivAt_log_norm hh hβ
    (IsSolutionAt.isPotentialFrame hf hfs) hr hG hD
  obtain ⟨k, hk, hkq⟩ := mk_eq_iff.1 hρ'
  obtain ⟨φ', hφ, hφη⟩ := exists_hasFDerivAt_norm_imaginaryParts hr hG fun h1 => h₀ (by
    rw [← norm_eq_zero, ← hkq, norm_imaginaryParts_conjQuad hk, ← hG0, h1, norm_zero])
  -- a transversal line
  let A : (Fin 4 → ℂ) →L[ℝ] (Fin 3 → ℂ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ
  obtain ⟨v, hv⟩ := exists_transversal (L := A.comp (F'.comp (ContinuousLinearMap.inl ℝ _ _)))
    ((injective_iff_map_eq_zero _).2 fun t ht =>
      hFt t (funext (Fin.cases (hF₀ _) fun i => congrFun ht i))) (by
      rw [← Module.finrank_mul_finrank ℝ ℂ (Fin 3 → ℂ), Complex.finrank_real_complex,
        Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card]
      simp)
  obtain ⟨δ, hδ, hκ⟩ := exists_mul_norm_snd_le hs hsl
  have hcomm : commutators (quad (G 0)) = 0 := commutators_eq_zero_iff.2 (by
    rw [hG0, hq, (isSymmetry_shift hε x₀).isCommuting_iff]
    exact fun x y => (commute_flat_iff _ _).2 (by simp))
  rw [← hp₀'] at hD
  refine hasDisc_of_eventually hh hx hf hD fun ζ hζ => ⟨Fin.cons 0 v, rfl, ?_⟩
  have key := eventually_lt_of_slice (F := fun y => A (szegoCoordinates h x (Quotient.mk'' (G y))))
    (F' := A.comp F') (A.hasFDerivAt.comp 0 hF) (fun η => by simp [hFη]) hv hφ hφη hψ hψη hδ
    (κ := fun y => ‖commutators (quad (G y))‖) (by
      filter_upwards [hκ, Metric.ball_mem_nhds 0 hr] with y h1 h2
      rwa [(hG y h2).2.2, norm_commutators_shift]) hζ
  rw [hp₀', hG0]
  filter_upwards [hGm _ (inter_mem key hψf)] with m ⟨y, ⟨hy, hyψ⟩, hym⟩ t ht hmt p hp
  have h1 := hy t ht (by
    rw [hym, hmt, hG0, map_add]
    rfl)
  rw [← hyψ p (hp.trans hym.symm), ← hψf.self_of_nhds p₀ hp₀', ← hym, ← hG0, kink_mk, kink_mk,
    quadKink, quadKink, hcomm, norm_zero, zero_add]
  exact h1

end FurtherTheory.Faithful
