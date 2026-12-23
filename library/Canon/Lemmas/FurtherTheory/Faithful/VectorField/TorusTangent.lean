/-
The tangent vectors of the torus of a monomial representation.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.HarmonicPrimitive
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.TorusPeriod
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.TorusSmooth

/-!
# Tangent vectors of the torus

The torus through a monomial representation has as tangent vectors at this representation the
classes of all cocycles with diagonal values.

## Main result

* `FurtherTheory.Faithful.InducedTorus.exists_mfderiv_eq`
-/

open Complex FlatConnection Matrix QuantumRep.SUn LowDimensionalTopology.TwistedHodge
open scoped ContDiff Manifold MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful.InducedTorus

variable {g n : ℕ} {d : ZMod n} {ι : RelatorGroup g →* SL(2, ℝ)}
  {σ : RelatorGroup g →* Equiv.Perm (Fin n)} {ρ₀ : IrreducibleRep g n d} (T : InducedTorus ι σ ρ₀)

/-- A line of parameters is a smooth curve of representations. -/
theorem isSmoothRepCurve_smul (a : Fin T.dim → ℂ) : IsSmoothRepCurve fun t : ℝ => T.rep (t • a) :=
  isSmoothRepCurve_iff.2 fun t => IsSmoothFamilyAt.comp (I := 𝓘(ℝ, Fin T.dim → ℂ))
    (T.isSmoothFamilyAt _) (ContDiffAt.contMDiffAt (by fun_prop))

/-- The velocity of a line of parameters. -/
theorem velocity_smul (a : Fin T.dim → ℂ) (w : FreeGroup (Fin g × Fin 2)) :
    velocity (fun t : ℝ => T.rep (t • a)) w =
      diagonal fun j => formPhase (T.form a) (PresentedGroup.mk _ w) j * I := by
  have h1 : ∀ t : ℝ, ∀ j, formPhase (T.form (t • a)) (PresentedGroup.mk _ w) j =
      t * formPhase (T.form a) (PresentedGroup.mk _ w) j := fun t j => by
    have h := formPhase_add_smul t (T.form a) 0 (PresentedGroup.mk _ w) j
    rw [add_zero, formPhase_zero, add_zero] at h
    rw [← h]
    congr 2
    exact T.form.map_smul (t : ℂ) a
  have h2 : (Matrix.of fun i j => deriv (fun t : ℝ => (T.rep (t • a)).holonomy w i j) 0) =
      (diagonal fun j => formPhase (T.form a) (PresentedGroup.mk _ w) j * I) *
        ρ₀.holonomy w := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.of_apply]
    refine HasDerivAt.deriv ?_
    simp only [T.holonomy_rep, phaseMatrix, Matrix.diagonal_mul, h1]
    have h3 := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const
      (formPhase (T.form a) (PresentedGroup.mk _ w) i * I)).cexp.mul_const (ρ₀.holonomy w i j))
    simpa [mul_assoc] using h3
  rw [velocity, h2, zero_smul, T.rep_zero, mul_assoc, ρ₀.holonomy_mul_star, mul_one]

include T in
/-- A cocycle with diagonal values at the generators has diagonal values. -/
theorem exists_apply_eq_diagonal {c : ρ₀.tangentCocycles}
    (hc : ∀ x, ∃ f : Fin n → ℂ, c.1 (FreeGroup.of x) = diagonal f)
    (w : FreeGroup (Fin g × Fin 2)) : ∃ f : Fin n → ℂ, c.1 w = diagonal f := by
  induction w using FreeGroup.induction_on with
  | C1 => exact ⟨0, by rw [tangentCocycle_one, ← diagonal_zero]; rfl⟩
  | of x => exact hc x
  | inv_of x hx =>
    obtain ⟨f, hf⟩ := hx
    have h := c.2.2.1 (FreeGroup.of x)⁻¹ (FreeGroup.of x)
    rw [inv_mul_cancel, tangentCocycle_one, hf, T.isMonomial.conj_diagonal, eq_comm,
      add_eq_zero_iff_eq_neg, diagonal_neg] at h
    exact ⟨_, h⟩
  | mul v w hv hw =>
    obtain ⟨f, hf⟩ := hv
    obtain ⟨f', hf'⟩ := hw
    rw [c.2.2.1, hf, hf', T.isMonomial.conj_diagonal, diagonal_add]
    exact ⟨_, rfl⟩

/-- **The tangent vectors of the torus** at the monomial representation are the classes of the
cocycles with diagonal values. -/
theorem exists_mfderiv_eq (h : IsProperCocompact ι)
    [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
    [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)] (hA : IsModuliAtlas g n d)
    (hg : 0 < g) {L : ρ₀.tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hL : IsTangentMap ρ₀ L) {c : ρ₀.tangentCocycles}
    (hc : ∀ x, ∃ f : Fin n → ℂ, c.1 (FreeGroup.of x) = diagonal f) :
    ∃ a : Fin T.dim → ℂ, (mfderiv 𝓘(ℝ, Fin T.dim → ℂ) (𝓡 (moduliDim g n))
      (fun a => (T.rep a).toModuli) 0 a : EuclideanSpace ℝ (Fin (moduliDim g n))) = L c := by
  choose f hf using T.exists_apply_eq_diagonal hc
  -- the values are imaginary
  have hfi : ∀ w j, f w j = (f w j).im * I := fun w j => by
    have h1 := congrFun (congrFun (c.2.1 w).1 j) j
    rw [hf, star_apply, Matrix.neg_apply, diagonal_apply_eq] at h1
    refine Complex.ext ?_ (by simp)
    have h2 := congrArg re h1
    simp only [star_def, conj_re, neg_re] at h2
    simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero]
    linarith
  have hfm : ∀ v w j, f (v * w) (σ (PresentedGroup.mk _ v) j) =
      f v (σ (PresentedGroup.mk _ v) j) + f w j := fun v w j => by
    have h1 := c.2.2.1 v w
    rw [hf, hf, hf, T.isMonomial.conj_diagonal, diagonal_add, diagonal_injective.eq_iff] at h1
    have h2 := congrFun h1 (σ (PresentedGroup.mk _ v) j)
    simpa using h2
  have hfc : ∀ {v w}, PresentedGroup.mk {FreeGroup.mk (surfaceWord g)} v = PresentedGroup.mk _ w →
      f v = f w := fun {v w} h1 => diagonal_injective (by
    rw [← hf, ← hf, tangentCocycle_congr c h1])
  set s := Function.surjInv (PresentedGroup.mk_surjective {FreeGroup.mk (surfaceWord g)})
  have hs : ∀ γ, PresentedGroup.mk _ (s γ) = γ := Function.surjInv_eq _
  obtain ⟨q, δ, hq⟩ := exists_formPhase_eq (σ := σ) h (θ := fun γ j => (f (s γ) j).im)
    (fun γ => by
      have h1 := (c.2.1 (s γ)).2
      rw [hf, trace_diagonal] at h1
      rw [← im_sum, h1, zero_im])
    fun γ γ' j => by
      have h1 := hfm (s γ) (s γ') j
      rw [hs] at h1
      rw [hfc (w := s γ * s γ') (by rw [map_mul, hs, hs, hs]), h1, add_im]
  refine ⟨T.form.symm q, ?_⟩
  set a := T.form.symm q
  have h0 : T.rep ((0 : ℝ) • a) = ρ₀ := by rw [zero_smul, T.rep_zero]
  have hd : MDifferentiableAt 𝓘(ℝ, Fin T.dim → ℂ) (𝓡 (moduliDim g n))
      (fun a => (T.rep a).toModuli) ((0 : ℝ) • a) :=
    (hA.contMDiffAt_toModuli hg (T.isSmoothFamilyAt _)).mdifferentiableAt (by simp)
  have h1 : HasDerivAt (fun t : ℝ => t • a) a 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const a
  have h2 := congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)) => A 1)
    (mfderiv_comp (I := 𝓘(ℝ)) (0 : ℝ) hd h1.differentiableAt.mdifferentiableAt)
  have h3 : (mfderiv 𝓘(ℝ) 𝓘(ℝ, Fin T.dim → ℂ) (fun t : ℝ => t • a) 0 (1 : ℝ) :
      Fin T.dim → ℂ) = a :=
    (congrArg (fun A : ℝ →L[ℝ] Fin T.dim → ℂ => A 1) mfderiv_eq_fderiv).trans
      (fderiv_apply_one_eq_deriv.trans h1.deriv)
  have h4 : (mfderiv 𝓘(ℝ, Fin T.dim → ℂ) (𝓡 (moduliDim g n)) (fun a => (T.rep a).toModuli) 0 a :
      EuclideanSpace ℝ (Fin (moduliDim g n))) =
      mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t : ℝ => (T.rep (t • a)).toModuli) 0 (1 : ℝ) := by
    refine Eq.trans ?_ h2.symm
    refine Eq.trans ?_ (congrArg (mfderiv 𝓘(ℝ, Fin T.dim → ℂ) (𝓡 (moduliDim g n))
      (fun a => (T.rep a).toModuli) ((0 : ℝ) • a)) h3.symm)
    exact congrArg (fun b => (mfderiv 𝓘(ℝ, Fin T.dim → ℂ) (𝓡 (moduliDim g n))
      (fun a => (T.rep a).toModuli) b a : EuclideanSpace ℝ (Fin (moduliDim g n))))
        (zero_smul ℝ a).symm
  suffices h5 : L ((T.isSmoothRepCurve_smul a).velocityCocycle h0) = L c from
    h4.trans ((hL.mfderiv_eq _ (T.isSmoothRepCurve_smul a) h0).trans h5)
  rw [← sub_eq_zero, ← map_sub, hL.eq_zero_iff]
  set m : ℝ := (∑ j, δ j) / n
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ρ₀.2.1.ne'
  refine ⟨diagonal fun j => ((δ j - m : ℝ) : ℂ) * I, ?_, ?_, fun w => ?_⟩
  · rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_neg]
    congr 1
    funext j
    simp
  · rw [trace_diagonal, ← Finset.sum_mul, ← ofReal_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hn, sub_self, ofReal_zero,
      zero_mul]
  · show velocity (fun t : ℝ => T.rep (t • a)) w - c.1 w = _
    rw [T.velocity_smul, hf, T.isMonomial.conj_diagonal, diagonal_sub, diagonal_sub]
    congr 1
    funext i
    obtain ⟨i, rfl⟩ := (σ (PresentedGroup.mk _ w)).surjective i
    rw [hfi, ← hfc (hs (PresentedGroup.mk _ w)), ← sub_mul, ← sub_mul, ← ofReal_sub, ← ofReal_sub,
      ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply, T.form.apply_symm_apply, hq]
    congr 2
    ring

end FurtherTheory.Faithful.InducedTorus
