/-
The entries of twisted holomorphic forms along a torus of monomial representations.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.TangentForm
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Torus

/-!
# The entries of twisted forms along a torus

A monomial representation permutes the entries of the matrices, up to constants, so an entry of a
twisted holomorphic form is a one-form with phases on a covering of the surface.  Along a torus of
monomial representations the entries of the forms of a holomorphic vector field are holomorphic
sections over the torus.

## Main result

* `FurtherTheory.Faithful.InducedTorus.isTorusSection_entry`
-/

open Complex FlatConnection Function Matrix QuantumRep.SUn Set LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff Manifold MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {σ : RelatorGroup g →* Equiv.Perm (Fin n)}
  {ρ ρ₀ : IrreducibleRep g n d} {ι : RelatorGroup g →* SL(2, ℝ)}

/-- A monomial representation permutes the entries of the matrices, up to constants. -/
theorem IsMonomial.conj_apply (h : IsMonomial ρ σ) (w : FreeGroup (Fin g × Fin 2))
    (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    (ρ.holonomy w * A * star (ρ.holonomy w)) (σ (PresentedGroup.mk _ w) i)
      (σ (PresentedGroup.mk _ w) j) = ρ.holonomy w (σ (PresentedGroup.mk _ w) i) i *
        conj (ρ.holonomy w (σ (PresentedGroup.mk _ w) j) j) * A i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j, Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [star_apply, Complex.star_def]
    ring
  · exact fun k _ hk => by rw [h w _ k fun e => hk ((σ _).injective e).symm, zero_mul]
  · simp
  · exact fun k _ hk => by
      rw [star_apply, h w _ k fun e => hk ((σ _).injective e).symm, star_zero, mul_zero]
  · simp

/-- The representations of the torus are monomial. -/
theorem InducedTorus.isMonomial_rep (T : InducedTorus ι σ ρ₀) (a : Fin T.dim → ℂ) :
    IsMonomial (T.rep a) σ := fun w i j hij => by
  rw [T.holonomy_rep, phaseMatrix, Matrix.diagonal_mul, T.isMonomial w i j hij, mul_zero]

/-- The entries of a twisted form of a monomial representation are permuted, up to constants. -/
theorem IsMonomial.entry_moebius {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x) (hρ : IsMonomial ρ σ)
    {f : ℂ → Matrix (Fin n) (Fin n) ℂ} (hf : IsAdjointDifferential h ρ f)
    (w : FreeGroup (Fin g × Fin 2)) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) (i j : Fin n) :
    deriv (moebius (ι (PresentedGroup.mk _ w))) z * f (moebius (ι (PresentedGroup.mk _ w)) z)
      (σ (PresentedGroup.mk _ w) i) (σ (PresentedGroup.mk _ w) j) =
        ρ.holonomy w (σ (PresentedGroup.mk _ w) i) i *
          conj (ρ.holonomy w (σ (PresentedGroup.mk _ w) j) j) * f z i j := by
  have h1 := toVec_smul_moebius hι hf (PresentedGroup.mk _ w) z hz
  rw [adjointRep_mk, ← map_smul] at h1
  rw [← hρ.conj_apply, ← toVec.injective h1, Matrix.smul_apply, smul_eq_mul]

open scoped Matrix.Norms.L2Operator

namespace InducedTorus

variable (T : InducedTorus ι σ ρ₀)

/-- The derivative `∂̄` of the gauge transformations in the parameter. -/
theorem cderiv_gauge (v a : Fin T.dim → ℂ) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    cderiv (v, I • v) (fun b => T.gauge b z) a =
      diagonal (fun k => -(2 * conj (T.potential v z k))) * T.gauge a z := by
  let L (k : Fin n) : (Fin T.dim → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun b => T.potential b z k
      map_add' := fun b c => T.potential_add b c hz k
      map_smul' := fun c b => T.potential_smul c b hz k }
  have h1 := hasFDerivAt_pi.2 fun k => ((ofRealCLM.hasFDerivAt.comp a ((imCLM.hasFDerivAt.comp a
    ((L k).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt).const_mul 2)).mul_const I).cexp
  have h2 := (diagonalLinearMap (Fin n) ℝ ℂ).toContinuousLinearMap.hasFDerivAt.comp a h1
  have h3 : HasFDerivAt (fun b => T.gauge b z) _ a := h2
  rw [cderiv, h3.fderiv]
  ext k j
  rw [gauge, phaseMatrix, diagonal_mul_diagonal]
  rcases eq_or_ne k j with rfl | hk
  · have h4 : conj (T.potential v z k) = (T.potential v z k).re - (T.potential v z k).im * I := by
      apply Complex.ext <;> simp
    simp [L]
    linear_combination (2 * cexp (2 * (T.potential a z k).im * I) * (T.potential v z k).re) * I_sq +
      2 * cexp (2 * (T.potential a z k).im * I) * h4
  · simp [hk]

/-- **The entries of a holomorphic family of twisted forms** along the torus, up to exact ones, are
holomorphic sections. -/
theorem isTorusSection_entry {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x) {H : Subgroup (RelatorGroup g)}
    {i j : Fin n} (hi : ∀ γ ∈ H, σ γ i = i) (hj : ∀ γ ∈ H, σ γ j = j)
    {Λ : Submodule ℤ (Fin T.dim → ℂ)} {R : (Fin T.dim → ℂ) → H →* ℂ}
    (hR : ∀ a w (hw : PresentedGroup.mk _ w ∈ H), R a ⟨_, hw⟩ =
      (T.rep a).holonomy w i i * conj ((T.rep a).holonomy w j j)) {ψ : (Fin T.dim → ℂ) → ℂ}
    {φ : (Fin T.dim → ℂ) → ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hφ : ContDiffOn ℝ ∞ (uncurry φ) (univ ×ˢ upperHalfPlaneSet))
    (hf : ∀ a, IsAdjointDifferential h (T.rep a) (φ a))
    (hadd : ∀ l ∈ Λ, ∀ a, ∀ z ∈ upperHalfPlaneSet, φ (a + l) z i j = ψ l * φ a z i j)
    (hex : ∀ a v, ∃ e, IsAffineSection h (T.rep a) 0 e ∧ ∀ z ∈ upperHalfPlaneSet,
      cderiv (v, I • v) (fun b => φ b z) a -
        (cderiv (v, I • v) (fun b => T.gauge b z) a * (T.gauge a z)⁻¹ * φ a z -
          φ a z * (cderiv (v, I • v) (fun b => T.gauge b z) a * (T.gauge a z)⁻¹)) = dz e z) :
    IsTorusSection (ι.comp H.subtype) Λ (fun a z => T.potential a z i - T.potential a z j) R ψ
      fun a z => φ a z i j where
  contDiffOn := ((Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.restrictScalars
    ℝ).contDiff.comp_contDiffOn hφ
  differentiableOn a := (hf a).1 i j
  apply_moebius a γ z hz := by
    obtain ⟨γ, hγ⟩ := γ
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ γ
    have h1 := (T.isMonomial_rep a).entry_moebius hι (hf a) w hz i j
    rw [hi _ hγ, hj _ hγ] at h1
    rw [hR]
    exact h1
  apply_add := hadd
  exact a v := by
    obtain ⟨e, he, hez⟩ := hex a v
    refine ⟨fun z => e z i j, ((Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.restrictScalars
      ℝ).contDiff.comp_contDiffOn he.contDiffOn, fun γ z hz => ?_, fun z hz => ?_⟩
    · obtain ⟨γ, hγ⟩ := γ
      obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ γ
      have h1 := (T.isMonomial_rep a).conj_apply w (e z) i j
      have h2 : ι.comp (PresentedGroup.mk _) = FreeGroup.lift (markedGenerator h) :=
        FreeGroup.ext_hom _ _ fun x => by simpa [PresentedGroup.of] using hι x
      rw [hi _ hγ, hj _ hγ, ← equivariant_of_generators (Z := e) (h := h) (fun x w hw => by
        simpa using he.apply_moebius x w hw) w hz, ← h2] at h1
      rw [hR]
      exact h1
    · let L : Matrix (Fin n) (Fin n) ℂ →L[ℂ] ℂ :=
        (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
      have hd : DifferentiableAt ℝ (fun b => φ b z) a :=
        ((hφ.contDiffAt ((isOpen_univ.prod isOpen_upperHalfPlaneSet).mem_nhds
          ⟨mem_univ a, hz⟩)).comp (f := fun b => (b, z)) a
            (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
      have h1 := congrArg L (hez z hz)
      have hE : cderiv (v, I • v) (fun b => T.gauge b z) a * (T.gauge a z)⁻¹ =
          diagonal fun k => -(2 * conj (T.potential v z k)) := by
        rw [T.cderiv_gauge v a hz, Matrix.inv_eq_right_inv (T.gauge_mul_star a z), mul_assoc,
          T.gauge_mul_star, mul_one]
      rw [hE, map_sub, ← cderiv_clm L hd, ← (dz_clm L (he.differentiableAt hz)).1] at h1
      refine Eq.trans ?_ h1
      have h2 : L (diagonal (fun k => -(2 * conj (T.potential v z k))) * φ a z -
          φ a z * diagonal fun k => -(2 * conj (T.potential v z k))) =
          -(2 * conj (T.potential v z i)) * φ a z i j -
            φ a z i j * -(2 * conj (T.potential v z j)) := by
        show (_ - _ : Matrix (Fin n) (Fin n) ℂ) i j = _
        rw [Matrix.sub_apply, diagonal_mul, mul_diagonal]
      rw [h2, torusDeriv, map_sub]
      show _ = cderiv (v, I • v) (fun b => φ b z i j) a - _
      ring

end InducedTorus

end FurtherTheory.Faithful
