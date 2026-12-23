/-
Twisted holomorphic forms that are periodic along a torus of representations.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Induction
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Resonance
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.TorusEntries

/-!
# Periodic forms along a torus

The holomorphic forms of a vector field that is periodic along a torus of monomial representations,
up to twists and constants, are periodic up to conjugation with diagonal matrices.  If the entries
off the diagonal are zero as soon as they have a zero, the same holds for the field.

## Main results

* `FurtherTheory.Faithful.IsTangentForm.eqOn_conjugate_twist`: the forms at a twist;
* `FurtherTheory.Faithful.InducedTorus.apply_eq_zero`: periodic families of forms with a zero.
-/

open Complex FlatConnection Function Matrix QuantumRep.SUn Set LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {ρ : IrreducibleRep g n d}
  [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
  {v v' : EuclideanSpace ℝ (Fin (moduliDim g n))} {b b' : ℂ → Matrix (Fin n) (Fin n) ℂ}

namespace IsTangentForm

/-- Real multiples of the forms of tangent vectors. -/
theorem real_smul (hb : IsTangentForm h ρ v b) (r : ℝ) :
    IsTangentForm h ρ (r • v) fun z => (r : ℂ) • b z := by
  obtain ⟨L, c, P, hL, rfl, hP, hd⟩ := hb
  refine ⟨L, r • c, fun z => (r : ℂ) • P z, hL, map_smul L r c, ?_, fun z hz => ?_⟩
  · convert hP.const_smul r using 1
    funext x
    exact (Complex.coe_smul r (c.1 (FreeGroup.of x))).symm
  · exact (dz_const_smul (r : ℂ) (hP.differentiableAt hz)).1.trans (by rw [hd z hz])

variable (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)

include hg hh

/-- Complex multiples of the forms of tangent vectors. -/
theorem complex_smul {J} (hJ : IsRotationBy (IsHarmonicPair h hh ρ.toModuli) J)
    (hb : IsTangentForm h ρ v b) (c : ℂ) :
    IsTangentForm h ρ (c.re • v + c.im • J v) fun z => c • b z := by
  have h1 := (hb.real_smul c.re).sub ((hb.I_smul hg hh hJ).real_smul (-c.im))
  convert h1 using 1
  · rw [neg_smul, sub_neg_eq_add]
  · funext z
    nth_rw 1 [← re_add_im c]
    rw [ofReal_neg, neg_smul, sub_neg_eq_add, smul_smul, ← add_smul]

/-- The holomorphic forms at a representation that is conjugate to a twist. -/
theorem eqOn_conjugate_twist [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)]
    (hA : IsModuliAtlas g n d) {J : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))
      →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hJ : ∀ m, IsRotationBy (IsHarmonicPair h hh m) (J m)) {χ : Fin g × Fin 2 → ZMod n}
    {k : specialUnitaryGroup (Fin n) ℂ} {c : ℂ} {ρ' : IrreducibleRep g n d}
    (hρ : ρ' = Faithful.conjugate k (twistRep χ ρ)) (hf : IsAdjointDifferential h ρ b)
    (hf' : IsAdjointDifferential h ρ' b') (hb : IsTangentForm h ρ v b)
    (hb' : IsTangentForm h ρ' (complexMul (fun m v => J m v) (twistModuli χ ρ.toModuli) c
      (dSelf (𝓡 (moduliDim g n)) (twistModuli χ) ρ.toModuli v)) b') :
    EqOn b' (fun z => c • (k.1 * b z * star k.1)) upperHalfPlaneSet := by
  subst hρ
  have hg' : 0 < g := by lia
  obtain ⟨L, hL⟩ := hA.exists_isTangentMap hg' (Faithful.conjugate k (twistRep χ ρ))
  have h1 := ((hb.twist hA hg' χ).complex_smul hg hh (J := J (twistModuli χ ρ.toModuli))
    (toModuli_twistRep χ ρ ▸ hJ _) c).conjugate k hL
  have hd := differentiableOn_of_isAdjointDifferential hf
  have h2 := hb'.eqOn hg hh h1 (differentiableOn_of_isAdjointDifferential hf')
    (((hd.const_smul c).const_mul k.1).mul_const (star k.1))
  exact fun z hz => (h2 hz).trans (by beta_reduce; rw [Matrix.mul_smul, Matrix.smul_mul])

end IsTangentForm

/-- The entries of a conjugate under a diagonal unitary matrix. -/
theorem phaseMatrix_conj_apply (θ : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    (phaseMatrix θ * A * star (phaseMatrix θ)) i j = exp ((θ i - θ j) * I) * A i j := by
  rw [star_phaseMatrix, phaseMatrix, phaseMatrix, mul_diagonal, diagonal_mul, mul_right_comm,
    ← exp_add]
  push_cast
  ring_nf

section Torus

variable {σ : RelatorGroup g →* Equiv.Perm (Fin n)} {ρ₀ : IrreducibleRep g n d}
  {ι : RelatorGroup g →* SL(2, ℝ)} (T : InducedTorus ι σ ρ₀) {H : Subgroup (RelatorGroup g)}
  {Λ : Submodule ℤ (Fin T.dim → ℂ)}

omit [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)] in
/-- The diagonal entries of a monomial representation have absolute value one. -/
theorem IsMonomial.apply_mul_conj (hρ : IsMonomial ρ σ) {w : FreeGroup (Fin g × Fin 2)}
    (hw : σ (PresentedGroup.mk _ w) = 1) (i : Fin n) :
    ρ.holonomy w i i * conj (ρ.holonomy w i i) = 1 := by
  have h1 := hρ.conj_apply w 1 i i
  rw [mul_one, ρ.holonomy_mul_star, hw] at h1
  simpa using h1.symm

omit [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)] in
/-- **Periodic families of twisted forms with a zero**: if the entries off the diagonal are zero as
soon as they have a zero and their constants are no phases of certain points, then a family with a
zero, with such constants, is zero. -/
theorem InducedTorus.apply_eq_zero (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x)
    (hpc : IsProperCocompact (ι.comp H.subtype)) (hσ : ∀ γ ∈ H, σ γ = 1)
    (hΛ : Submodule.span ℝ (Λ : Set (Fin T.dim → ℂ)) = ⊤)
    {R : Fin n → Fin n → (Fin T.dim → ℂ) → H →* ℂ}
    (hR : ∀ i j a w (hw : PresentedGroup.mk _ w ∈ H), R i j a ⟨_, hw⟩ =
      (T.rep a).holonomy w i i * conj ((T.rep a).holonomy w j j)) {B : Set ℂ}
    (hkey : ∀ i j, i ≠ j → ∀ ψ : (Fin T.dim → ℂ) → ℂ, (∀ l ∈ Λ, ‖ψ l‖ = 1) →
      (∀ y ∈ upperHalfPlaneSet, y ∈ B →
        ¬IsResonant Λ (fun a z => T.potential a z i - T.potential a z j) ψ y) →
      ∀ f, IsTorusSection (ι.comp H.subtype) Λ (fun a z => T.potential a z i - T.potential a z j)
        (R i j) ψ f → (∀ z ∈ upperHalfPlaneSet, f 0 z = 0) →
      ∀ a, ∀ z ∈ upperHalfPlaneSet, f a z = 0)
    {φ : (Fin T.dim → ℂ) → ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hφ : ContDiffOn ℝ ∞ (uncurry φ) (univ ×ˢ upperHalfPlaneSet))
    (hf : ∀ a, IsAdjointDifferential h (T.rep a) (φ a))
    (hex : ∀ a v, ∃ e, IsAffineSection h (T.rep a) 0 e ∧ ∀ z ∈ upperHalfPlaneSet,
      cderiv (v, I • v) (fun b => φ b z) a -
        (cderiv (v, I • v) (fun b => T.gauge b z) a * (T.gauge a z)⁻¹ * φ a z -
          φ a z * (cderiv (v, I • v) (fun b => T.gauge b z) a * (T.gauge a z)⁻¹)) = dz e z)
    {S : Type*} {vec : S → Fin T.dim → ℂ} {θ : S → Fin n → ℝ} {c : S → ℂ} (hc : ∀ s, ‖c s‖ = 1)
    (hvec : ∀ l ∈ Λ, ∃ s, vec s = l) (hvecΛ : ∀ s, vec s ∈ Λ)
    (hadd : ∀ s a, ∀ z ∈ upperHalfPlaneSet,
      φ (a + vec s) z = c s • (phaseMatrix (θ s) * φ a z * star (phaseMatrix (θ s))))
    (hgen : ∀ i j, i ≠ j → ∀ y ∈ upperHalfPlaneSet, y ∈ B → ∃ s, c s * exp ((θ s i - θ s j) * I) ≠
      phaseAt (fun z => T.potential (vec s) z i - T.potential (vec s) z j) y)
    (h0 : ∀ z ∈ upperHalfPlaneSet, φ 0 z = 0) (a : Fin T.dim → ℂ) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) : φ a z = 0 := by
  have hS : Nonempty S := let ⟨s, _⟩ := hvec 0 Λ.zero_mem; ⟨s⟩
  choose! s hs using hvec
  have hadd' : ∀ s a, ∀ z ∈ upperHalfPlaneSet, ∀ i j,
      φ (a + vec s) z i j = c s * exp ((θ s i - θ s j) * I) * φ a z i j := fun s a z hz i j => by
    rw [hadd s a z hz, Matrix.smul_apply, phaseMatrix_conj_apply, smul_eq_mul, mul_assoc]
  have hψ : ∀ i j l, ‖c (s l) * exp ((θ (s l) i - θ (s l) j) * I)‖ = 1 := fun i j l => by
    rw [norm_mul, hc, ← ofReal_sub, norm_exp_ofReal_mul_I, one_mul]
  have hsec : ∀ i j R', (∀ a w (hw : PresentedGroup.mk _ w ∈ H), R' a ⟨_, hw⟩ =
      (T.rep a).holonomy w i i * conj ((T.rep a).holonomy w j j)) →
        IsTorusSection (ι.comp H.subtype) Λ (fun a z => T.potential a z i - T.potential a z j) R'
        (fun l => c (s l) * exp ((θ (s l) i - θ (s l) j) * I)) fun a z => φ a z i j :=
    fun i j R' hR' => T.isTorusSection_entry hι (fun γ hγ => by simp [hσ γ hγ])
      (fun γ hγ => by simp [hσ γ hγ]) hR' hφ hf (fun l hl a z hz => by
        rw [← hadd' _ _ z hz, hs l hl]) hex
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · have h1 := hsec i i 1 fun a w hw =>
      ((T.isMonomial_rep a).apply_mul_conj (hσ _ hw) i).symm
    have h2 : (fun a z => T.potential a z i - T.potential a z i) = 0 :=
      funext fun a => funext fun z => sub_self _
    rw [h2] at h1
    exact h1.apply_eq_zero hpc hΛ (fun l _ => hψ i i l) hz (by rw [h0 z hz]; rfl) a
  · by_contra hne
    refine hne (hkey i j hij _ (fun l _ => hψ i j l) (fun y hy hyB => ?_) _
      (hsec i j _ (hR i j)) (fun z hz => by rw [h0 z hz]; rfl) a z hz)
    obtain ⟨t, ht⟩ := hgen i j hij y hy hyB
    refine fun h1 => ht (Eq.trans ?_ (h1 _ (hvecΛ t)))
    have h2 := hadd' t a z hz i j
    rw [← hs _ (hvecΛ t), hadd' _ a z hz] at h2
    exact (mul_right_cancel₀ hne h2).symm

end Torus

end FurtherTheory.Faithful
