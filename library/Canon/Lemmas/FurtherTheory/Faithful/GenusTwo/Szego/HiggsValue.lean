/-
The determinants of the Szegő kernel as functions of a representation.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.DetVariation
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Family

/-!
# Determinants of the Szegő kernel along curves of representations

## Main results

* `FurtherTheory.Faithful.IsSpinorFamily.isSzegoFamily`: the kernels of a smooth family of
  representations form a smooth family.
* `FurtherTheory.Faithful.hasDerivAt_det_szegoKernel`: the derivative of the determinant along a
  curve of irreducible representations.
-/

open Complex FlatConnection MeasureTheory Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped ComplexConjugate ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator Real

noncomputable section

namespace FurtherTheory.Faithful

section Family

variable {Γ : Type*} [Group Γ] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {q₀ v : P}
  {ι : Γ →* SL(2, ℝ)} {F : P → Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ}
  {S : P → ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} {p : ℂ → Matrix (Fin 2) (Fin 2) ℂ}

/-- The Szegő kernels of a smooth family of representations form a smooth family. -/
theorem IsSpinorFamily.isSzegoFamily {ι : P → Γ →* SL(2, ℝ)} (h : IsSpinorFamily univ q₀ ι F)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι q₀ γ) z = z → γ = 1)
    (hS : ∀ᶠ q in 𝓝 q₀, IsSzegoKernel (ι q) (F q) (S q)) : IsSzegoFamily ι F S q₀ := by
  have h0 : HasNoSpinor (ι q₀) (F q₀) := fun s hs z hz =>
    hS.self_of_nhds.eq_zero_of_isSpinor h.isProperCocompact hfree hs hz
  have hS' : ∀ᶠ q in 𝓝[univ] q₀, IsSzegoKernel (ι q) (F q) (S q) := by rwa [nhdsWithin_univ]
  refine ⟨hS, fun z hz w hw hn => contDiffAt_of_entries fun i k => ?_, fun x hx => ?_⟩
  · have := h.isSmoothWithin_szegoKernel hfree h0 hS' hz hw hn i k
    rw [univ_prod_univ] at this
    exact this.contDiffAt univ_mem
  · obtain ⟨B, hB, hBS⟩ := h.exists_contDiffAt_szegoKernel hfree h0 hS' hx
    rw [univ_prod_univ, nhdsWithin_univ] at hBS
    exact ⟨fun q z w => B (q, z, w), contDiffAt_of_entries hB, hBS⟩

/-- A change of gauge for generators is one for the group. -/
theorem gauge_of_closure {T : Set Γ} (hT : Subgroup.closure T = ⊤)
    (hF : ∀ γ, DifferentiableAt ℝ (fun q => (F q γ).1) q₀)
    (hpF : ∀ γ ∈ T, ∀ x ∈ upperHalfPlaneSet, p (moebius (ι γ) x) * (F q₀ γ).1 =
      fderiv ℝ (fun q => (F q γ).1) q₀ v + (F q₀ γ).1 * p x) (γ : Γ) :
    ∀ x ∈ upperHalfPlaneSet, p (moebius (ι γ) x) * (F q₀ γ).1 =
      fderiv ℝ (fun q => (F q γ).1) q₀ v + (F q₀ γ).1 * p x := by
  have hmul : ∀ a b : Γ, fderiv ℝ (fun q => (F q (a * b)).1) q₀ v =
      fderiv ℝ (fun q => (F q a).1) q₀ v * (F q₀ b).1 +
        (F q₀ a).1 * fderiv ℝ (fun q => (F q b).1) q₀ v := fun a b => by
    have h1 : (fun q => (F q (a * b)).1) = fun q => (F q a).1 * (F q b).1 := funext fun q => by
      rw [map_mul]
      rfl
    rw [h1]
    refine (congrArg (fun L : P →L[ℝ] _ => L v)
      ((hF a).hasFDerivAt.mul' (hF b).hasFDerivAt).fderiv).trans ?_
    simp [add_comm]
  have hone : ∀ a : Γ, (F q₀ a⁻¹).1 * (F q₀ a).1 = 1 := fun a => by
    rw [← Submonoid.coe_mul, ← map_mul, inv_mul_cancel, map_one, OneMemClass.coe_one]
  have hone' : fderiv ℝ (fun q => (F q 1).1) q₀ v = 0 := by simp
  induction (hT ▸ Subgroup.mem_top γ : γ ∈ Subgroup.closure T) using Subgroup.closure_induction with
  | mem a ha => exact hpF a ha
  | one =>
    intro x hx
    rw [map_one, map_one, moebius_one hx, hone', OneMemClass.coe_one, mul_one, one_mul, zero_add]
  | mul a b _ _ ha hb =>
    intro x hx
    rw [hmul, map_mul, map_mul, moebius_mul _ _ hx, Submonoid.coe_mul, ← mul_assoc,
      ha _ (moebius_mem _ hx), add_mul, mul_assoc (F q₀ a).1, hb x hx, mul_add, mul_assoc,
      add_assoc]
  | inv a _ ha =>
    intro x hx
    have h1 := congrArg (fun M => (F q₀ a⁻¹).1 * M * (F q₀ a⁻¹).1)
      (ha _ (moebius_mem (ι a⁻¹) hx))
    have h2 := congrArg (· * (F q₀ a⁻¹).1) (hmul a⁻¹ a)
    have h3 : (F q₀ a).1 * (F q₀ a⁻¹).1 = 1 := mul_eq_one_comm.1 (hone a)
    simp only [inv_mul_cancel, hone', zero_mul, add_mul, mul_assoc, h3, mul_one] at h2
    simp only [map_inv ι, moebius_moebius_inv _ hx, mul_add, add_mul, mul_assoc, h3, mul_one] at h1
    simp only [← mul_assoc, hone, one_mul] at h1 h2
    rw [map_inv ι, h1, ← add_assoc, ← h2, zero_add]

end Family

section Curve

variable {g : ℕ} {d : ZMod 2} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {ι : RelatorGroup g →* SL(2, ℝ)} {χ : ℂ → ℝ} {z w : ℂ} {γ : ℝ → IrreducibleRep g 2 d}
  {p : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {S : ℝ → ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
  {F : ℝ → RelatorGroup g →* Matrix.specialUnitaryGroup (Fin 2) ℂ}

/-- The values of a representation of the surface group at all elements. -/
theorem val_eq_holonomy {φ : RelatorGroup g →* Matrix.specialUnitaryGroup (Fin 2) ℂ}
    {ρ : IrreducibleRep g 2 d}
    (hφ : ∀ x, (φ (PresentedGroup.of x)).1 = ρ.holonomy (FreeGroup.of x))
    (u : FreeGroup (Fin g × Fin 2)) : (φ (PresentedGroup.mk _ u)).1 = ρ.holonomy u := by
  have h1 : φ.comp (PresentedGroup.mk _) = FreeGroup.lift fun x => ρ.1.1 (some x) :=
    FreeGroup.ext_hom _ _ fun x => by
      rw [FreeGroup.lift_apply_of]
      exact Subtype.ext ((hφ x).trans (by rw [IrreducibleRep.holonomy, FreeGroup.lift_apply_of]))
  exact congrArg Subtype.val (DFunLike.congr_fun h1 u)

/-- A smooth family of representations, for a fixed action. -/
theorem isSpinorFamily_of_isSmoothFamilyAt {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {q₀ : P} {F : P → IrreducibleRep g 2 d}
    {φ : P → RelatorGroup g →* Matrix.specialUnitaryGroup (Fin 2) ℂ} (hpc : IsProperCocompact ι)
    (hφ : ∀ q x, (φ q (PresentedGroup.of x)).1 = (F q).holonomy (FreeGroup.of x))
    (hF : IsSmoothFamilyAt 𝓘(ℝ, P) F q₀) : IsSpinorFamily univ q₀ (fun _ => ι) φ := by
  refine ⟨mem_univ _, hpc, fun a i k => ⟨fun _ => ι a i k, contDiffAt_const, fun _ _ => rfl⟩,
    fun a i k => ⟨fun q => (φ q a).1 i k, ?_, fun _ _ => rfl⟩⟩
  obtain ⟨u, rfl⟩ := PresentedGroup.mk_surjective _ a
  simp only [val_eq_holonomy (hφ _)]
  exact (hF.contMDiffAt_holonomy u i k).contDiffAt

/-- **The derivative of the determinant of the Szegő kernel** along a curve of irreducible
representations. -/
theorem hasDerivAt_det_szegoKernel (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x)
    (hpc : IsProperCocompact ι) (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hχ : IsCutoff ι χ) (hγ : IsSmoothRepCurve γ)
    (hF : ∀ t x, (F t (PresentedGroup.of x)).1 = (γ t).holonomy (FreeGroup.of x))
    (hS : ∀ᶠ t in 𝓝 0, IsSzegoKernel ι (F t) (S t))
    (hp : IsAffineSection h (γ 0) (fun x => velocity γ (FreeGroup.of x)) p)
    (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet) (hn : ∀ γ, moebius (ι γ) w ≠ z) :
    HasDerivAt (fun t => (S t z w).det) (higgsPairing χ (szegoHiggs (S 0) z w) p) 0 := by
  have hfam : IsSpinorFamily univ (0 : ℝ) (fun _ => ι) F :=
    isSpinorFamily_of_isSmoothFamilyAt hpc hF (isSmoothRepCurve_iff.1 hγ 0)
  have hS' := hfam.isSzegoFamily hfree hS
  have hFd : ∀ a, DifferentiableAt ℝ (fun t => (F t a).1) 0 := fun a =>
    (contDiffAt_of_entries fun i k => by
      obtain ⟨f, hf, hFf⟩ := hfam.exists_rep a i k
      exact hf.congr_of_eventuallyEq (Eventually.of_forall fun q => hFf q (mem_univ q)))
        |>.differentiableAt (by simp)
  have hA : DifferentiableAt ℝ (fun t => S t z w) 0 :=
    (ContDiffAt.comp (g := fun y : ℝ × ℂ × ℂ => S y.1 y.2.1 y.2.2) (f := fun q : ℝ => (q, z, w)) 0
      (hS'.contDiffAt z hz w hw hn) (by fun_prop)).differentiableAt (by simp)
  have key := hS'.fderiv_det (v := 1) hpc hχ hfree hFd hp.contDiffOn (gauge_of_closure
    (T := range PresentedGroup.of) (PresentedGroup.closure_range_of _) hFd ?_) hz hw hn
  · exact key ▸ (differentiableAt_det hA).hasFDerivAt.hasDerivAt
  · rintro _ ⟨x, rfl⟩ y hy
    have h1 : (Matrix.of fun i j => deriv (fun t => (γ t).holonomy (FreeGroup.of x) i j) 0) =
        fderiv ℝ (fun t => (F t (PresentedGroup.of x)).1) 0 1 := Matrix.ext fun i j => by
      simp only [← hF]
      exact (hasFDerivAt_entry (hFd _) i j).hasDerivAt.deriv
    have h2 : star (F 0 (PresentedGroup.of x)).1 * (F 0 (PresentedGroup.of x)).1 = 1 :=
      Matrix.mem_unitaryGroup_iff'.1 (F 0 (PresentedGroup.of x)).2.1
    rw [hι, hp.apply_moebius x y hy, velocity, h1, ← hF, add_mul, mul_assoc, h2, mul_one, mul_assoc,
      h2, mul_one]

end Curve

end FurtherTheory.Faithful
