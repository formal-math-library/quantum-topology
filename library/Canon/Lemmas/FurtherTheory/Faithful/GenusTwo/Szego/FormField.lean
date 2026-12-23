/-
Fields of twisted holomorphic forms from Szegő kernels.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.HiggsFrame
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Diagonal
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.ModuliFamily

/-!
# The field of constant terms of the Szegő kernels

The constant term of the Szegő kernel on the diagonal is a twisted holomorphic one-form.  It is a
field over the flat bundles without spinors, and so it gives a one-form on the moduli space.

## Main results

* `FurtherTheory.Faithful.isVarietyForm_of_moebius`
* `FurtherTheory.Faithful.isHiggsField_szegoDiagonal`
* `FurtherTheory.Faithful.isEntrySmoothAt_szegoDiagonal`
-/

open FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge Filter Function Set Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)}

/-- A function with the law of one-forms with values in the endomorphisms of a flat bundle. -/
theorem isVarietyForm_of_moebius (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    {ρ : centralHolonomyVariety g _ (specialUnitaryCentre 2 0)} {b : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hb : DifferentiableOn ℂ b upperHalfPlaneSet)
    (hγ : ∀ γ, ∀ z ∈ upperHalfPlaneSet, b (moebius (markingHom h γ) z) =
      automorphyFactor (markingHom h γ) z ^ 2 •
        ((surfaceHom ρ γ).1 * b z * star (surfaceHom ρ γ).1)) : IsVarietyForm h ρ b := by
  refine ⟨hb, fun x z hz => ?_⟩
  have h1 := hγ (PresentedGroup.of x) z hz
  rw [markingHom_of hg hh, surfaceHom_of] at h1
  rw [h1, deriv_moebius_eq _ hz, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero 2 (automorphyFactor_ne_zero _ hz)), one_smul]

/-- The constant terms of conjugate kernels are conjugate. -/
theorem szegoDiagonal_conj {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)}
    {ρ ρ' : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ} {S S' : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hS : IsSzegoKernel ι ρ S) (hS' : IsSzegoKernel ι ρ' S') (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    {k : Matrix (Fin 2) (Fin 2) ℂ} (hk : k * star k = 1)
    (hρ : ∀ γ, (ρ' γ).1 = k * (ρ γ).1 * star k) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    szegoDiagonal S' z = k * szegoDiagonal S z * star k := by
  refine tendsto_nhds_unique (hS'.tendsto_szegoDiagonal hz) ((((tendsto_const_nhds (x := k)).mul
    (hS.tendsto_szegoDiagonal hz)).mul (tendsto_const_nhds (x := star k))).congr' ?_)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds hz)] with x hx
  rw [hS'.eq (hS.conjugate hk hρ) h hfree hx hz, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
    mul_one, hk]

/-- **The field of constant terms** over the classes without spinors. -/
theorem isHiggsField_szegoDiagonal (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) :
    IsHiggsField h (Subtype.val ⁻¹' (spinorLocus h)ᶜ) fun ρ : IrreducibleRep g 2 0 =>
      szegoDiagonal (szegoKernel (markingHom h) (surfaceHom ρ.1)) := by
  have hp := isProperCocompact_markingHom hg hh
  have hfree := eq_one_of_moebius_markingHom hg hh
  have hS : ∀ ρ : centralHolonomyVariety g _ (specialUnitaryCentre 2 0),
      Quotient.mk'' ρ ∈ (spinorLocus h)ᶜ →
      IsSzegoKernel (markingHom h) (surfaceHom ρ) (szegoKernel (markingHom h) (surfaceHom ρ)) :=
    fun ρ hρ => (mk_notMem_spinorLocus.1 hρ).isSzegoKernel hp hfree
  refine isHiggsField_of_isVarietyForm (fun ρ hρ => isVarietyForm_of_moebius hg hh (fun z hz =>
    ((hS ρ hρ).differentiableAt_szegoDiagonal hz).differentiableWithinAt) fun γ z hz =>
      (hS ρ hρ).szegoDiagonal_moebius γ hz) (fun ρ hρ z hz =>
        (hS ρ hρ).trace_szegoDiagonal hp hfree hz) fun ρ hρ k z hz => ?_
  have e : (Quotient.mk'' (ConjAct.toConjAct k • ρ) : SpecialUnitaryModuli g 2 0) =
    Quotient.mk'' ρ := Quotient.sound ⟨ConjAct.toConjAct k, rfl⟩
  exact szegoDiagonal_conj (hS ρ hρ) (hS (ConjAct.toConjAct k • ρ) (e ▸ hρ)) hp hfree
    (Matrix.mem_unitaryGroup_iff.1 k.2.1)
      (fun γ => congrArg Subtype.val (surfaceHom_smul ρ (ConjAct.toConjAct k) γ)) hz

/-- **The constant terms are smooth** in the marking, the matrix entries of the representation and
the point of the half-plane together. -/
theorem isEntrySmoothAt_szegoDiagonal {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} (hg : 2 ≤ g) (hh : ∀ z, IsTeichmullerPoint (h z))
    {z : T} (hs : ∀ x i j, ContDiffAt ℝ ∞ (fun z => (markedGenerator (h z) x).1 i j) z)
    {ρ : centralHolonomyVariety g _ (specialUnitaryCentre 2 0)}
    (hρ : Quotient.mk'' ρ ∉ spinorLocus (h z)) {x : ℂ} (hx : x ∈ upperHalfPlaneSet) :
    IsEntrySmoothAt (fun (y : T × ℂ) ρ =>
      szegoDiagonal (szegoKernel (markingHom (h y.1)) (surfaceHom ρ)) y.2) (z, x) ρ := by
  have : Nonempty (centralHolonomyVariety g _ (specialUnitaryCentre 2 0)) := ⟨ρ⟩
  have hr : LeftInverse (invFun entries) (entries : centralHolonomyVariety g _
    (specialUnitaryCentre 2 0) → _) := leftInverse_invFun injective_entries
  have hF := isSpinorFamily_surfaceHom hg hh hs hr ρ
  have h0 : HasNoSpinor (markingHom (h z)) (surfaceHom (invFun entries (entries ρ))) := by
    rw [hr ρ]
    exact mk_notMem_spinorLocus.1 hρ
  obtain ⟨B, hB, hBS⟩ := hF.exists_contDiffAt_szegoKernel (eq_one_of_moebius_markingHom hg (hh z))
    h0 ((hF.eventually_hasNoSpinor h0).mono fun y hy => hy.isSzegoKernel
      (isProperCocompact_markingHom hg (hh y.1)) (eq_one_of_moebius_markingHom hg (hh y.1))) hx
  have hB := contDiffAt_of_entries hB
  refine ⟨fun y => B ((y.1.1, y.2), y.1.2, y.1.2), ContDiffAt.comp (g := B)
    (f := fun y : (T × ℂ) × (Fin g × Fin 2 → Fin 2 → Fin 2 → ℂ) => ((y.1.1, y.2), y.1.2, y.1.2)) _
      hB (by fun_prop), ?_⟩
  have hc : Continuous fun p : (T × centralHolonomyVariety g _ (specialUnitaryCentre 2 0)) ×
      ℂ × ℂ => (((p.1.1, entries p.1.2), p.2) : (T × _) × ℂ × ℂ) :=
    ((continuous_fst.comp continuous_fst).prodMk (continuous_entries.comp
      (continuous_snd.comp continuous_fst))).prodMk continuous_snd
  have h1 := hc.tendsto ((z, ρ), x, x)
  have h2 : ∀ᶠ p : (T × centralHolonomyVariety g _ (specialUnitaryCentre 2 0)) × ℂ × ℂ in
      𝓝 ((z, ρ), x, x), ContinuousAt (fun p : (T × _) × ℂ × ℂ =>
        B ((p.1.1, entries p.1.2), p.2.1, p.2.2)) p :=
    (h1.eventually ((hB.of_le (by norm_cast) : ContDiffAt ℝ 1 _ _).eventually (by simp))).mono
      fun p hp => ContinuousAt.comp (g := B) hp.continuousAt hc.continuousAt
  have h3 := eventually_szegoDiagonal_eq (q₀ := (z, ρ)) (z := x)
    (S := fun y => szegoKernel (markingHom (h y.1)) (surfaceHom y.2))
    (B := fun y z w => B ((y.1, entries y.2), z, w)) h2
    (((tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1 (Eventually.of_forall fun p =>
      (⟨⟨mem_univ _, mem_range_self _⟩, mem_univ _⟩ : _ ∈ (univ ×ˢ varietyEntries g 2 0) ×ˢ
        univ))).eventually hBS).mono fun p hp hne => by simpa only [hr p.1.2] using hp hne)
  have h4 : Tendsto (fun y : (T × ℂ) × centralHolonomyVariety g _ (specialUnitaryCentre 2 0) =>
    ((y.1.1, y.2), y.1.2)) (𝓝 ((z, x), ρ)) (𝓝 ((z, ρ), x)) := Continuous.tendsto (by fun_prop) _
  exact h4.eventually h3

end FurtherTheory.Faithful

end
