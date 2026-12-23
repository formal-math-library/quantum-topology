/-
Szegő kernels over the moduli space of flat connections of rank two.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.QuaternionRep
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Existence
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Symmetry
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.HarmonicPrimitive
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Cover

/-!
# Szegő kernels over the moduli space

The points of the moduli space of degree zero and rank two are flat bundles on the surface.  Those
with spinors, for the complex structure of a marking, form a subset, and off it the determinant of
the Szegő kernel at two points is a function on the moduli space.

## Main definitions

* `FurtherTheory.Faithful.surfaceHom`: the representation of the surface group of a point of the
  representation variety.
* `FurtherTheory.Faithful.szegoKernel`: the Szegő kernel of a representation.
* `FurtherTheory.Faithful.spinorLocus`: the classes with spinors.
* `FurtherTheory.Faithful.szegoDet`: the determinant of the Szegő kernel as a function of the class.
-/

open FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge Filter
open UpperHalfPlane (upperHalfPlaneSet)
open scoped MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

section Representation

variable {g n : ℕ} [NeZero n] (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n 0))

/-- The representation of the surface group of a point of the variety of degree zero. -/
def surfaceHom : RelatorGroup g →* Matrix.specialUnitaryGroup (Fin n) ℂ :=
  PresentedGroup.toGroup (f := fun x => ρ.1 (some x)) fun w hw => by
    rw [Set.mem_singleton_iff.1 hw, lift_variety, Deformation.centre_zero]

theorem surfaceHom_of (x : Fin g × Fin 2) :
    surfaceHom ρ (PresentedGroup.of x) = ρ.1 (some x) :=
  PresentedGroup.toGroup.of _

theorem surfaceHom_smul (k : ConjAct (Matrix.specialUnitaryGroup (Fin n) ℂ)) (γ : RelatorGroup g) :
    surfaceHom (k • ρ) γ = ConjAct.ofConjAct k * surfaceHom ρ γ * (ConjAct.ofConjAct k)⁻¹ :=
  DFunLike.congr_fun (PresentedGroup.ext (φ := surfaceHom (k • ρ))
    (ψ := (MulAut.conj (ConjAct.ofConjAct k)).toMonoidHom.comp (surfaceHom ρ)) fun x => by
      rw [surfaceHom_of, MonoidHom.comp_apply, surfaceHom_of]
      rfl) γ

/-- Every representation of the surface group is a point of the variety. -/
theorem surjective_surfaceHom : Function.Surjective (surfaceHom :
    centralHolonomyVariety g _ (specialUnitaryCentre n 0) → _) := fun σ => by
  obtain ⟨ρ, hρ⟩ := exists_variety (d := 0) (a := fun x => σ (PresentedGroup.of x)) (by
    rw [Deformation.centre_zero, ← map_one σ, ← PresentedGroup.one_of_mem
      (Set.mem_singleton (FreeGroup.mk (surfaceWord g)))]
    exact DFunLike.congr_fun (FreeGroup.ext_hom (FreeGroup.lift fun x => σ (PresentedGroup.of x))
      (σ.comp (PresentedGroup.mk _)) fun x => by simp [PresentedGroup.of]) _)
  exact ⟨ρ, PresentedGroup.ext fun x => by rw [surfaceHom_of, hρ]⟩

end Representation

section Kernel

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)}
  {ρ ρ' : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ} {S S' : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
  {k : Matrix (Fin 2) (Fin 2) ℂ}

open scoped Classical in
variable (ι ρ) in
/-- The Szegő kernel of a flat bundle; it is zero if there are spinors. -/
def szegoKernel : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
  if h : ∃ S, IsSzegoKernel ι ρ S then h.choose else 0

theorem HasNoSpinor.isSzegoKernel (h0 : HasNoSpinor ι ρ) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1) :
    IsSzegoKernel ι ρ (szegoKernel ι ρ) := by
  have h1 := h0.exists_isSzegoKernel h hfree
  rw [szegoKernel, dif_pos h1]
  exact h1.choose_spec

theorem szegoKernel_eq_zero (h0 : ¬ HasNoSpinor ι ρ) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1) : szegoKernel ι ρ = 0 :=
  dif_neg fun ⟨_, hS⟩ => h0 fun _ hs _ hz => hS.eq_zero_of_isSpinor h hfree hs hz

/-- **The Szegő kernel is unique.** -/
theorem IsSzegoKernel.eq (hS : IsSzegoKernel ι ρ S) (hS' : IsSzegoKernel ι ρ S')
    (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1) {z w : ℂ}
    (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet) : S z w = S' z w := by
  by_cases hne : ∀ γ, moebius (ι γ) w ≠ z
  · have h0 : HasNoSpinor ι ρ := fun s hs z hz => hS.eq_zero_of_isSpinor h hfree hs hz
    exact (hS.isDbarKernel.isPoleForm w hw).eq (hS'.isDbarKernel.isPoleForm w hw)
      differentiableOn_spinorFactor h h0.hasNoForm hw hz hne
  · push Not at hne
    obtain ⟨γ, rfl⟩ := hne
    rw [hS.orbit γ w hw, hS'.orbit γ w hw]

/-- The kernel of a conjugate representation. -/
theorem IsSzegoKernel.conjugate (hS : IsSzegoKernel ι ρ S) (hk : k * star k = 1)
    (hρ : ∀ γ, (ρ' γ).1 = k * (ρ γ).1 * star k) :
    IsSzegoKernel ι ρ' fun z w => k * S z w * star k := by
  have hk' : star k * k = 1 := mul_eq_one_comm.1 hk
  refine ⟨fun z hz w hw hn i j => ?_, fun x hx => ?_, fun γ z hz w hw => ?_, fun γ z hz w hw => ?_,
    fun γ w hw => ?_⟩
  · exact (entryCLM i j).differentiableAt.comp (z, w) (((differentiableAt_const k).mul
      (differentiableAt_of_entries (hS.differentiableAt z hz w hw hn))).mul
        (differentiableAt_const (star k)))
  · obtain ⟨B, hB, hBS⟩ := hS.pole x hx
    refine ⟨fun z w => k * B z w * star k, fun i j => ?_, hBS.mono fun p hp hn => ?_⟩
    · filter_upwards [eventually_all.2 fun i => eventually_all.2 (hB i)] with p hp
      exact (entryCLM i j).differentiableAt.comp p (((differentiableAt_const k).mul
        (differentiableAt_of_entries hp)).mul (differentiableAt_const (star k)))
    · rw [hp hn, mul_add, add_mul, mul_smul_comm, mul_one, smul_mul_assoc, hk]
  · rw [hS.left γ z hz w hw, hρ, mul_smul_comm, smul_mul_assoc]
    simp only [mul_assoc, ← mul_assoc (star k) k, hk', one_mul]
  · rw [hS.right γ z hz w hw, hρ, mul_smul_comm, smul_mul_assoc, star_mul, star_mul, star_star]
    simp only [mul_assoc, ← mul_assoc (star k) k, hk', one_mul]
  · rw [hS.orbit γ w hw, mul_zero, zero_mul]

/-- Conjugate representations both have spinors or none. -/
theorem HasNoSpinor.conjugate (h0 : HasNoSpinor ι ρ) (hk : k * star k = 1)
    (hρ : ∀ γ, (ρ' γ).1 = k * (ρ γ).1 * star k) : HasNoSpinor ι ρ' := fun s hs z hz => by
  have hk' : star k * k = 1 := mul_eq_one_comm.1 hk
  have h3 := h0 (fun z => (star k).mulVec (s z)) ⟨?_, fun γ z hz => ?_⟩ z hz
  · rw [← Matrix.one_mulVec (s z), ← hk, ← Matrix.mulVec_mulVec, h3, Matrix.mulVec_zero]
  · exact (Matrix.mulVecLin (star k)).toContinuousLinearMap.differentiable.comp_differentiableOn
      hs.differentiableOn
  · rw [hs.equivariant γ z hz, hρ, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← mul_assoc, ← mul_assoc, hk', one_mul]

end Kernel

section Moduli

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {ρ ρ' : centralHolonomyVariety g _ (specialUnitaryCentre 2 0)}

/-- The group of a marked surface acts freely. -/
theorem eq_one_of_moebius_markingHom (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) (γ : RelatorGroup g)
    (z : ℂ) (hz : z ∈ upperHalfPlaneSet) (e : moebius (markingHom h γ) z = z) : γ = 1 :=
  eq_one_of_moebius_eq_self (isProperCocompact_markingHom hg hh)
    (fun _ => isOfFinOrder_relatorGroup hg) hz e

/-- Points of the variety with one class are conjugate representations. -/
theorem exists_surfaceHom_eq_conj
    (e : (Quotient.mk'' ρ : SpecialUnitaryModuli g 2 0) = Quotient.mk'' ρ') :
    ∃ k : Matrix (Fin 2) (Fin 2) ℂ, k * star k = 1 ∧
      ∀ γ, (surfaceHom ρ' γ).1 = k * (surfaceHom ρ γ).1 * star k := by
  obtain ⟨k, rfl⟩ := Quotient.exact e.symm
  exact ⟨(ConjAct.ofConjAct k).1, Matrix.mem_unitaryGroup_iff.1 (ConjAct.ofConjAct k).2.1,
    fun γ => congrArg Subtype.val (surfaceHom_smul ρ k γ)⟩

/-- The classes of the flat bundles that have spinors for the complex structure of a marking. -/
def spinorLocus (h : SurfaceGroupExtension g →* SL(2, ℝ)) : Set (SpecialUnitaryModuli g 2 0) :=
  {m | ¬ HasNoSpinor (markingHom h) (surfaceHom (Quotient.out m))}

theorem mk_notMem_spinorLocus :
    Quotient.mk'' ρ ∉ spinorLocus h ↔ HasNoSpinor (markingHom h) (surfaceHom ρ) := by
  obtain ⟨k, hk, hk'⟩ := exists_surfaceHom_eq_conj (Quotient.out_eq' (Quotient.mk'' ρ))
  obtain ⟨l, hl, hl'⟩ := exists_surfaceHom_eq_conj (Quotient.out_eq' (Quotient.mk'' ρ)).symm
  exact not_not.trans ⟨fun h0 => h0.conjugate hk hk', fun h0 => h0.conjugate hl hl'⟩

/-- The determinant of the Szegő kernel at two points, as a function of the class. -/
def szegoDet (h : SurfaceGroupExtension g →* SL(2, ℝ)) (z w : ℂ) (m : SpecialUnitaryModuli g 2 0) :
    ℂ :=
  (szegoKernel (markingHom h) (surfaceHom (Quotient.out m)) z w).det

theorem szegoDet_mk (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    {S : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hS : IsSzegoKernel (markingHom h) (surfaceHom ρ) S)
    {z w : ℂ} (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet) :
    szegoDet h z w (Quotient.mk'' ρ) = (S z w).det := by
  have hp := isProperCocompact_markingHom hg hh
  have hfree := eq_one_of_moebius_markingHom hg hh
  obtain ⟨k, hk, hk'⟩ := exists_surfaceHom_eq_conj (Quotient.out_eq' (Quotient.mk'' ρ)).symm
  have h1 := hS.conjugate hk hk'
  have h2 : HasNoSpinor _ _ := fun s hs z hz => h1.eq_zero_of_isSpinor hp hfree hs hz
  rw [szegoDet, (h2.isSzegoKernel hp hfree).eq h1 hp hfree hz hw, Matrix.det_mul_right_comm, hk,
    one_mul]

theorem szegoDet_eq_zero (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) {m : SpecialUnitaryModuli g 2 0}
    (hm : m ∈ spinorLocus h) (z w : ℂ) : szegoDet h z w m = 0 := by
  rw [szegoDet, szegoKernel_eq_zero hm (isProperCocompact_markingHom hg hh)
    (eq_one_of_moebius_markingHom hg hh)]
  exact Matrix.det_zero

end Moduli

end FurtherTheory.Faithful

end
