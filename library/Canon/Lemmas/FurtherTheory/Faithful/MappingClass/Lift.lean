/-
Lifts to the prequantum line bundle: composition, inverses, and their action on sections.
-/
import Canon.Lemmas.FurtherTheory.Faithful.ComplexStructure.MappingClass
import Canon.Lemmas.FurtherTheory.Faithful.Sections.Basic
import Canon.Lemmas.Supplements.PrequantumIntegrality.Irreducible
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Lifts to the line bundle

The lifts of relations between points of the moduli space to automorphisms of the prequantum line
bundle compose and have inverses, and composition with a lift carries smooth sections to smooth
sections and covariant derivatives to covariant derivatives.  The conjugate of the lift of a twist
by a character with the lift of a mapping class is the lift of a twist.

## Main definitions

* `FurtherTheory.Faithful.symmLift`, `FurtherTheory.Faithful.transLift`: inverses and composites.

## Main results

* `FurtherTheory.Faithful.cov_comp_restrict`: the covariant derivative of a composite.
* `FurtherTheory.Faithful.exists_conjTwist`: conjugates of twists are twists.
-/

open FlatConnection Matrix QuantumRep.SUn
open scoped ContDiff Manifold MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}
  {R R' R'' : SpecialUnitaryModuli g n d → SpecialUnitaryModuli g n d → Prop}

/-- The inverse of a lift. -/
def symmLift (h : ∀ a b, R a b → R' b a) (Ψ : Q.BundleLift R) : Q.BundleLift R' where
  toHomeomorph := Ψ.toHomeomorph.symm
  map_smul c p := Ψ.toHomeomorph.injective (by
    rw [Ψ.map_smul c, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply])
  rel_proj p := h _ _ (by
    have := Ψ.rel_proj (Ψ.toHomeomorph.symm p)
    rwa [Homeomorph.apply_symm_apply] at this)
  restrict := Ψ.restrict.symm
  restrict_apply p := Ψ.toHomeomorph.injective (by
    rw [← Ψ.restrict_apply, Equiv.apply_symm_apply, Homeomorph.apply_symm_apply])
  contMDiff_restrict := Ψ.contMDiff_restrict_symm
  contMDiff_restrict_symm := Ψ.contMDiff_restrict
  map_θ p v := by
    have hd := mfderiv_comp (I' := 𝓡 (moduliDim g n + 1)) p
      (Ψ.contMDiff_restrict.mdifferentiableAt (by simp) (x := Ψ.restrict.symm p))
      (Ψ.contMDiff_restrict_symm.mdifferentiableAt (by simp) (x := p))
    rw [show Ψ.restrict ∘ Ψ.restrict.symm = id from funext Ψ.restrict.apply_symm_apply,
      mfderiv_id] at hd
    have hp : ∀ q, q = p → ∀ w : EuclideanSpace ℝ (Fin (moduliDim g n + 1)),
        Q.θ q w = Q.θ p w := by
      rintro q rfl w
      rfl
    exact (Ψ.map_θ (Ψ.restrict.symm p) _).symm.trans ((hp _ (Ψ.restrict.apply_symm_apply p) _).trans
      (congrArg (Q.θ p) (DFunLike.congr_fun hd v).symm))

/-- The composite of two lifts. -/
def transLift (h : ∀ a b c, R a b → R' b c → R'' a c) (Ψ : Q.BundleLift R)
    (Ψ' : Q.BundleLift R') : Q.BundleLift R'' where
  toHomeomorph := Ψ.toHomeomorph.trans Ψ'.toHomeomorph
  map_smul c p := by
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, Ψ.map_smul c, Ψ'.map_smul c]
  rel_proj p := h _ _ _ (Ψ.rel_proj p) (Ψ'.rel_proj _)
  restrict := Ψ.restrict.trans Ψ'.restrict
  restrict_apply p := by
    rw [Equiv.trans_apply, Ψ'.restrict_apply, Ψ.restrict_apply]
    rfl
  contMDiff_restrict := Ψ'.contMDiff_restrict.comp Ψ.contMDiff_restrict
  contMDiff_restrict_symm := Ψ.contMDiff_restrict_symm.comp Ψ'.contMDiff_restrict_symm
  map_θ p v := by
    have hd := mfderiv_comp (I' := 𝓡 (moduliDim g n + 1)) p
      (Ψ'.contMDiff_restrict.mdifferentiableAt (by simp) (x := Ψ.restrict p))
      (Ψ.contMDiff_restrict.mdifferentiableAt (by simp) (x := p))
    rw [Equiv.coe_trans, hd]
    exact (Ψ'.map_θ _ _).trans (Ψ.map_θ p v)

variable {k : ℕ+} {s : IrrTotal Q → ℂ}

/-- Composition with a lift keeps smooth sections. -/
theorem comp_restrict_mem_smoothSections (Ψ : Q.BundleLift R) (hs : s ∈ Q.smoothSections k) :
    s ∘ Ψ.restrict ∈ Q.smoothSections k :=
  ⟨hs.1.comp Ψ.contMDiff_restrict, fun c p q h => hs.2 c _ _ (by
    rw [Ψ.restrict_apply, Ψ.restrict_apply, ← h, Ψ.map_smul c])⟩

/-- The covariant derivative of the composite of a section with a lift. -/
theorem cov_comp_restrict (Ψ : Q.BundleLift R) (hs : s ∈ Q.smoothSections k) (p : IrrTotal Q)
    (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) :
    Q.cov k (s ∘ Ψ.restrict) p v = Q.cov k s (Ψ.restrict p)
      (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)) Ψ.restrict p v) := by
  have hc := mfderiv_comp p (hs.1.mdifferentiableAt (by simp) (x := Ψ.restrict p))
    (Ψ.contMDiff_restrict.mdifferentiableAt (by simp) (x := p))
  simp only [QuantumModuli.cov, covDeriv, hc, ← show _ = Q.θ p v from Ψ.map_θ p v]
  rfl

/-- The covariant derivative of a difference of smooth sections. -/
theorem cov_sub {s' : IrrTotal Q → ℂ} (hs : s ∈ Q.smoothSections k) (hs' : s' ∈ Q.smoothSections k)
    (p : IrrTotal Q) (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) :
    Q.cov k (s - s') p v = Q.cov k s p v - Q.cov k s' p v := by
  rw [eq_sub_iff_add_eq, ← Q.cov_add k (sub_mem hs hs').1 hs'.1, sub_add_cancel]

section Twist

variable {χ : Fin g × Fin 2 → ZMod n}

/-- The values at words of a representation twisted by a character. -/
theorem lift_twist [NeZero n] {ρ ρ' : centralHolonomyVariety g _ (specialUnitaryCentre n d)}
    (h : ∀ x, ρ'.1 (some x) = (specialUnitaryCentre n (χ x)).1 * ρ.1 (some x))
    (w : FreeGroup (Fin g × Fin 2)) :
    extensionHom ρ' (PresentedGroup.mk _ (FreeGroup.map some w)) =
      (specialUnitaryCentre n
        (FreeGroup.lift (fun x => Multiplicative.ofAdd (χ x)) w).toAdd).1 *
        extensionHom ρ (PresentedGroup.mk _ (FreeGroup.map some w)) := by
  have h0 : specialUnitaryCentre n 0 = 1 := by
    have := specialUnitaryCentre_add (n := n) 0 0
    rw [add_zero] at this
    exact left_eq_mul.1 this
  let A : FreeGroup (Fin g × Fin 2) →* specialUnitaryGroup (Fin n) ℂ :=
    { toFun := fun w => (specialUnitaryCentre n
        (FreeGroup.lift (fun x => Multiplicative.ofAdd (χ x)) w).toAdd).1 *
        extensionHom ρ (PresentedGroup.mk _ (FreeGroup.map some w))
      map_one' := by simp [h0]
      map_mul' := fun v w => by
        simp only [map_mul, toAdd_mul, specialUnitaryCentre_add]
        have hz := Subgroup.mem_center_iff.1 (specialUnitaryCentre n
          (FreeGroup.lift (fun x => Multiplicative.ofAdd (χ x)) w).toAdd).2
          (extensionHom ρ (PresentedGroup.mk _ (FreeGroup.map some v)))
        rw [Subgroup.coe_mul, mul_assoc, mul_assoc, ← mul_assoc _ (extensionHom ρ _), ← hz]
        simp only [mul_assoc] }
  refine DFunLike.congr_fun (show ((extensionHom ρ').comp (PresentedGroup.mk _)).comp
    (FreeGroup.map some) = A from FreeGroup.ext_hom _ _ fun x => ?_) w
  show extensionHom ρ' (PresentedGroup.mk _ (FreeGroup.map some (FreeGroup.of x))) =
    (specialUnitaryCentre n (FreeGroup.lift (fun x => Multiplicative.ofAdd (χ x))
      (FreeGroup.of x)).toAdd).1 * extensionHom ρ (PresentedGroup.mk _
        (FreeGroup.map some (FreeGroup.of x)))
  rw [FreeGroup.map.of, FreeGroup.lift_apply_of, toAdd_ofAdd]
  exact (PresentedGroup.toGroup.of ρ'.2.1).trans
    ((h x).trans (congrArg _ (PresentedGroup.toGroup.of ρ.2.1).symm))

/-- **Conjugates of twists are twists**: the lift of a twist, conjugated with the lift of a mapping
class, is the lift of the twist by the moved character. -/
theorem exists_conjTwist {α : SurfaceGroupExtension.centreAut g}
    (Ψ : Q.BundleLift fun m m' => m' = α • m) (Ψ' : Q.BundleLift (QuantumModuli.IsTwist χ)) :
    ∃ (χ' : Fin g × Fin 2 → ZMod n) (Ψ'' : Q.BundleLift (QuantumModuli.IsTwist χ')),
      ∀ p, Ψ''.restrict p = Ψ.restrict.symm (Ψ'.restrict (Ψ.restrict p)) := by
  have : NeZero n := ⟨Q.rank_pos.ne'⟩
  choose a ha using fun x : Fin g × Fin 2 =>
    exists_mk_map_some_eq (α.1 (PresentedGroup.of (some x)))
  refine ⟨fun x => (FreeGroup.lift (fun x => Multiplicative.ofAdd (χ x)) (a x)).toAdd,
    transLift (R := fun m m' => QuantumModuli.IsTwist χ (α • m) m') (R' := fun m m' => m = α • m')
      ?_ (transLift (fun a b c h h' => h ▸ h') Ψ Ψ') (symmLift (fun a b h => h) Ψ), fun p => rfl⟩
  rintro m _ m' ⟨ρ, ρ', hρ, hρ', h⟩ rfl
  refine ⟨α⁻¹ • ρ, α⁻¹ • ρ', ?_, ?_, fun x => ?_⟩
  · exact (congrArg (α⁻¹ • ·) hρ).trans (inv_smul_smul α m)
  · exact (congrArg (α⁻¹ • ·) hρ').trans (inv_smul_smul α m')
  · have hx : ∀ ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d), (α⁻¹ • ρ).1 (some x) =
        extensionHom ρ (PresentedGroup.mk _ (FreeGroup.map some (a x))) := fun ρ => by
      rw [ha, ← extensionHom_inv_smul]
      exact (PresentedGroup.toGroup.of (α⁻¹ • ρ).2.1).symm
    rw [hx, hx, lift_twist h]

end Twist

end FurtherTheory.Faithful
