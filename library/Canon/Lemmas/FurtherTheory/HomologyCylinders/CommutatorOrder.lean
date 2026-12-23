/-
Two homology cylinders whose commutator has infinite order modulo surgeries along claspers.
-/
import Canon.FiniteTypeFoundations.CylinderLie.YEquivalence
import Canon.Lemmas.FurtherTheory.HomologyCylinders.QuadraticShift
import Canon.Lemmas.FurtherTheory.HomologyCylinders.SurgeryInvariant

/-!
# A commutator of homology cylinders of infinite order

The mapping cylinders of two pushes of the rim are invertible homology cylinders.  They conjugate
the representations of the closed surface, and representations of class three show that no power of
their commutator is `Y_k`-equivalent to the product, for any `k ≥ 3`.

## Main results

* `FurtherTheory.HomologyCylinders.exists_commutator_forall_pow_not_yEquivalent`.
-/

open FiniteTypeFoundations CylinderLie Cobordism
open scoped commutatorElement

noncomputable section

namespace FurtherTheory.HomologyCylinders

variable {g : ℕ} {G : Type*} [Group G]

/-- The mapping cylinder of a homeomorphism which acts trivially on the first homology is
invertible. -/
theorem exists_unit_isConjugation {τ : PathTransport (standardSurface g) G} {p : standardSurface g}
    {x : G} {φ : standardSurface g ≃ₜ standardSurface g}
    (hp : max |(p : Space) 0| |(p : Space) 1| = 1) (hφ : FixesRim φ)
    (h1 : firstHomologyMap (φ : C(standardSurface g, standardSurface g)) = LinearMap.id)
    (hx : ∀ w : Path p p, τ.toFun (w.map φ.continuous) = x * τ.toFun w * x⁻¹) :
    ∃ c : (Cylinder g)ˣ, IsConjugation τ p x c ∧ IsConjugation τ p x⁻¹ ↑c⁻¹ := by
  have h1' : firstHomologyMap (φ.symm : C(standardSurface g, standardSurface g)) = LinearMap.id :=
    LinearMap.ext fun c => by
      have h := firstHomologyMap_leftInverse (u := (φ : C(standardSurface g, standardSurface g)))
        (v := (φ.symm : C(standardSurface g, standardSurface g))) (fun q => φ.symm_apply_apply q) c
      rwa [h1] at h
  have hinv : ∀ {φ ψ : standardSurface g ≃ₜ standardSurface g} (hφ : FixesRim φ) (hψ : FixesRim ψ),
      φ.trans ψ = Homeomorph.refl _ → CobordismClass.comp (CobordismClass.mk (mappingCylinder φ hφ))
        (CobordismClass.mk (mappingCylinder ψ hψ)) = (1 : Cylinder g).1 := fun hφ hψ e => by
    refine (CobordismClass.comp_mk (isComposite_mappingCylinder hφ hψ)).trans ?_
    simp only [e]
    exact Quot.sound equivalent_mappingCylinder_refl
  refine ⟨⟨.mk (mappingCylinder φ hφ) (isHomologyCylinder_mappingCylinder hφ h1),
    .mk (mappingCylinder φ.symm hφ.symm) (isHomologyCylinder_mappingCylinder hφ.symm h1'),
    Subtype.ext (hinv hφ.symm hφ φ.symm_trans_self),
    Subtype.ext (hinv hφ hφ.symm φ.self_trans_symm)⟩,
    ⟨φ, hφ, rfl, hx⟩, φ.symm, hφ.symm, rfl, fun w => ?_⟩
  have hp' := hφ.symm p hp
  have h2 := hx ((w.map φ.symm.continuous).cast hp'.symm hp'.symm)
  have h3 : τ.toFun ((w.map φ.symm.continuous).cast hp'.symm hp'.symm) =
      τ.toFun (w.map φ.symm.continuous) := τ.toFun_congr _ _ fun _ => rfl
  have h4 : τ.toFun (((w.map φ.symm.continuous).cast hp'.symm hp'.symm).map φ.continuous) =
      τ.toFun w := τ.toFun_congr _ _ fun t => φ.apply_symm_apply (w t)
  rw [h4, h3] at h2
  rw [h2]
  group

/-- **A commutator of infinite order**: in genus two and more there are two invertible homology
cylinders such that no power of their commutator is `Y_k`-equivalent to the product, for any
`k ≥ 3`. -/
theorem exists_commutator_forall_pow_not_yEquivalent (hg : 2 ≤ g) :
    ∃ x y : (Cylinder g)ˣ, ∀ n : ℕ, n ≠ 0 → ∀ k, 3 ≤ k →
      ¬ YEquivalent k ((⁅x, y⁆ : (Cylinder g)ˣ) ^ n : Cylinder g) 1 := by
  obtain ⟨p, τ, hp, h⟩ :=
    exists_pushes_transport hg (⟨1, 0, 0, 0⟩ : QuadraticShift) ⟨0, 1, 0, 0⟩
  obtain ⟨⟨w, hw⟩, φ, hφ, h1, hφ'⟩ := h _ (.inl rfl)
  obtain ⟨-, ψ, hψ, h2, hψ'⟩ := h _ (.inr rfl)
  obtain ⟨x, hx, hx'⟩ := exists_unit_isConjugation hp hφ h1 hφ'
  obtain ⟨y, hy, hy'⟩ := exists_unit_isConjugation hp hψ h2 hψ'
  refine ⟨x, y, fun n hn k hk he => hn ?_⟩
  have hc := (((hx.mul hp hy).mul hp hx').mul hp hy').pow hp n
  obtain ⟨M, hM, hcyl⟩ := ((x * y * ↑x⁻¹ * ↑y⁻¹ : Cylinder g) ^ n).2
  have he' : YkEquivalent k (Quot.mk _ M : CobordismClass g g) (Quot.mk _ (Cobordism.identity g)) :=
    hM ▸ he
  have h3 := hc.commute hp hM ((he'.extendsTo_iff_three (by omega) hk
    QuadraticShift.lowerCentralSeries_eq_bot hcyl _).2 (extendsTo_identity τ)) w
  have hpow : ∀ n : ℕ, ((⟨1, 0, 0, 0⟩ : QuadraticShift) * ⟨0, 1, 0, 0⟩ * ⟨1, 0, 0, 0⟩⁻¹ *
      ⟨0, 1, 0, 0⟩⁻¹) ^ n = ⟨0, 0, 2 * n, n⟩ := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, ih]
      ext <;> simp only [QuadraticShift.mul_def, QuadraticShift.inv_def] <;> push_cast <;> ring
  rw [hpow, hw] at h3
  have h4 := congrArg QuadraticShift.c h3.eq
  simp only [QuadraticShift.mul_def] at h4
  omega

end FurtherTheory.HomologyCylinders

end
