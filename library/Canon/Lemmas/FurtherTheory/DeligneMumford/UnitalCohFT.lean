/-
Theories on the Deligne–Mumford spaces as theories over their intersection data.
-/
import Canon.AlgebraicGeometry.Moduli.FlatCohFT
import Canon.Lemmas.FurtherTheory.DeligneMumford.Data
import Canon.Lemmas.Supplements.UnitalCohFT.ForgetPush

/-!
# Cohomological field theories on the Deligne–Mumford spaces and on their data

A cohomological field theory with flat unit on the Deligne–Mumford spaces is one over their
intersection data, with the same product and the same degree-zero part, and it is homogeneous
when that one is.

## Main definitions

* `FurtherTheory.FlatCohFT.toUnital`, `FurtherTheory.FlatCohFT.ofUnital`: the two directions.

## Main results

* `toUnital_mul`, `toUnital_isSemisimple`, `toUnital_degreeZero`, `toUnital_isHomogeneous`.
* `UnitalCohFT.exists_equiv_flatCohFT`: every theory over the data is of this kind.
-/

open ModuliIntersectionData AlgebraicTopology StableMappingClass.Moduli

noncomputable section

namespace FurtherTheory

open StableNodalCurve (Moduli)
open DeligneMumford

/-- The integral over `M̄_{0,3}` is the value at its point. -/
theorem DeligneMumford.integral_zero_three (p : Moduli 0 3) (x : ComplexCohomology (Moduli 0 3)) :
    integral 0 3 x = ComplexCohomology.valueAt p x := by
  have := subsingleton_moduli_zero_three
  have h1 : integral 0 3 1 = 1 := apply_of_countsPoint_zero_three
    (existsUnique_integral 0 3).choose_spec.1.2 p (constantCocycle ℂ _ (1 : ℂ))
  rw [StableMappingClass.Recon.eq_valueAt_smul_one p x, map_smul, map_smul, h1,
    valueAt_unit]

namespace FlatCohFT

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {η : LinearMap.BilinForm ℂ V} {one : V} (F : FlatCohFT η one)

/-- A theory on the Deligne–Mumford spaces as a theory over their intersection data. -/
def toUnital : UnitalCohFT data V where
  isDeligneMumford := isDeligneMumford_data
  pairing := η
  pairing_isSymm := F.isSymm
  pairing_nondegenerate := F.nondegenerate
  unit := one
  omega := F.omega
  omega_relabel _ := F.omega_relabel
  omega_glueSep h h' _ _ _ := F.omega_glueSep h h'
  omega_glueNonsep h _ _ := F.omega_glueNonsep h
  omega_forget := F.omega_forget
  omega_three := F.omega_three
  omega_unstable {g n} h := by
    have := isEmpty_moduli_of_le_two h
    have := subsingleton_cohomology_of_isEmpty (X := Moduli g n)
    exact MultilinearMap.ext fun _ => Subsingleton.elim (α := ComplexCohomology (Moduli g n)) _ _

/-- A theory over the intersection data as a theory on the Deligne–Mumford spaces. -/
def ofUnital (F : UnitalCohFT data V) : FlatCohFT F.pairing F.unit where
  isSymm := F.pairing_isSymm
  nondegenerate := F.pairing_nondegenerate
  omega := F.omega
  omega_relabel {g n} σ v := by
    rcases isEmpty_or_nonempty (Moduli g n) with _ | ⟨⟨x⟩⟩
    · exact subsingleton_cohomology_of_isEmpty.elim _ _
    · exact F.omega_relabel (not_le.1 fun h => (isEmpty_moduli_of_le_two h).false x) σ v
  omega_glueSep {g n g₁ n₁ g₂ n₂} h h' r b v := by
    rcases isEmpty_or_nonempty (Moduli g₁ (n₁ + 1) × Moduli g₂ (n₂ + 1)) with _ | ⟨⟨x, y⟩⟩
    · exact subsingleton_cohomology_of_isEmpty.elim _ _
    · exact F.omega_glueSep h h' (not_le.1 fun h => (isEmpty_moduli_of_le_two h).false x)
        (not_le.1 fun h => (isEmpty_moduli_of_le_two h).false y) b v
  omega_glueNonsep {g g' n} h r b v := by
    rcases isEmpty_or_nonempty (Moduli g' (n + 2)) with _ | ⟨⟨x⟩⟩
    · exact subsingleton_cohomology_of_isEmpty.elim _ _
    · exact F.omega_glueNonsep h (not_le.1 fun h => (isEmpty_moduli_of_le_two h).false x) b v
  omega_forget := F.omega_forget
  omega_three := F.omega_three

/-- The products agree. -/
theorem toUnital_mul (u w : V) : F.toUnital.mul u w = F.mul u w := by
  have := subsingleton_moduli_zero_three
  obtain ⟨B, -⟩ := exists_threePointedSphere
  have hp : PathConnectedSpace (data.space 0 3) :=
    ⟨⟨(.mk B : Moduli 0 3)⟩, fun x y => by
      rw [show x = y from subsingleton_moduli_zero_three.elim x y]⟩
  have h : F.toUnital.threePoint = (integral 0 3).compMultilinearMap (F.omega 0 3) :=
    MultilinearMap.ext fun v => by
      rw [UnitalCohFT.threePoint, dif_pos hp]
      exact (integral_zero_three _ _).symm
  rw [UnitalCohFT.mul, h]
  rfl

/-- A theory is semisimple when it is so over the data. -/
theorem toUnital_isSemisimple : F.toUnital.IsSemisimple ↔ F.IsSemisimple := by
  simp only [UnitalCohFT.IsSemisimple, IsSemisimple, toUnital_mul]

/-- The degree-zero parts agree. -/
theorem toUnital_degreeZero : F.toUnital.degreeZero = F.degreeZero.toUnital :=
  rfl

/-- A theory is homogeneous when it is so over the data. -/
theorem toUnital_isHomogeneous {μ : Module.End ℂ V} {δ : ℂ} {r : V} :
    F.toUnital.IsHomogeneous μ δ r ↔ F.IsHomogeneous μ δ r :=
  forall₄_congr fun g n h v => by
    have e : UnitalCohFT.forgetPush (M := data) h (F.omega g (n + 1) (Fin.snoc v r)) =
        pushforward (forget h) (integral g (n + 1)) (F.omega g (n + 1) (Fin.snoc v r)) :=
      Supplements.forgetPush_eq (M := data) (isPushforward_iff.2 rfl) fun _ => isPushforward_iff.1
    exact Eq.congr_left (congrArg _ e)

end FlatCohFT

end FurtherTheory

open FurtherTheory in
/-- **Cohomological field theories over the intersection data of the Deligne–Mumford spaces are
those on the moduli spaces of stable curves themselves**, with the same pairing, unit, classes,
product, semisimplicity, degree-zero part and homogeneity. -/
theorem UnitalCohFT.exists_equiv_flatCohFT (V : Type*) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] :
    ∃ e : (Σ p : LinearMap.BilinForm ℂ V × V, FlatCohFT p.1 p.2) ≃
        UnitalCohFT DeligneMumford.data V,
      ∀ F, (e F).pairing = F.1.1 ∧ (e F).unit = F.1.2 ∧
        (∀ g n v, (e F).omega g n v = F.2.omega g n v) ∧ (∀ u w, (e F).mul u w = F.2.mul u w) ∧
          ((e F).IsSemisimple ↔ F.2.IsSemisimple) ∧ (e F).degreeZero = e ⟨F.1, F.2.degreeZero⟩ ∧
            ∀ μ δ r, (e F).IsHomogeneous μ δ r ↔ F.2.IsHomogeneous μ δ r :=
  ⟨⟨fun F => F.2.toUnital, fun F => ⟨(F.pairing, F.unit), FlatCohFT.ofUnital F⟩,
    fun _ => rfl, fun _ => rfl⟩, fun F => ⟨rfl, rfl, fun _ _ _ => rfl, F.2.toUnital_mul,
      F.2.toUnital_isSemisimple, rfl, fun _ _ _ => F.2.toUnital_isHomogeneous⟩⟩
