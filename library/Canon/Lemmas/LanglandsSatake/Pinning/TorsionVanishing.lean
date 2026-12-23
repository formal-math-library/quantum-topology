/-
Extensions of the functions by a module torsion along some coordinates.
-/
import Canon.Lemmas.LanglandsStatement.Semipurity.DeRhamCount

/-!
# Extensions of the functions by a module torsion along coordinates

On an affine open with coordinates let a module over the differential operators be torsion along
`m` of the coordinates.  The derivatives along these act on it as a regular family, so it receives
no extensions from the functions below degree `m`.

## Main results

* `LanglandsSatake.subsingleton_ext_sections_of_torsion`: the vanishing.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Abelian Opposite DerivedGeometry ClassicalLanglands
  LanglandsStatement Semipurity

open scoped ModuleCat

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin n))
  [HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U)))]

include hU in
/-- Below the number of the coordinates a module is torsion along it receives no extensions from
the functions. -/
theorem subsingleton_ext_sections_of_torsion {m : ℕ} (e : Fin m ↪ Fin n)
    (L : ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U)))
    (htors : ∀ j (ℓ : L), ∃ a : ℕ, functionOperators X U (c.coord (e j) ^ a) • ℓ = 0)
    {i : ℕ} (hi : i < m) :
    Subsingleton (Ext.{u} ((sectionsAt U).obj (structureModule X)) L i) := by
  classical
  obtain ⟨hm, σ, hσ, -⟩ := exists_perm_castLE e
  let ψ := functionOperators X U
  let Φ : DifferentialFrame Γ(X.left, U) ((differentialOperatorSheaf X).obj.obj (op U)) n :=
    differentialFrameOn X hU c
  have hψ : ∀ a, Φ.coeff a = ψ a := fun a => coe_differentialFrameOn_coeff X hU c a
  let act : (differentialOperatorSheaf X).obj.obj (op U) → Module.End k L := fun P =>
    { toFun := fun ℓ => P • ℓ
      map_add' := smul_add P
      map_smul' := fun r ℓ => by
        change P • constantOperator X (op U) r • ℓ = constantOperator X (op U) r • P • ℓ
        rw [smul_smul, smul_smul, constantOperator_comm] }
  let x : Fin m → Module.End k L := fun j => act (ψ (c.coord (e j)))
  let d : Fin n → Module.End k L := fun i => act (Φ.op i)
  have hrel : ∀ i a (ℓ : L), Φ.op i • ψ a • ℓ = ψ a • Φ.op i • ℓ + ψ (c.deriv i a) • ℓ :=
    fun i a ℓ => by
      rw [smul_smul, smul_smul, ← add_smul]
      exact congrArg (· • ℓ) (coordinateOperator_mul X hU c i a)
  have hpow : ∀ j (a : ℕ) (ℓ : L), (x j ^ a) ℓ = ψ (c.coord (e j) ^ a) • ℓ := fun j a => by
    induction a with
    | zero => simp
    | succ a ih =>
      intro ℓ
      rw [pow_succ, Module.End.mul_apply, ih, pow_succ, map_mul, mul_smul]
      rfl
  obtain ⟨b, -, hbsurj, hbker, hbreg⟩ := WeylTorsion.exists_isRegularFamily
    (x := x) (d := fun j => d (e j))
    (fun j => LinearMap.ext fun ℓ => by
      change Φ.op (e j) • ψ (c.coord (e j)) • ℓ - ψ (c.coord (e j)) • Φ.op (e j) • ℓ = ℓ
      rw [hrel, CoordinateSystem.deriv_coord, if_pos rfl, map_one, one_smul, add_sub_cancel_left])
    (fun i j hij => LinearMap.ext fun ℓ => by
      change ψ (c.coord (e i)) • Φ.op (e j) • ℓ = Φ.op (e j) • ψ (c.coord (e i)) • ℓ
      rw [hrel, CoordinateSystem.deriv_coord, if_neg (e.injective.ne hij.symm), map_zero,
        zero_smul, add_zero])
    (fun i j => LinearMap.ext fun ℓ => by
      change ψ (c.coord (e i)) • ψ (c.coord (e j)) • ℓ = ψ (c.coord (e j)) • ψ (c.coord (e i)) • ℓ
      rw [smul_smul, smul_smul, ← map_mul, ← map_mul, mul_comm])
    (fun i j => LinearMap.ext fun ℓ => by
      change Φ.op (e i) • Φ.op (e j) • ℓ = Φ.op (e j) • Φ.op (e i) • ℓ
      rw [smul_smul, smul_smul, (Φ.op_commute _ _).eq])
    (fun j ℓ => (htors j ℓ).imp fun a ha => (hpow j a ℓ).trans ha)
  obtain ⟨hlt, -⟩ := ext_trivialConnection (k := k) Φ
    (N := (sectionsAt U).obj (structureModule X))
    (ν := (show (structureModule X).val.obj (op U) from (1 : Γ(X.left, U))))
    (by
      have h : ∀ r : Γ(X.left, U), Φ.coeff r •
          (show (structureModule X).val.obj (op U) from (1 : Γ(X.left, U))) = r := fun r => by
        rw [hψ]
        exact (functionOperators_smul_self X r 1).trans (mul_one r)
      exact ⟨fun r r' hrr => (h r).symm.trans (hrr.trans (h r')), fun r => ⟨_, h r⟩⟩)
    (fun i => coordinateOperator_one X hU c i) σ hm L b d (fun i ℓ => rfl) hbsurj
    (by simpa [hσ] using hbker) (fun j ℓ h => by simp only [hσ] at h ⊢; exact hbreg j ℓ h)
  exact hlt i hi

end LanglandsSatake

end
