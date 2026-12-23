import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LocallyExact
import Canon.StatementNotions.WebsterWilliamson.Adic.ConstructibleComplex.ModuleSystem
import Canon.StatementNotions.WebsterWilliamson.WeightsSystem.ExtSystem

/-!
# Modules over the quotients by the powers of a prime number, on charts

A sheaf on the charts of a quotient stack belongs to a system of modules over the rings `R / ℓ ^ m`,
if `ℓ ^ m` kills its sections on the charts of level `m`. The restriction of such a sheaf to a
chart, extended by zero, is again one.

## Main results

* `WebsterWilliamson.Adic.isModule_toSystem_iff`
* `WebsterWilliamson.Adic.isModule_extendedRestriction`
-/

open CategoryTheory Opposite MonoidalCategory TensorProduct

noncomputable section

namespace WebsterWilliamson.Adic

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {ℓ : ℕ}

/-- The system of a sheaf on the charts consists of modules over the rings `R / ℓ ^ m`, if `ℓ ^ m`
kills the sections on the charts of level `m`. -/
theorem isModule_toSystem_iff {M : Charts.WeilSheaf S F R} : IsModule ℓ ((toSystem S F R).obj M) ↔
    ∀ (p : Chart S F) (s : M.obj.obj (op p)), ℓ ^ p.level • s = 0 := by
  refine ⟨fun h p s ↦ ?_, fun h m ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun q ↦
    ModuleCat.hom_ext (LinearMap.ext fun s ↦ h (q.unop.toChart m) s)))⟩
  have h' : ℓ ^ p.level • M.obj.map (inv (p.toScheme 0 le_rfl)).op s = 0 :=
    congr((($(h p.level)).hom.app (op (p.scheme 0))) (M.obj.map (inv (p.toScheme 0 le_rfl)).op s))
  have e : M.obj.map (p.toScheme 0 le_rfl).op (M.obj.map (inv (p.toScheme 0 le_rfl)).op s) = s := by
    rw [← ConcreteCategory.comp_apply, ← M.obj.map_comp, ← op_comp, IsIso.hom_inv_id, op_id,
      M.obj.map_id]
    rfl
  rw [← e, ← map_nsmul, h', map_zero]

/-- If `ℓ ^ m` kills the sections of a presheaf on the charts of level `m`, then this holds for its
sheaf. -/
theorem smul_presheafToSheaf_eq_zero {P : (Chart S F)ᵒᵖ ⥤ ModuleCat.{0} R}
    (hP : ∀ (p : Chart S F) (s : P.obj (op p)), ℓ ^ p.level • s = 0) (p : Chart S F)
    (s : ((presheafToSheaf (S.etaleTopology F) _).obj P).obj.obj (op p)) : ℓ ^ p.level • s = 0 := by
  let J := S.etaleTopology F
  refine _root_.StatementNotions.WebsterWilliamson.section_ext ((presheafToSheaf J _).obj P)
    (Presheaf.imageSieve_mem J (toSheafify J P) s) fun q f ⟨t, ht⟩ ↦ ?_
  obtain ⟨n, hn⟩ : ℓ ^ q.level ∣ ℓ ^ p.level := pow_dvd_pow _ f.level_le
  have ht' : ((presheafToSheaf J _).obj P).obj.map f.op s = (toSheafify J P).app (op q) t := ht.symm
  rw [map_zero, map_nsmul, hn, mul_comm, ← smul_smul, ht', ← map_nsmul, hP, map_zero, smul_zero]

theorem smul_tensor_eq_zero {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module R A]
    [Module R B] {n : ℕ} (hB : ∀ b : B, n • b = 0) (t : A ⊗[R] B) : n • t = 0 := by
  induction t with
  | zero => exact smul_zero _
  | tmul a b => rw [← TensorProduct.tmul_smul, hB, TensorProduct.tmul_zero]
  | add a b ha hb => rw [smul_add, ha, hb, add_zero]

/-- The restriction of modules to a chart, extended by zero, consists of modules. -/
theorem isModule_extendedRestriction {M : Charts.WeilSheaf S F R}
    (hM : IsModule ℓ ((toSystem S F R).obj M)) (X : Chart S F) : IsModule ℓ ((toSystem S F R).obj
      (((extendedRestriction (S.etaleTopology F) R).obj X).obj M)) :=
  isModule_toSystem_iff.2 (smul_presheafToSheaf_eq_zero
    (P := (yoneda.obj X ⋙ ModuleCat.free R) ⊗ M.obj) fun p ↦
      smul_tensor_eq_zero (isModule_toSystem_iff.1 hM p))

end WebsterWilliamson.Adic
