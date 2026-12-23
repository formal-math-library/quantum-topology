import Canon.Lemmas.FloerLinks.Webster.ClassIndex
import Canon.Lemmas.QuantumInvariant.IndexQuotient
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence

/-!
# Euler characteristics and classes of shifted objects

The cohomology of `X(a)[t]` in bidegree `(i, j)` is that of `X` in `(i + t, j + a)`. So its
Euler characteristic has the sign `(-1) ^ t` and its class is that of `X` times
`(-1) ^ t q^(a/D)`.

## Main results

* `FloerLinks.Webster.nonempty_cohomology_shift_iso`
* `FloerLinks.Webster.eulerCoeff_shift`
* `FloerLinks.Webster.isClass_shiftAll`
-/

universe u v

open CategoryTheory

open scoped LaurentPolynomial TensorProduct

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

section Cohomology

variable {I : Type u} (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)]
  {l : ℕ} (ls : Fin l → I → ℕ) {ν : Multiset I}

/-- The piece of degree `j` of a module with degrees lowered by `a` is that of degree `j + a`. -/
noncomputable def gradingShiftPieceIso (s : StendhalTriple ls ν) (a j : ℤ) :
    gradingShift C Q D ls ν (-a) ⋙ piece C Q D ls s j ≅ piece C Q D ls s (j + a) :=
  NatIso.ofComponents
    (fun M => LinearEquiv.toModuleIso
      { toFun := fun x => ⟨x.1, by
          have h : ofVector x.1 ∈ M.obj.deg (j - -a) := x.2.1
          rw [sub_neg_eq_add] at h
          exact ⟨h, x.2.2⟩⟩
        invFun := fun x => ⟨x.1, by
          have h : ofVector x.1 ∈ M.obj.deg (j + a) := x.2.1
          refine ⟨?_, x.2.2⟩
          show ofVector x.1 ∈ M.obj.deg (j - -a)
          exact (sub_neg_eq_add j a).symm ▸ h⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })
    fun _ => rfl

/-- The cohomology of `X(a)[t]` in bidegree `(i, j)` is that of `X` in `(i + t, j + a)`. -/
theorem nonempty_cohomology_shift_iso (s : StendhalTriple ls ν) (a t i j : ℤ)
    (X : ScaledDerivedCategory C Q D ls ν) :
    Nonempty ((cohomology C Q D ls s i j).obj ((shift C Q D ls ν a t).obj X) ≅
      (cohomology C Q D ls s (i + t) (j + a)).obj X) := by
  obtain ⟨K, rfl⟩ := (Localization.Construction.objEquiv (scaledQuasiIso C Q D ls ν)).surjective X
  let P := (piece C Q D ls s (j + a)).mapHomologicalComplex (ComplexShape.up ℤ)
  let e₁ : ((piece C Q D ls s j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((shiftComplex C Q D ls ν a t).obj K).obj) ≅ P.obj (K.obj⟦t⟧) :=
    (NatIso.mapHomologicalComplex (gradingShiftPieceIso C Q D ls s a j) (ComplexShape.up ℤ)).app
      (K.obj⟦t⟧)
  let e₂ : P.obj (K.obj⟦t⟧) ≅ (P.obj K.obj)⟦t⟧ := (P.commShiftIso t).app K.obj
  exact ⟨(HomologicalComplex.homologyFunctor _ _ i).mapIso (e₁ ≪≫ e₂) ≪≫
    ((HomologicalComplex.homologyFunctor (ModuleCat.{max u v} k) (ComplexShape.up ℤ) 0).shiftIso
      t i (i + t) (add_comm t i)).app (P.obj K.obj)⟩

/-- **The Euler characteristic of `X(a)[t]`** is `(-1) ^ t` times that of `X`, moved by `a`. -/
theorem eulerCoeff_shift (s : StendhalTriple ls ν) (a t j : ℤ)
    (X : ScaledDerivedCategory C Q D ls ν) :
    eulerCoeff C Q D ls s ((shift C Q D ls ν a t).obj X) j =
      (t.negOnePow : ℤ) * eulerCoeff C Q D ls s X (j + a) := by
  rw [eulerCoeff, eulerCoeff, mul_finsum]
  rw [← finsum_comp_equiv (Equiv.addRight t)
    (f := fun i => (t.negOnePow : ℤ) * ((i.negOnePow : ℤ) *
      (Module.finrank k ((cohomology C Q D ls s i (j + a)).obj X) : ℤ)))]
  refine finsum_congr fun i => ?_
  obtain ⟨e⟩ := nonempty_cohomology_shift_iso C Q D ls s a t i j X
  rw [e.toLinearEquiv.finrank_eq, Equiv.coe_addRight, Int.negOnePow_add, Units.val_mul, ← mul_assoc,
    mul_left_comm (t.negOnePow : ℤ), ← Units.val_mul t.negOnePow, Int.units_mul_self, Units.val_one,
    mul_one]

end Cohomology

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {w : List I} {hC : C.IsFiniteType} {hN : C.IsNormalized} {S : STData C hC hN w}
  {col : Colouring C hC hN S.q w}

/-- The variable of `ℤ[T, T⁻¹]` to the power `a` is the series with the coefficient `1` at
`-a`. -/
theorem algebraMap_T_eq_single (a : ℤ) :
    algebraMap ℤ[T;T⁻¹] QSeries (LaurentPolynomial.T a) = QSeries.single (-a) 1 := by
  show QSeries.ofPolynomial (LaurentPolynomial.T a) = HahnSeries.single (-a) (1 : ℤ)
  rw [QSeries.ofPolynomial, LaurentPolynomial.eval₂_T]
  induction a with
  | zero => simp [HahnSeries.single_zero_one]
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, ih, Units.val_mk, HahnSeries.single_mul_single, mul_one]
    congr 2
    ring
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, ih, Units.inv_mk, Units.val_mk,
      HahnSeries.single_mul_single, mul_one]
    congr 2
    ring

/-- **The class of `X(a)[t]`** is `(-1) ^ t q^(a/D)` times that of `X`, where `q^(a/D)` is the power
`T^b` of the variable `T = q^(1/det C)`. -/
theorem isClass_shiftAll [NeZero D] {n : ℕ} {r : Fin n → (I → ℕ) × Bool}
    {X : Cat C Q D (labels C w r)} {x : Completion col r} (h : IsClass Q D col X x) {a b : ℤ}
    (hab : a * C.index = b * D) (t : ℤ) :
    IsClass Q D col ((shiftAll C Q D (labels C w r) a t).obj X)
      ((((t.negOnePow : ℤ) : QSeries) * algebraMap ℤ[T;T⁻¹] QSeries (LaurentPolynomial.T b)) •
        x) := by
  classical
  obtain ⟨d, hfin, hco, rfl⟩ := h
  set c : QSeries :=
    ((t.negOnePow : ℤ) : QSeries) * algebraMap ℤ[T;T⁻¹] QSeries (LaurentPolynomial.T b) with hc
  refine ⟨fun ν s => c * d ν s, hfin.subset fun ν ⟨s, hs⟩ => ⟨s, fun h0 => hs (by
    show c * d ν s = 0
    rw [h0, mul_zero])⟩, fun ν s => ?_, ?_⟩
  · have key (F : QSeries) (j : ℤ) :
        QSeries.coeff (c * F) j = t.negOnePow * QSeries.coeff F (j + b) := by
      rw [hc, algebraMap_T_eq_single]
      let F' : LaurentSeries ℤ := F
      show (((t.negOnePow : ℤ) : LaurentSeries ℤ) * HahnSeries.single (-b) (1 : ℤ) * F').coeff j =
        t.negOnePow * F'.coeff (j + b)
      rw [mul_assoc, ← zsmul_eq_mul, HahnSeries.coeff_smul, smul_eq_mul,
        show j = j + b + -b by ring, HahnSeries.coeff_single_mul_add, one_mul,
        show j + b + -b + b = j + b by ring]
    rw [finsum_congr fun u => mul_assoc c (d ν u) _, ← mul_finsum' _ _ (Set.toFinite _)]
    exact Supplements.Webster.isSameSeries_shift (hco ν s) hab (key _)
      fun j => eulerCoeff_shift ..
  · refine (smul_finsum' (M := Completion col r) c (hfin.subset fun ν hν => ?_)).trans
      (finsum_congr fun ν => (smul_finsum' (M := Completion col r) c (Set.toFinite _)).trans
        (finsum_congr fun s => TensorProduct.smul_tmul' c (d ν s) _))
    by_contra h0
    refine Function.mem_support.1 hν (finsum_eq_zero_of_forall_eq_zero fun s => ?_)
    rw [show d ν s = 0 from by_contra fun h1 => h0 ⟨s, h1⟩]
    exact TensorProduct.zero_tmul _ _

end FloerLinks.Webster
