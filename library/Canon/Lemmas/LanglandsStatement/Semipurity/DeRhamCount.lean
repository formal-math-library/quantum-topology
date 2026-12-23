import Canon.Lemmas.LanglandsStatement.ExtensionByZero.ChartCover
import Canon.Lemmas.LanglandsStatement.Semipurity.FrameExt
import Canon.Lemmas.LanglandsStatement.Semipurity.HorizontalConstants
import Canon.Lemmas.LanglandsStatement.Semipurity.StructureSheafChart
import Canon.Lemmas.LanglandsStatement.Semipurity.TransversalRegular
import Mathlib.Logic.Equiv.Fintype

/-!
# Semipurity for a coordinate subspace

Let `U` be an affine open with coordinates and `Y` the zero locus in `U` of `m` of them. Then
`Ext^q(O_Y, O)`, de Rham cohomology with supports in `Y`, vanishes for `q < 2m`, and for `Y`
integral over an algebraically closed field it is a line for `q = 2m`.

## Main results

* `Semipurity.subsingleton_ext_coordinateSubspace`: vanishing below twice the codimension.
* `Semipurity.nonempty_linearEquiv_coordinateSubspace`: the fundamental class.
-/

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement

open scoped ModuleCat

noncomputable section

namespace Semipurity

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin n))

omit [CharZero k] in
/-- A constant function acts as the constant. -/
theorem functionOperators_algebraMap (r : k) :
    functionOperators X U (algebraMap k Γ(X.left, U) r) = constantOperator X (op U) r :=
  Subtype.ext (funext fun V => LinearMap.ext fun s => by
    change restrictSections X V.2 (algebraMap k Γ(X.left, U) r) * s = r • s
    rw [(restrictSections X V.2).commutes, ← Algebra.smul_def])

/-- A permutation sending the first `m` indices to the chosen ones and the others outside them. -/
theorem exists_perm_castLE {m : ℕ} (e : Fin m ↪ Fin n) :
    ∃ (hm : m ≤ n) (σ : Equiv.Perm (Fin n)), (∀ i, σ (Fin.castLE hm i) = e i) ∧
      ∀ l : Fin n, m ≤ l → σ l ∉ Set.range e := by
  classical
  have hm : m ≤ n := by simpa using Fintype.card_le_of_embedding e
  let E : {x // x ∈ Set.range (Fin.castLE hm)} ≃ {x // x ∈ Set.range e} :=
    (Equiv.ofInjective _ (Fin.castLE_injective hm)).symm.trans (Equiv.ofInjective _ e.injective)
  refine ⟨hm, E.extendSubtype, fun i => ?_, fun l hl => E.extendSubtype_not_mem l ?_⟩
  · rw [E.extendSubtype_apply_of_mem (Fin.castLE hm i) ⟨i, rfl⟩]
    simp [E]
  · rintro ⟨i, rfl⟩
    exact absurd hl (by simp [i.isLt])

omit [CharZero k] in
/-- A function with differential in the ideal of the coordinates along the others has zero
differential on the coordinate subspace. -/
theorem kaehler_mk_eq_zero {m : ℕ} (e : Fin m ↪ Fin n) {a : Γ(X.left, U)}
    (ha : ∀ i, i ∉ Set.range e → c.deriv i a ∈ Ideal.span (Set.range fun j => c.coord (e j))) :
    KaehlerDifferential.D k (Γ(X.left, U) ⧸ Ideal.span (Set.range fun j => c.coord (e j)))
      (Ideal.Quotient.mk _ a) = 0 := by
  classical
  let I := Ideal.span (Set.range fun j => c.coord (e j))
  have h := congrArg (KaehlerDifferential.map k k Γ(X.left, U) (Γ(X.left, U) ⧸ I))
    (c.basis.sum_repr (KaehlerDifferential.D k Γ(X.left, U) a))
  rw [KaehlerDifferential.map_D, map_sum] at h
  refine h.symm.trans (Finset.sum_eq_zero fun i _ => ?_)
  rw [map_smul, c.basis_apply, KaehlerDifferential.map_D,
    ← algebraMap_smul (Γ(X.left, U) ⧸ I) (c.basis.repr _ i)]
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hi
    rw [show algebraMap Γ(X.left, U) (Γ(X.left, U) ⧸ I) (c.coord (e j)) = 0 from
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨j, rfl⟩), map_zero, smul_zero]
  · refine (congrArg (· • _) (?_ : _ = (0 : Γ(X.left, U) ⧸ I))).trans (zero_smul _ _)
    exact Ideal.Quotient.eq_zero_iff_mem.2 (ha i hi)

omit [CharZero k] in
include hU in
/-- The structure sheaf is a chart module. -/
theorem isChartModule_structureModule : IsChartModule U (structureModule X) :=
  haveI : ((forgetAction X).obj (structureModule X)).IsQuasicoherent :=
    (DModule.structureSheaf X).property
  ⟨Scheme.Modules.isLocalizingOn_of_isAffineOpen (M := (forgetAction X).obj (structureModule X)) hU,
    Module.Finite.of_surjective
      (LinearMap.toSpanSingleton (differentialOperatorsOn X U)
        (sectionsModule X (structureModule X) U) (1 : Γ(X.left, U)))
      fun s => ⟨mulOn X U s,
        (functionOperators_smul_self X s 1).trans (mul_one (show Γ(X.left, U) from s))⟩⟩

variable [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U)))]
  {m : ℕ} (e : Fin m ↪ Fin n) [IsNoetherianRing Γ(X.left, U)]

include hU in
/-- The extensions of the sections of `O` into the top local cohomology along the coordinate
subspace: zero below `m`, and in degree `m` the horizontal functions on the subspace. -/
theorem ext_sections_localCohomology {Y : Set X.left} (hY : IsLocallyClosed Y)
    (hYeq : Y = (U : Set X.left) \ ⋃ j, ↑(X.left.basicOpen (c.coord (e j)))) :
    (∀ i, i < m → Subsingleton (Ext.{u} ((sectionsAt U).obj (structureModule X))
        (localExtModule U hY (structureModule X) m) i)) ∧
      (IsAlgClosed k → (Ideal.span (Set.range fun j => c.coord (e j))).IsPrime →
        Nonempty (Ext.{u} ((sectionsAt U).obj (structureModule X))
          (localExtModule U hY (structureModule X) m) m ≃ₗ[k] k)) := by
  classical
  obtain ⟨H, ε, hε, hor⟩ := exists_coordinateSocle_structureModule X hU c e hY hYeq
  obtain ⟨hm, σ, hσ, hσ'⟩ := exists_perm_castLE e
  let L := localExtModule U hY (structureModule X) m
  let ψ := functionOperators X U
  let Φ : DifferentialFrame Γ(X.left, U) ((differentialOperatorSheaf X).obj.obj (op U)) n :=
    differentialFrameOn X hU c
  have hψ : ∀ a, Φ.coeff a = ψ a := fun a => coe_differentialFrameOn_coeff X hU c a
  have hchart : ∀ (a : Γ(X.left, U)) (ℓ : L),
      (a • (show ChartExt ψ le_rfl hY (structureModule X) m from ℓ) :
        ChartExt ψ le_rfl hY (structureModule X) m) = (show L from ψ a • ℓ) := fun a ℓ =>
    (chartExt_smul a _).trans (congrArg (· • _) (map_homOfLE_rfl (ψ a)))
  let ε' : L := ε
  have hor' : ∀ i, i ∉ Set.range e → Φ.op i • ε' = 0 := fun i hi =>
    (congrArg (· • ε') (map_homOfLE_rfl (coordinateOperator X hU c i)).symm).trans (hor i hi)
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
  obtain ⟨b, hb, hbsurj, hbker, hbreg⟩ := WeylTorsion.exists_isRegularFamily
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
    (fun j ℓ => by
      obtain ⟨a, ha⟩ := hε.nilpotent j ℓ
      refine ⟨a, ?_⟩
      have hpow : ∀ (a : ℕ) (ℓ : L), (x j ^ a) ℓ = ψ (c.coord (e j) ^ a) • ℓ := fun a => by
        induction a with
        | zero => simp
        | succ a ih =>
          intro ℓ
          rw [pow_succ, Module.End.mul_apply, ih, pow_succ, map_mul, mul_smul]
          rfl
      rw [hpow]
      exact (hchart _ ℓ).symm.trans ha)
  obtain ⟨hlt, τ, hτ, hτr⟩ := ext_trivialConnection (k := k) Φ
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
  refine ⟨hlt, fun hk hI => ?_⟩
  have hεK : ε' ∈ (⨅ j, LinearMap.ker (x j) : Submodule k L) := by
    refine Submodule.mem_iInf _ |>.2 fun j => ?_
    exact (hchart _ ε').symm.trans
      ((hε.smul_eq_zero_iff _).2 (Ideal.subset_span ⟨j, rfl⟩))
  have hε0 : (⟨ε', hεK⟩ : ↥(⨅ j, LinearMap.ker (x j))) ≠ 0 := fun h => by
    refine hI.ne_top ((Ideal.eq_top_iff_one _).2 ((hε.smul_eq_zero_iff 1).1 ?_))
    rw [one_smul]
    exact congrArg Subtype.val h
  have hcomm : ∀ l : Fin n, m ≤ l → ∀ ℓ : L, b (Φ.op (σ l) • ℓ) = b (Φ.op (σ l) • (b ℓ : L)) :=
    fun l hl ℓ => by
      rw [← sub_eq_zero, ← map_sub, ← smul_sub]
      have hmem : ℓ - (b ℓ : L) ∈ ⨆ j, LinearMap.range (d (e j)) := by
        rw [← hbker, LinearMap.mem_ker, map_sub, hb, sub_self]
      rw [← LinearMap.mem_ker, hbker]
      have : (⨆ j, LinearMap.range (d (e j))) ≤
          (⨆ j, LinearMap.range (d (e j))).comap (d (σ l)) := iSup_le fun j => by
        rintro _ ⟨v, rfl⟩
        refine Submodule.mem_iSup_of_mem j ⟨d (σ l) v, ?_⟩
        change Φ.op (e j) • Φ.op (σ l) • v = Φ.op (σ l) • Φ.op (e j) • v
        rw [smul_smul, smul_smul, (Φ.op_commute _ _).eq]
      exact this hmem
  have hmemK : ∀ l : Fin n, m ≤ l → ∀ z : ↥(⨅ j, LinearMap.ker (x j)),
      Φ.op (σ l) • (z : L) ∈ (⨅ j, LinearMap.ker (x j) : Submodule k L) := fun l hl z => by
    refine Submodule.mem_iInf _ |>.2 fun j => ?_
    have hz : ψ (c.coord (e j)) • (z : L) = 0 := (Submodule.mem_iInf _).1 z.2 j
    have h := hrel (σ l) (c.coord (e j)) z
    rw [hz, smul_zero, CoordinateSystem.deriv_coord, if_neg fun h => hσ' l hl ⟨j, h.symm⟩,
      map_zero, zero_smul, add_zero] at h
    exact h.symm
  have hrange : LinearMap.range τ = k ∙ (⟨ε', hεK⟩ : ↥(⨅ j, LinearMap.ker (x j))) := by
    ext z
    rw [hτr, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨ℓ, rfl, hℓ⟩
      obtain ⟨a, ha⟩ := hε.exists_eq_smul (b ℓ : L) fun j =>
        (hchart _ _).trans ((Submodule.mem_iInf _).1 (b ℓ).2 j)
      rw [hchart a ε'] at ha
      have hderiv : ∀ i, i ∉ Set.range e →
          c.deriv i a ∈ Ideal.span (Set.range fun j => c.coord (e j)) := fun i hi => by
        obtain ⟨l, rfl⟩ := σ.surjective i
        have hl : m ≤ l := not_lt.1 fun h => hi ⟨⟨l, h⟩, (hσ ⟨l, h⟩).symm⟩
        have h0 := hℓ l hl
        rw [hcomm l hl] at h0
        have h1 : Φ.op (σ l) • (b ℓ : L) = 0 :=
          (congrArg Subtype.val (hb ⟨_, hmemK l hl (b ℓ)⟩)).symm.trans (congrArg Subtype.val h0)
        rw [ha, hrel, hor' _ hi, smul_zero, zero_add] at h1
        exact (hε.smul_eq_zero_iff _).1 ((hchart _ ε').trans h1)
      have := hI
      obtain ⟨r, hr⟩ := exists_algebraMap_eq_of_D_eq_zero (kaehler_mk_eq_zero c e hderiv)
      refine ⟨r, Subtype.ext ?_⟩
      change constantOperator X (op U) r • ε' = (b ℓ : L)
      have hmem : algebraMap k Γ(X.left, U) r - a ∈
          Ideal.span (Set.range fun j => c.coord (e j)) := by
        rw [← Ideal.Quotient.eq]
        exact hr
      have h2 : ψ (algebraMap k Γ(X.left, U) r - a) • ε' = 0 :=
        (hchart _ ε').symm.trans ((hε.smul_eq_zero_iff _).2 hmem)
      rw [map_sub, sub_smul, sub_eq_zero] at h2
      rw [ha, ← h2]
      exact congrArg (· • ε') (functionOperators_algebraMap r).symm
    · rintro ⟨r, rfl⟩
      refine ⟨r • ε', (map_smul b r ε').trans (congrArg (r • ·) (hb ⟨ε', hεK⟩)), fun l hl => ?_⟩
      change b (d (σ l) (r • ε')) = 0
      rw [map_smul, show d (σ l) ε' = 0 from hor' _ (hσ' l hl), smul_zero, map_zero]
  exact ⟨(LinearEquiv.ofInjective τ hτ).trans ((LinearEquiv.ofEq _ _ hrange).trans
    (LinearEquiv.toSpanNonzeroSingleton k _ _ hε0).symm)⟩

variable [Smooth X.hom] {Y : Set X.left} (hY : IsLocallyClosed Y)
  (hYeq : Y = (U : Set X.left) \ ⋃ j, ↑(X.left.basicOpen (c.coord (e j))))

include hU hYeq in
/-- De Rham cohomology with supports in a coordinate subspace of codimension `m` vanishes below
degree `2 m`. -/
theorem subsingleton_ext_coordinateSubspace {q : ℕ} (hq : q < 2 * m) :
    Subsingleton (Ext.{u} ((extendByZero hY).obj (structureModule X)) (structureModule X) q) := by
  have := isNoetherianRing_differentialOperatorsOn U hU c
  have hgen := (exists_coordinateSocle_structureModule X hU c e hY hYeq).1.subsingleton
  have hYU : Y ⊆ U := hYeq ▸ Set.sdiff_subset
  let D := chartConcentration U hY (structureModule X) m hU hYU hgen
  by_cases h : q < m
  · exact D.subsingleton_lt q h _ (isChartModule_structureModule hU)
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
    obtain ⟨E⟩ := D.nonempty_linearEquiv i _ (isChartModule_structureModule hU)
    have := (ext_sections_localCohomology hU c e hY hYeq).1 i (by omega)
    exact E.toEquiv.subsingleton

include hU hYeq in
/-- For an integral coordinate subspace of codimension `m` over an algebraically closed field, de
Rham cohomology with supports in degree `2 m` is a line. -/
theorem nonempty_linearEquiv_coordinateSubspace [IsAlgClosed k]
    (hI : (Ideal.span (Set.range fun j => c.coord (e j))).IsPrime) :
    Nonempty (Ext.{u} ((extendByZero hY).obj (structureModule X)) (structureModule X) (2 * m)
      ≃ₗ[k] k) := by
  have := isNoetherianRing_differentialOperatorsOn U hU c
  have hgen := (exists_coordinateSocle_structureModule X hU c e hY hYeq).1.subsingleton
  have hYU : Y ⊆ U := hYeq ▸ Set.sdiff_subset
  obtain ⟨E⟩ := (chartConcentration U hY (structureModule X) m hU hYU hgen).nonempty_linearEquiv m _
    (isChartModule_structureModule hU)
  obtain ⟨E'⟩ := (ext_sections_localCohomology hU c e hY hYeq).2 inferInstance hI
  rw [two_mul]
  exact ⟨E.trans E'⟩

end Semipurity
