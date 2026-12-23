import Canon.ClassicalLanglands.DModule.IntermediateExtension
import Canon.Lemmas.LanglandsStatement.Semipurity.DeRhamCount
import Canon.Lemmas.LanglandsStatement.Semipurity.MixedExt
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Semipurity on the open stratum of a delta module

Let `U` be an affine open with coordinates, `Y` the zero locus of those in `S` and `Z ⊆ Y` that of
`m` coordinates containing `S`. If the sections of `M` on `U` form the delta module of `Y`, then
`Ext^q(M_Z, O)` vanishes for `q + |S| < 2 m`, and for `Z` integral over an algebraically closed
field it is a line for `q + |S| = 2 m`: with `e = m - |S|` the codimension of `Z` in `Y`, this is
the degree `|S| + 2 e`.

## Main results

* `Semipurity.subsingleton_ext_deltaModule`: the vanishing.
* `Semipurity.nonempty_linearEquiv_deltaModule`: the fundamental class.
* `Semipurity.deltaRelations_eq_of_coord_eq`: any coordinates completing those of `Y` will do, so
  the two results apply to every piece of `Y` that is a coordinate subspace in such coordinates.
-/

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement CochainComplex

open scoped ModuleCat

noncomputable section

namespace Semipurity

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin n))

/-- A coordinate is regular modulo any others. -/
theorem isSMulRegular_coord_quotient [IsNoetherianRing Γ(X.left, U)] (T : Set (Fin n)) {j : Fin n}
    (hj : j ∉ T) :
    IsSMulRegular (Γ(X.left, U) ⧸ Ideal.span (c.coord '' T)) (c.coord j) := by
  classical
  obtain ⟨p, g, rfl⟩ : ∃ (p : ℕ) (g : Fin p ↪ Fin n), Set.range g = T :=
    ⟨T.toFinset.card, T.toFinset.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _),
      Set.ext fun i => ⟨fun ⟨l, hl⟩ => hl ▸ Set.mem_toFinset.1 (T.toFinset.equivFin.symm l).2,
        fun hi => ⟨T.toFinset.equivFin ⟨i, Set.mem_toFinset.2 hi⟩, by simp⟩⟩⟩
  let h : Fin (p + 1) → Fin n := Fin.snoc g j
  have hinj : Function.Injective h := Fin.snoc_injective_iff.2 ⟨g.injective, hj⟩
  have hreg := isSMulRegular_quotient_span (x := fun i => c.coord (h i)) (fun i => c.deriv (h i))
    (fun i => by simp) (fun i l hil => by simp [hinj.ne hil]) (Fin.last p)
  have hset : (fun i => c.coord (h i)) '' Set.Iio (Fin.last p) = c.coord '' Set.range g := by
    ext y
    simp only [Set.mem_image, Set.mem_Iio, Set.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hi.ne
      exact ⟨_, ⟨i, rfl⟩, by simp [h]⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i.castSucc, Fin.castSucc_lt_last i, by simp [h]⟩
  rw [hset] at hreg
  simpa [h] using hreg

/-- The coordinate derivatives of other coordinates are combinations of those of the first. -/
theorem differentialFrameOn_op_eq_sum (c' : CoordinateSystem k Γ(X.left, U) (Fin n)) (t : Fin n) :
    (differentialFrameOn X hU c').op t = ∑ l, (differentialFrameOn X hU c).coeff
      (c'.deriv t (c.coord l)) * (differentialFrameOn X hU c).op l := by
  refine evalOperators_injective X hU ?_
  have hop : ∀ (c : CoordinateSystem k Γ(X.left, U) (Fin n)) (l : Fin n),
      evalOperators X hU.isCompact ((differentialFrameOn X hU c).op l) = c.derivOperator l :=
    fun c l => (AlgEquiv.ofBijective _ (evalOperators_bijective X hU c)).apply_symm_apply _
  rw [hop, map_sum]
  simp only [map_mul, hop]
  refine Subtype.ext (LinearMap.ext fun f => ?_)
  rw [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
  refine ((congrArg (fun d : Derivation k _ _ => d f) (c.derivation_eq_sum (c'.deriv t))).trans
    ((congrFun (map_sum Derivation.coeFnAddMonoidHom
      (fun l => c'.deriv t (c.coord l) • c.deriv l) Finset.univ) f).trans
        (Finset.sum_apply _ _ _))).trans (Finset.sum_congr rfl fun l _ => ?_)
  rw [coe_differentialFrameOn_coeff]
  change c'.deriv t (c.coord l) * c.deriv l f =
    restrictSections X le_rfl (c'.deriv t (c.coord l)) * c.deriv l f
  rw [restrictSections_self]

open Classical in
/-- The delta relations of `Y` do not depend on the coordinates completing those cutting out `Y`. -/
theorem deltaRelations_eq_of_coord_eq (c' : CoordinateSystem k Γ(X.left, U) (Fin n))
    {S : Set (Fin n)} (h : ∀ i ∈ S, c'.coord i = c.coord i) :
    deltaRelations hU c S = deltaRelations hU c' S := by
  suffices H : ∀ c c' : CoordinateSystem k Γ(X.left, U) (Fin n),
      (∀ i ∈ S, c'.coord i = c.coord i) → deltaRelations hU c' S ≤ deltaRelations hU c S from
    le_antisymm (H c' c fun i hi => (h i hi).symm) (H c c' h)
  intro c c' h
  refine Submodule.span_le.2 ?_
  rintro _ (⟨i, hi, rfl⟩ | ⟨t, ht, rfl⟩)
  · refine Submodule.subset_span (.inl ⟨i, hi, ?_⟩)
    beta_reduce
    rw [coe_differentialFrameOn_coeff, coe_differentialFrameOn_coeff, h i hi]
  · rw [differentialFrameOn_op_eq_sum hU c c' t]
    refine Submodule.sum_mem _ fun l _ => ?_
    by_cases hl : l ∈ S
    · rw [show c'.deriv t (c.coord l) = 0 by
        rw [← h l hl, CoordinateSystem.deriv_coord, if_neg]
        rintro rfl
        exact ht hl, map_zero, zero_mul]
      exact zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (.inr ⟨l, hl, rfl⟩))

variable (S : Set (Fin n)) {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

open Classical in
/-- The presentation of a delta module by a regular family, in any order. -/
theorem exists_deltaPresentation [IsNoetherianRing Γ(X.left, U)]
    (E : (differentialOperatorsOn X U ⧸ deltaRelations hU c S)
      ≃ₗ[differentialOperatorsOn X U] dSections M U) :
    ∃ a : ModuleCat.of ((differentialOperatorSheaf X).obj.obj (op U))
        ((differentialOperatorSheaf X).obj.obj (op U)) ⟶ (sectionsAt U).obj M,
      ∀ σ : Equiv.Perm (Fin n),
        IsRegularFamily (fun i => mixedMul (D := (differentialOperatorSheaf X).obj.obj (op U))
          (differentialFrameOn X hU c) (C := S.toFinset) (z := c.coord) (σ i)) a.hom := by
  let q : differentialOperatorsOn X U →ₗ[differentialOperatorsOn X U] dSections M U :=
    E.toLinearMap.comp (deltaRelations hU c S).mkQ
  refine ⟨(ModuleCat.ofHom q : ModuleCat.of (differentialOperatorsOn X U)
    (differentialOperatorsOn X U) ⟶ dSections M U), fun σ => ?_⟩
  have hker : LinearMap.ker q = ⨆ i, LinearMap.range
      (mixedMul (differentialFrameOn X hU c) (C := S.toFinset) (z := c.coord) (σ i)) := by
    simp only [mixedMul, LinearMap.range_toSpanSingleton]
    rw [← Submodule.span_range_eq_iSup, LinearMap.ker_comp_of_ker_eq_bot _ E.ker,
      Submodule.ker_mkQ, deltaRelations]
    refine congrArg (Submodule.span _) (Set.ext fun P => ⟨?_, ?_⟩)
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact ⟨σ.symm i, by simp [mixedOp, hi]⟩
      · exact ⟨σ.symm i, by simp [mixedOp, show i ∉ S from hi]⟩
    · rintro ⟨i, rfl⟩
      by_cases hi : σ i ∈ S
      · exact .inl ⟨σ i, hi, by simp [mixedOp, hi]⟩
      · exact .inr ⟨σ i, hi, by simp [mixedOp, hi]⟩
  have hsurj : Function.Surjective q := E.surjective.comp (Submodule.mkQ_surjective _)
  have hreg := fun (j : Fin n) (P : differentialOperatorsOn X U) hP =>
    mem_of_mixedMul_mem (differentialFrameOn X hU c) (C := S.toFinset) (z := c.coord)
      (fun i hi l hl => by
        change c.deriv l (c.coord i) = 0
        rw [CoordinateSystem.deriv_coord, if_neg]
        rintro rfl
        exact hl hi)
      (fun T l _ _ hl => isSMulRegular_coord_quotient c T hl)
      (fun i : {i // i < j} => σ i.1)
      (j := σ j) (fun ⟨i, hi⟩ => i.2.ne (σ.injective hi)) (P := P) hP
  exact ⟨hsurj, hker, hreg⟩

variable [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U)))]
  [IsNoetherianRing Γ(X.left, U)] {m : ℕ} (e : Fin m ↪ Fin n) (hS : S ⊆ Set.range e)

include hU hS in
/-- The extensions of the sections of a delta module by the top local cohomology along `Z`: zero
below the codimension `r` of `Z` in `Y`, and in degree `r` the horizontal functions on `Z`. -/
theorem ext_delta_localCohomology
    (E : (differentialOperatorsOn X U ⧸ deltaRelations hU c S)
      ≃ₗ[differentialOperatorsOn X U] dSections M U)
    {Z : Set X.left} (hZ : IsLocallyClosed Z)
    (hZeq : Z = (U : Set X.left) \ ⋃ j, ↑(X.left.basicOpen (c.coord (e j)))) :
    ∃ r, r + S.ncard = m ∧
      (∀ i, i < r → Subsingleton (Ext.{u} ((sectionsAt U).obj M)
        (localExtModule U hZ (structureModule X) m) i)) ∧
      (IsAlgClosed k → (Ideal.span (Set.range fun j => c.coord (e j))).IsPrime →
        Nonempty (Ext.{u} ((sectionsAt U).obj M)
          (localExtModule U hZ (structureModule X) m) r ≃ₗ[k] k)) := by
  classical
  obtain ⟨H, ε, hε, hor⟩ := exists_coordinateSocle_structureModule X hU c e hZ hZeq
  let L := localExtModule U hZ (structureModule X) m
  let ψ := functionOperators X U
  let Φ : DifferentialFrame Γ(X.left, U) ((differentialOperatorSheaf X).obj.obj (op U)) n :=
    differentialFrameOn X hU c
  have hψ : ∀ a, Φ.coeff a = ψ a := fun a => coe_differentialFrameOn_coeff X hU c a
  have hchart : ∀ (a : Γ(X.left, U)) (ℓ : L),
      (a • (show ChartExt ψ le_rfl hZ (structureModule X) m from ℓ) :
        ChartExt ψ le_rfl hZ (structureModule X) m) = (show L from ψ a • ℓ) := fun a ℓ =>
    (chartExt_smul a _).trans (congrArg (· • _) (map_homOfLE_rfl (ψ a)))
  obtain ⟨a, ha⟩ := exists_deltaPresentation hU c S E
  obtain ⟨r, hr, hlt, τ, hτ, hτr⟩ := exists_injective_ext_mixedQuotient (k := k) Φ
    (fun l i => CoordinateSystem.deriv_coord c l i) e (fun i hi => hS (Set.mem_toFinset.1 hi)) a ha (L := L)
    (fun j ℓ => by
      obtain ⟨b, hb⟩ := hε.nilpotent j ℓ
      refine ⟨b, ?_⟩
      rw [hψ]
      exact (hchart _ ℓ).symm.trans hb)
  refine ⟨r, by rwa [Set.ncard_eq_toFinset_card'], hlt, fun hk hI => ?_⟩
  let ε' : L := ε
  have hε' : ∀ b, ψ b • ε' = 0 ↔ b ∈ Ideal.span (Set.range fun j => c.coord (e j)) := fun b =>
    ⟨fun h => (hε.smul_eq_zero_iff b).1 ((hchart b ε').trans h),
      fun h => (hchart b ε').symm.trans ((hε.smul_eq_zero_iff b).2 h)⟩
  have hor' : ∀ i, i ∉ Set.range e → Φ.op i • ε' = 0 := fun i hi =>
    (congrArg (· • ε') (map_homOfLE_rfl (coordinateOperator X hU c i)).symm).trans (hor i hi)
  have hε0 : ε' ≠ 0 := fun h => hI.ne_top
    ((Ideal.eq_top_iff_one _).2 ((hε' 1).1 (by rw [h, smul_zero])))
  have hscalar : ∀ t : k, t • ε' = ψ (algebraMap k Γ(X.left, U) t) • ε' := fun t => by
    rw [functionOperators_algebraMap]
    rfl
  have hrange : LinearMap.range τ = k ∙ ε' := by
    ext ℓ
    rw [hτr, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨hz0, hop0⟩
      obtain ⟨b, hb⟩ := hε.exists_eq_smul ℓ fun j => (hchart _ ℓ).trans (by rw [← hψ]; exact hz0 j)
      rw [hchart b ε'] at hb
      have hderiv : ∀ i, i ∉ Set.range e →
          c.deriv i b ∈ Ideal.span (Set.range fun j => c.coord (e j)) := fun i hi => by
        have h := hop0 i hi
        rw [hb, smul_smul, show Φ.op i * ψ b = ψ b * Φ.op i + ψ (c.deriv i b) from
          coordinateOperator_mul X hU c i b, add_smul, mul_smul, hor' i hi, smul_zero,
          zero_add] at h
        exact (hε' _).1 h
      have := hI
      obtain ⟨t, ht⟩ := exists_algebraMap_eq_of_D_eq_zero (kaehler_mk_eq_zero c e hderiv)
      refine ⟨t, ?_⟩
      have hmem : algebraMap k Γ(X.left, U) t - b ∈
          Ideal.span (Set.range fun j => c.coord (e j)) := by
        rw [← Ideal.Quotient.eq]
        exact ht
      have h := (hε' _).2 hmem
      rw [map_sub, sub_smul, sub_eq_zero] at h
      rw [hscalar, h, hb]
    · rintro ⟨t, rfl⟩
      rw [hscalar]
      refine ⟨fun j => ?_, fun i hi => ?_⟩
      · rw [hψ, smul_smul, ← map_mul]
        exact (hε' _).2 (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩))
      · rw [smul_smul, show Φ.op i * ψ _ = ψ _ * Φ.op i + ψ (c.deriv i _) from
          coordinateOperator_mul X hU c i _, Derivation.map_algebraMap, map_zero, add_zero,
          mul_smul, hor' i hi, smul_zero]
  exact ⟨(LinearEquiv.ofInjective τ hτ).trans ((LinearEquiv.ofEq _ _ hrange).trans
    (LinearEquiv.toSpanNonzeroSingleton k _ _ hε0).symm)⟩

variable [Smooth X.hom] (hM : IsChartModule U M)
  (E : (differentialOperatorsOn X U ⧸ deltaRelations hU c S)
    ≃ₗ[differentialOperatorsOn X U] dSections M U)
  {Z : Set X.left} (hZ : IsLocallyClosed Z)
  (hZeq : Z = (U : Set X.left) \ ⋃ j, ↑(X.left.basicOpen (c.coord (e j))))

include hU hS hM E hZeq in
/-- The extensions by `O` of the delta module of `Y` with supports in `Z` vanish below the degree
`2 m - |S|`. -/
theorem subsingleton_ext_deltaModule {q : ℕ} (hq : q + S.ncard < 2 * m) :
    Subsingleton (Ext.{u} ((extendByZero hZ).obj M) (structureModule X) q) := by
  have := isNoetherianRing_differentialOperatorsOn U hU c
  have hgen := (exists_coordinateSocle_structureModule X hU c e hZ hZeq).1.subsingleton
  have hZU : Z ⊆ U := hZeq ▸ Set.sdiff_subset
  let D := chartConcentration U hZ (structureModule X) m hU hZU hgen
  by_cases h : q < m
  · exact D.subsingleton_lt q h _ hM
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
    obtain ⟨F⟩ := D.nonempty_linearEquiv i _ hM
    obtain ⟨r, hr, hlt, -⟩ := ext_delta_localCohomology hU c S e hS E hZ hZeq
    have := hlt i (by omega)
    exact F.toEquiv.subsingleton

include hU hS hM E hZeq in
/-- For an integral `Z` over an algebraically closed field the extensions by `O` of the delta
module of `Y` with supports in `Z` are a line in degree `2 m - |S|`. -/
theorem nonempty_linearEquiv_deltaModule [IsAlgClosed k]
    (hI : (Ideal.span (Set.range fun j => c.coord (e j))).IsPrime) {q : ℕ}
    (hq : q + S.ncard = 2 * m) :
    Nonempty (Ext.{u} ((extendByZero hZ).obj M) (structureModule X) q ≃ₗ[k] k) := by
  have := isNoetherianRing_differentialOperatorsOn U hU c
  have hgen := (exists_coordinateSocle_structureModule X hU c e hZ hZeq).1.subsingleton
  have hZU : Z ⊆ U := hZeq ▸ Set.sdiff_subset
  obtain ⟨r, hr, -, hline⟩ := ext_delta_localCohomology hU c S e hS E hZ hZeq
  obtain rfl : q = m + r := by omega
  obtain ⟨F⟩ := (chartConcentration U hZ (structureModule X) m hU hZU hgen).nonempty_linearEquiv
    r _ hM
  obtain ⟨F'⟩ := hline inferInstance hI
  exact ⟨F.trans F'⟩

end Semipurity
