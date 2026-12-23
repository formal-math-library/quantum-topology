import Canon.Lemmas.LanglandsStatement.ExtTransport
import Canon.Lemmas.LanglandsStatement.Semipurity.ChartWeylAlgebra
import Canon.Lemmas.LanglandsStatement.Semipurity.DeRhamCount
import Canon.Lemmas.LanglandsStatement.StandardGeneration

/-!
# Extensions with supports in a coordinate subspace of affine space

Let `U` be an affine open whose coordinates identify its functions with polynomials and `Y` the
linear subspace where `m` of them vanish. The `m`-th local cohomology of `O` along `Y` is the
standard module of the other coordinates over the Weyl algebra, so for a coherent D-module `M` the
group `Ext^{m+i}(M_Y, O)` is `Ext^i` over the Weyl algebra of the sections of `M` on `U` into the
standard module.

## Main results

* `Semipurity.exists_standardModule_equiv`: local cohomology is the standard module.
* `Semipurity.nonempty_addEquiv_ext_standard`: the comparison.
-/

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement Monodromic

open scoped ModuleCat

noncomputable section

namespace Semipurity

/-- Recognition of the standard module after restriction along a map from the Weyl algebra. -/
theorem nonempty_iso_restrictScalars_of_support {k : Type u} [Field k] [CharZero k] {n : ℕ}
    {D : Type u} [Ring D] (φ : WeylAlgebra k (Fin n) →+* D) (L : ModuleCat.{u} D)
    (S : Fin n → Bool) (ε : L) (hε : ε ≠ 0) (hD : ∀ i, S i = true → φ (WeylAlgebra.D i) • ε = 0)
    (hX : ∀ i, S i = false → φ (WeylAlgebra.X i) • ε = 0)
    (hnil : ∀ i, S i = false → ∀ ℓ : L, ∃ a : ℕ, φ (WeylAlgebra.X i ^ a) • ℓ = 0)
    (hker : ∀ ℓ : L, (∀ i, S i = false → φ (WeylAlgebra.X i) • ℓ = 0) → ∃ P, φ P • ε = ℓ) :
    Nonempty (Weyl.standardModule (k := k) S ≅ (ModuleCat.restrictScalars φ).obj L) :=
  let : Module (WeylAlgebra k (Fin n)) L := Module.compHom L φ
  (Weyl.exists_equiv_of_support (M := (L : Type u)) S hε hD hX hnil
    fun ℓ hℓ => Submodule.mem_span_singleton.2 (hker ℓ hℓ)).map fun f =>
      (LinearEquiv.toModuleIso (X₁ := Weyl.standardModule (k := k) S)
        (X₂ := (ModuleCat.restrictScalars φ).obj L) f)

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin n))
  (hpoly : Function.Bijective
    (MvPolynomial.aeval c.coord : MvPolynomial (Fin n) k →ₐ[k] Γ(X.left, U)))
  {m : ℕ} (e : Fin m ↪ Fin n)

/-- The coordinates that are free on the subspace where the chosen ones vanish. -/
def freeCoordinates : Fin n → Bool :=
  open scoped Classical in fun i => decide (i ∉ Set.range e)

theorem freeCoordinates_eq_true {i : Fin n} : freeCoordinates e i = true ↔ i ∉ Set.range e := by
  simp [freeCoordinates]

theorem freeCoordinates_eq_false {i : Fin n} : freeCoordinates e i = false ↔ i ∈ Set.range e := by
  simp [freeCoordinates]

omit [CharZero k] in
include hpoly in
/-- The ideal of a coordinate subspace of affine space is proper. -/
theorem span_coord_ne_top : Ideal.span (Set.range fun j => c.coord (e j)) ≠ ⊤ := by
  intro h
  let ev : Γ(X.left, U) →ₐ[k] k :=
    (MvPolynomial.aeval (fun _ : Fin n => (0 : k))).comp
      (AlgEquiv.ofBijective _ hpoly).symm.toAlgHom
  have hle : Ideal.span (Set.range fun j => c.coord (e j)) ≤ RingHom.ker ev.toRingHom :=
    Ideal.span_le.2 <| by
      rintro _ ⟨j, rfl⟩
      change MvPolynomial.aeval (fun _ : Fin n => (0 : k))
        ((AlgEquiv.ofBijective _ hpoly).symm (c.coord (e j))) = 0
      rw [show (AlgEquiv.ofBijective _ hpoly).symm (c.coord (e j)) = MvPolynomial.X (e j) from
        (AlgEquiv.symm_apply_eq _).2 (MvPolynomial.aeval_X c.coord (e j)).symm,
        MvPolynomial.aeval_X]
  rw [h, top_le_iff] at hle
  exact (RingHom.ker_ne_top ev.toRingHom) hle

variable [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X))] {Y : Set X.left}
  (hY : IsLocallyClosed Y)

/-- Modules over the operators of the chart as modules over the Weyl algebra of its coordinates. -/
abbrev weylRestrict :
    ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U)) ⥤
      ModuleCat.{u} (WeylAlgebra k (Fin n)) :=
  ModuleCat.restrictScalars (chartWeylHom X hU c).toRingHom

include hpoly in
/-- Local cohomology of `O` along a coordinate subspace of affine space is the standard module of
the free coordinates. -/
theorem exists_standardModule_equiv [IsNoetherianRing Γ(X.left, U)]
    (hYeq : Y = (U : Set X.left) \ ⋃ j, ↑(X.left.basicOpen (c.coord (e j)))) :
    Nonempty (Weyl.standardModule (k := k) (freeCoordinates e) ≅
      (weylRestrict hU c).obj (localExtModule U hY (structureModule X) m)) := by
  classical
  obtain ⟨-, ε, hε, hor⟩ := exists_coordinateSocle_structureModule X hU c e hY hYeq
  let L := localExtModule U hY (structureModule X) m
  let φ : WeylAlgebra k (Fin n) →+* (differentialOperatorSheaf X).obj.obj (op U) :=
    (chartWeylHom X hU c).toRingHom
  let ψ := functionOperators X U
  let ε' : L := ε
  have hchart : ∀ (a : Γ(X.left, U)) (ℓ : L),
      (a • (show ChartExt ψ le_rfl hY (structureModule X) m from ℓ) :
        ChartExt ψ le_rfl hY (structureModule X) m) = (show L from ψ a • ℓ) := fun a ℓ =>
    (chartExt_smul a _).trans (congrArg (· • _) (map_homOfLE_rfl (ψ a)))
  have hXpow : ∀ (i : Fin n) (a : ℕ), φ (WeylAlgebra.X i ^ a) = ψ (c.coord i ^ a) :=
    fun i a => by
      rw [map_pow, map_pow]
      exact congrArg (· ^ a) (chartWeylHom_X X hU c i)
  have hXeq : ∀ i : Fin n, φ (WeylAlgebra.X i) = ψ (c.coord i) := chartWeylHom_X X hU c
  have hDeq : ∀ i : Fin n, φ (WeylAlgebra.D i) =
      (differentialOperatorSheaf X).obj.map (homOfLE (le_refl U)).op
        (coordinateOperator X hU c i) :=
    fun i => (chartWeylHom_D X hU c i).trans (map_homOfLE_rfl (coordinateOperator X hU c i)).symm
  have hXsmul : ∀ (i : Fin n) (ℓ : L), φ (WeylAlgebra.X i) • ℓ = ψ (c.coord i) • ℓ := fun i ℓ =>
    congrArg (· • ℓ) (hXeq i)
  have hne : ε' ≠ 0 := fun h => span_coord_ne_top c hpoly e
    ((Ideal.eq_top_iff_one _).2 ((hε.smul_eq_zero_iff 1).1 ((one_smul _ ε).trans h)))
  have hD : ∀ i, freeCoordinates e i = true → φ (WeylAlgebra.D i) • ε' = 0 := fun i hi =>
    (congrArg (· • ε') (hDeq i)).trans (hor i ((freeCoordinates_eq_true e).1 hi))
  refine nonempty_iso_restrictScalars_of_support φ L (freeCoordinates e) ε' hne hD
    (fun i hi => ?_) (fun i hi ℓ => ?_) (fun ℓ hℓ => ?_)
  · obtain ⟨j, rfl⟩ := (freeCoordinates_eq_false e).1 hi
    exact (hXsmul _ ε').trans ((hchart _ ε').symm.trans
      ((hε.smul_eq_zero_iff _).2 (Ideal.subset_span ⟨j, rfl⟩)))
  · obtain ⟨j, rfl⟩ := (freeCoordinates_eq_false e).1 hi
    obtain ⟨a, ha⟩ := hε.nilpotent j ℓ
    exact ⟨a, (congrArg (· • ℓ) (hXpow _ a)).trans ((hchart _ ℓ).symm.trans ha)⟩
  · obtain ⟨a, ha⟩ := hε.exists_eq_smul ℓ fun j => (hchart _ ℓ).trans
      ((hXsmul _ ℓ).symm.trans (hℓ (e j) ((freeCoordinates_eq_false e).2 ⟨j, rfl⟩)))
    obtain ⟨P, hP⟩ : ∃ P, φ P = ψ a := (chartWeylHom_bijective X hU c hpoly).2 (ψ a)
    exact ⟨P, (congrArg (· • ε') hP).trans ((hchart a ε').symm.trans ha.symm)⟩

variable [HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U)))]
  [HasExt.{u} (ModuleCat.{u} (WeylAlgebra k (Fin n)))] [Smooth X.hom]

include hpoly in
/-- Extensions with supports in a coordinate subspace of affine space of a chart module, for
instance a coherent D-module, are extensions over the Weyl algebra into the standard module,
shifted by the codimension. -/
theorem nonempty_addEquiv_ext_standard [IsNoetherianRing Γ(X.left, U)]
    (hYeq : Y = (U : Set X.left) \ ⋃ j, ↑(X.left.basicOpen (c.coord (e j))))
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsChartModule U M) (i : ℕ) :
    Nonempty (Ext.{u} ((extendByZero hY).obj M) (structureModule X) (m + i) ≃+
      Ext.{u} ((weylRestrict hU c).obj ((sectionsAt U).obj M))
        (Weyl.standardModule (k := k) (freeCoordinates e)) i) := by
  have := isNoetherianRing_differentialOperatorsOn U hU c
  have hgen := (exists_coordinateSocle_structureModule X hU c e hY hYeq).1.subsingleton
  have hYU : Y ⊆ U := hYeq ▸ Set.sdiff_subset
  obtain ⟨E⟩ := (chartConcentration U hY (structureModule X) m hU hYU hgen).nonempty_linearEquiv i M hM
  obtain ⟨F⟩ := exists_standardModule_equiv hU c hpoly e hY hYeq
  let w : WeylAlgebra k (Fin n) ≃+* (differentialOperatorSheaf X).obj.obj (op U) :=
    RingEquiv.ofBijective (chartWeylHom X hU c).toRingHom (chartWeylHom_bijective X hU c hpoly)
  let T := AddEquiv.ofBijective ((ModuleCat.restrictScalars w.toRingHom).mapExtAddHom
      ((sectionsAt U).obj M) (localExtModule U hY (structureModule X) m) i)
    (ext_restrictScalars_bijective w _ _ i)
  exact ⟨E.toAddEquiv.trans (T.trans
    ((Abelian.extFunctorObj ((weylRestrict hU c).obj ((sectionsAt U).obj M)) i).mapIso
      F.symm).addCommGroupIsoToAddEquiv)⟩

end Semipurity
