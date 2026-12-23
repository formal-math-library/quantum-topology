/-
Rational cochains with given periods on an open part and integral coboundary.
-/
import Canon.AlgebraicTopology.HomologySphere
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.FurtherProofs.RationalSurgery.CGP.TorusPeriodClass
import Canon.Lemmas.FurtherProofs.RationalSurgery.SingularCohomology.Torsion
import Canon.Lemmas.SingularCohomology.Kronecker
import Canon.Lemmas.SingularCohomology.One
import Canon.Lemmas.SingularCohomology.Relative
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# Rational cochains with given periods on a part of a space

Let `U` be a path-connected part of a path-connected space `X`, let `ξ` be a rational period
homomorphism on `H₁(U)` and `χ` one with values in `ℚ/ℤ` on `H₁(X)` that agrees with `ξ` modulo
one.  Some rational one-cochain of `X` has these periods, is a cocycle on `U` and has integral
coboundary.

## Main results

* `AlgebraicTopology.kronecker_mk_loopClass`: the period of a cocycle at the class of a loop.
* `AlgebraicTopology.exists_cocycle_kronecker_eq`: every period homomorphism is that of a cocycle.
* `AlgebraicTopology.exists_rationalCochain_of_periods`: the cochain described above.
-/

noncomputable section

open CategoryTheory Simplicial Opposite Set

namespace FurtherProofs.RationalSurgery.AlgebraicTopology

open _root_.AlgebraicTopology

variable {X : Type} [TopologicalSpace X] {A : Type*} [AddCommGroup A]

/-- The class of a loop is that of the cycle carried by the simplex of the loop. -/
theorem exists_cycles_ofPath {x : X} (γ : Path x x) :
    ∃ z : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).cycles 1,
      ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).iCycles 1).hom z =
          singularSimplexChain ℤ (SingularSimplex.ofPath γ) ∧
      ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).homologyπ 1).hom z =
        Hurewicz.loopClass (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) x
          (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) := by
  obtain ⟨z, hz⟩ := exists_iCycles_eq_of_d_eq_zero ℤ
    (singularSimplexChain ℤ (SingularSimplex.ofPath γ)) (d_singularSimplexChain_ofPath ℤ γ)
  refine ⟨z, hz, ?_⟩
  have hι : Function.Injective ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).homologyι 1).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  apply hι
  have e1 := Hurewicz.homologyι_loopClass_mk (R := ℤ) (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
    (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) γ
  have e2 := (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).homology_π_ι 1
  have e3 := congrArg (fun f => f.hom z) e2
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e3
  rw [e3, hz]
  refine Eq.trans ?_ e1.symm
  rw [CGP.pathSimplex_eq_ofPath]
  rfl

/-- The Kronecker pairing of a cocycle with the class of a loop is its value on the loop. -/
theorem kronecker_mk_loopClass (φ : singularCocyclesB ℤ X A 1) {x : X} (γ : Path x x) :
    singularCohomologyB.kronecker ℤ X A 1 (Submodule.Quotient.mk φ)
      (Hurewicz.loopClass (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) x
        (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))) =
      (φ : singularCochain X A 1) (SingularSimplex.ofPath γ) := by
  obtain ⟨z, hz, hcls⟩ := exists_cycles_ofPath γ
  rw [← hcls, singularCohomologyB.kronecker_mk_homologyπ, hz,
    singularChainEval_singularSimplexChain]

/-- Every homomorphism on first homology is the period homomorphism of a cocycle. -/
theorem exists_cocycle_kronecker_eq [PathConnectedSpace X] (κ : singularHomology ℤ 1 X →+ A) :
    ∃ g : singularCocyclesB ℤ X A 1,
      ∀ z, singularCohomologyB.kronecker ℤ X A 1 (Submodule.Quotient.mk g) z = κ z := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨g, hg⟩ := Submodule.Quotient.mk_surjective _ ((singularCohomologyOneEquivHom ℤ X A x).symm
    (κ.comp (Hurewicz.loopClass (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) x)))
  refine ⟨g, fun z => ?_⟩
  obtain ⟨p, rfl⟩ := Hurewicz.loopClass_surjective (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) x z
  obtain ⟨γ, hγ⟩ := exists_fromPath_eq x p.toMul
  obtain rfl : p = Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) :=
    (congrArg Additive.ofMul hγ).symm
  rw [kronecker_mk_loopClass, ← singularCohomologyOneEquivHom_mk x g γ, hg,
    LinearEquiv.apply_symm_apply]
  rfl

/-- A cocycle of a path-connected space all of whose periods vanish is a coboundary. -/
theorem exists_coboundary_eq_of_kronecker_eq_zero [PathConnectedSpace X]
    (g : singularCocyclesB ℤ X A 1)
    (h : ∀ z, singularCohomologyB.kronecker ℤ X A 1 (Submodule.Quotient.mk g) z = 0) :
    ∃ ψ : singularCochain X A 0,
      singularCoboundary ℤ X A 0 ψ = (g : singularCochain X A 1) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have h0 : @Eq (singularCohomologyB ℤ X A 1) (Submodule.Quotient.mk g) 0 := by
    refine (LinearEquiv.map_eq_zero_iff (singularCohomologyOneEquivHom ℤ X A x)).1 ?_
    refine AddMonoidHom.ext fun p => ?_
    obtain ⟨γ, hγ⟩ := exists_fromPath_eq x p.toMul
    obtain rfl : p = Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) :=
      (congrArg Additive.ofMul hγ).symm
    rw [singularCohomologyOneEquivHom_mk, ← kronecker_mk_loopClass, h]
    rfl
  exact mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_zero_iff.1 h0)

/-- The coboundary of a rational cochain read modulo one. -/
theorem singularCoboundary_coe_addCircle (n : ℕ) (φ : singularCochain X ℚ n)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌) :
    singularCoboundary ℤ X (AddCircle (1 : ℚ)) n (fun s => ((φ s : ℚ) : AddCircle (1 : ℚ))) σ =
      ((singularCoboundary ℤ X ℚ n φ σ : ℚ) : AddCircle (1 : ℚ)) :=
  congrFun (singularCoboundary_comp_addMonoidHom ℤ
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))) n φ) σ

/-- **Rational cochains with given periods.**  If `χ` on `H₁(X)` agrees modulo one with `ξ` on
`H₁(U)`, some rational cochain of `X` is a cocycle with periods `ξ` on `U`, has periods `χ`
modulo one, and has an integral coboundary, which vanishes on the simplices in `U`. -/
theorem exists_rationalCochain_of_periods {U : Set X} [PathConnectedSpace X]
    [PathConnectedSpace U] (ξ : singularHomology ℤ 1 U →+ ℚ)
    (χ : singularHomology ℤ 1 X →+ AddCircle (1 : ℚ))
    (h : ∀ z, χ ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map
          (TopCat.ofHom ((ContinuousMap.id X).restrict U))).hom z) = (ξ z : AddCircle (1 : ℚ))) :
    ∃ (g : singularCocyclesB ℤ U ℚ 1) (Γ : singularCochain X ℚ 1) (α : singularCochain X ℤ 2)
      (b : singularCocyclesB ℤ X (AddCircle (1 : ℚ)) 1),
      (∀ σ, singularCoboundary ℤ X ℚ 1 Γ σ = (α σ : ℚ)) ∧
      (∀ σ, (b : singularCochain X (AddCircle (1 : ℚ)) 1) σ = ((Γ σ : ℚ) : AddCircle (1 : ℚ))) ∧
      (∀ σ, (∀ t, SingularSimplex.toMap σ t ∈ U) → α σ = 0) ∧
      singularCochainMap ℤ ℚ 1 ((ContinuousMap.id X).restrict U) Γ = g ∧
      (∀ z, singularCohomologyB.kronecker ℤ U ℚ 1 (Submodule.Quotient.mk g) z = ξ z) ∧
      ∀ z, singularCohomologyB.kronecker ℤ X (AddCircle (1 : ℚ)) 1
        (Submodule.Quotient.mk b) z = χ z := by
  classical
  let incl : C(U, X) := (ContinuousMap.id X).restrict U
  let q : ℚ →+ AddCircle (1 : ℚ) := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))
  obtain ⟨b, hb⟩ := exists_cocycle_kronecker_eq χ
  obtain ⟨g₀, hg₀⟩ := exists_cocycle_kronecker_eq ξ
  -- the reduction of `g₀` and the restriction of `b` differ by a coboundary
  let r : singularCocyclesB ℤ U (AddCircle (1 : ℚ)) 1 :=
    ⟨fun s => q ((g₀ : singularCochain U ℚ 1) s), mem_singularCocycles_iff.2 (by
      funext σ
      refine (singularCoboundary_coe_addCircle 1 _ σ).trans ?_
      rw [mem_singularCocycles_iff.1 g₀.2]
      rfl)⟩
  let d : singularCocyclesB ℤ U (AddCircle (1 : ℚ)) 1 :=
    singularCocycleMap ℤ (AddCircle (1 : ℚ)) 1 incl b - r
  obtain ⟨ψ, hψ⟩ := exists_coboundary_eq_of_kronecker_eq_zero d fun z => by
    obtain ⟨x⟩ := (inferInstance : Nonempty U)
    obtain ⟨p, rfl⟩ := Hurewicz.loopClass_surjective (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) x z
    obtain ⟨γ, hγ⟩ := exists_fromPath_eq x p.toMul
    obtain rfl : p = Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) :=
      (congrArg Additive.ofMul hγ).symm
    have h1 := h (Hurewicz.loopClass (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) x
      (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))))
    rw [Hurewicz.loopClass_map, ← hb, ← hg₀, kronecker_mk_loopClass] at h1
    rw [kronecker_mk_loopClass]
    change (b : singularCochain X (AddCircle (1 : ℚ)) 1)
        ((TopCat.toSSet.map (TopCat.ofHom incl)).app (op ⦋1⦌) (SingularSimplex.ofPath γ)) -
      q ((g₀ : singularCochain U ℚ 1) (SingularSimplex.ofPath γ)) = 0
    rw [SingularSimplex.toSSet_map_ofPath, sub_eq_zero]
    exact (kronecker_mk_loopClass b (γ.map incl.continuous)).symm.trans h1
  -- lift the primitive
  choose lift hlift using fun a : AddCircle (1 : ℚ) => QuotientAddGroup.mk'_surjective _ a
  let g : singularCocyclesB ℤ U ℚ 1 :=
    g₀ + ⟨singularCoboundary ℤ U ℚ 0 fun s => lift (ψ s),
      mem_singularCocycles_of_mem_singularCoboundaries ℤ U ℚ 1
        (mem_singularCoboundaries_succ_iff.2 ⟨_, rfl⟩)⟩
  have hgq : ∀ s, q ((g : singularCochain U ℚ 1) s) =
      (b : singularCochain X (AddCircle (1 : ℚ)) 1)
        ((TopCat.toSSet.map (TopCat.ofHom incl)).app (op ⦋1⦌) s) := by
    intro s
    have h1 : q (singularCoboundary ℤ U ℚ 0 (fun s => lift (ψ s)) s) =
        singularCoboundary ℤ U (AddCircle (1 : ℚ)) 0 ψ s := by
      refine (singularCoboundary_coe_addCircle 0 _ s).symm.trans ?_
      exact congrFun (congrArg (singularCoboundary ℤ U (AddCircle (1 : ℚ)) 0)
        (funext fun s => hlift (ψ s))) s
    change q ((g₀ : singularCochain U ℚ 1) s + singularCoboundary ℤ U ℚ 0 _ s) = _
    rw [map_add, h1, hψ]
    change q _ + ((b : singularCochain X (AddCircle (1 : ℚ)) 1) _ - q _) = _
    abel
  -- extend
  let push : ∀ {n : ℕ}, (TopCat.toSSet.obj (TopCat.of U)) _⦋n⦌ →
      (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ :=
    fun {n} s => (TopCat.toSSet.map (TopCat.ofHom incl)).app (op ⦋n⦌) s
  have hinj : Function.Injective (push (n := 1)) :=
    singularSimplexMap_injective 1 (f := incl) Subtype.val_injective
  let Γ : singularCochain X ℚ 1 := Function.extend (push (n := 1))
    (fun s => (g : singularCochain U ℚ 1) s)
    fun σ => lift ((b : singularCochain X (AddCircle (1 : ℚ)) 1) σ)
  have hΓg : singularCochainMap ℤ ℚ 1 incl Γ = g :=
    funext fun s => hinj.extend_apply (fun s => (g : singularCochain U ℚ 1) s)
      (fun σ => lift ((b : singularCochain X (AddCircle (1 : ℚ)) 1) σ)) s
  have hΓb : ∀ σ, (b : singularCochain X (AddCircle (1 : ℚ)) 1) σ =
      ((Γ σ : ℚ) : AddCircle (1 : ℚ)) := by
    intro σ
    by_cases hσ : ∃ s, push s = σ
    · obtain ⟨s, rfl⟩ := hσ
      rw [show Γ (push s) = (g : singularCochain U ℚ 1) s from hinj.extend_apply _ _ s]
      exact (hgq s).symm
    · rw [show Γ σ = lift _ from Function.extend_apply' _ _ _ hσ]
      exact (hlift _).symm
  have hint : ∀ σ, ∃ n : ℤ, singularCoboundary ℤ X ℚ 1 Γ σ = n := by
    intro σ
    have h1 := singularCoboundary_coe_addCircle 1 Γ σ
    rw [← funext hΓb, mem_singularCocycles_iff.1 b.2] at h1
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℚ)).1 h1.symm
    exact ⟨n, by rw [← hn, zsmul_eq_mul, mul_one]⟩
  choose α hα using hint
  refine ⟨g, Γ, α, b, hα, hΓb, fun σ hσ => ?_, hΓg, fun z => ?_, hb⟩
  · obtain ⟨s, rfl⟩ := exists_map_restrict_eq σ hσ
    have h1 := congrFun (singularCochainMap_singularCoboundary ℤ ℚ 1 incl Γ) s
    rw [hΓg, mem_singularCocycles_iff.1 g.2, singularCochainMap_apply, hα] at h1
    exact Int.cast_eq_zero.1 h1
  · have hmk : @Eq (singularCohomologyB ℤ U ℚ 1) (Submodule.Quotient.mk g)
        (Submodule.Quotient.mk g₀) := by
      refine singularCohomologyB.mk_eq_mk_iff.2
        (mem_singularCoboundaries_succ_iff.2 ⟨fun s => lift (ψ s), ?_⟩)
      change _ = ((g₀ : singularCochain U ℚ 1) + singularCoboundary ℤ U ℚ 0 _) - g₀
      abel
    rw [hmk, hg₀]

end FurtherProofs.RationalSurgery.AlgebraicTopology
