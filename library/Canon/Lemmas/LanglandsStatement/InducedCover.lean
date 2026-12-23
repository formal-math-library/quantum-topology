import Canon.Lemmas.ClassicalLanglands.Coherent.Projective.NegTwistHom
import Canon.Lemmas.ClassicalLanglands.DModule.Serre
import Canon.Lemmas.ClassicalLanglands.Fourier.InductionCoherent

/-!
# Coherent D-modules are covered by induced negative line bundles

On a smooth scheme with projective chart data every coherent D-module is the target of an
epimorphism from a finite sum of copies of the module induced from `𝒪(-m)`, for all large `m`,
and the kernel is coherent.

## Main results

* `LanglandsStatement.isCoherentDModule_induce_negTwist`.
* `LanglandsStatement.exists_forall_shortExact_induce_negTwist`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry
  ClassicalLanglands

namespace LanglandsStatement

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [X.left.IsSeparated] (D : ProjectiveChartData X.hom)

attribute [local instance] sectionsAlgebra Abelian.hasFiniteBiproducts

/-- The D-module induced from `𝒪(-m)` is coherent. -/
theorem isCoherentDModule_induce_negTwist (m : ℕ) :
    IsCoherentDModule ((induceAction X).obj (D.negTwist m)) := by
  refine isCoherentDModule_induceAction _ fun x => ?_
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (D.iSup_chart.ge (show x ∈ (⊤ : X.left.Opens) from trivial))
  exact ⟨_, hi, D.isAffineOpen_chart i, (D.negTwistCocycle m).finite_sections i⟩

/-- For all large `m` a coherent D-module is the quotient of a finite sum of copies of the module
induced from `𝒪(-m)` by a coherent submodule. -/
theorem exists_forall_shortExact_induce_negTwist
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsCoherentDModule M) :
    ∃ n m₀ : ℕ, ∀ m, m₀ ≤ m →
      ∃ (S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X))) (_ : S.ShortExact)
        (_ : S.X₃ ≅ M), Nonempty (S.X₂ ≅ ⨁ fun _ : Fin n => (induceAction X).obj (D.negTwist m)) ∧
          IsCoherentDModule S.X₁ := by
  classical
  have : ((forgetAction X).obj M).IsQuasicoherent := hM.1
  choose T hT using fun i => (hM.finite (D.isAffineOpen_chart i)).fg_top
  have := Fintype.ofFinite D.index
  let n := Fintype.card (Σ i : D.index, T i)
  let σ := Fin n
  let r : σ ≃ Σ i : D.index, T i := (Fintype.equivFin _).symm
  choose b hb using fun p : σ =>
    D.exists_forall_hom_negTwist (M := (forgetAction X).obj M) (r p).1 (r p).2.1
  refine ⟨n, Finset.univ.sup b, fun m hm => ?_⟩
  choose φ hφ using fun p : σ => hb p m ((Finset.le_sup (Finset.mem_univ p)).trans hm)
  let I := (induceAction X).obj (D.negTwist m)
  let ψ (p : σ) : I ⟶ M := ((induceActionAdjunction X).homEquiv _ _).symm (φ p)
  let Φ : (⨁ fun _ : σ => I) ⟶ M := biproduct.desc ψ
  have hI := isCoherentDModule_induce_negTwist D m
  have hS : isQuasicoherentDModule X (⨁ fun _ : σ => I) :=
    (isQuasicoherentDModule X).prop_of_isLimit_fan (biproduct.isLimit _) fun _ => hI.1
  have hepi : Epi Φ := by
    refine epi_of_forall_surjective Φ hS hM.1 D.chart D.isAffineOpen_chart D.iSup_chart fun i => ?_
    let L := LinearMap.range (dSectionsMap Φ (D.chart i))
    suffices L = ⊤ from LinearMap.range_eq_top.1 this
    refine eq_top_iff.2 (hT i ▸ Submodule.span_le.2 fun x hx => ?_)
    obtain ⟨p, hp⟩ := r.surjective ⟨i, x, hx⟩
    let e := ((induceActionAdjunction X).unit.app (D.negTwist m)).app (D.chart i)
      ((D.negTwistCocycle m).generator i)
    refine ⟨(biproduct.ι (fun _ : σ => I) p).val.app (op (D.chart i)) e, ?_⟩
    have hψ : (induceActionAdjunction X).unit.app (D.negTwist m) ≫ (forgetAction X).map (ψ p) =
        φ p := by
      exact ((induceActionAdjunction X).homEquiv_unit _ _ _).symm.trans
        (((induceActionAdjunction X).homEquiv _ _).apply_symm_apply _)
    have key : (φ p).app (D.chart i) ((D.negTwistCocycle m).generator i) = x := by
      have h := hφ p
      revert h
      generalize φ p = χ
      rw [hp]
      exact id
    have hΦ : biproduct.ι (fun _ : σ => I) p ≫ Φ = ψ p := biproduct.ι_desc _ _
    refine (congr(($hΦ).val.app (op (D.chart i)) e)).trans ?_
    exact (congr(Scheme.Modules.Hom.app $hψ (D.chart i)
      ((D.negTwistCocycle m).generator i))).trans key
  refine ⟨ShortComplex.mk (kernel.ι Φ) Φ (kernel.condition Φ),
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel Φ) }, Iso.refl _,
    ⟨Iso.refl _⟩, ?_⟩
  have hsum : IsCoherentDModule (⨁ fun _ : σ => I) := by
    refine isCoherentDModule_iff_forall_finite.2 ⟨hS, fun U hU => ?_⟩
    have : Module.Finite (differentialOperatorsOn X U) (dSections I U) := hI.finite hU
    have := Fintype.ofFinite σ
    let f : (σ → dSections I U) →ₗ[differentialOperatorsOn X U]
        dSections (⨁ fun _ : σ => I) U :=
      ∑ p, (dSectionsMap (biproduct.ι (fun _ : σ => I) p) U).comp (LinearMap.proj p)
    refine Module.Finite.of_surjective f fun z => ⟨fun p =>
      dSectionsMap (biproduct.π (fun _ : σ => I) p) U z, ?_⟩
    let ev : ((⨁ fun _ : σ => I) ⟶ ⨁ fun _ : σ => I) →+ dSections (⨁ fun _ : σ => I) U :=
      AddMonoidHom.mk' (fun g => g.val.app (op U) z) fun _ _ => rfl
    have htot := congrArg ev (biproduct.total (f := fun _ : σ => I))
    rw [map_sum] at htot
    exact (LinearMap.sum_apply _ _ _).trans htot
  exact hsum.of_mono (kernel.ι Φ) (isQuasicoherentDModule_kernel Φ hS hM.1)

end LanglandsStatement

end
