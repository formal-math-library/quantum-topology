import Canon.Lemmas.ClassicalLanglands.DModule.Inequality
import Canon.Lemmas.ClassicalLanglands.DModule.Serre
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Morphism
import Canon.Lemmas.LanglandsStatement.DualResolution
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.ChartCokernel
import Canon.Lemmas.LanglandsStatement.Semipurity.AffineSpaceSupport

/-!
# The dual of a holonomic module on an affine chart

Let `U` be an affine open whose coordinates identify its functions with polynomials and `M` a
holonomic D-module. Then there is a chart module `N` on `U` such that the sections of `M` and `N`,
as modules over the Weyl algebra, the latter turned into a right module, have projective
resolutions of length `n` dual to each other in complementary degrees. This is the datum asked by
`Semipurity.subsingleton_ext_attractingSubspace`.

## Main results

* `DifferentialFrame.exists_of_ringEquiv`: frames transport along ring isomorphisms.
* `Semipurity.exists_dual_chartModule`.
-/

universe u v w

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement Monodromic

noncomputable section

namespace DifferentialFrame

variable {R : Type u} {D E : Type v} [CommRing R] [Ring D] [Ring E] {n : ℕ}

/-- A frame transported along an isomorphism of rings, with the same derivations. -/
theorem exists_of_ringEquiv (Φ : DifferentialFrame R D n) (e : E ≃+* D) :
    ∃ Ψ : DifferentialFrame R E n, (∀ f, e (Ψ.coeff f) = Φ.coeff f) ∧
      (∀ i, e (Ψ.op i) = Φ.op i) ∧ Ψ.der = Φ.der := by
  let c : R →+* E := e.symm.toRingHom.comp Φ.coeff
  let o : Fin n → E := fun i => e.symm (Φ.op i)
  have ho : ∀ i j, Commute (o i) (o j) := fun i j => (Φ.op_commute i j).map e.symm
  have hnf : ∀ s, normalFormHom c o ho s = e.symm (Φ.nf s) := fun s => by
    induction s using MvPolynomial.induction_on' with
    | monomial α a =>
      rw [nf_monomial, map_mul]
      refine (AddMonoidAlgebra.liftNC_single _ _ _ _).trans (congrArg (c a * ·) ?_)
      change evalCommuting o ho _ = e.symm (evalCommuting Φ.op Φ.op_commute _)
      have h : evalCommuting o ho =
          e.symm.toRingHom.toIntAlgHom.comp (evalCommuting Φ.op Φ.op_commute) :=
        MvPolynomial.algHom_ext fun i => by simp [evalCommuting, o]
      rw [h]
      rfl
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  refine ⟨⟨c, Φ.der, o, ho, fun i f => ?_, ?_⟩, fun f => e.apply_symm_apply _,
    fun i => e.apply_symm_apply _, rfl⟩
  · simp only [c, o, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      ← map_mul, ← map_add, Φ.op_coeff]
  · rw [funext hnf]
    exact e.symm.bijective.comp Φ.nf.bijective

end DifferentialFrame

namespace Semipurity

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin n))
  (hpoly : Function.Bijective
    (MvPolynomial.aeval c.coord : MvPolynomial (Fin n) k →ₐ[k] Γ(X.left, U)))

include hpoly in
/-- The sections on the chart of a module with small characteristic variety have a dual chart
module, with resolutions over the Weyl algebra dual to each other. -/
theorem exists_dual_chartModule {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : IsHolonomicDModule M) :
    ∃ (N : SheafOfModules.{u} (differentialOperatorSheaf X)) (_ : IsChartModule U N)
      (R : ProjectiveResolution ((weylRestrict hU c).obj ((sectionsAt U).obj M)))
      (R' : ProjectiveResolution
        (Weyl.leftToRight.obj ((weylRestrict hU c).obj ((sectionsAt U).obj N))))
      (θ : ∀ p q : ℕ, p + q = n → (R'.complex.X q ≃ₗ[(WeylAlgebra k (Fin n))ᵐᵒᵖ]
        (R.complex.X p →ₗ[WeylAlgebra k (Fin n)] WeylAlgebra k (Fin n)))),
      (∀ p, Module.Finite (WeylAlgebra k (Fin n)) (R.complex.X p)) ∧
      IsZero (R.complex.X (n + 1)) ∧
      (∀ (p q : ℕ) (h : p + (q + 1) = n) (h' : p + 1 + q = n) (x : R'.complex.X (q + 1)),
        θ (p + 1) q h' ((R'.complex.d (q + 1) q).hom x) =
          dualPrecomp (R.complex.d (p + 1) p).hom (θ p (q + 1) h x)) ∧
      IsZero (R'.complex.X (n + 1)) := by
  let A := WeylAlgebra k (Fin n)
  let D := differentialOperatorsOn X U
  let w : A ≃+* D :=
    RingEquiv.ofBijective (chartWeylHom X hU c).toRingHom (chartWeylHom_bijective X hU c hpoly)
  have := smooth_sections (k := k) hU
  have : IsNoetherianRing Γ(X.left, U) := isNoetherianRing_sections hU
  have : IsRegularRing Γ(X.left, U) := (Algebra.smooth_iff_isRegularRing k _).1 inferInstance
  obtain ⟨Ψ, hc, ho, hder⟩ := (differentialFrameOn X hU c).exists_of_ringEquiv w
  have hΦ := isCoordinate_differentialFrameOn hU c
  have hΨ : Ψ.IsCoordinate k :=
    ⟨fun i r => by rw [hder]; exact hΦ.der_algebraMap i r, by rw [hder]; exact hΦ.span_eq_top⟩
  have hchar := (isHolonomicDModule_iff.1 hM).2 ⟨U, hU⟩ n c
  let MW := (weylRestrict hU c).obj ((sectionsAt U).obj M)
  let : Module A (dSections M U) := Module.compHom _ (chartWeylHom X hU c).toRingHom
  have hMW : Ψ.HasCharDimLE MW n :=
    DifferentialFrame.HasCharDimLE.of_ringEquiv (Φ := Ψ) (M := dSections M U) w hc ho
      (fun _ _ => rfl) hchar
  obtain ⟨M', hM', R, R', θ, hfin, hR, hθ, hzero⟩ := hMW.exists_dual_resolutions hΨ
    (fun P _ => inferInstance) fun P _ => c.height_add_ringKrullDim_quotient_mvPolynomial P
  obtain ⟨L, ⟨i⟩⟩ := Weyl.exists_leftToRight_iso M'
  have : Module.Finite Aᵐᵒᵖ M' := hM'.1
  have : Module.Finite Aᵐᵒᵖ (Weyl.leftToRight.obj L) := Module.Finite.equiv i.toLinearEquiv.symm
  let P : ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U)) :=
    (ModuleCat.restrictScalars w.symm.toRingHom).obj L
  have : Module.Finite ((differentialOperatorSheaf X).obj.obj (op U)) P := by
    let τ : Aᵐᵒᵖ →+* (differentialOperatorSheaf X).obj.obj (op U) :=
      w.toRingHom.comp (WeylAlgebra.principalAntiautomorphism k (Fin n)).toRingEquiv.toRingHom
    have : RingHomSurjective τ :=
      ⟨w.surjective.comp (WeylAlgebra.principalAntiautomorphism k (Fin n)).surjective⟩
    let f : Weyl.leftToRight.obj L →ₛₗ[τ] P :=
      { toFun := fun y => y
        map_add' := fun _ _ => rfl
        map_smul' := fun a y => congrArg (fun b : A => (b • (show L from y) : L))
          (w.symm_apply_apply (WeylAlgebra.principalAntiautomorphism k (Fin n) a)).symm }
    exact Module.Finite.of_surjective f fun y => ⟨y, rfl⟩
  have := isNoetherianRing_differentialOperatorsOn U hU c
  obtain ⟨N, hN, ⟨eN⟩⟩ : ∃ N, IsChartModule U N ∧
      Nonempty ((sectionsAt U).obj N ≅ P) := by
    let : Module D P := inferInstanceAs
      (Module ((differentialOperatorSheaf X).obj.obj (op U)) P)
    have : Module.Finite D P := ‹_›
    obtain ⟨N, hN, ⟨E⟩⟩ := exists_isChartModule_linearEquiv U hU P
    exact ⟨N, hN, ⟨E.toModuleIso (X₁ := (sectionsAt U).obj N) (X₂ := P)⟩⟩
  let j : (weylRestrict hU c).obj ((sectionsAt U).obj N) ≅ L :=
    (weylRestrict hU c).mapIso eN ≪≫
      (ModuleCat.restrictScalarsComp' _ _ (RingHom.id _)
        (RingHom.ext fun a => (w.symm_apply_apply a).symm)).symm.app L ≪≫
      (ModuleCat.restrictScalarsId' _ rfl).app L
  let ι : M' ≅ Weyl.leftToRight.obj ((weylRestrict hU c).obj ((sectionsAt U).obj N)) :=
    i.symm ≪≫ Weyl.leftToRight.mapIso j.symm
  let S : ProjectiveResolution
      (Weyl.leftToRight.obj ((weylRestrict hU c).obj ((sectionsAt U).obj N))) :=
    { complex := R'.complex
      π := R'.π ≫ (ChainComplex.single₀ _).map ι.hom }
  exact ⟨N, hN, R, S, θ, hfin, hR, hθ, hzero⟩

end Semipurity
