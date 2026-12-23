/-
Comparison of the equivariant Frobenius system with the universal rank two system.
-/
import Canon.Khovanov.RankTwoFrobenius
import Canon.Khovanov.RankTwoGrading
import Canon.Khovanov.UniversalFrobenius.Equivariant.LinkHomology
import Canon.Lemmas.Frobenius.Basic
import Canon.Lemmas.Khovanov.RankTwoGradedIso
import Canon.Lemmas.Khovanov.RankTwoShift

/-!
# The equivariant Frobenius system and the universal system

The equivariant system of `U(2)` is the universal rank two system transported along the
identifications of the rings, with its link homology and bidegrees.

## Main results

* `FurtherTheory.map_parameters`, `FurtherTheory.exists_rankTwoFrobenius_iso`,
  `FurtherTheory.exists_linkHomologyEquiv`, `FurtherTheory.exists_presentationEquiv`.
-/

open AlgebraicTopology KhovanovB KhovanovB.EquivariantFrobeniusSystem MulAction DirectSum Diagram
  CategoryTheory
open scoped LinearAlgebra.Projectivization QuadraticAlgebra

namespace FurtherTheory

attribute [local instance] equivariantLineAlgebra

/-- The ring `A_G` is `R_G[X]/(X² - hX - t)`: the pull-back is the inclusion, `X` the generator
and integration the counit. -/
theorem exists_totalEquiv :
    ∃ Ψ : QuadraticAlgebra EquivariantPointRing t h ≃+* EquivariantLineRing,
      (∀ r, Ψ (algebraMap _ _ r) = linePullback r) ∧ Ψ ω = X ∧
      ∀ a, equivariantIntegration (Ψ a) = rankTwoCounit h t a := by
  let g : QuadraticAlgebra EquivariantPointRing t h → EquivariantLineRing := fun a =>
    linePullback a.re + linePullback a.im * X
  have hg : Function.Bijective g := free.comp (QuadraticAlgebra.equivProd t h).bijective
  have hmul : ∀ a b, g (a * b) = g a * g b := fun a b => by
    simp only [g, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_add, map_mul]
    let _ : CommRing EquivariantLineRing := equivariantLineCommRing
    linear_combination (-(linePullback a.im * linePullback b.im)) * X_mul_X
  have hadd : ∀ a b, g (a + b) = g a + g b := fun a b => by
    simp only [g, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add, add_mul]
    abel
  refine ⟨RingEquiv.ofBijective (RingHom.mk' ⟨⟨g, by simp [g]⟩, hmul⟩ hadd) hg,
    fun r => show g (algebraMap _ _ r) = _ by simp [g], show g ω = _ by simp [g], fun a => ?_⟩
  show equivariantIntegration (g a) = a.im
  exact apply_add isFibreIntegration_equivariantIntegration
    isQuotientChernClass_quotientClass a.re a.im

/-- The system is the rank two system of its parameters, as a Frobenius algebra, by an isomorphism
that takes the generator to the class of the quotient bundle. -/
theorem exists_rankTwoFrobenius_iso :
    ∃ e : rankTwoFrobenius h t ≅ EquivariantFrobeniusSystem,
      e.hom (ω : QuadraticAlgebra EquivariantPointRing t h) = X := by
  obtain ⟨Ψ, hΨ, hX, hε⟩ := exists_totalEquiv
  let e : (rankTwoFrobenius h t).carrier ≃ₐ[EquivariantPointRing]
      (KhovanovB.EquivariantFrobeniusSystem : CommFrobAlgCat EquivariantPointRing).carrier :=
    AlgEquiv.ofRingEquiv (f := Ψ) hΨ
  have he : ∀ a, (Coalgebra.counit (e a) : EquivariantPointRing) = Coalgebra.counit a := fun a =>
    hε a
  obtain ⟨f, hf⟩ := FrobeniusAlgebra.exists_bialgHom_of_algEquiv e he
  obtain ⟨g, hgf, hfg⟩ := FrobeniusAlgebra.exists_bialgHom_inverse f
  exact ⟨{ hom := f, inv := g, hom_inv_id := hgf, inv_hom_id := hfg }, (hf _).trans hX⟩

variable (φ : MvPolynomial (Fin 2) ℤ ≃+* EquivariantPointRing)
  (ψ : QuadraticAlgebra (MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 1) (MvPolynomial.X 0) ≃+*
    EquivariantLineRing)

/-- Against isomorphisms `φ`, `ψ` with the universal system taking `X` to the class of the
quotient bundle, `h` and `t` are the images of the variables. -/
theorem map_parameters
    (hπ : ∀ r, ψ (algebraMap _ _ r) = equivariantPullback (ℙ ℂ (Fin 2 → ℂ)) (φ r))
    (hω : ψ ω = X) : φ (MvPolynomial.X 0) = h ∧ φ (MvPolynomial.X 1) = t := by
  have e : (φ (MvPolynomial.X 1), φ (MvPolynomial.X 0)) = (t, h) := free.1 <| by
    dsimp only
    rw [← X_mul_X, ← hπ, ← hπ, ← hω, ← map_mul, ← map_add, ← map_mul]
    exact congrArg ψ (QuadraticAlgebra.ext (by simp) (by simp))
  exact ⟨(Prod.ext_iff.1 e).2, (Prod.ext_iff.1 e).1⟩

/-- The link homology of the equivariant system is that of the universal system, with the
bidegrees, semilinearly along the identification of the ground rings. -/
theorem exists_linkHomologyEquiv
    (hφ : ∀ (n : ℕ) r, r ∈ universalGrading n ↔ ∃ y, φ r = DirectSum.of (fun k =>
      singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ k) n y)
    (hπ : ∀ r, ψ (algebraMap _ _ r) = equivariantPullback (ℙ ℂ (Fin 2 → ℂ)) (φ r))
    (hω : ψ ω = X)
    (D : PD) (o : D.Orientation) (σ : D.State → D.Crossing → ℤ) (hσ : IsSignAssignment D σ)
    (i : ℤ) :
    ∃ η : (rankTwoComplex (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 1)
        D o σ hσ).homology i ≃+ linkHomology D o σ hσ i,
      (∀ r x, η (r • x) = φ r • η x) ∧
        ∀ (hH : MvPolynomial.X 0 ∈ universalGrading 2)
          (hT : MvPolynomial.X 1 ∈ universalGrading 4) (j : ℤ) x,
          x ∈ rankTwoHomologyPart (MvPolynomial.X 0) (MvPolynomial.X 1) universalGrading
              hH hT D o σ hσ i j ↔ η x ∈ linkHomologyPart D o σ hσ i j := by
  have hθ := RankTwo.mem_universalGrading_iff_of_ringEquiv (A := EquivariantPointRing)
    (fun k => DirectSum.of (fun k => singularCohomologyB ℤ
      (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ k) k)
    (fun a => DirectSum.induction_on a (zero_mem _)
      (fun k x => le_iSup (fun k => AddMonoidHom.mrange (DirectSum.of (fun k =>
        singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ k) k)) k
          ⟨x, rfl⟩)
      fun _ _ hx hy => add_mem hx hy)
    φ hφ (RingEquiv.refl _) equivariantPointGrading fun _ _ => mem_equivariantPointGrading_iff
  obtain ⟨h0, t0⟩ := map_parameters φ ψ hπ hω
  obtain ⟨η, hη, hpart⟩ := RankTwo.exists_homologyAddEquiv_of_ringEquiv φ universalGrading
    equivariantPointGrading hθ h0 t0 D o σ hσ i
  exact ⟨η, hη, fun hH hT j x => hpart hH hT h_mem t_mem j x⟩

/-- A class `u` of degree `2` that integrates to `1` along the fibre is `q` moved by a class `a` of
degree `2` from the base, so the link homology of the presentation by `u` is again that of the
universal system, with the bidegrees in any grading by the degrees of cohomology. -/
theorem exists_presentationEquiv
    (hφ : ∀ (n : ℕ) r, r ∈ universalGrading n ↔ ∃ y, φ r = DirectSum.of (fun k =>
      singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ k) n y)
    (hψ : ∀ (n : ℕ) a, a ∈ universalAlgebraGrading n ↔ ∃ y, ψ a = DirectSum.of (fun k =>
      singularCohomologyB ℤ (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ k)
        n y)
    (hπ : ∀ r, ψ (algebraMap _ _ r) = equivariantPullback (ℙ ℂ (Fin 2 → ℂ)) (φ r))
    {f : EquivariantLineRing →+ EquivariantPointRing}
    (hε : ∀ a, f (ψ a) = φ (rankTwoCounit (MvPolynomial.X 0) (MvPolynomial.X 1) a))
    (hH : MvPolynomial.X 0 ∈ universalGrading 2) (hT : MvPolynomial.X 1 ∈ universalGrading 4)
    {u : EquivariantLineRing} (hu : ∃ y, u = DirectSum.of (fun k =>
      singularCohomologyB ℤ (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ k) 2 y)
    (hfu : f u = 1) {h' t' : EquivariantPointRing}
    (hrel : u * u = equivariantPullback (ℙ ℂ (Fin 2 → ℂ)) t' +
      equivariantPullback (ℙ ℂ (Fin 2 → ℂ)) h' * u)
    (𝒢 : ℤ → Submodule ℤ EquivariantPointRing) [GradedRing 𝒢]
    (h𝒢 : ∀ (n : ℕ) b, b ∈ 𝒢 n ↔ ∃ y, b = DirectSum.of (fun k =>
      singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ k) n y) :
    ∃ (hh : h' ∈ 𝒢 2) (ht : t' ∈ 𝒢 4), ∀ (D : PD) (o : D.Orientation)
      (σ : D.State → D.Crossing → ℤ) (hσ : IsSignAssignment D σ) (i : ℤ),
      ∃ η : (rankTwoComplex (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 1)
          D o σ hσ).homology i ≃+ (rankTwoComplex h' t' D o σ hσ).homology i,
        (∀ r x, η (r • x) = φ r • η x) ∧
          ∀ (hH : MvPolynomial.X 0 ∈ universalGrading 2)
            (hT : MvPolynomial.X 1 ∈ universalGrading 4) (j : ℤ) x,
            x ∈ rankTwoHomologyPart (MvPolynomial.X 0) (MvPolynomial.X 1) universalGrading
                hH hT D o σ hσ i j ↔
              η x ∈ rankTwoHomologyPart h' t' 𝒢 hh ht D o σ hσ i j := by
  obtain ⟨y, rfl⟩ := hu
  obtain ⟨z, hz⟩ := ψ.surjective (DirectSum.of (fun k => singularCohomologyB ℤ
    (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ k) 2 y)
  have ha : z.re ∈ universalGrading 2 := ((hψ 2 z).2 ⟨y, hz⟩).1
  have him : z.im = 1 := φ.injective (by
    rw [map_one]
    exact ((hε z).symm.trans ((congrArg f hz).trans hfu)))
  have hsq : z * z = algebraMap _ _ (φ.symm t') + algebraMap _ _ (φ.symm h') * z :=
    ψ.injective (by
      rw [map_mul, map_add, map_mul, hπ, hπ, hz, φ.apply_symm_apply, φ.apply_symm_apply]
      exact hrel)
  have h0 : φ.symm h' = MvPolynomial.X 0 + 2 * z.re := by
    have := congrArg QuadraticAlgebra.im hsq
    simp [him] at this
    linear_combination -this
  have t0 : φ.symm t' = MvPolynomial.X 1 - MvPolynomial.X 0 * z.re - z.re ^ 2 := by
    have := congrArg QuadraticAlgebra.re hsq
    simp [him, h0] at this
    linear_combination -this
  have hθ := RankTwo.mem_universalGrading_iff_of_ringEquiv (A := EquivariantPointRing)
    (fun k => DirectSum.of (fun k => singularCohomologyB ℤ
      (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ k) k)
    (fun a => DirectSum.induction_on a (zero_mem _)
      (fun k x => le_iSup (fun k => AddMonoidHom.mrange (DirectSum.of (fun k =>
        singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ k) k)) k
          ⟨x, rfl⟩)
      fun _ _ hx hy => add_mem hx hy)
    φ hφ (RingEquiv.refl _) 𝒢 fun n b => h𝒢 n b
  have hh' : φ.symm h' ∈ universalGrading 2 := by
    rw [h0, two_mul]
    exact add_mem hH (add_mem ha ha)
  have ht' : φ.symm t' ∈ universalGrading 4 := by
    rw [t0, sq]
    exact sub_mem (sub_mem hT (SetLike.mul_mem_graded hH ha)) (SetLike.mul_mem_graded ha ha)
  have hh : h' ∈ 𝒢 2 := φ.apply_symm_apply h' ▸ (hθ 2 _).1 hh'
  have ht : t' ∈ 𝒢 4 := φ.apply_symm_apply t' ▸ (hθ 4 _).1 ht'
  refine ⟨hh, ht, fun D o σ hσ i => ?_⟩
  obtain ⟨E, hE⟩ := RankTwo.exists_homologyEquiv_shift universalGrading (MvPolynomial.X 0)
    (MvPolynomial.X 1) ha h0 t0 o hσ i
  obtain ⟨η, hη, hpart⟩ := RankTwo.exists_homologyAddEquiv_of_ringEquiv φ universalGrading
    𝒢 hθ (φ.apply_symm_apply h') (φ.apply_symm_apply t') D o σ hσ i
  refine ⟨E.toAddEquiv.trans η, fun r x => ?_, fun hH hT j x => ?_⟩
  · exact (congrArg η (map_smul E r x)).trans (hη r (E x))
  · exact (hE hH hT hh' ht' j x).trans (hpart hh' ht' hh ht j (E x))

end FurtherTheory
