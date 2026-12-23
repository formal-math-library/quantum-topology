/-
The Chern form of the line bundle of theta functions on the classes of representations.
-/
import Canon.Goldman.LiouvilleMeasure
import Canon.Lemmas.FurtherProofs.LaszloTheta.Maps
import Canon.Lemmas.FurtherProofs.ThetaMetric.OppositeMarking
import Canon.Lemmas.FurtherProofs.ThetaMetric.Quotient
import Canon.Lemmas.FurtherProofs.ThetaMetric.ThetaLength
import Canon.StatementNotions.PairingForm

/-!
# The Chern form of the line bundle of theta functions

On the space of complex points of the moduli space, the classes of representations, the line bundle
of the theta functions has the Chern form `r m ω`, where the trace form of the representation with
values in `SU(N)` is `m` times the form that defines `ω`. The classes are identified with the points
by a marking opposite to the orientation of the surface.

## Main results

* `ThetaMetric.isGoodCovector_of_ker`: covectors for which the theta function does not vanish at a
  trivial bundle.
* `ThetaMetric.exists_hasChernForm`
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CharacterVariety FlatConnection Goldman LaszloRoute
open LaszloTheta QuantumRep.SUn QuotientCharts Scheme.Modules StatementNotions UpperHalfPlane
open scoped Manifold ContDiff MatrixGroups

namespace ThetaMetric

variable {g N n q r : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {xs : Fin q → ℍ}

/-- A theta function that does not vanish at the trivial bundle of rank `N` does not vanish at the
trivial line bundle. -/
theorem isGoodCovector_of_ker {lam : Fin q → Fin r → ℂ} (hN : 0 < N)
    (hker : (sectionEquations h (fun _ => (1 : Matrix (Fin N) (Fin N) ℂ)) n xs lam).ker = ⊥) :
    IsGoodCovector h n xs lam := by
  let A : Matrix (Fin N) (Fin 1) ℂ := Matrix.of fun _ _ => 1
  have hA : ∀ _ : Fin g × Fin 2, (1 : Matrix (Fin N) (Fin N) ℂ) * A =
      A * (1 : Matrix (Fin 1) (Fin 1) ℂ) := fun _ => by rw [Matrix.one_mul, Matrix.mul_one]
  refine LinearMap.ker_eq_bot'.2 fun u hu => funext fun l => Subtype.ext (funext fun z => ?_)
  have h₁ := LinearMap.ker_eq_bot'.1 hker (fun l => LaszloTheta.sectionMap h n A hA (u l)) <|
    funext fun i => by
      rw [sectionEquations_sectionMap, hu, Pi.zero_apply, Matrix.mulVec_zero, Pi.zero_apply]
  have h₂ := congrFun (congrFun (congrArg Subtype.val (congrFun h₁ l)) z) ⟨0, hN⟩
  funext k
  rw [Subsingleton.elim k 0]
  simpa [LaszloTheta.sectionMap, A, Matrix.mulVec, dotProduct] using h₂

/-- **The Chern form of the line bundle of theta functions** on a quotient whose complex points are
the classes of representations. -/
theorem exists_hasChernForm {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    {oS : Manifold.Orientation (𝓡 2) S} {x : S} (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g)
    (hN : 2 ≤ N) (hr : 0 < r) (hh : IsTeichmullerPoint h) (hn : IsGoodDegree (mirrorMarking h) N n)
    (hq : q = r * functionCount (mirrorMarking h) n)
    (hx : ∀ i, (xs i : ℂ) ∉ markedOrbit (mirrorMarking h)) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {G : Type} [TopologicalSpace G] [T2Space G]
    [CompactSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G] {V : G →* Matrix.specialUnitaryGroup (Fin N) ℂ}
    (hV : Continuous V) {B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)} {m : ℕ}
    (hm : IsTraceForm V B m) {M : Type} [TopologicalSpace M] [T2Space M] {d : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    {p : centralLocus (FundamentalGroup S x)ᵐᵒᵖ G → M}
    {w : ∀ y : M, TangentSpace (𝓡 d) y [⋀^Fin 2]→L[ℝ] ℝ}
    (hw : IsPairingForm 𝓘(ℝ, E) (𝓡 d) oS ((4 * Real.pi ^ 2)⁻¹ • B) p w)
    {H : Type} [CommRing H] [HopfAlgebra ℂ H] {Y : Type*} [Category Y]
    {T : Y ⥤ Over (Spec (CommRingCat.of ℂ))} {ι : Type} {A : QuotientCharts H T ι}
    [∀ i, Algebra.FiniteType ℂ (A.B i)] {μ : H →ₗ[ℂ] ℂ} (hμ : RightComodule.IsNormalizedIntegral μ)
    (Q : A.Quotient) {l : ι → Fin q → Fin r → ℂ}
    (hl : ∀ i, IsGoodCovector (mirrorMarking h) n xs (l i)) {L : Q.pt.left.Modules}
    [L.IsQuasicoherent] (hL : L.IsInvertible) {σ : ι → Γ(L, ⊤)}
    (hσ : ∀ i, (nonvanishingLocus L (σ i) : Set Q.pt.left) = Set.range (Q.chart i).left)
    (hratio : ∀ i k, Q.pull L (σ k) (A.obj i) = ratioFunction A i k • Q.pull L (σ i) (A.obj i))
    (hC : letI : TopologicalSpace (HomConj (FundamentalGroup S x)ᵐᵒᵖ G) := homConjTopology _ G
      ∀ e : (FundamentalGroup S x)ᵐᵒᵖ ≃* SurfaceGroup g,
      ∃ (Φ : analyticPoints Q.pt ≃ₜ HomConj (FundamentalGroup S x)ᵐᵒᵖ G)
        (j : M → analyticPoints Q.pt)
        (J : ∀ y : M, TangentSpace (𝓡 d) y →L[ℝ] TangentSpace (𝓡 d) y),
        (∀ φ i, (sectionEquations (mirrorMarking h) (rep V e φ).value n xs (l i)).ker = ⊥ ↔
          ∃ b, Φ (Q.point i b) = HomConj.mk φ) ∧
        (∀ φ i k b (D : Module.End ℂ (Fin q → Fin N → ℂ)), Φ (Q.point i b) = HomConj.mk φ →
          D ∘ₗ sectionEquations (mirrorMarking h) (rep V e φ).value n xs (l i) =
            sectionEquations (mirrorMarking h) (rep V e φ).value n xs (l k) →
              b (A.ratio i k) = D.det) ∧
        (∀ φ, Φ (j (p φ)) = HomConj.mk φ.1) ∧ IsComplexStructure (𝓡 d) j J ∧
          IsPeriodRotation E h (fun φ => rep V e φ.1) p J) :
    letI : TopologicalSpace (HomConj (FundamentalGroup S x)ᵐᵒᵖ G) := homConjTopology _ G
    ∃ (Φ : analyticPoints Q.pt ≃ₜ HomConj (FundamentalGroup S x)ᵐᵒᵖ G)
      (j : M → analyticPoints Q.pt),
      (∀ φ, Φ (j (p φ)) = HomConj.mk φ.1) ∧ HasChernForm (𝓡 d) j L ((r * m) • w) := by
  let _ : TopologicalSpace (HomConj (FundamentalGroup S x)ᵐᵒᵖ G) := homConjTopology _ G
  obtain ⟨e, he⟩ := exists_isOppositeMarking oS x hS (by omega)
  obtain ⟨Φ, j, J, h₁, h₂, hj, hJ, hrot⟩ := hC e
  obtain ⟨f, hf⟩ := exists_isThetaLength hg hN hh hr hn hq hx hV hm he hw hrot
  refine ⟨Φ, j, hj, hf.hasChernForm_quotient hw.isSmoothQuotient.surjective hμ Q hJ hl
    (fun φ i => (h₁ φ.1 i).trans ?_) (fun φ i k b D hb => h₂ φ.1 i k b D ?_) hL hσ hratio⟩
  · simp only [← hj, Φ.injective.eq_iff]
  · rw [hb, hj]

end ThetaMetric
