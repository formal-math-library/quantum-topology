/-
The Chern–Simons lines descend to every smooth structure on the classes.
-/
import Canon.ChernSimons.Classical.PrequantumBundle
import Canon.Lemmas.ChernSimons.Prequantum.Curvature
import Canon.Lemmas.ChernSimons.PrequantumConnection
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.ConnectionsSide
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.CupNondegenerate
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.DescentAssembly
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.LineTransport
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.TwoFormExact
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Canon.Lemmas.FurtherTheorems.ClassicalChernSimons.SmoothLift

/-!
# The prequantum line bundle on the classes

The gauge lifts preserve the Chern–Simons connection. For a compact group, over every smooth
structure on the classes of flat connections that makes the projection a quotient the two-form and
the lines with their connection descend.

## Main results

* `FurtherTheory.ChernSimons.isInvariantLift_isTransport`
* `FurtherTheory.ChernSimons.exists_isPrequantumQuotient`
-/

open Bundle MulOpposite Set ChernSimons
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4}

/-- A map on the lines is smooth on smooth sections along a curve if it is on the transported
vectors. -/
theorem contDiffOn_apply_section {D : UniversalData I G ξ lam} {P : SurfaceBundle I G}
    {γ : ℝ → P.Connection} {σ : ∀ t,
      D.line (P.field (γ t)).surface.orientation (P.field (γ t)).connection}
    {F : ∀ t, D.line (P.field (γ t)).surface.orientation (P.field (γ t)).connection →ₗ[ℂ] ℂ}
    {S : Set ℝ} (hσ : IsSmoothSection D P γ σ)
    (hF : ∀ s (U : ∀ t, D.line (P.field (γ 0)).surface.orientation (P.field (γ 0)).connection →ₗ[ℂ]
        D.line (P.field (γ t)).surface.orientation (P.field (γ t)).connection),
      (∀ t, IsTransport D P γ 0 t (U t)) → ContDiffOn ℝ ∞ (fun t => F t (U t s)) S) :
    ContDiffOn ℝ ∞ (fun t => F t (σ t)) S := by
  obtain ⟨hex, hcomp, -, hpar⟩ := connection_clauses (D := D) (P := P) γ hσ.1
  choose U hU huniq hiso using hex 0
  obtain ⟨u, hu, -⟩ := exists_isUnitVector D (P.field (γ 0))
  have hρ : ∀ t, IsUnitVector D (U t u) := fun t => (hiso t).2.2 u hu
  have hρs : IsSmoothSection D P γ fun t => U t u := hpar _ fun t T hT => by
    have h0 : U 0 u = u := ((hiso 0).2.1.injective
      (LinearMap.congr_fun (hcomp 0 0 0 _ _ _ (hU 0) (hU 0) (hU 0)) u)).symm
    rw [h0, huniq t T hT]
  obtain ⟨f, rfl⟩ := exists_coefficient hρ σ
  have hf : ContDiff ℝ ∞ f := (isSmoothSection_smul_iff hρ hρs f).1 hσ id contDiff_id
  simp only [map_smul, smul_eq_mul]
  exact hf.contDiffOn.mul (hF u U hU)

variable (D : UniversalData I G ξ lam) (P : SurfaceBundle I G)

/-- The gauge lifts are a lift of the gauge action to the Chern–Simons lines that preserves the
metric and the connection of the cylinder transports. -/
theorem isInvariantLift_isTransport :
    IsInvariantLift P (fun A => D.line (P.field A).surface.orientation (P.field A).connection)
      (fun A => {u : D.line (P.field A).surface.orientation (P.field A).connection |
          IsUnitVector D u})
      (fun _ _ _ _ γ σ => IsSmoothSection D P γ σ) (IsTransport D P)
      fun φ _ _ Ψ => IsGaugeLift D P φ Ψ := by
  obtain ⟨w, hw, -⟩ := exists_atiyahBottForm P D.form
  exact ⟨isUnitaryConnection_isTransport hw, SurfaceBundle.exists_isPullback, fun _ _ _ h =>
      let ⟨Ψ, hΨ, hu, hi⟩ := exists_isGaugeLift D h
      ⟨Ψ, hΨ, hu, hi.2.1, hi.2.2⟩,
    fun _ _ _ _ _ _ hχ h h' => ⟨SurfaceBundle.IsPullback.trans hχ h h', fun _ _ _ hΨ hΨ' hΨ'' =>
      hΨ.comp hχ h h' hΨ' hΨ''⟩,
    fun _ _ _ _ _ _ _ _ _ hφ hγ' _ h hσ hσs =>
      FurtherTheorems.ClassicalChernSimons.isSmoothSection_of_isGaugeLift_family hφ h hσ hγ' hσs,
    fun _ _ _ _ hγ h _ _ _ _ _ _ hT hT' hΨa hΨb =>
      hT.comp_isGaugeLift ((SurfaceBundle.exists_classifyingFamily hγ).imp fun _ ⟨_, hK, _⟩ => hK)
        h hT' hΨa hΨb⟩

variable {D P} [T2Space G] [SecondCountableTopology G] [CompactSpace G]

/-- Over a smooth structure on the classes for which the projection is a submersion with the
exact variations as kernel, the two-form and the lines with their connection descend. -/
theorem exists_isPrequantumQuotient {w : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ}
    (hw : IsAtiyahBottForm P D.form (-w)) {n : ℕ} [TopologicalSpace (StarModuli D P)]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) (StarModuli D P)]
    [IsManifold (𝓡 n) ∞ (StarModuli D P)]
    {dπ : ∀ A : flatStar D P, P.Variation →ₗ[ℝ] TangentSpace (𝓡 n) (StarModuli.mk D P A)}
    (hbase : (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
        (γ : V → flatStar D P), P.IsSmoothFamily (fun v => (γ v).1) →
        ContMDiff 𝓘(ℝ, V) (𝓡 n) ∞ fun v => StarModuli.mk D P (γ v)) ∧
      (∀ m, ∃ (U : Set (StarModuli D P)) (s : StarModuli D P → flatStar D P), IsOpen U ∧
        m ∈ U ∧ (∀ x ∈ U, StarModuli.mk D P (s x) = x) ∧
        ContMDiffOn ((𝓡 n).prod P.IQ.tangent) 𝓘(ℝ, E) ∞
          (fun z : StarModuli D P × TangentBundle P.IQ P.bundle.E =>
            @id E ((s z.1).1.1 z.2.1 z.2.2)) (U ×ˢ univ)) ∧
      (∀ γ : ℝ → flatStar D P, P.IsSmoothFamily (fun t => (γ t).1) → ∀ a,
        P.HasVariation (fun t => (γ t).1) 0 1 a →
          mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun t => StarModuli.mk D P (γ t)) 0 (1 : ℝ) = dπ (γ 0) a) ∧
      ∀ A : flatStar D P,
        (∀ v, ∃ a : P.Variation,
          a.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1 ∧ dπ A a = v) ∧
        ∀ a : P.Variation, a.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1 →
          (dπ A a = 0 ↔ P.IsExactVariation A.1 a)) :
    ∃ (wbar : (m : StarModuli D P) → TangentSpace (𝓡 n) m [⋀^Fin 2]→L[ℝ] ℝ)
      (B : Manifold.HermitianLineConnection (𝓡 n) (StarModuli D P))
      (Φ : ∀ A : flatStar D P, D.line (P.field A.1).surface.orientation (P.field A.1).connection
          ≃ₗ[ℂ] B.Line (StarModuli.mk D P A)),
      IsPrequantumQuotient D P dπ B Φ (-wbar) ∧
      (Manifold.IsSmoothForm (𝓡 n) wbar ∧ Manifold.extDeriv (𝓡 n) wbar = 0 ∧
        (∀ (A : flatStar D P) (a b : P.Variation),
          a.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1 →
          b.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1 →
            wbar (StarModuli.mk D P A) ![dπ A a, dπ A b] = w a b) ∧
        (IsNondegenerateForm D.form → ∀ m v, (∀ u, wbar m ![v, u] = 0) → v = 0)) ∧
      B.HasCurvature (-wbar) := by
  have hconn := connection_clauses (D := D) (P := P)
  obtain ⟨wbar, B, Φ, hform, hnorm, hequiv, hpar, hsmooth, hB⟩ := exists_descent hw
    (fun _ _ _ ha hb => (hw.eq_zero_of_isExactVariation ha hb).1)
    (fun hD A _ ha h => hw.isExactVariation_of_forall_eq_zero hD A.2.1 ha h)
    (fun _ _ _ h hA => SurfaceBundle.mem_flatStar_of_isPullback h hA)
    (StarModuli.lineData_gaugeLiftMap D P)
    (fun γ hγ => ⟨(hconn γ hγ).1, (hconn γ hγ).2.1, (hconn γ hγ).2.2.1⟩)
    (fun Γ hΓ =>
      let ⟨d, hd, _⟩ := SurfaceBundle.exists_hasVariation hΓ
      ⟨_, _, fun z => ⟨hd z (1, 0), hd z (0, 1)⟩,
        square_transport (D := D) hw hΓ (a := fun z => d z (1, 0)) (b := fun z => d z (0, 1))
          (fun z => hd z (1, 0)) fun z => hd z (0, 1)⟩)
    hbase.1 hbase.2.1 hbase.2.2.1 hbase.2.2.2
  refine ⟨wbar, B, Φ, ⟨hbase, hnorm, fun A' A => hequiv A A', hpar, fun γ σ hσ i =>
    contDiffOn_apply_section (F := fun t =>
      (innerSL ℂ (B.frame i (StarModuli.mk D P (γ t)))).toLinearMap ∘ₗ (Φ (γ t)).toLinearMap) hσ
      fun s U hU => hsmooth γ hσ.1 i 0 s U hU, ⟨hform.1.neg, ?_,
        ⟨-w, hw, fun A a b ha hb => congrArg Neg.neg (hform.2.2.1 A a b ha hb)⟩,
        fun hD m v h => hform.2.2.2 hD m v fun u => neg_eq_zero.1 (h u)⟩, hB⟩, hform, hB⟩
  rw [show -wbar = (-1 : ℝ) • wbar from (neg_one_smul ℝ wbar).symm, Manifold.extDeriv_smul,
    hform.2.1, smul_zero]

end FurtherTheory.ChernSimons
