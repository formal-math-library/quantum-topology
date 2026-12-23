/-
The descent of the two-form and of the lines with their connection to the classes, assembled.
-/
import Canon.Lemmas.ChernSimons.Prequantum.RadialSection
import Canon.Lemmas.ChernSimons.Prequantum.TwoFormFamily
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.DescentBundle
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.DescentData

/-!
# The prequantum line bundle on the classes

Given a manifold of classes of the flat connections with smallest stabiliser acting trivially,
with local smooth families of representatives and the differential of the projection, the
two-form `2 ∫ ⟨a ∧ b⟩` descends to a closed two-form, nondegenerate when the pairing is, and the
lines with the transports descend to a Hermitian line bundle with connection of curvature `2πi`
times it.

## Main results

* `ChernSimons.exists_descent`
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [CompactSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
  {P : SurfaceBundle I G} {n : ℕ} [TopologicalSpace (StarModuli D P)]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) (StarModuli D P)]
  [IsManifold (𝓡 n) ∞ (StarModuli D P)]

/-- The two-form, the lines and the connection descend to the classes. -/
theorem exists_descent {w : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ}
    (hw : IsAtiyahBottForm P D.form (-w))
    (hexact : ∀ (A : flatStar D P) (a b : P.Variation), P.IsExactVariation A.1 a →
      b.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1 → w a b = 0)
    (hnd : (∀ x, (∀ y, D.form.1 ![x, y] = 0) → x = 0) → ∀ (A : flatStar D P) (a : P.Variation),
      a.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1 →
      (∀ b : P.Variation, b.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1 → w a b = 0) →
        P.IsExactVariation A.1 a)
    (hstar : ∀ (φ : P.Gauge) A' A, P.IsPullback φ A' A → A ∈ flatStar D P → A' ∈ flatStar D P)
    (hL : StarModuli.LineData D P gaugeLiftMap)
    (hconn : ∀ γ : ℝ → P.Connection, P.IsSmoothFamily γ →
      (∀ a b, ∃ T, IsTransport D P γ a b T ∧ (∀ T', IsTransport D P γ a b T' → T' = T) ∧
        IsIsometry D T) ∧
      (∀ a b c T T' T'', IsTransport D P γ a b T → IsTransport D P γ b c T' →
        IsTransport D P γ a c T'' → T'' = T'.comp T) ∧
      ∀ r : ℝ → ℝ, ContDiff ℝ ∞ r → ∀ a b T T', IsTransport D P (fun t => γ (r t)) a b T →
        IsTransport D P γ (r a) (r b) T' → T = T')
    (hcurv : ∀ Γ : ℝ × ℝ → P.Connection, P.IsSmoothFamily Γ → ∃ a b : ℝ × ℝ → P.Variation,
      (∀ z, P.HasVariation Γ z (1, 0) (a z) ∧ P.HasVariation Γ z (0, 1) (b z)) ∧
      ∀ Tb Tr Tl Tt, IsTransport D P (fun s => Γ (s, 0)) 0 1 Tb →
        IsTransport D P (fun t => Γ (1, t)) 0 1 Tr →
        IsTransport D P (fun t => Γ (0, t)) 0 1 Tl →
        IsTransport D P (fun s => Γ (s, 1)) 0 1 Tt → ∀ σ,
          Tr (Tb σ) = Complex.exp (-2 * Real.pi * Complex.I *
            ((∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, w (a (s, t)) (b (s, t)) : ℝ) : ℂ)) •
              Tt (Tl σ))
    (hmk : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (γ : V → flatStar D P), P.IsSmoothFamily (fun v => (γ v).1) →
        ContMDiff 𝓘(ℝ, V) (𝓡 n) ∞ fun v => StarModuli.mk D P (γ v))
    (hsec : ∀ m, ∃ (U : Set (StarModuli D P)) (s : StarModuli D P → flatStar D P), IsOpen U ∧
      m ∈ U ∧ (∀ x ∈ U, StarModuli.mk D P (s x) = x) ∧
      ContMDiffOn ((𝓡 n).prod P.IQ.tangent) 𝓘(ℝ, E) ∞
        (fun z : StarModuli D P × TangentBundle P.IQ P.bundle.E =>
          @id E ((s z.1).1.1 z.2.1 z.2.2)) (U ×ˢ univ))
    {dπ : ∀ A : flatStar D P, P.Variation →ₗ[ℝ] TangentSpace (𝓡 n) (StarModuli.mk D P A)}
    (hdπ : ∀ γ : ℝ → flatStar D P, P.IsSmoothFamily (fun t => (γ t).1) → ∀ a,
      P.HasVariation (fun t => (γ t).1) 0 1 a →
        mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun t => StarModuli.mk D P (γ t)) 0 (1 : ℝ) = dπ (γ 0) a)
    (hspan : ∀ A : flatStar D P,
      (∀ v, ∃ a : P.Variation,
        a.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1 ∧ dπ A a = v) ∧
      ∀ a : P.Variation, a.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1 →
        (dπ A a = 0 ↔ P.IsExactVariation A.1 a)) :
    ∃ (wbar : (m : StarModuli D P) → TangentSpace (𝓡 n) m [⋀^Fin 2]→L[ℝ] ℝ)
      (B : Manifold.HermitianLineConnection (𝓡 n) (StarModuli D P))
      (Φ : ∀ A : flatStar D P, D.line (P.field A.1).surface.orientation (P.field A.1).connection
          ≃ₗ[ℂ] B.Line (StarModuli.mk D P A)),
      (Manifold.IsSmoothForm (𝓡 n) wbar ∧ Manifold.extDeriv (𝓡 n) wbar = 0 ∧
        (∀ (A : flatStar D P) (a b : P.Variation),
          a.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1 →
          b.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1 →
            wbar (StarModuli.mk D P A) ![dπ A a, dπ A b] = w a b) ∧
        ((∀ x, (∀ y, D.form.1 ![x, y] = 0) → x = 0) →
          ∀ m v, (∀ u, wbar m ![v, u] = 0) → v = 0)) ∧
      (∀ (A : flatStar D P) σ F y, ‖Φ A σ‖ = ‖σ.1 F y‖) ∧
      (∀ (A' A : flatStar D P) (φ : P.Gauge)
        (Ψ : D.line (P.field A'.1).surface.orientation (P.field A'.1).connection →ₗ[ℂ] D.line
            (P.field A.1).surface.orientation (P.field A.1).connection),
        P.IsPullback φ A.1 A'.1 → IsGaugeLift D P φ Ψ → ∀ σ,
          (⟨StarModuli.mk D P A, Φ A (Ψ σ)⟩ : Σ m, B.Line m) =
            ⟨StarModuli.mk D P A', Φ A' σ⟩) ∧
      (∀ γ : ℝ → flatStar D P, P.IsSmoothFamily (fun t => (γ t).1) → ∀ a b T,
        IsTransport D P (fun t => (γ t).1) a b T → ∀ σ,
          ∃ u, B.IsParallel (fun t => StarModuli.mk D P (γ t)) u ∧
            u a = Φ (γ a) σ ∧ u b = Φ (γ b) (T σ)) ∧
      (∀ γ : ℝ → flatStar D P, P.IsSmoothFamily (fun t => (γ t).1) → ∀ i a s
        (U : ∀ t, D.line (P.field (γ a).1).surface.orientation (P.field (γ a).1).connection →ₗ[ℂ]
            D.line (P.field (γ t).1).surface.orientation (P.field (γ t).1).connection),
        (∀ t, IsTransport D P (fun t => (γ t).1) a t (U t)) → ContDiffOn ℝ ∞
          (fun t => inner ℂ (B.frame i (StarModuli.mk D P (γ t))) (Φ (γ t) (U t s)))
          {t | StarModuli.mk D P (γ t) ∈ B.domain i}) ∧
      B.HasCurvature (-wbar) := by
  have hker := fun A a ha => (hspan A).2 a ha
  obtain ⟨wbar, hwsm, hwcl, hwapply, hwpar⟩ := StarModuli.exists_descendedForm
    (StarModuli.descentData hw hexact hstar hsec hmk hdπ hker)
    (fun _ _ _ _ _ _ ha hb => hw.contDiff ha hb)
    fun _ _ _ _ _ _ hγ hd v x y z => hw.cyclic_fderiv_eq_zero hγ hd v x y z
  obtain ⟨B, Φ, hB⟩ := StarModuli.exists_lineBundle (wbar := wbar) hL hsec
    (fun γ hγ => hmk ℝ γ hγ) (fun _ _ _ _ h hΨ => gaugeLiftMap_eq h hΨ) fun p => by
      obtain ⟨d, hd, hdsmooth⟩ := SurfaceBundle.exists_hasVariation p.isSmooth
      obtain ⟨σ, θ, hσ, -, hθ, hlaw, hdθ⟩ := exists_radialSection w hw.apply_self hconn hcurv
        (fun v => (p.family v).1) p.isSmooth (fun v u => d v u) hd
        (fun x y => hw.contDiff (hdsmooth x) (hdsmooth y))
        fun v x y z => hw.cyclic_fderiv_eq_zero p.isSmooth hd v x y z
      exact ⟨σ, θ, hσ, hθ, hlaw, fun v x y =>
        (hdθ v x y).trans (by rw [hwpar p (fun v u => d v u) hd v x y])⟩
  exact ⟨wbar, B, Φ, ⟨hwsm, hwcl, hwapply, fun hD m v h =>
    StarModuli.eq_zero_of_forall_descendedForm (hnd hD) (fun A => (hspan A).1) hker hwapply m v h⟩,
    hB⟩

end ChernSimons
