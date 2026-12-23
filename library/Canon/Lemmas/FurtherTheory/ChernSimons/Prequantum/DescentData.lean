/-
What the descent of the two-form uses, from the properties of the two-form and of the moduli.
-/
import Canon.Lemmas.ChernSimons.Prequantum.TwoForm
import Canon.Lemmas.FurtherTheory.ChernSimons.FlatVariation
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.DescentForm
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.LineLifts

/-!
# The hypotheses of the descent

A two-form on the variations of connections that is alternating, gauge invariant and kills exact
variations against closed ones, with a manifold of classes of flat connections with local sections
and the differential of the projection, gives the data that the descent of the two-form uses.  If
moreover only exact variations are orthogonal to all closed ones, the descended form is
nondegenerate.

## Main results

* `ChernSimons.StarModuli.descentData`
* `ChernSimons.StarModuli.eq_zero_of_forall_descendedForm`
-/

open Bundle Set
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
  {P : SurfaceBundle I G}

namespace StarModuli

variable {n : ℕ} [TopologicalSpace (StarModuli D P)]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) (StarModuli D P)]
  [IsManifold (𝓡 n) ∞ (StarModuli D P)]
  {w : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ}
  {dπ : ∀ A : flatStar D P, P.Variation →ₗ[ℝ] TangentSpace (𝓡 n) (StarModuli.mk D P A)}

omit [IsManifold (𝓡 n) ∞ (StarModuli D P)] in
/-- The descent data of the two-form `2 ∫ ⟨a ∧ b⟩`, which kills exact variations against closed
ones, on a manifold of classes with sections and the differential of the projection. -/
theorem descentData {pol : LieGroup.invariantForms I G 2} (hw : IsAtiyahBottForm P pol (-w))
    (hexact : ∀ (A : flatStar D P) (a b : P.Variation), P.IsExactVariation A.1 a →
      b.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1 → w a b = 0)
    (hstar : ∀ (φ : P.Gauge) A' A, P.IsPullback φ A' A → A ∈ flatStar D P → A' ∈ flatStar D P)
    (hsec : ∀ m, ∃ (U : Set (StarModuli D P)) (s : StarModuli D P → flatStar D P), IsOpen U ∧
      m ∈ U ∧ (∀ x ∈ U, StarModuli.mk D P (s x) = x) ∧
      ContMDiffOn ((𝓡 n).prod P.IQ.tangent) 𝓘(ℝ, E) ∞
        (fun z : StarModuli D P × TangentBundle P.IQ P.bundle.E =>
          @id E ((s z.1).1.1 z.2.1 z.2.2)) (U ×ˢ univ))
    (hmk : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (γ : V → flatStar D P), P.IsSmoothFamily (fun v => (γ v).1) →
        ContMDiff 𝓘(ℝ, V) (𝓡 n) ∞ fun v => StarModuli.mk D P (γ v))
    (hdπ : ∀ γ : ℝ → flatStar D P, P.IsSmoothFamily (fun t => (γ t).1) → ∀ a,
      P.HasVariation (fun t => (γ t).1) 0 1 a →
        mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun t => StarModuli.mk D P (γ t)) 0 (1 : ℝ) = dπ (γ 0) a)
    (hker : ∀ (A : flatStar D P) (a : P.Variation),
      a.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1 →
        (dπ A a = 0 ↔ P.IsExactVariation A.1 a)) :
    DescentData D P w dπ where
  self_eq_zero a := by
    obtain ⟨w', hw', hself⟩ := exists_atiyahBottForm P pol
    rw [hw.unique hw']
    exact hself a
  exists_section := hsec
  contMDiff_mk := hmk
  mfderiv_eq := hdπ
  eq_zero_iff := hker
  exists_variation _ _ _ _ _ hγ := SurfaceBundle.exists_hasVariation hγ
  mem_flatTangent _ _ _ _ γ hγ v _ _ ha :=
    FurtherTheory.ChernSimons.mem_flatTangentSpace_of_hasVariation hγ (fun v => (γ v).2.1) ha
  sub_mem _ _ _ := FurtherTheory.ChernSimons.sub_mem_flatTangentSpace
  exact_eq_zero := hexact
  exists_gauge _ _ := StarModuli.exists_gauge
  exists_pullback _ _ _ _ φ γ hγ := by
    choose γ' hγ' using fun v => SurfaceBundle.exists_isPullback φ (γ v).1
    refine ⟨fun v => ⟨γ' v, hstar φ _ _ (hγ' v) (γ v).2⟩, hγ.pullback hγ', hγ',
      fun v x y a b a' b' ha hb ha' hb' => ?_⟩
    rw [(ha.pullback hγ').unique ha' |>.symm, (hb.pullback hγ').unique hb' |>.symm,
      hw.apply_pullback φ rfl rfl]

omit [IsManifold (𝓡 n) ∞ (StarModuli D P)] in
/-- The descended form is nondegenerate when only exact variations are orthogonal to all closed
ones. -/
theorem eq_zero_of_forall_descendedForm
    (hnd : ∀ (A : flatStar D P) (a : P.Variation),
      a.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1 →
      (∀ b : P.Variation, b.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1 → w a b = 0) →
        P.IsExactVariation A.1 a)
    (honto : ∀ (A : flatStar D P) v, ∃ a : P.Variation,
      a.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1 ∧ dπ A a = v)
    (hker : ∀ (A : flatStar D P) (a : P.Variation),
      a.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1 →
        (dπ A a = 0 ↔ P.IsExactVariation A.1 a))
    {wbar : (m : StarModuli D P) → TangentSpace (𝓡 n) m [⋀^Fin 2]→L[ℝ] ℝ}
    (hwbar : ∀ (A : flatStar D P) (a b : P.Variation),
      a.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1 →
      b.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1 →
        wbar (StarModuli.mk D P A) ![dπ A a, dπ A b] = w a b)
    (m : StarModuli D P) (v : TangentSpace (𝓡 n) m) (h : ∀ u, wbar m ![v, u] = 0) : v = 0 := by
  obtain ⟨A, rfl⟩ : ∃ A, StarModuli.mk D P A = m := Quot.exists_rep m
  obtain ⟨a, ha, rfl⟩ := honto A v
  exact (hker A a ha).2 (hnd A a ha fun b hb => by rw [← hwbar A a b ha hb]; exact h _)

end StarModuli

end ChernSimons
