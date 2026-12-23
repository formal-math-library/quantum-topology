import Canon.Lemmas.ClassicalLanglands.BunG.Charts.Realisation
import Canon.Lemmas.LanglandsStatement.LocalSystems.OverlapEmbedding

/-!
# Bundles with connection form a bounded family

On a smooth projective curve in characteristic zero with a two-chart cover and a representation
`c` of determinant one there is a twist `m₀` such that for every torsor with connection and every
`m ≥ m₀` the twisted associated bundle has no first cohomology and its sections have a dimension
depending only on `m`, the rank and the curve.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.cech_of_connection`: the algebraic form.
* `ClassicalLanglands.BunG.exists_forall_cech_of_connection`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open BeilinsonDrinfeldGrassmannian AlgebraicSet CurveField Function
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open scoped TensorProduct

namespace ClassicalLanglands.BunG

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {n : ℕ} {c : Fin n → Fin n → H}

section

variable {D : TwoChartCurve k} (T : TwoChartTorsor H D k) {K : Type u} [Field K] [Algebra k K]
  [Algebra D.A K] [IsScalarTower k D.A K] [IsFractionRing D.A K] [IsCurveField k K]
  (hdet : (Matrix.of c).det = 1) (v : Fin n → T.P.rows c) {η : Ω[K⁄k]} {δ : Derivation k K K}
  {cd : Place k K →₀ ℤ} {nabla : (Fin n → K) →+ Fin n → K}

/-- **No first cohomology and sections of fixed dimension**, from a connection in coordinates that
is regular on both charts. -/
theorem TwoChartTorsor.cech_of_connection (hc : FDComod.IsComatrix (k := k) c)
    (hv : D.overlapEmbedding K (T.P.volume hdet v) ≠ 0) (hη : η ≠ 0)
    (hδ : ∀ g, δ g • η = KaehlerDifferential.D k K g)
    (hcd : ∀ x h, h • η ∈ regularForms x ↔ ((-cd x : ℤ) : WithTop ℤ) ≤ placeOrd x h)
    (hnabla : ∀ (a : K) (x : Fin n → K), nabla (a • x) = δ a • x + a • nabla x)
    (hn₀ : ∀ h, (∀ y : Place k K, D.coordField K ∈ y.ring → h ∈ ordGE y (cd y)) →
      ∀ e ∈ LinearMap.range (T.P.coords hdet v (D.overlapEmbedding K) ∘ₗ T.ι₀.mapRows),
        h • nabla e ∈ LinearMap.range (T.P.coords hdet v (D.overlapEmbedding K) ∘ₗ T.ι₀.mapRows))
    (hn₁ : ∀ h, (∀ y : Place k K, (D.coordField K)⁻¹ ∈ y.ring → h ∈ ordGE y (cd y)) →
      ∀ e ∈ LinearMap.range (T.P.coords hdet v (D.overlapEmbedding K) ∘ₗ T.ι₁.mapRows),
        h • nabla e ∈ LinearMap.range (T.P.coords hdet v (D.overlapEmbedding K) ∘ₗ T.ι₁.mapRows))
    {m : ℤ} (hm : (n + 2 : ℕ) * max (degree cd) 0 < 2 * m) :
    Surjective (T.cech c m) ∧ (Module.finrank k (T.sections c m) : ℤ) =
      n * (1 - genus k K + m * degree (poleDivisor (k := k) (D.coordField K)) : ℤ) := by
  set ψ := D.overlapEmbedding K
  set t := D.coordField K
  set Φ := T.P.coords hdet v ψ with hΦdef
  have ht : t ≠ 0 := D.coordField_ne_zero K
  have htr : Transcendental k t := D.transcendental_coordField K
  have hψ : Injective ψ := D.overlapEmbedding_injective K
  have hΦ : Injective Φ := T.P.coords_injective hdet v ψ hv hc hψ
  obtain ⟨hu₀, hE₀⟩ := AffineTorsor.isUnimodular_range_mapRows hdet v ψ hv T.ι₀ hc
    (D.overlapEmbedding_res₀_range K) (D.exists_pow_mul_overlapEmbedding₀ K)
    ⟨1 ⊗ₜ D.i₁ D.s, by
      simp only [ψ, TwoChartCurve.overlapEmbedding_tmul, map_one, one_mul, ← D.coordField_inv]
      exact inv_mul_cancel₀ ht⟩
  obtain ⟨hu₁, hE₁⟩ := AffineTorsor.isUnimodular_range_mapRows hdet v ψ hv T.ι₁ hc
    (D.overlapEmbedding_res₁_range K) (D.exists_pow_mul_overlapEmbedding₁ K)
    ⟨1 ⊗ₜ D.i₀ D.t, by
      simp only [ψ, TwoChartCurve.overlapEmbedding_tmul, map_one, one_mul]
      exact mul_inv_cancel₀ ht⟩
  have hloc : ∀ e, (∃ N : ℕ, t ^ N • e ∈ LinearMap.range (Φ ∘ₗ T.ι₀.mapRows)) ↔
      ∃ N : ℕ, t⁻¹ ^ N • e ∈ LinearMap.range (Φ ∘ₗ T.ι₁.mapRows) := fun e =>
    (hE₀ e).symm.trans (hE₁ e)
  have hcech : ∀ x, Φ (T.cech c m x) = Φ (T.ι₀.mapRows x.1) - t ^ m • Φ (T.ι₁.mapRows x.2) :=
    fun x => by
      change Φ (_ - _) = _
      rw [map_sub, hΦdef, AffineTorsor.coords_smul, D.overlapEmbedding_coord_zpow]
  constructor
  · intro y
    obtain ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, hpq⟩ := exists_add_eq_of_isUnimodular_connection hη
      (Module.finrank_fin_fun K) htr hu₀ hu₁ hloc hδ hcd hnabla hn₀ hn₁ hm
      ((hE₀ (Φ y)).1 ⟨y, rfl⟩)
    exact ⟨(p, q), hΦ ((hcech _).trans hpq)⟩
  let F : T.sections c m →ₗ[k] Fin n → K :=
    Φ ∘ₗ T.ι₀.mapRows ∘ₗ LinearMap.fst k _ _ ∘ₗ (T.sections c m).subtype
  have hι₀ := T.ι₀.injective_mapRows hdet hc (D.res₀_injective k)
  have hι₁ := T.ι₁.injective_mapRows hdet hc (D.res₁_injective k)
  have hker : ∀ x : T.sections c m,
      Φ (T.ι₀.mapRows x.1.1) = t ^ m • Φ (T.ι₁.mapRows x.1.2) := fun x => by
    rw [← sub_eq_zero, ← hcech, LinearMap.mem_ker.1 x.2, map_zero]
  have hF : Injective F := fun x y hxy ↦ by
    have e₀ : x.1.1 = y.1.1 := hι₀ (hΦ hxy)
    refine Subtype.ext (Prod.ext e₀ (hι₁ (hΦ (smul_right_injective _ (zpow_ne_zero m ht) ?_))))
    change t ^ m • _ = t ^ m • _
    rw [← hker, ← hker, e₀]
  have hrangeF : LinearMap.range F = LinearMap.range (Φ ∘ₗ T.ι₀.mapRows) ⊓
      (LinearMap.range (Φ ∘ₗ T.ι₁.mapRows)).map ((LinearEquiv.smulOfUnit (R := K)
        (M := Fin n → K) (Units.mk0 (t ^ m) (zpow_ne_zero m ht))).restrictScalars
          k).toLinearMap := by
    ext w
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨⟨x.1.1, rfl⟩, Submodule.mem_map.2 ⟨_, ⟨x.1.2, rfl⟩, (hker x).symm⟩⟩
    · rintro ⟨⟨p, rfl⟩, hq⟩
      obtain ⟨_, ⟨q, rfl⟩, hq⟩ := Submodule.mem_map.1 hq
      exact ⟨⟨(p, q), LinearMap.mem_ker.2 (hΦ (by
        rw [hcech, map_zero, sub_eq_zero]; exact hq.symm))⟩, rfl⟩
  rw [(LinearEquiv.ofInjective F hF).finrank_eq, hrangeF]
  exact finrank_inf_of_isUnimodular_connection hη (Module.finrank_fin_fun K) htr hu₀ hu₁ hloc hδ
    hcd hnabla hn₀ hn₁ hm

end

variable [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom)

section

variable {K : Type u} [Field K] [Algebra k K] [Algebra C.toTwoChartCurve.A K]
  [IsScalarTower k C.toTwoChartCurve.A K] [IsFractionRing C.toTwoChartCurve.A K]
  [IsCurveField k K] {η : Ω[K⁄k]} {δ : Derivation k K K} {cd : Place k K →₀ ℤ}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) X}
  {T : TwoChartTorsor H C.toTwoChartCurve k}
  {q₀ : T.P₀.torsor.tot ⟶ (P.pullback (fst X ((Spec (.of k)).asOver (Spec (.of k))))).tot}
  {q₁ : T.P₁.torsor.tot ⟶ (P.pullback (fst X ((Spec (.of k)).asOver (Spec (.of k))))).tot}

/-- A torsor with connection on the curve gives, on the coordinates of some rows, a connection
regular on both charts. -/
theorem IsRealisation.exists_connection_coords
    (hT : IsRealisation (P.pullback (fst X ((Spec (.of k)).asOver (Spec (.of k))))) T q₀ q₁)
    (Conn : P.Connection) (hc : FDComod.IsComatrix (k := k) c) (hdet : (Matrix.of c).det = 1)
    (hδ : ∀ g, δ g • η = KaehlerDifferential.D k K g)
    (hcd : ∀ x h, h • η ∈ regularForms x ↔ ((-cd x : ℤ) : WithTop ℤ) ≤ placeOrd x h) :
    ∃ (v : Fin n → T.P.rows c) (nabla : (Fin n → K) →+ Fin n → K),
      C.toTwoChartCurve.overlapEmbedding K (T.P.volume hdet v) ≠ 0 ∧
      (∀ (a : K) (x : Fin n → K), nabla (a • x) = δ a • x + a • nabla x) ∧
      (∀ h, (∀ y : Place k K, C.toTwoChartCurve.coordField K ∈ y.ring → h ∈ ordGE y (cd y)) →
        ∀ e ∈ LinearMap.range
          (T.P.coords hdet v (C.toTwoChartCurve.overlapEmbedding K) ∘ₗ T.ι₀.mapRows),
          h • nabla e ∈ LinearMap.range
            (T.P.coords hdet v (C.toTwoChartCurve.overlapEmbedding K) ∘ₗ T.ι₀.mapRows)) ∧
      ∀ h, (∀ y : Place k K, (C.toTwoChartCurve.coordField K)⁻¹ ∈ y.ring → h ∈ ordGE y (cd y)) →
        ∀ e ∈ LinearMap.range
          (T.P.coords hdet v (C.toTwoChartCurve.overlapEmbedding K) ∘ₗ T.ι₁.mapRows),
          h • nabla e ∈ LinearMap.range
            (T.P.coords hdet v (C.toTwoChartCurve.overlapEmbedding K) ∘ₗ T.ι₁.mapRows) := by
  have htr := C.toTwoChartCurve.transcendental_coordField K
  obtain ⟨x₀, hx₀⟩ := exists_notMem_ring (K := K) htr
  obtain ⟨g₀, hg₀, -, hg₀'⟩ :=
    exists_ord_eq_forall_le (fun h => htr (inv_inv (C.toTwoChartCurve.coordField K) ▸ h.inv)) cd
      ((x₀.ring.mem_or_inv_mem _).resolve_left hx₀)
  obtain ⟨d, hd⟩ := C.toTwoChartCurve.exists_derivation_overlap K hδ hcd hg₀'
  obtain ⟨l, b, u, hsum⟩ := T.P₀.exists_sum_volume hdet hc
  obtain ⟨i, hi⟩ : ∃ i, C.toTwoChartCurve.overlapEmbedding K
      ((C.toTwoChartCurve.res₀ k).restrictScalars k (T.P₀.volume hdet (u i))) ≠ 0 := by
    by_contra! hne
    have h := congrArg (fun a ↦ C.toTwoChartCurve.overlapEmbedding K
      ((C.toTwoChartCurve.res₀ k).restrictScalars k a)) hsum
    simp only [map_sum, map_mul, map_one, hne, mul_zero, Finset.sum_const_zero] at h
    exact zero_ne_one h
  have hv : C.toTwoChartCurve.overlapEmbedding K
      (T.P.volume hdet fun a ↦ T.ι₀.mapRows (u i a)) ≠ 0 := by
    rw [AffineTorsor.Hom.volume_mapRows]
    exact hi
  have hP := isBaseChange_pullbackFst P (fst X ((Spec (.of k)).asOver (Spec (.of k))))
  have h₀ := hT.isBaseChange₀.comp hP
  obtain ⟨nabla, hnabla, hchart⟩ := AffineTorsor.exists_connection_coords_of_connection hdet Conn
    (T.ι₀.isBaseChange.comp h₀) hv (C.toTwoChartCurve.overlapEmbedding_injective K)
    (C.toTwoChartCurve.exists_overlapEmbedding_div K) hg₀ hd
  exact ⟨_, nabla, hv, hnabla,
    fun h hh => hchart T.ι₀ h₀ rfl rfl (C.toTwoChartCurve.res₀_injective k) h fun s =>
      (C.toTwoChartCurve.overlapEmbedding_res₀_range K _).2 (isRegularAway_mul_derivation hδ hcd
        hh ((C.toTwoChartCurve.overlapEmbedding_res₀_range K _).1 ⟨s, rfl⟩)),
    fun h hh => hchart T.ι₁ (hT.isBaseChange₁.comp hP)
      (by rw [← Category.assoc, ← Category.assoc, (C.isPullback_chart k).w])
      (by rw [← Category.assoc, ← Category.assoc, hT.comm]) (C.toTwoChartCurve.res₁_injective k)
      h fun s => (C.toTwoChartCurve.overlapEmbedding_res₁_range K _).2
        (isRegularAway_mul_derivation hδ hcd hh
          ((C.toTwoChartCurve.overlapEmbedding_res₁_range K _).1 ⟨s, rfl⟩))⟩

end

/-- **Bundles with connection form a bounded family**: one twist kills the first cohomology of all
of them, and then their spaces of sections have one dimension. -/
theorem exists_forall_cech_of_connection (hc : FDComod.IsComatrix (k := k) c)
    (hdet : (Matrix.of c).det = 1) :
    ∃ m₀ : ℤ, ∀ m, m₀ ≤ m → ∃ a : ℕ,
      ∀ (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) X) (_ : P.Connection)
        (T : TwoChartTorsor H C.toTwoChartCurve k)
        (q₀ : T.P₀.torsor.tot ⟶ (P.pullback (fst X ((Spec (.of k)).asOver (Spec (.of k))))).tot)
        (q₁ : T.P₁.torsor.tot ⟶ (P.pullback (fst X ((Spec (.of k)).asOver (Spec (.of k))))).tot),
        IsRealisation (P.pullback (fst X ((Spec (.of k)).asOver (Spec (.of k))))) T q₀ q₁ →
          Surjective (T.cech c m) ∧ Module.finrank k (T.sections c m) = a := by
  let K := FractionRing C.toTwoChartCurve.A
  have := C.toTwoChartCurve.isCurveField K
  obtain ⟨η, hη⟩ := exists_form_ne_zero k K
  obtain ⟨δ, hδ⟩ := exists_formDerivation hη
  obtain ⟨cd, hcd⟩ := exists_formDivisor hη
  refine ⟨(n + 2 : ℕ) * max (degree cd) 0 + 1, fun m hm => ⟨Int.toNat ((n : ℤ) *
    (1 - genus k K + m * degree (poleDivisor (k := k) (C.toTwoChartCurve.coordField K)))),
    fun P Conn T q₀ q₁ hT => ?_⟩⟩
  obtain ⟨v, nabla, hv, hnabla, hn₀, hn₁⟩ := hT.exists_connection_coords C Conn hc hdet hδ hcd
  have hmax : 0 ≤ ((n + 2 : ℕ) : ℤ) * max (degree cd) 0 := by positivity
  obtain ⟨hsurj, hdim⟩ :=
    T.cech_of_connection hdet v hc hv hη hδ hcd hnabla hn₀ hn₁ (m := m) (by omega)
  exact ⟨hsurj, by rw [← hdim, Int.toNat_natCast]⟩

end ClassicalLanglands.BunG
