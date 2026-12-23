/-
The spectral flow of a connection is unchanged by constant gauge transformations.
-/
import Canon.Gauge.GaugeEquivalence
import Canon.Gauge.SpectralFlow
import Canon.Lemmas.Gauge.CohomologyInvariance
import Canon.Lemmas.SpectralFlow.Conjugation

/-!
# The spectral flow of a connection and constant gauge transformations

Let `a` be an invertible element of the algebra whose conjugation `X ↦ a X a⁻¹` preserves the
Lie algebra, and let `A' = a A a⁻¹`.  Then `t A' = a (t A) a⁻¹` for every real `t`, the map
`(η, ζ) ↦ (a η a⁻¹, a ζ a⁻¹)` on pairs of forms commutes with the Hodge star and carries the
operator `(η, ζ) ↦ (⋆d_{tA} η - d_{tA} ⋆ζ, d_{tA} ⋆η)` to the operator of `t A'`.  So the two
paths of operators have the same eigenspaces up to a linear equivalence, and the spectral flow
modulo eight of `A'` is that of `A`.  This is the gauge invariance of the spectral flow for the
gauge transformations that are constant on `M`.

## Main results

* `Orientation.hodgeStar_compContinuousAlternatingMap`: the Hodge star commutes with linear
  maps of the values.
* `SpectralFlow.eigenspace_eq_map_of_conj`: conjugate operators have corresponding eigenspaces.
* `Gauge.GaugeTransformation.eigenCount_oddSignatureOperator`: the operators of two gauge
  equivalent connections have the same eigenvalues with the same multiplicities.
* `Gauge.isSpectralFlow_iff_of_conj`: `a A a⁻¹` has the spectral flow modulo eight of `A`.
* `Gauge.isSpectralFlow_iff_of_units_conj`: the same for an invertible element `u` of the group,
  in the form `u⁻¹ A u`.
* `Gauge.GaugeTransformation.isSpectralFlow_iff_of_const`: a constant gauge transformation
  carries a connection to one with the same spectral flow modulo eight.
-/

open scoped Manifold ContDiff Bundle

set_option maxSynthPendingDepth 3

noncomputable section

namespace Orientation

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {n : ℕ} [Fact (Module.finrank ℝ W = n)]
  {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V']

/-- The Hodge star commutes with continuous linear maps of the values: `⋆(L ∘ α) = L ∘ ⋆α`. -/
theorem hodgeStar_compContinuousAlternatingMap (o : Orientation ℝ W (Fin n)) {k : ℕ} (l : ℕ)
    (L : V →L[ℝ] V') (α : W [⋀^Fin k]→L[ℝ] V) :
    o.hodgeStar l (L.compContinuousAlternatingMap α) =
      L.compContinuousAlternatingMap (o.hodgeStar l α) := by
  simp only [hodgeStar, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with h
  · ext v
    simp [map_sum]
  · ext v
    exact (map_zero L).symm

end Orientation

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V']

/-- The Hodge star of differential forms commutes with continuous linear maps of the values
that may depend on the point: `⋆(L ∘ η) = L ∘ ⋆η`. -/
theorem hodgeStar_compContinuousAlternatingMap
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    (o : Orientation I M) {k : ℕ} (l : ℕ) (L : M → V →L[ℝ] V')
    (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) :
    hodgeStar g o l (fun x => (L x).compContinuousAlternatingMap (η x)) =
      fun x => (L x).compContinuousAlternatingMap (hodgeStar g o l η x) := by
  funext x
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : Fact (Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E) := ⟨rfl⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  exact (o.toFun x).hodgeStar_compContinuousAlternatingMap l (L x) (η x)

end Manifold

namespace SpectralFlow

variable {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']

/-- If a linear equivalence `U` carries the domain of `T` onto the domain of `T'` and
`T' (U x) = U (T x)` on the domain of `T`, then `U` carries every eigenspace of `T` onto the
eigenspace of `T'` for the same number. -/
theorem eigenspace_eq_map_of_conj (U : V ≃ₗ[ℝ] V') {T : V →ₗ.[ℝ] V} {T' : V' →ₗ.[ℝ] V'}
    (hdom : ∀ x, U x ∈ T'.domain ↔ x ∈ T.domain)
    (hT : ∀ (x : V) (hx : x ∈ T.domain) (hx' : U x ∈ T'.domain),
      (T' ⟨U x, hx'⟩ : V') = U (T ⟨x, hx⟩)) (μ : ℝ) :
    eigenspace T' μ = (eigenspace T μ).map (U : V →ₗ[ℝ] V') := by
  ext y
  rw [Submodule.mem_map]
  constructor
  · intro hy
    obtain ⟨hy, h⟩ := mem_eigenspace.mp hy
    obtain ⟨x, rfl⟩ := U.surjective y
    have hx : x ∈ T.domain := (hdom x).mp hy
    refine ⟨x, mem_eigenspace.mpr ⟨hx, U.injective ?_⟩, rfl⟩
    rw [← hT x hx hy, h, map_smul]
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hx, h⟩ := mem_eigenspace.mp hx
    have hx' : U x ∈ T'.domain := (hdom x).mpr hx
    refine mem_eigenspace.mpr ⟨hx', ?_⟩
    change T' ⟨U x, hx'⟩ = μ • U x
    rw [hT x hx hx', h, map_smul]

end SpectralFlow

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- The Hodge star commutes with `η ↦ u η w`: `⋆(u η w) = u (⋆η) w`. -/
theorem hodgeStar_conjForm
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    (o : Manifold.Orientation I M) (u w : M → 𝔸) {k : ℕ} (l : ℕ)
    (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸) :
    Manifold.hodgeStar g o l (conjForm u w η) = conjForm u w (Manifold.hodgeStar g o l η) :=
  (Manifold.hodgeStar_compContinuousAlternatingMap g o l
    (fun x => (ContinuousLinearMap.mul ℝ 𝔸).flip (w x))
    (fun x => (ContinuousLinearMap.mul ℝ 𝔸 (u x)).compContinuousAlternatingMap (η x))).trans
    (congrArg (fun ζ : (x : M) → TangentSpace I x [⋀^Fin l]→L[ℝ] 𝔸 => fun x =>
        ((ContinuousLinearMap.mul ℝ 𝔸).flip (w x)).compContinuousAlternatingMap (ζ x))
      (Manifold.hodgeStar_compContinuousAlternatingMap g o l
        (fun x => ContinuousLinearMap.mul ℝ 𝔸 (u x)) η))

/-- The linear equivalence `η ↦ u η w` of the space of forms of degree `k`, for functions `u`
and `w` that are inverse to each other. -/
def conjFormEquiv (u w : M → 𝔸) (huw : ∀ x, u x * w x = 1) (hwu : ∀ x, w x * u x = 1) (k : ℕ) :
    ((x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸) ≃ₗ[ℝ]
      ((x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸) where
  toFun := conjForm u w
  map_add' := conjForm_add u w
  map_smul' := conjForm_smul u w
  invFun := conjForm w u
  left_inv := conjForm_conjForm hwu
  right_inv := conjForm_conjForm huw

variable {u w : M → 𝔸} {A A' : Connection I M G}

omit [FiniteDimensional ℝ E] in
/-- If `u` and `w` conjugate `A` to `A'` and `w` and `u` conjugate `A'` to `A`, the form
`u η w` is a smooth form with values in the Lie algebra exactly when `η` is. -/
theorem Conjugates.conjForm_mem_iff (h : Conjugates u w A A') (h' : Conjugates w u A' A) {k : ℕ}
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸} :
    conjForm u w η ∈ lieAlgebraForms I M G k ↔ η ∈ lieAlgebraForms I M G k :=
  ⟨fun hη => by
    have := h'.conjForm_mem hη
    rwa [conjForm_conjForm h.mul_eq_one'] at this, h.conjForm_mem⟩

/-- **The operators of conjugate connections.**  If `u` and `w` conjugate `A` to `A'` and `w`
and `u` conjugate `A'` to `A`, the linear equivalence `(η, ζ) ↦ (u η w, u ζ w)` carries every
eigenspace of the operator `(η, ζ) ↦ (⋆d_A η - d_A ⋆ζ, d_A ⋆η)` of `A` onto the eigenspace of
the operator of `A'` for the same number. -/
theorem Conjugates.eigenspace_oddSignatureOperator (h : Conjugates u w A A')
    (h' : Conjugates w u A' A)
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    (o : Manifold.Orientation I M) (μ : ℝ) :
    SpectralFlow.eigenspace (IsSpectralFlow.oddSignatureOperator A' g o) μ =
      (SpectralFlow.eigenspace (IsSpectralFlow.oddSignatureOperator A g o) μ).map
        (((conjFormEquiv u w h.mul_eq_one h.mul_eq_one' 1).prodCongr
          (conjFormEquiv u w h.mul_eq_one h.mul_eq_one' 3) :
            (((x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸) ×
              ((x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] 𝔸)) ≃ₗ[ℝ] _) :
          _ →ₗ[ℝ] _) := by
  refine SpectralFlow.eigenspace_eq_map_of_conj _ (fun p => ?_) (fun p hp hp' => ?_) μ
  · change (conjForm u w p.1 ∈ lieAlgebraForms I M G 1 ∧
        conjForm u w p.2 ∈ lieAlgebraForms I M G 3) ∧
      Manifold.hodgeStar g o 2 (conjForm u w p.1) ∈ lieAlgebraForms I M G 2 ∧
        Manifold.hodgeStar g o 0 (conjForm u w p.2) ∈ lieAlgebraForms I M G 0 ↔
      (p.1 ∈ lieAlgebraForms I M G 1 ∧ p.2 ∈ lieAlgebraForms I M G 3) ∧
        Manifold.hodgeStar g o 2 p.1 ∈ lieAlgebraForms I M G 2 ∧
          Manifold.hodgeStar g o 0 p.2 ∈ lieAlgebraForms I M G 0
    rw [hodgeStar_conjForm, hodgeStar_conjForm, h.conjForm_mem_iff h', h.conjForm_mem_iff h',
      h.conjForm_mem_iff h', h.conjForm_mem_iff h']
  · have h1 : Manifold.IsSmoothForm I p.1 := hp.1.1.1
    have h2 : Manifold.IsSmoothForm I (Manifold.hodgeStar g o 2 p.1) := hp.2.1.1
    have h0 : Manifold.IsSmoothForm I (Manifold.hodgeStar g o 0 p.2) := hp.2.2.1
    change (Manifold.hodgeStar g o 1 (A'.covariantExtDeriv (conjForm u w p.1)) -
          A'.covariantExtDeriv (Manifold.hodgeStar g o 0 (conjForm u w p.2)),
        A'.covariantExtDeriv (Manifold.hodgeStar g o 2 (conjForm u w p.1))) =
      (conjForm u w (Manifold.hodgeStar g o 1 (A.covariantExtDeriv p.1) -
          A.covariantExtDeriv (Manifold.hodgeStar g o 0 p.2)),
        conjForm u w (A.covariantExtDeriv (Manifold.hodgeStar g o 2 p.1)))
    rw [hodgeStar_conjForm, hodgeStar_conjForm, h.covariantExtDeriv_conjForm h1,
      h.covariantExtDeriv_conjForm h2, h.covariantExtDeriv_conjForm h0, hodgeStar_conjForm]
    exact congrArg (fun ζ => (ζ, conjForm u w (A.covariantExtDeriv (Manifold.hodgeStar g o 2 p.1))))
      (map_sub (conjFormEquiv (I := I) u w h.mul_eq_one h.mul_eq_one' 1) _ _).symm

/-- **Gauge covariance of the operator.**  If a gauge transformation carries the connection `A`
to the connection `A'`, where `G` is a group, the operators
`(η, ζ) ↦ (⋆d_A η - d_A ⋆ζ, d_A ⋆η)` of `A` and of `A'` have the same number of eigenvalues in
every set of reals, counted with multiplicity; in particular the eigenvalue zero has the same
multiplicity for both. -/
theorem GaugeTransformation.eigenCount_oddSignatureOperator [CompleteSpace 𝔸]
    (hG : ∀ a ∈ G, IsUnit a ∧ Ring.inverse a ∈ G) (γ : GaugeTransformation I M G)
    (hc : γ.Carries A A')
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    (o : Manifold.Orientation I M) (s : Set ℝ) :
    SpectralFlow.eigenCount (IsSpectralFlow.oddSignatureOperator A' g o) s =
      SpectralFlow.eigenCount (IsSpectralFlow.oddSignatureOperator A g o) s :=
  SpectralFlow.eigenCount_eq_of_eigenspace_eq_map _
    (fun μ => (γ.conjugates hG hc).eigenspace_oddSignatureOperator (γ.conjugates_symm hG hc)
      g o μ) s

omit [FiniteDimensional ℝ E] in
/-- Constant functions `a` and `b`, inverse to each other, conjugate the connection `A` to the
connection `A' = a A b` when `X ↦ a X b` preserves the span of the Lie algebra. -/
theorem conjugates_const {a b : 𝔸} (hab : a * b = 1) (hba : b * a = 1)
    (hmem : ∀ X ∈ Submodule.span ℝ (lieAlgebra G), a * X * b ∈ Submodule.span ℝ (lieAlgebra G))
    (hA : ∀ (x : M) (v : TangentSpace I x), A' x ![v] = a * A x ![v] * b) :
    Conjugates (fun _ : M => a) (fun _ : M => b) A A' where
  contMDiff_left := contMDiff_const
  contMDiff_right := contMDiff_const
  mul_eq_one _ := hab
  mul_eq_one' _ := hba
  carries x v Y := by
    rw [hA x v, mfderiv_const, zero_apply, map_zero, mul_zero, add_zero, sub_self]
    exact Commute.zero_left Y
  mem_span _ := hmem

/-- **Conjugation by a constant.**  Let `a` and `b` be inverse to each other in the algebra,
with `X ↦ a X b` and `X ↦ b X a` preserving the span of the Lie algebra.  Then the connections
`A` and `A' = a A b` have the same spectral flow modulo eight, for every Riemannian metric and
every orientation: the operators of `t • A'` are those of `t • A` carried over by the linear
equivalence `(η, ζ) ↦ (a η b, a ζ b)`. -/
theorem isSpectralFlow_iff_of_conj {a b : 𝔸} (hab : a * b = 1) (hba : b * a = 1)
    (hmem : ∀ X ∈ Submodule.span ℝ (lieAlgebra G), a * X * b ∈ Submodule.span ℝ (lieAlgebra G))
    (hmem' : ∀ X ∈ Submodule.span ℝ (lieAlgebra G), b * X * a ∈ Submodule.span ℝ (lieAlgebra G))
    (hA : ∀ (x : M) (v : TangentSpace I x), A' x ![v] = a * A x ![v] * b)
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    (o : Manifold.Orientation I M) (i : ZMod 8) :
    IsSpectralFlow g o A' i ↔ IsSpectralFlow g o A i := by
  have hc : ∀ t : ℝ, Conjugates (fun _ : M => a) (fun _ : M => b) (t • A) (t • A') := fun t =>
    conjugates_const hab hba hmem fun x v => by
      change t • A' x ![v] = a * (t • A x ![v]) * b
      rw [hA x v, mul_smul_comm, smul_mul_assoc]
  have h1 : Conjugates (fun _ : M => a) (fun _ : M => b) A A' := conjugates_const hab hba hmem hA
  have hflow : ∀ n : ℤ,
      SpectralFlow.IsSpectralFlow
          (fun t : ℝ => IsSpectralFlow.oddSignatureOperator (t • A') g o) 0 1 n ↔
        SpectralFlow.IsSpectralFlow
          (fun t : ℝ => IsSpectralFlow.oddSignatureOperator (t • A) g o) 0 1 n := fun n =>
    SpectralFlow.isSpectralFlow_iff_of_eigenspace_eq_map
      ((conjFormEquiv (fun _ : M => a) (fun _ : M => b) (fun _ => hab) (fun _ => hba) 1).prodCongr
        (conjFormEquiv (fun _ : M => a) (fun _ : M => b) (fun _ => hab) (fun _ => hba) 3))
      fun t μ => (hc t).eigenspace_oddSignatureOperator ((hc t).symm fun _ => hmem') g o μ
  have hcount : SpectralFlow.eigenCount (IsSpectralFlow.oddSignatureOperator A' g o) {0} =
      SpectralFlow.eigenCount (IsSpectralFlow.oddSignatureOperator A g o) {0} :=
    SpectralFlow.eigenCount_eq_of_eigenspace_eq_map _
      (fun μ => h1.eigenspace_oddSignatureOperator (h1.symm fun _ => hmem') g o μ) {0}
  unfold IsSpectralFlow
  simp only [hflow, hcount]

/-- **Conjugation by an element of the group.**  Let `u` be an invertible element of the
algebra that lies in `G` together with its inverse.  Then the connections `A` and
`A' = u⁻¹ A u` have the same spectral flow modulo eight, for every Riemannian metric and every
orientation. -/
theorem isSpectralFlow_iff_of_units_conj [CompleteSpace 𝔸] (u : 𝔸ˣ) (hu : (u : 𝔸) ∈ G)
    (hu' : ((u⁻¹ : 𝔸ˣ) : 𝔸) ∈ G)
    (hA : ∀ (x : M) (v : TangentSpace I x), A' x ![v] = ((u⁻¹ : 𝔸ˣ) : 𝔸) * A x ![v] * u)
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    (o : Manifold.Orientation I M) (i : ZMod 8) :
    IsSpectralFlow g o A' i ↔ IsSpectralFlow g o A i :=
  isSpectralFlow_iff_of_conj u.inv_mul u.mul_inv
    (fun X hX => by
      have h := units_conj_mem_span_lieAlgebra u⁻¹ hu' (by rwa [inv_inv]) hX
      rwa [inv_inv] at h)
    (fun X hX => units_conj_mem_span_lieAlgebra u hu hu' hX) hA g o i

/-- **Constant gauge transformations.**  If a gauge transformation that is constant on `M`
carries the connection `A` to the connection `A'`, then `A'` and `A` have the same spectral flow
modulo eight, for every Riemannian metric and every orientation. -/
theorem GaugeTransformation.isSpectralFlow_iff_of_const [CompleteSpace 𝔸]
    (γ : GaugeTransformation I M G) (hγ : ∀ x y : M, γ x = γ y) (hc : γ.Carries A A')
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    (o : Manifold.Orientation I M) (i : ZMod 8) :
    IsSpectralFlow g o A' i ↔ IsSpectralFlow g o A i := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact isSpectralFlow_iff_of_units_conj 1 (by rw [Units.val_one]; exact one_mem G)
      (by rw [inv_one, Units.val_one]; exact one_mem G) (fun x => isEmptyElim x) g o i
  · obtain ⟨u, hu⟩ := γ.isUnit' x₀
    have hmem : (u : 𝔸) ∈ G := hu ▸ γ.mem' x₀
    have hinv : ((u⁻¹ : 𝔸ˣ) : 𝔸) ∈ G := by
      have h := γ.inverse_mem' x₀
      rwa [← hu, Ring.inverse_unit] at h
    refine isSpectralFlow_iff_of_units_conj u hmem hinv (fun x v => ?_) g o i
    have h := hc x v
    rwa [γ.mfderiv_eq_zero_of_forall_eq (fun y => hγ y x₀) x, zero_apply, map_zero, mul_zero,
      add_zero, hγ x x₀, ← hu, Ring.inverse_unit] at h

end Gauge
