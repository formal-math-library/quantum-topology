/-
Connections and equations on isomorphic bundles over a four-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Equations
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.GluedConnections
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Isomorphic
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Regular
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.LocalEquivalence

/-!
# Connections on isomorphic bundles

Two bundles over a four-orbifold are the same near a closed set, and they are isomorphic by a gauge
transformation there.  Then their connections correspond, and so do the equations for perturbations
in this set.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.AreIsomorphicAlong.exists_isConnection`:
  **connections** correspond, and so do their curvatures.
* `FurtherProofs.Orbifold.QuaternionBundle.IsRelative.equation_eq_apply`: so do **the equations**
  of a family of perturbations.
-/

open scoped Manifold Quaternion Topology
open Set Filter
open FurtherProofs.InstantonKnot (formMap formMap_one_apply)
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M] {T T₁ T₂ : MetricFrame I M 4}
  {F : QuaternionBundle T} {F₁ : QuaternionBundle T₁} {F₂ : QuaternionBundle T₂} {C D : Set M}

/-- **Connections which correspond** have curvatures which do.  Near `D`, where the isomorphism is a
gauge transformation, they are transforms of each other. -/
theorem IsBundleMap.exists_isOpen {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : M → FormSpace} {g : M → ℍ[ℝ]}
    (hU : F₁.IsBundleMap F₂ (.refl M) U (fun _ => 1) b) (h₁ : F₁.IsRelative F D)
    (h₂ : F₂.IsRelative F D)
    (hg : ∀ᶠ x in 𝓝ˢ D, (F.IsSmoothAt g x ∧ ‖g x‖ = 1) ∧ ∀ q, U x q = (g x)⁻¹ * q * g x) :
    ∃ O, IsOpen O ∧ D ⊆ O ∧
      (∀ x ∈ O, (F.IsSmoothAt g x ∧ ‖g x‖ = 1) ∧ ∀ q, U x q = (g x)⁻¹ * q * g x) ∧
      ∀ A A' : M → FormSpace, F₂.IsConnection A' →
        (∀ x, A x = formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A' x) + b x) →
          (∀ x i j, F₂.curvature A' i j x = U x (F₁.curvature A i j x)) ∧
            ∀ x ∈ O, A' x = F.gaugeTransform g A x := by
  obtain ⟨K₁, hK₁, -, hD₁, e₁⟩ := h₁.exists_isIdentification
  obtain ⟨K₂, hK₂, -, hD₂, e₂⟩ := h₂.exists_isIdentification
  obtain ⟨N, hN, hDN, hNg⟩ := eventually_nhdsSet_iff_exists.1 hg
  have hO : IsOpen (K₁ᶜ ∩ N) := hK₁.isOpen_compl.inter hN
  refine ⟨K₁ᶜ ∩ N ∩ K₂ᶜ, hO.inter hK₂.isOpen_compl, fun x hx =>
    ⟨⟨disjoint_right.1 hD₁ hx, hDN hx⟩, disjoint_right.1 hD₂ hx⟩, fun x hx => hNg x hx.1.2,
      fun A A' hA' hA => ⟨fun x i j => ?_, fun x hx => ?_⟩⟩
  · rw [← OpenPartialHomeomorph.ofSet_univ_eq_refl] at hU
    rw [funext hA, hU.curvature_eq_apply (mem_univ x) (hA'.1.isDiffAt x),
      LinearIsometryEquiv.apply_symm_apply]
  · have h6 : F₁.IsBundleMap F (.ofSet K₂ᶜ hK₂.isOpen_compl) U (fun _ => 1) b := by
      simpa using hU.trans (isBundleMap_of_isIdentification e₂)
    have e₁' : F₁.toMetricBundle.IsIdentification F.toMetricBundle (.ofSet (K₁ᶜ ∩ N) hO) :=
      (e₁.restrOpen hN).of_eqOnSource ⟨rfl, fun _ _ => rfl⟩
    have h7 := (isBundleMap_of_isIdentification e₁').add_shift_eq h6 (fun y hy => (hNg y hy.1.2).1)
      (fun y hy => (hNg y hy.1.2).2) hx A
    rw [Pi.zero_apply, add_zero, hA x] at h7
    exact PiLp.ext fun i => (U x).symm.injective (by
      rw [← formMap_one_apply, ← formMap_one_apply, add_right_cancel h7])

/-- **Connections on isomorphic bundles.** -/
theorem AreIsomorphicAlong.exists_isConnection (h : F.AreIsomorphicAlong D F₁ F₂)
    (h₁ : F₁.IsRelative F D) (h₂ : F₂.IsRelative F D) :
    ∃ (O : Set M) (g : M → ℍ[ℝ]) (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), IsOpen O ∧ D ⊆ O ∧
      (∀ x ∈ O, (F.IsSmoothAt g x ∧ ‖g x‖ = 1) ∧ ∀ q, U x q = (g x)⁻¹ * q * g x) ∧
      ∀ A, F₁.IsConnection A → ∃ A', F₂.IsConnection A' ∧
        (∀ x i j, F₂.curvature A' i j x = U x (F₁.curvature A i j x)) ∧
        ∀ x ∈ O, A' x = F.gaugeTransform g A x := by
  obtain ⟨U, b, g, hU, hg⟩ := h
  obtain ⟨O, hO, hDO, hOg, hOA⟩ := hU.exists_isOpen h₁ h₂ hg
  refine ⟨O, g, U, hO, hDO, hOg, fun A hA => ?_⟩
  rw [← OpenPartialHomeomorph.ofSet_univ_eq_refl] at hU
  obtain ⟨A', h3, h4, -⟩ := hU.exists_eq hA
  have hA' : F₂.IsConnection A' := ⟨MetricBundle.isSmooth_iff.2 fun x => (h4 x (mem_univ x)).1,
    fun x => (h4 x (mem_univ x)).2⟩
  exact ⟨A', hA', hOA A A' hA' h3⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} {Z : Λ → (M → FormSpace) → Φ}

/-- **Equations on isomorphic bundles**, for perturbations in `D`. -/
theorem IsRelative.equation_eq_apply (h₁ : F₁.IsRelative F C) (h₂ : F₂.IsRelative F C)
    (hC : IsClosed C) (hPC : P.IsWithin C) (hD : IsClosed D) (hDC : D ⊆ C) (hPD : P.IsWithin D)
    {O : Set M} (hO : IsOpen O) (hDO : D ⊆ O) {g : M → ℍ[ℝ]} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hg : ∀ x ∈ O, (F.IsSmoothAt g x ∧ ‖g x‖ = 1) ∧ ∀ q, U x q = (g x)⁻¹ * q * g x)
    {A A' : M → FormSpace} (hA : F₁.IsConnection A) (hA' : F₂.IsConnection A')
    (hU : ∀ x i j, F₂.curvature A' i j x = U x (F₁.curvature A i j x))
    (hAA : ∀ x ∈ O, A' x = F.gaugeTransform g A x) (l : Λ) (x : M) (i : Fin 4) :
    ((h₂.carryFamily hC hPC).problem Z).equation (l, A') x i =
      U x (((h₁.carryFamily hC hPC).problem Z).equation (l, A) x i) := by
  obtain ⟨B, hB, hBA⟩ := h₁.exists_eqOn hC hA
  obtain ⟨B', hB', hBA'⟩ := h₂.exists_eqOn hC hA'
  have h3 : (h₂.carryFamily hC hPC).term l A' x i = U x ((h₁.carryFamily hC hPC).term l A x i) := by
    rw [h₁.term_carryFamily hC hPC hB hA hBA, h₂.term_carryFamily hC hPC hB' hA' hBA']
    by_cases hx : x ∈ D
    · have h4 {Q : Perturbation F} (hQ : Q.IsWithin D) (i : Fin 4) :
          Q.toFun B' x i = U x (Q.toFun B x i) :=
        (hQ.toFun_eq_of_gaugeTransform hD hO hDO (fun y hy => (hg y hy).1) hB hB' (fun y hy =>
          (hBA' (hDC hy)).trans ((hAA y (hDO hy)).trans
            (gaugeTransform_apply_congr g (hBA (hDC hy)).symm))) x i).trans
              ((hg x (hDO hx)).2 _).symm
      simp only [Family.term, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
        map_add, map_sum, map_smul, h4 hPD.fixedTerm, h4 (hPD.localTerm _)]
    · rw [hPD.term_eq_zero hx, hPD.term_eq_zero hx, PiLp.zero_apply, map_zero]
  show F₂.theory.equation _ A' x i + (h₂.carryFamily hC hPC).term l A' x i =
    U x (F₁.theory.equation _ A x i + (h₁.carryFamily hC hPC).term l A x i)
  rw [map_add, h3, equation_eq_map (F := F₁) (F' := F₂) (G := (h₁.carryFamily hC hPC).metric l) rfl
    (hA.1.isSmoothAt x) (hA'.1.isSmoothAt x) (U x : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) (hU x)]
  rfl

end FurtherProofs.Orbifold.QuaternionBundle
