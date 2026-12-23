/-
Quaternions which give automorphisms of bundles over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.CarriedGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.HalfTurn
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.LocalIsomorphisms

/-!
# Lifts of automorphisms

An automorphism of a bundle of quaternion algebras over an orbifold is near each point the
conjugation with unit quaternions.  In a chart in which the moves of the orbifold are linear these
are smooth, and the moves keep them up to signs.  If the signs of two automorphisms agree, then the
quotient of the quaternions is a smooth section of the bundle.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.HasLifts F B s P Λ`: such quaternions over `B`.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_hasLifts`: they exist near each point.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Metric

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {θ : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {B : Set M} {x : M}

namespace QuaternionBundle

/-- Over `B` the automorphisms `θ` of the bundle are conjugations with the quaternions `Λ θ`.  The
quotients of these are smooth sections for automorphisms which satisfy the same of finitely many
conditions. -/
structure HasLifts (F : QuaternionBundle T) (B : Set M) (s : Finset (Move I M))
    (P : Move I M → (M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) → Prop)
    (Λ : (M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) → M → ℍ[ℝ]) : Prop where
  norm_eq {θ : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {x : M} : F.IsIsoOver F B θ → x ∈ B → ‖Λ θ x‖ = 1
  apply_eq {θ : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {x : M} : F.IsIsoOver F B θ → x ∈ B →
    ∀ q, θ x q = Λ θ x * q * (Λ θ x)⁻¹
  isSmoothAt {θ θ' : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {x : M} : F.IsIsoOver F B θ → F.IsIsoOver F B θ' →
    (∀ m ∈ s, P m θ ↔ P m θ') → x ∈ B → F.IsSmoothAt (fun y => Λ θ y * (Λ θ' y)⁻¹) x

variable {k : T.cover.Index} {p : EuclideanSpace ℝ (Fin 4) → T.cover.piece k}
  {r : T.cover.piece k → EuclideanSpace ℝ (Fin 4)} {R ρ : ℝ} {s : Finset (Move I M)}
  {L : Move I M → EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)}
  {G : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {C : Move I M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- The moves respect the products of the fibres. -/
private theorem map_mul_of_isLinearFrame (hp : IsLinearChart T k p r R ρ s L)
    (hG : IsLinearFrame F p R s L G C) {m : Move I M} (hm : m ∈ s) (a b : ℍ[ℝ]) :
    C m (a * b) = C m a * C m b := by
  obtain ⟨z, -, hz, hr⟩ := (mem_closure_iff_nhds.1
    (hp.subset_closure (mem_ball_self hp.pos))) univ univ_mem
  obtain ⟨a, rfl⟩ := (G z).surjective a
  obtain ⟨b, rfl⟩ := (G z).surjective b
  rw [← hG.map_mul, ← hG.apply_isometry hm hz hr, ← hG.apply_isometry hm hz hr,
    ← hG.apply_isometry hm hz hr, hG.map_mul]

/-- An automorphism of the bundle over a linear chart is the conjugation with quaternions, which
the moves keep up to signs. -/
private theorem exists_lift (hp : IsLinearChart T k p r R ρ s L) (hG : IsLinearFrame F p R s L G C)
    (hθ : F.IsIsoOver F B θ) (hB : ∀ z ∈ ball 0 R, proj (p z : Cover I M) ∈ B) :
    ∃ (w : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ]) (ε : Move I M → ℍ[ℝ]), ContDiffOn ℝ ∞ w (ball 0 R) ∧
      (∀ z ∈ ball 0 R, ‖w z‖ = 1 ∧
        ∀ q, G z (θ (proj (p z : Cover I M)) q) = w z * G z q * (w z)⁻¹) ∧
      ∀ m ∈ s, (ε m = 1 ∨ ε m = -1) ∧ ∀ z ∈ ball 0 R, w (L m z) = ε m * C m (w z) := by
  have hGs (z : EuclideanSpace ℝ (Fin 4)) (a b : ℍ[ℝ]) :
      (G z).symm (a * b) = (G z).symm a * (G z).symm b := (G z).injective (by simp [hG.map_mul])
  obtain ⟨w, hw, hw1⟩ := InstantonKnot.exists_conj_of_map_mul isOpen_ball (convex_ball 0 R)
    (τ := fun z => (G z).symm.trans ((θ (proj (p z : Cover I M))).trans (G z)))
    (fun z a b => by simp [hG.map_mul, hθ.map_mul, hGs])
    fun q z hz => (hθ.contDiffAt_frame hp hG hG hz (hB z hz) q).contDiffWithinAt
  have h1 (m : Move I M) : ∃ ε : ℍ[ℝ], m ∈ s → (ε = 1 ∨ ε = -1) ∧
      ∀ z ∈ ball 0 R, w (L m z) = ε * C m (w z) := by
    by_cases hm : m ∈ s
    swap
    · exact ⟨1, fun h => absurd h hm⟩
    have hL {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ ball 0 R) : L m y ∈ ball 0 R := by
      simpa using hy
    have hC := map_mul_of_isLinearFrame hp hG hm
    obtain ⟨ε, h2⟩ := InstantonKnot.exists_sign_of_forall_conj (convex_ball 0 R).isPreconnected
      ((C m).continuous.comp_continuousOn hw.continuousOn)
      (hw.continuousOn.comp (L m).continuous.continuousOn fun z hz => hL hz)
      (fun z hz => ⟨by simp [(hw1 z hz).1], (hw1 _ (hL hz)).1⟩) fun z hz q => by
        obtain ⟨q, rfl⟩ := (C m).surjective q
        have h3 := hθ.frame_apply hp hG hG hz (hB z hz) hm q
        have h4 : proj (p (L m z) : Cover I M) = proj (p z : Cover I M) := by
          rw [hp.apply_isometry hm hz,
            proj_move _ (hp.isUniformized.subset_source hm ⟨z, hz, rfl⟩)]
        have h5 := (hw1 _ (hL hz)).2 (C m q)
        have h6 := (hw1 z hz).2 q
        simp only [LinearIsometryEquiv.trans_apply, h4] at h5 h6
        show w (L m z) * C m q * (w (L m z))⁻¹ = C m (w z) * C m q * (C m (w z))⁻¹
        rw [← h5, h3, h6, hC, hC, InstantonKnot.map_inv_of_map_mul hC]
    exact ⟨ε, fun _ => h2⟩
  choose ε hε using h1
  refine ⟨w, ε, hw, fun z hz => ⟨(hw1 z hz).1, fun q => ?_⟩, hε⟩
  rw [← (hw1 z hz).2]
  simp

/-- **Lifts of automorphisms** near each point. -/
theorem exists_hasLifts (F : QuaternionBundle T) {N : Set M} (hN : N ∈ 𝓝 x) :
    ∃ B s P Λ, IsOpen B ∧ x ∈ B ∧ B ⊆ N ∧ F.HasLifts B s P Λ := by
  obtain ⟨k, hk⟩ : ∃ k, lift x ∈ T.cover.source k := ⟨_, T.cover.mem_source_index _⟩
  obtain ⟨p, r, R, s, L, hp, hp0, hpN⟩ := T.exists_isLinearChart hk (U := proj ⁻¹' N)
    (continuous_proj.continuousAt.preimage_mem_nhds (by rwa [proj_lift])) one_pos
  obtain ⟨G, C, hG⟩ := hp.exists_isLinearFrame F
  set B : Set M := (fun z => proj (p z : Cover I M)) '' ball 0 R
  have hBz : ∀ z ∈ ball 0 R, proj (p z : Cover I M) ∈ B := fun z hz => ⟨z, hz, rfl⟩
  have hBo : IsOpen B := by
    have h1 := isOpenMap_proj _ hp.isUniformized.isOpen
    rwa [image_image] at h1
  choose! w ε hw hw1 hε using fun θ (hθ : F.IsIsoOver F B θ) => exists_lift hp hG hθ hBz
  choose! ζ hζ hζp using fun y (hy : y ∈ B) => hy
  have hGs (z : EuclideanSpace ℝ (Fin 4)) (a b : ℍ[ℝ]) :
      (G z).symm (a * b) = (G z).symm a * (G z).symm b := (G z).injective (by simp [hG.map_mul])
  refine ⟨B, s, fun m θ => ε θ m = 1, fun θ y => (G (ζ y)).symm (w θ (ζ y)), hBo,
    ⟨0, mem_ball_self hp.pos, (congrArg proj hp0).trans (proj_lift x)⟩, ?_, fun hθ hy => ?_,
    fun {θ y} hθ hy q => ?_, fun {θ θ' y} hθ hθ' h hy => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hpN ⟨z, hz, rfl⟩
  · rw [LinearIsometryEquiv.norm_map, (hw1 _ hθ _ (hζ _ hy)).1]
  · refine (G (ζ y)).injective ?_
    have h1 := (hw1 _ hθ _ (hζ _ hy)).2 q
    have h2 : proj (p (ζ y) : Cover I M) = y := hζp y hy
    rw [h2] at h1
    rw [h1, hG.map_mul, hG.map_mul, ← InstantonKnot.map_inv_of_map_mul (hGs _)]
    simp
  · -- the quotient is compatible with the moves
    have h0 {z : EuclideanSpace ℝ (Fin 4)} (hz : z ∈ ball 0 R) : w θ' z ≠ 0 :=
      norm_ne_zero_iff.1 (by simp [(hw1 _ hθ' z hz).1])
    have h1 {m : Move I M} (hm : m ∈ s) {z : EuclideanSpace ℝ (Fin 4)} (hz : z ∈ ball 0 R) :
        w θ (L m z) * (w θ' (L m z))⁻¹ = C m (w θ z * (w θ' z)⁻¹) := by
      have h2 := hε _ hθ m hm
      have h3 := hε _ hθ' m hm
      have h4 : ε θ m = ε θ' m := by
        obtain h4 | h4 := h2.1
        · rw [h4, (h m hm).1 h4]
        · obtain h5 | h5 := h3.1
          exacts [((h m hm).2 h5).trans h5.symm, h4.trans h5.symm]
      have hC := map_mul_of_isLinearFrame hp hG hm
      rw [h2.2 z hz, h3.2 z hz, h4, hC, InstantonKnot.map_inv_of_map_mul hC]
      obtain h5 | h5 := h3.1 <;> simp [h5]
    obtain ⟨f, hf, -⟩ := hG.exists_section (fun z => w θ z * (w θ' z)⁻¹) 0
    have h2 {z : EuclideanSpace ℝ (Fin 4)} (hz : z ∈ ball 0 R) :
        G z (f (proj (p z : Cover I M))) = w θ z * (w θ' z)⁻¹ := hf z hz fun m hm => h1 hm hz
    have h3 : F.IsSmoothAt f y := by
      obtain ⟨z, hz, rfl⟩ := hy
      refine (hG.isSmoothAt_iff hz).2 (ContDiffAt.congr_of_eventuallyEq ?_ (by
        filter_upwards [isOpen_ball.mem_nhds hz] with y hy using h2 hy))
      have h4 : ContDiffAt ℝ ∞ Inv.inv (w θ' z) := by
        simpa [Ring.inverse_eq_inv'] using contDiffAt_ringInverse ℝ (n := ∞) (Units.mk0 _ (h0 hz))
      exact ((hw _ hθ).contDiffAt (isOpen_ball.mem_nhds hz)).mul
        (h4.comp z ((hw _ hθ').contDiffAt (isOpen_ball.mem_nhds hz)))
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [hBo.mem_nhds hy] with u hu
    refine (G (ζ u)).injective ?_
    have h4 := h2 (hζ u hu)
    have h5 : proj (p (ζ u) : Cover I M) = u := hζp u hu
    rw [h5] at h4
    rw [h4, hG.map_mul, ← InstantonKnot.map_inv_of_map_mul (hGs _)]
    simp

end QuaternionBundle

end FurtherProofs.Orbifold
