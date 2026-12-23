/-
Strata of orbifolds whose local groups change the signs of coordinates.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.SignChart
import Canon.Lemmas.FurtherProofs.Orbifold.Strata
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Strata where signs of coordinates change

Near a point where the moves change signs of coordinates, an orbifold has finitely many strata, and
each of them has finitely many parts.

## Main results

* `FurtherProofs.Orbifold.not_isClopenOnStrata_singleton`: strata of positive dimension.
* `FurtherProofs.Orbifold.exists_finite_forall_inter_nonempty`: finitely many points in all parts
  of the strata which meet a compact set.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]

/-- Near a point of a chart all points with the same zeros are in one part of a stratum. -/
private theorem eventually_proj_mem_iff {φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I
      (EuclideanSpace ℝ (Fin n)) (Cover I X) ∞} {T : Finset (Fin n)}
    (hφ : ∀ v ∈ φ.source, ∀ w ∈ φ.source, proj (φ v) = (proj (φ w) : X) ↔ ∃ s : Fin n → ℤˣ,
      (∀ k ∉ T, s k = 1) ∧ ∏ k, s k = 1 ∧ ∀ k, w k = ((s k : ℤ) : ℝ) * v k)
    {U : Set X} (hU : IsClopenOnStrata I U) {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ φ.source) :
    ∀ᶠ w in 𝓝 v, (∀ k ∈ T, v k = 0 → w k = 0) → (proj (φ w) ∈ U ↔ proj (φ v) ∈ U) := by
  obtain ⟨W, s, h1, h2, h3, h4⟩ := hU (proj (φ v))
  set ψ := φ.toOpenPartialHomeomorph
  set e := move (base (ψ v))
  have he : lift (proj (ψ v)) ∈ e.source := lift_mem_source _
  have hev : e (lift (proj (ψ v))) = ψ v := move_base _
  have hve : ψ v ∈ e.target := hev ▸ e.map_source he
  have h5 : Tendsto (fun w => e.symm (ψ w)) (𝓝 v) (𝓝 (lift (proj (ψ v)))) := by
    have h5 := (e.continuousAt_symm hve).tendsto.comp (ψ.continuousAt hv).tendsto
    rwa [← hev, e.left_inv he] at h5
  -- the other points over the same point
  have h6 (m : Move I X) (hm : m ∈ s) :
      Tendsto (fun w => move m (e.symm (ψ w))) (𝓝 v) (𝓝 (lift (proj (ψ v)))) := by
    have h6 := ((move m).continuousAt (h2.subset_source hm h1)).tendsto
    rw [h3 m hm] at h6
    exact h6.comp h5
  have h7 (m : Move I X) (hm : m ∈ s) :
      Tendsto (fun w => ψ.symm (e (move m (e.symm (ψ w))))) (𝓝 v) (𝓝 v) := by
    have h7 := (ψ.continuousAt_symm (ψ.map_source hv)).tendsto
    rw [ψ.left_inv hv, ← hev] at h7
    exact (h7.comp (e.continuousAt he).tendsto).comp (h6 m hm)
  have h8 : ∀ᶠ w in 𝓝 v, ∀ m ∈ s, (move m (e.symm (ψ w)) ∈ e.source ∧
      e (move m (e.symm (ψ w))) ∈ ψ.target) ∧
        ∀ k, v k ≠ 0 → 0 < ψ.symm (e (move m (e.symm (ψ w)))) k * w k := by
    refine (eventually_all_finset s).2 fun m hm => ?_
    refine .and (h6 m hm ((e.isOpen_inter_preimage ψ.open_target).mem_nhds
      ⟨he, by rw [mem_preimage, hev]; exact ψ.map_source hv⟩)) (eventually_all.2 fun k => ?_)
    by_cases hk : v k = 0
    · exact .of_forall fun w h => absurd hk h
    · have h8 := (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.tendsto v).comp (h7 m hm)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.tendsto v)
      filter_upwards [h8.eventually_const_lt (mul_self_pos.2 hk)] with w hw _ using hw
  filter_upwards [h8, ψ.open_source.mem_nhds hv, h5 (h2.isOpen.mem_nhds h1),
    (ψ.continuousAt hv) (e.open_target.mem_nhds hve)] with w hw hwψ hwW hwe hw0
  have h9 : proj (e.symm (ψ w)) = (proj (ψ w) : X) := by
    rw [← proj_move _ (e.map_target hwe)]
    exact congrArg proj (e.right_inv hwe)
  rw [show φ w = ψ w from rfl, ← h9]
  refine h4 _ hwW fun m hm => ?_
  obtain ⟨⟨h10, h11⟩, h12⟩ := hw m hm
  set w' := ψ.symm (e (move m (e.symm (ψ w))))
  have h13 : ψ w' = e (move m (e.symm (ψ w))) := ψ.right_inv h11
  obtain ⟨σ, hσ, -, hσw⟩ := (hφ w hwψ w' (ψ.map_target h11)).1 (by
    show proj (ψ w) = proj (ψ w')
    rw [h13, proj_move _ h10, proj_move _ (h2.subset_source hm hwW), h9])
  have h14 : w' = w := PiLp.ext fun k => by
    rw [hσw]
    by_cases hk : v k = 0
    · by_cases hkT : k ∈ T
      · rw [hw0 k hkT hk, mul_zero]
      · rw [hσ k hkT, Units.val_one, Int.cast_one, one_mul]
    · have h14 := h12 k hk
      rw [hσw] at h14
      obtain h15 | h15 := Int.units_eq_one_or (σ k)
      · rw [h15, Units.val_one, Int.cast_one, one_mul]
      · rw [h15] at h14
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul,
          one_mul] at h14
        nlinarith [mul_self_nonneg (w k)]
  rw [h14] at h13
  exact (e.injOn (e.map_target hwe) h10 ((e.right_inv hwe).trans h13)).symm

/-- **Points are not alone** in their stratum if one coordinate keeps its sign. -/
theorem not_isClopenOnStrata_singleton {φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I
      (EuclideanSpace ℝ (Fin n)) (Cover I X) ∞} {T : Finset (Fin n)}
    (hφ : ∀ v ∈ φ.source, ∀ w ∈ φ.source, proj (φ v) = (proj (φ w) : X) ↔ ∃ s : Fin n → ℤˣ,
      (∀ k ∉ T, s k = 1) ∧ ∏ k, s k = 1 ∧ ∀ k, w k = ((s k : ℤ) : ℝ) * v k)
    {k : Fin n} (hk : k ∉ T) {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ φ.source) :
    ¬IsClopenOnStrata I {(proj (φ v) : X)} := fun hU => by
  have h1 : Tendsto (fun t : ℝ => v + t • EuclideanSpace.single k 1) (𝓝 0) (𝓝 v) := by
    have h1 : Continuous fun t : ℝ => v + t • EuclideanSpace.single k (1 : ℝ) := by fun_prop
    simpa using h1.tendsto 0
  obtain ⟨t, ⟨h2, h3⟩, ht⟩ := ((h1.eventually ((eventually_proj_mem_iff hφ hU hv).and
    (φ.open_source.mem_nhds hv))).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin (s := {(0 : ℝ)}ᶜ))).exists
  obtain ⟨s, hs, -, h4⟩ := (hφ _ h3 v hv).1 ((h2 fun i hi h0 => by
    simp [h0, show i ≠ k from fun h => hk (h ▸ hi)]).2 rfl)
  have h5 := h4 k
  simp [hs k hk] at h5
  exact ht h5

/-- Finitely many points in all parts of the strata near a point. -/
private theorem exists_finite_near {x : X} (h : HasSignChart n I x) :
    ∃ N ∈ 𝓝 x, ∃ P : Set X, P.Finite ∧ ∀ U, IsClopenOnStrata I U → (U ∩ N).Nonempty →
      (U ∩ P).Nonempty := by
  classical
  obtain ⟨φ, T, ⟨v, hv, rfl⟩, hφ⟩ := h
  obtain ⟨ρ, hρ, hρφ⟩ := isOpen_iff.1 φ.open_source v hv
  let D (σ : Fin n → SignType) : Set (EuclideanSpace ℝ (Fin n)) :=
    {w ∈ ball v ρ | ∀ k ∈ T, SignType.sign (w k) = σ k}
  have hD (σ) : IsPreconnected (D σ) := by
    have h1 (c : SignType) : Convex ℝ {a : ℝ | SignType.sign a = c} :=
      (ordConnected_singleton.preimage_mono SignType.sign.monotone).convex
    have h2 : D σ = ball v ρ ∩ ⋂ k ∈ T, (EuclideanSpace.proj (𝕜 := ℝ) k) ⁻¹'
        {a : ℝ | SignType.sign a = σ k} := by
      ext w
      simp [D]
    rw [h2]
    exact ((convex_ball v ρ).inter (convex_iInter₂ fun k _ =>
      (h1 (σ k)).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) k).toLinearMap)).isPreconnected
  have hp (σ) : ∃ w, (D σ).Nonempty → w ∈ D σ := by
    by_cases h : (D σ).Nonempty
    exacts [h.imp fun w hw _ => hw, ⟨v, fun h' => absurd h' h⟩]
  choose p hp using hp
  have hN := isOpenMap_proj (X := X) _
    (φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball hρφ)
  refine ⟨proj '' (φ '' ball v ρ), hN.mem_nhds (mem_image_of_mem _ (mem_image_of_mem _
    (mem_ball_self hρ))), range fun σ => proj (φ (p σ)), finite_range _, ?_⟩
  rintro U hU ⟨_, hwU, _, ⟨w, hw, rfl⟩, rfl⟩
  set σ : Fin n → SignType := fun k => SignType.sign (w k)
  have hwD : w ∈ D σ := ⟨hw, fun _ _ => rfl⟩
  have : PreconnectedSpace (D σ) := Subtype.preconnectedSpace (hD σ)
  have h1 : IsLocallyConstant fun z : D σ => proj (φ z.1) ∈ U :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun z => by
      filter_upwards [continuous_subtype_val.continuousAt.eventually
        (eventually_proj_mem_iff hφ hU (hρφ z.2.1))] with y hy
      refine propext (hy fun k hk hz => ?_)
      rw [← sign_eq_zero_iff, y.2.2 k hk, ← z.2.2 k hk, hz, sign_zero]
  exact ⟨_, (h1.apply_eq_of_preconnectedSpace ⟨p σ, hp σ ⟨w, hwD⟩⟩ ⟨w, hwD⟩).mpr hwU,
    mem_range_self σ⟩

/-- **Finitely many points in all parts of the strata** which meet a compact set. -/
theorem exists_finite_forall_inter_nonempty {K : Set X} (hK : IsCompact K)
    (h : ∀ x ∈ K, HasSignChart n I x) : ∃ P : Set X, P.Finite ∧ ∀ U, IsClopenOnStrata I U →
      (U ∩ K).Nonempty → (U ∩ P).Nonempty := by
  choose! N hN P hP hNP using fun x hx => exists_finite_near (h x hx)
  obtain ⟨t, ht, hKt⟩ := hK.elim_nhds_subcover N hN
  refine ⟨⋃ x ∈ t, P x, t.finite_toSet.biUnion fun x hx => hP x (ht x hx), ?_⟩
  rintro U hU ⟨y, hyU, hyK⟩
  obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 (hKt hyK)
  exact (hNP x (ht x hx) U hU ⟨y, hyU, hy⟩).mono
    (inter_subset_inter_right _ (subset_biUnion_of_mem hx))

end FurtherProofs.Orbifold
