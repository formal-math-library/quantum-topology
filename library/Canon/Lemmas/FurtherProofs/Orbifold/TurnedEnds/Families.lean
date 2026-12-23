/-
Families of equations on two bundles over the same four-orbifold with ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.ConstantEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Families
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.SlicedData
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.EndSlices
import Canon.Lemmas.FurtherProofs.Orbifold.TurnedEnds.Terms

/-!
# Families of equations on two bundles over the same four-orbifold

Let an isomorphism of two bundles be on each end a gauge transformation of the slice. Families of
metrics and of perturbations on the ends correspond. Cylindrical families stay so, and sliced data
do so, too.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.exists_family`: **families on the ends
  correspond**.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.mem_slicedData`: sliced data.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open Set Manifold Filter MeasureTheory
open FurtherProofs.InstantonKnot (formMap formMap_one_apply)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F F' : QuaternionBundle T} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {b : M → FormSpace} {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [FiniteDimensional ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {J : ModelWithCorners ℝ E₀ H₀} {κ : Type*} {S : κ → SliceDatum J} {ε : κ → ℝ} {W' : F'.Ends S ε}
  {W : F.Ends S ε} {u : ∀ k, (S k).Slice → ℍ[ℝ]} {R : ℝ}

/-- The ends are the same. -/
private theorem target_eq (hW : W'.IsTurned W U u R) (k : κ) :
    (W'.endAt k).map.target = (W.endAt k).map.target := by
  have h1 : (W'.endAt k).map.source = (W.endAt k).map.source := by
    ext p
    rw [(W'.endAt k).mem_source_map, (W.endAt k).mem_source_map]
  rw [← (W'.endAt k).map.image_source_eq_target, ← (W.endAt k).map.image_source_eq_target, h1]
  exact image_congr fun p hp => hW.map_eq k (((W.endAt k).mem_source_map p).1 hp)

variable [I.Boundaryless]

/-- Terms which only depend on the connection on the slices of products keep this property. -/
theorem IsTurn.isSliced {η : Type*} {Ω : Set M} {t : η → M → ℝ} {N : η → Set M}
    (h : F'.IsTurn F U b) {Q Q' : (M → FormSpace) → M → FormSpace} (hQ : F.IsSliced Ω t N Q)
    (hQ' : ∀ A, F.IsConnection A → ∀ x,
      Q' (h.carry A) x = formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (Q A x)) :
    F'.IsSliced Ω t N Q' where
  eq_zero {A x} hA hx := by
    obtain ⟨A, rfl⟩ := h.carry.surjective A
    have hA := h.isConnection_carry.1 hA
    rw [hQ' A hA, hQ.eq_zero hA hx, map_zero]
  eq_of_slice k A B x hA hB hx hAB := by
    obtain ⟨A, rfl⟩ := h.carry.surjective A
    obtain ⟨B, rfl⟩ := h.carry.surjective B
    have hA := h.isConnection_carry.1 hA
    have hB := h.isConnection_carry.1 hB
    rw [hQ' A hA, hQ' B hB, hQ.eq_of_slice k hA hB hx fun y hy hyt => ?_]
    have h1 := h.norm_carry_sub A B y
    rwa [hAB y hy hyt, sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero] at h1

/-- Products remain products. -/
theorem Ends.IsTurned.isProductSystem (hW : W'.IsTurned W U u R) {G : T.Stretch} {r r' : ℝ}
    {η : Type*} {Ω : Set M} {t : η → M → ℝ} {N : η → Set M} {I' : η → Set ℝ}
    (h : W.IsProductSystem G r r' Ω t N I') : W'.IsProductSystem G r r' Ω t N I' where
  toIsProductSystem := h.toIsProductSystem
  eq_one hx := h.eq_one (hW.time_eq ▸ hx)
  mem hx hx' := h.mem (hW.time_eq ▸ hx) (hW.time_eq ▸ hx')
  exists_eq k := by
    obtain ⟨i, c, h1, h2⟩ := h.exists_eq k
    refine ⟨i, c, by rw [h1, target_eq hW, hW.time_eq], fun x hx => (h2 x hx).trans ?_⟩
    obtain ⟨p, hp, rfl⟩ := (W.endAt k).map.image_source_eq_target.superset (h1.subset hx).1
    have hp' := ((W.endAt k).mem_source_map p).1 hp
    rw [(W.endAt k).map.left_inv hp, ← hW.map_eq k hp',
      (W'.endAt k).map.left_inv (((W'.endAt k).mem_source_map p).2 hp')]

/-- **Sliced data correspond.** -/
theorem IsTurn.mem_slicedData {κ : Type} {S : κ → SliceDatum J} {ε : κ → ℝ} {W' : F'.Ends S ε}
    {W : F.Ends S ε} {u : ∀ k, (S k).Slice → ℍ[ℝ]} (h : F'.IsTurn F U b)
    (hW : W'.IsTurned W U u R) {G : T.Stretch} {Q Q' : (M → FormSpace) → M → FormSpace} {r : ℝ}
    (hQ' : ∀ A, F.IsConnection A → ∀ x,
      Q' (h.carry A) x = formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (Q A x))
    (hQ : (G, Q) ∈ W.slicedData r) : (G, Q') ∈ W'.slicedData r := by
  obtain ⟨s, s', hs, hss', hs', η, Ω, t, N, I', h1, h2⟩ := hQ
  exact ⟨s, s', hs, hss', hs', η, Ω, t, N, I', hW.isProductSystem h1, h.isSliced h2 hQ'⟩

variable [J.Boundaryless]

/-- Perturbations which depend on the slices keep this property. -/
private theorem isSliceTermAfter_carry (h : F'.IsTurn F U b) (hW : W'.IsTurned W U u R) {k : κ}
    {Q Q' : (M → FormSpace) → M → FormSpace} {r : ℝ} (hQ : (W.toEnd k).IsSliceTermAfter Q r)
    (hQ' : ∀ A, F.IsConnection A → ∀ x,
      Q' (h.carry A) x = formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (Q A x)) :
    (W'.toEnd k).IsSliceTermAfter Q' (max r (max R 1)) := fun A hA t y ht => by
  obtain ⟨A, rfl⟩ := h.carry.surjective A
  have hA := h.isConnection_carry.1 hA
  have h1 : R < ε k * t := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt ht)
  have h2 : (W'.endAt k).map (t, y) = (W.endAt k).map (t, y) := hW.map_eq k (hW.nonneg.trans_lt h1)
  have h3 : (W'.toEnd k).slice (h.carry A) t =
      (S k).bundle.gaugeTransform (u k) ((W.toEnd k).slice A t) := by
    refine Eq.trans ?_ (timeSlice_gaugeTransform (static_mem_gaugeGroup (hW.mem_gaugeGroup k)).1
      (A ∘ (W.endAt k).map) t)
    funext z
    exact congrArg (fun a : FormSpace => WithLp.toLp 2 fun i : Fin 3 => a i.succ)
      ((congrArg (h.carry A) (hW.map_eq k (hW.nonneg.trans_lt h1))).trans (h.carry_map hW hA k h1))
  have h4 := hQ A hA t y ((le_max_left _ _).trans_lt ht)
  have h5 := (S k).term.toFun_gaugeTransform
    ((W.toEnd k).isConnection_slice hA (hW.nonneg.trans_lt h1)) (hW.mem_gaugeGroup k) y
  -- a one-form with the same value
  obtain ⟨a, ha, ha'⟩ := W.isEndSystem.exists_isConnection_map_eq (Φ := W.toEnd)
    (a := fun l => (S l).term.toFun ((W.toEnd l).slice A (ε l * (ε k * t)))) fun l =>
      (S l).term.isConnection ((W.toEnd l).isConnection_slice hA (by
        show 0 < ε l * (ε l * (ε k * t))
        rw [← mul_assoc, W.sign_mul_self, one_mul]
        exact hW.nonneg.trans_lt h1))
  have h6 := ha' k t y ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt ht))
  rw [← mul_assoc, W.sign_mul_self, one_mul] at h6
  show Q' (h.carry A) ((W'.endAt k).map (t, y)) = liftForm ((S k).term.toFun _ y)
  rw [h3, h2, hQ' A hA]
  refine PiLp.ext fun i => ?_
  rw [formMap_one_apply]
  refine (congrArg (fun a : FormSpace => (U ((W.endAt k).map (t, y))).symm (a i))
    (h4.trans h6.symm)).trans ((h.symm_apply hW ha k h1 i).trans ?_)
  refine (congrArg (fun a : FormSpace => (u k y)⁻¹ * a i * u k y) h6).trans ?_
  refine Fin.cases ?_ (fun i => (h5 i).symm) i
  show (u k y)⁻¹ * 0 * u k y = 0
  simp

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- **Families on the ends correspond.** -/
theorem IsTurn.exists_family (h : F'.IsTurn F U b) (hW : W'.IsTurned W U u R) {C : Set M}
    (hCc : IsClosed C) (hC : ∀ x ∈ C, R < W.time x) {P : Family F Λ} (hP : P.IsWithin C)
    (hc : P.IsCylindrical W) : ∃ P' : Family F' Λ, P'.IsCylindrical W' ∧ P'.metric = P.metric ∧
      ∀ l A, F.IsConnection A → ∀ x, P'.term l (h.carry A) x =
        formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (P.term l A x) := by
  obtain ⟨Q, hQ, hQm, hQc⟩ := h.exists_perturbation hW hCc hC hP.fixedTerm
  choose q hq hqm hqc using fun m => h.exists_perturbation hW hCc hC (hP.localTerm m)
  have h1 (m : P.Index) : (q m).HasCompactDomain := by
    obtain ⟨L, hL, h1⟩ := P.hasCompactDomain m
    refine ⟨L, hL, fun f g hfg => ?_⟩
    rw [hqm, hqm, h1 _ (C.indicator g) fun y hy => indicator_eq_indicator Iff.rfl (hfg hy)]
  have h2 {p : Perturbation F} {p' : Perturbation F'} {r : ℝ}
      (hp : ∀ f, p'.majorant.toFun f = C.indicator (p.majorant.toFun (C.indicator f)))
      (hl : p.IsLocalOver fun x => max r (W.time x)) :
      p'.IsLocalOver fun x => max r (W'.time x) := fun f g x hfg => by
    rw [hp, hp]
    refine indicator_eq_indicator Iff.rfl (hl _ _ _ fun y hy => indicator_eq_indicator Iff.rfl ?_)
    exact hfg y (by rwa [hW.time_eq])
  refine ⟨{ P with
    fixedTerm := Q
    localTerm := q
    hasCompactDomain := h1
    support_subset := fun m => (hq m).trans_subset (P.support_subset m) },
    ⟨hc.isStraight, ?_, ?_⟩, rfl, fun l A hA x => ?_⟩
  · exact hc.isAdapted.imp' (max · (max R 1)) fun r hr k => isSliceTermAfter_carry h hW (hr k) hQc
  · exact hc.exists_isLocalOver.imp fun r hr => ⟨h2 hQm hr.1, fun m => h2 (hqm m) (hr.2 m)⟩
  · simp only [Family.term, hQc A hA, hqc _ A hA, map_add, map_sum, map_smul]

end FurtherProofs.Orbifold.QuaternionBundle
