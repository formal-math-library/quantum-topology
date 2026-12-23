/-
Automorphisms between connections with limits do not depend on the time far out.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.GaugeCutoff
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.GaugeLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CarriedParts
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.UniformGroups
import Canon.Lemmas.FurtherProofs.Orbifold.TurnedEnds.Limits

/-!
# Automorphisms between connections with limits

Let an automorphism of a bundle over an orbifold with ends carry a connection with limits at the
ends to another one.  Then, up to a gauge transformation, it does not depend on the time far out.
There it carries the limits of the one connection to those of the other.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.isAsymptotic_carry_iff`: **the limits of
  connections which correspond** under a static automorphism.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_carry_mem_withLimits`: automorphisms carry
  **connections with limits** to such connections.
* `FurtherProofs.Orbifold.QuaternionBundle.AreSymmetric.exists_static`: static automorphisms
  between connections.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsAsymptotic.exists_static`: **static
  automorphisms between connections with limits**.
-/

open scoped Quaternion
open Set
open FurtherProofs.InstantonKnot (formMap_one_apply toForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {W : F.Ends N ε} {A A₁ : M → FormSpace}
  {B B₁ : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

section

variable {V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : M → FormSpace} (h : F.IsTurn F V b)
  {u : ∀ k, (N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {c : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  (hu : ∀ k, (N k).bundle.IsTurn (N k).bundle (u k) (c k)) {R : ℝ}
  (hV : ∀ k, ∀ p : ℝ × (N k).Slice, R < ε k * p.1 → V ((W.endAt k).map p) = u k p.2)
include hV

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- Connections which are static at a time correspond. -/
private theorem carry_map_eq_iff {k : κ} {t : ℝ} (ht : max R 0 < ε k * t) (y : (N k).Slice) :
    h.carry A ((W.endAt k).map (t, y)) = liftForm ((hu k).carry (B k) y) ↔
      A ((W.endAt k).map (t, y)) = liftForm (B k y) := by
  have h1 := h.carry_comp (x := (t, y)) (W.endAt k).isIdentification (hu k).cylinder
    (((W.endAt k).mem_source_map _).2 ((le_max_right _ _).trans_lt ht)) (by
      filter_upwards [(isOpen_lt continuous_const (continuous_const.mul continuous_fst)).mem_nhds
        ht] with p hp using hV k p ((le_max_left _ _).trans_lt hp)) A
  have h2 : liftForm ((hu k).carry (B k) y) =
      (hu k).cylinder.carry (fun p => liftForm (B k p.2)) (t, y) := PiLp.ext fun i => by
    rw [(hu k).cylinder.carry_apply, PiLp.add_apply, formMap_one_apply]
    refine Fin.cases ?_ (fun i => ?_) i
    · exact ((congrArg (· + (0 : ℍ[ℝ])) (map_zero (u k y).symm)).trans (add_zero 0)).symm
    · exact congrArg (· + c k y i) (formMap_one_apply (u k y).symm (B k y) i)
  rw [h1, h2, ← sub_eq_zero, ← norm_eq_zero, (hu k).cylinder.norm_carry_sub, norm_eq_zero,
    sub_eq_zero]
  rfl

/-- **The limits of connections which correspond** under a static automorphism. -/
theorem isAsymptotic_carry_iff :
    W.IsAsymptotic (h.carry A) (fun k => (hu k).carry (B k)) ↔ W.IsAsymptotic A B := by
  constructor
  · rintro ⟨A₁, c, h0, h1⟩
    obtain ⟨A₀, rfl⟩ := h.carry.surjective A₁
    obtain ⟨K', w, c', hK, hw⟩ := h1.exists_isJet
    obtain ⟨e, he, -⟩ := h.exists_jetEquiv
    obtain ⟨K, rfl⟩ := e.surjective K'
    have hw' (x : M) : h.variation x ((h.variation x).symm (w x)) = w x :=
      (h.variation x).apply_symm_apply _
    refine ⟨A₀, max c (max R 0), fun k t y ht => (carry_map_eq_iff h hu hV
      ((le_max_right _ _).trans_lt ht) y).1 (h0 k t y ((le_max_left _ _).trans_lt ht)),
        ⟨K, _, c', (he K fun x => (h.variation x).symm (w x)).1 (by simpa only [hw'] using hK),
          fun x hx => ?_⟩, fun hε => ?_⟩
    · have h2 := h.norm_carry_sub A (fun x => A₀ x + toForm ((h.variation x).symm (w x))) x
      rw [hw x hx, IsTurn.carry_apply, IsTurn.carry_apply, map_add, ← h.toForm_variation,
        hw', add_right_comm, sub_self, norm_zero] at h2
      exact sub_eq_zero.1 (norm_eq_zero.1 h2.symm)
    · obtain ⟨c, hc⟩ := h1.exists_norm_le hε
      exact ⟨c, fun x hx => (h.norm_carry_sub _ _ x).symm.trans_le (hc x hx)⟩
  · rintro ⟨A₀, c, h0, h1⟩
    obtain ⟨K, w, c', hK, hw⟩ := h1.exists_isJet
    obtain ⟨e, he, -⟩ := h.exists_jetEquiv
    refine ⟨h.carry A₀, max c (max R 0), fun k t y ht => (carry_map_eq_iff h hu hV
      ((le_max_right _ _).trans_lt ht) y).2 (h0 k t y ((le_max_left _ _).trans_lt ht)),
        ⟨e K, _, c', (he K w).2 hK, fun x hx => ?_⟩, fun hε => ?_⟩
    · rw [IsTurn.toForm_variation, IsTurn.carry_apply, IsTurn.carry_apply, hw x hx, map_add,
        add_right_comm]
    · obtain ⟨c, hc⟩ := h1.exists_norm_le hε
      exact ⟨c, fun x hx => (h.norm_carry_sub _ _ x).trans_le (hc x hx)⟩

end

variable {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}

/-- **Connections with limits** are carried to such connections. -/
theorem exists_carry_mem_withLimits (hG : ∀ k, (N k).IsUniformGroup (G k))
    {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : M → FormSpace} (hU : U ∈ W.symmetries G) (h : F.IsTurn F U b)
    {x : ∀ k, (N k).CriticalClass} (hA : A ∈ W.withLimits x) : ∃ y, h.carry A ∈ W.withLimits y := by
  obtain ⟨v, hv, V, hV, hUV⟩ :=
    exists_mem_staticSymmetries (fun k => (hG k).innerAutomorphisms_le) hU
  obtain ⟨b', h'⟩ := exists_isTurn hV
  have hu := sliceHom_mem hV
  choose c hc using fun k => (N k).bundle.exists_isTurn ((hG k).le_automorphisms (hu k))
  obtain ⟨A₀, R, h0, h1, h2⟩ := hA
  have h2 (k : κ) : ∃ B : {B // (N k).term.IsCritical B}, ∀ t y, R < ε k * t →
      A₀ ((W.endAt k).map (t, y)) = liftForm (B.1 y) := (h2 k).imp fun _ h => h.2
  choose B hB using h2
  have hcr (k : κ) : (N k).term.IsCritical ((hc k).carry (B k).1) := by
    refine ⟨(hc k).isConnection_carry.2 (B k).2.1, fun i y => ?_⟩
    have h4 : (N k).bundle.curvature ((hc k).carry (B k).1) (i + 1) (i + 2) y =
        (W.sliceHom k V y).symm ((N k).bundle.curvature (B k).1 (i + 1) (i + 2) y) := by
      refine ((hc k).isBundleMap.curvature_eq (x := y) (fun _ _ => one_mem _) trivial
        ((B k).2.1.1.isDiffAt y) (i + 1) (i + 2)).trans ?_
      simp [Matrix.one_apply]
    rw [h4, (hG k).keeps (hc k) (hu k) _ (B k).2.1, formMap_one_apply, ← map_add, (B k).2.2 i y,
      map_zero]
  have h5 := h.carry_gaugeTransform h' hv hUV h0
  have h6 : F.IsGaugeEquivalent (h'.carry A₀) (h.carry A₀) :=
    h5 ▸ h'.isGaugeEquivalent_carry.2 ⟨v, hv, rfl⟩
  have h7 (k : κ) (p : ℝ × (N k).Slice) (hp : 1 < ε k * p.1) :
      V ((W.endAt k).map p) = W.sliceHom k V p.2 :=
    hV.2 k p.1 (ε k) p.2 hp.le (W.sign_mul_self k).ge
  exact ⟨fun k => ⟦⟨_, hcr k⟩⟧, h'.carry A₀, max R (max 1 0), h'.isConnection_carry.2 h0,
    (h.inClass_carry.2 h1).trans ((InClass.of_isNear (.refl T _)).of_isGaugeEquivalent h6),
    fun k => ⟨⟨_, hcr k⟩, rfl, fun t y ht => (carry_map_eq_iff (B := fun k => (B k).1) h' hc h7
      ((le_max_right _ _).trans_lt ht) y).2 (hB k t y ((le_max_left _ _).trans_lt ht))⟩⟩

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- **Connections which automorphisms join** are joined by static ones, up to a gauge
transformation. -/
theorem _root_.FurtherProofs.Orbifold.QuaternionBundle.AreSymmetric.exists_static
    (hG : ∀ k, (N k).bundle.innerAutomorphisms ≤ G k)
    (h : F.AreSymmetric (W.symmetries G) A A₁) (hA : F.IsConnection A) :
    ∃ U ∈ W.staticSymmetries G, ∃ b, ∃ h : F.IsTurn F U b, F.IsGaugeEquivalent (h.carry A) A₁ := by
  obtain ⟨U, hU, b, hb, rfl⟩ := h
  obtain ⟨v, hv, V, hV, hUV⟩ := exists_mem_staticSymmetries hG hU
  obtain ⟨c, hc⟩ := exists_isTurn hV
  exact ⟨V, hV, c, hc, hb.carry_gaugeTransform hc hv hUV hA ▸
    hc.isGaugeEquivalent_carry.2 ⟨v, hv, rfl⟩⟩

/-- **Automorphisms between connections with limits** do not depend on the time far out, up to a
gauge transformation, and carry the limits of the one connection to those of the other. -/
theorem IsAsymptotic.exists_static (hG : ∀ k, (N k).IsUniformGroup (G k))
    [Finite κ] [∀ k, ConnectedSpace (N k).Slice] {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : M → FormSpace}
    (hU : U ∈ W.staticSymmetries G) (h : F.IsTurn F U b) (hA : F.IsConnection A)
    (hB : W.IsAsymptotic A B) (hB₁ : W.IsAsymptotic A₁ B₁)
    (hAA : F.IsGaugeEquivalent (h.carry A) A₁) (hC : ∀ k, ∃ C, (N k).bundle.HasGap (B k) C) :
    ∃ (V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (b' : M → FormSpace) (h' : F.IsTurn F V b')
      (u : ∀ k, (N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (c : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
      (hu : ∀ k, (N k).bundle.IsTurn (N k).bundle (u k) (c k)) (R : ℝ),
        (∀ k, ∀ p : ℝ × (N k).Slice, R < ε k * p.1 → V ((W.endAt k).map p) = u k p.2) ∧
          (∀ k, u k ∈ G k ∧ u k / W.sliceHom k U ∈ (N k).bundle.innerAutomorphisms) ∧
            F.IsGaugeEquivalent (h'.carry A) A₁ ∧ ∀ k, (hu k).carry (B k) = B₁ k := by
  have hs := sliceHom_mem hU
  choose c hc using fun k => (N k).bundle.exists_isTurn ((hG k).le_automorphisms (hs k))
  obtain ⟨A', rfl⟩ := h.carry.surjective A₁
  obtain ⟨v, hv, rfl⟩ := h.isGaugeEquivalent_carry.1 hAA
  have h0 := ne_zero_of_mem_gaugeGroup hv
  choose C' hC' using fun k => (hc k).carry.surjective (B₁ k)
  have hvA : W.IsAsymptotic (F.gaugeTransform v A) C' :=
    (isAsymptotic_carry_iff h hc fun k p => apply_eq_sliceHom hU).1 (by simpa only [hC'] using hB₁)
  choose g hg hgB hgv using fun k =>
    hB.exists_gaugeLimit (k := k) hA hv hvA (hC k).choose_spec
  choose r hr using fun k => hgv k (1 / 2) one_half_pos
  obtain ⟨d, hd⟩ := (finite_range r).bddAbove
  -- a gauge transformation which replaces `v` by its limits
  obtain ⟨q, hq⟩ : ∃ q : M → ℍ[ℝ], ∀ k, ∀ p ∈ (W.endAt k).map.source,
      q ((W.endAt k).map p) = g k p.2 * (v ((W.endAt k).map p))⁻¹ :=
    W.isEndSystem.exists_map_eq_apply _
  obtain ⟨D, -, hD⟩ := exists_gauge_eq_one F W.isEndSystem.isExhaustion
  obtain ⟨n, hn, hnq, -⟩ := hD 0 isConnection_zero q (max d 0 + 1) (1 / 2) one_half_pos.le le_rfl
    fun x hx' => by
      obtain ⟨k, p, hp, rfl⟩ : ∃ (k : κ) (p : ℝ × (N k).Slice),
        p ∈ (W.endAt k).map.source ∧ (W.endAt k).map p = x :=
          W.isEndSystem.exists_map_eq (by linarith [le_max_right d 0])
      have h1 : max d 0 + 1 ≤ ε k * p.1 := hx'.trans_eq (W.isEndSystem.apply_map k p hp)
      have h2 := hr k p.1 p.2 (by linarith [hd ⟨k, rfl⟩, le_max_left d 0])
      have h3 : ‖v ((W.endAt k).map p)‖ = 1 := hv.2 _
      have h4 : q ((W.endAt k).map p) - 1 =
          (g k p.2 - v ((W.endAt k).map p)) * (v ((W.endAt k).map p))⁻¹ := by
        rw [hq k p hp, sub_mul, mul_inv_cancel₀ (h0 _)]
      refine ⟨((W.endAt k).isIdentification.isSmoothAt_comp_iff hp).1 ?_, ?_, ?_⟩
      · have h5 := isSmoothAt_mul ((static_mem_gaugeGroup (hg k)).1.isSmoothAt p)
          (((W.endAt k).isIdentification.isSmoothAt_comp_iff hp).2
            ((inv_mem_gaugeGroup hv).1.isSmoothAt _))
        refine h5.congr_of_eventuallyEq ?_
        filter_upwards [(W.endAt k).map.open_source.mem_nhds hp] with p hp using hq k p hp
      · rw [hq k p hp, norm_mul, norm_inv, (hg k).2, h3, inv_one, one_mul]
      · rw [h4, norm_mul, norm_inv, h3, inv_one, mul_one, norm_sub_rev]
        exact h2
  have hnv := mul_mem hn hv
  obtain ⟨K, hK, hKn⟩ := F.exists_mem_innerAutomorphisms hnv
  choose Kg hKg hKg' using fun k => (N k).bundle.exists_mem_innerAutomorphisms (hg k)
  have huG (k : κ) : Kg k * W.sliceHom k U ∈ G k :=
    mul_mem ((hG k).innerAutomorphisms_le (hKg k)) (hs k)
  choose c' hc' using fun k => (N k).bundle.exists_isTurn ((hG k).le_automorphisms (huG k))
  obtain ⟨b', hb'⟩ := mul_mem (F.innerAutomorphisms_le hK) hU.1.1
  set R := max d 0 + 2
  have hR : 1 < R := by linarith [le_max_right d 0]
  have hV (k : κ) (p : ℝ × (N k).Slice) (hp : R < ε k * p.1) :
      (K * U) ((W.endAt k).map p) = (Kg k * W.sliceHom k U) p.2 :=
    LinearIsometryEquiv.ext fun q' => by
      have h1 : p ∈ (W.endAt k).map.source := ((W.endAt k).mem_source_map p).2
        (zero_lt_one.trans (hR.trans hp))
      have h2 : (n * v) ((W.endAt k).map p) = g k p.2 := by
        rw [Pi.mul_apply, hnq _ (by
          refine le_of_lt (lt_of_lt_of_eq ?_ (W.isEndSystem.apply_map k p h1).symm)
          exact (by ring : max d 0 + 1 + 1 = max d 0 + 2).trans_lt hp), hq k p h1,
          inv_mul_cancel_right₀ (h0 _)]
      show K _ (U _ q') = Kg k p.2 (W.sliceHom k U p.2 q')
      rw [hKn, hKg', h2, apply_eq_sliceHom hU (hR.trans hp)]
  have h' := W.isTurn hb' fun k y => ⟨_, fun t ht => hV k (t, y) ht⟩
  refine ⟨_, _, h', _, c', hc', R, hV, fun k => ⟨huG k, ?_⟩, ?_, fun k => ?_⟩
  · rw [mul_div_cancel_right]
    exact hKg k
  · rw [← h'.carry_gaugeTransform h hnv (fun x q => hKn x _) hA, h.isGaugeEquivalent_carry]
    exact .trans (.symm ⟨_, hnv, rfl⟩) ⟨v, hv, rfl⟩
  · rw [← (hc' k).carry_gaugeTransform (hc k) (hg k) (fun y q => hKg' k y _)
      (hB.isConnection hA k), hgB, hC']

end FurtherProofs.Orbifold.QuaternionBundle.Ends
