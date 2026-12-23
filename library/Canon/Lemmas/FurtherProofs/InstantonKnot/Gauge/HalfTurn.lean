/-
Automorphisms of the quaternions near the axis of an involution.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.Frame

/-!
# Automorphisms near an axis

A smooth family of automorphisms of the quaternions off the axis of an involution, which does not
change under the involution, is the conjugation by a continuous family of unit quaternions.  The
involution keeps these or changes their signs.

## Main results

* `FurtherProofs.InstantonKnot.exists_isUnitPair_of_involution`: automorphisms of order two.
* `FurtherProofs.InstantonKnot.exists_conj_of_involution`: families near an axis.
-/

open scoped ContDiff Quaternion Topology
open Set

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Unit quaternions with the same conjugation are equal up to the sign. -/
theorem eq_or_eq_neg_of_forall_conj {p r : ℍ[ℝ]} (hp : ‖p‖ = 1) (hr : ‖r‖ = 1)
    (h : ∀ v, p * v * p⁻¹ = r * v * r⁻¹) : p = r ∨ p = -r := by
  have hp0 : p ≠ 0 := norm_ne_zero_iff.1 (by simp [hp])
  have hr0 : r ≠ 0 := norm_ne_zero_iff.1 (by simp [hr])
  have hd : PropertyP.IsUnitPair ![ofPair Complex.I 0, ofPair 0 1] :=
    ⟨fun k => by fin_cases k <;> ext <;> simp, by ext <;> simp⟩
  have h1 (v : ℍ[ℝ]) : r⁻¹ * p * v = v * (r⁻¹ * p) := by
    have h2 := congrArg (r⁻¹ * · * p) (h v)
    simpa [mul_assoc, hp0, hr0] using h2
  refine (hd.eq_one_or_of_commute (v := r⁻¹ * p) (by simp [hp, hr]) fun k => h1 _).imp
    (fun h => ?_) fun h => ?_
  · simpa using (inv_mul_eq_iff_eq_mul₀ hr0).1 h
  · simpa using (inv_mul_eq_iff_eq_mul₀ hr0).1 h

/-- Continuous conjugations which agree on a connected set are given by quaternions which are equal
up to one sign. -/
theorem exists_sign_of_forall_conj {V : Type*} [TopologicalSpace V] {S : Set V}
    (hS : IsPreconnected S) {u u' : V → ℍ[ℝ]} (hu : ContinuousOn u S) (hu' : ContinuousOn u' S)
    (h1 : ∀ z ∈ S, ‖u z‖ = 1 ∧ ‖u' z‖ = 1)
    (h : ∀ z ∈ S, ∀ q, u' z * q * (u' z)⁻¹ = u z * q * (u z)⁻¹) :
    ∃ ε : ℍ[ℝ], (ε = 1 ∨ ε = -1) ∧ ∀ z ∈ S, u' z = ε * u z := by
  have h0 {z} (hz : z ∈ S) : u z ≠ 0 := norm_ne_zero_iff.1 (by simp [h1 z hz])
  have h2 := hS.eq_one_or_eq_neg_one_of_sq_eq (f := fun z => u' z * (u z)⁻¹)
    (hu'.mul (hu.inv₀ fun z hz => h0 hz)) fun z hz => by
      rcases eq_or_eq_neg_of_forall_conj (h1 z hz).2 (h1 z hz).1 (h z hz) with h3 | h3 <;>
        simp [h3, h0 hz]
  exact h2.elim (fun h2 => ⟨1, .inl rfl, fun z hz => (mul_inv_eq_iff_eq_mul₀ (h0 hz)).1 (h2 hz)⟩)
    fun h2 => ⟨-1, .inr rfl, fun z hz => (mul_inv_eq_iff_eq_mul₀ (h0 hz)).1 (h2 hz)⟩

/-- **Automorphisms of order two** of the quaternions are conjugations by imaginary units. -/
theorem exists_isUnitPair_of_involution {C : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hC : ∀ p q, C (p * q) = C p * C q) (hCC : ∀ q, C (C q) = q) (h : ∃ q, C q ≠ q) :
    ∃ e : Fin 2 → ℍ[ℝ], PropertyP.IsUnitPair e ∧ ∀ q, C q = e 0 * q * (e 0)⁻¹ := by
  obtain ⟨g, -, hg⟩ := exists_conj_of_map_mul (P := ℝ) isOpen_univ convex_univ (τ := fun _ => C)
    (fun _ => hC) fun _ => contDiffOn_const
  obtain ⟨ha, hCa⟩ := hg 0 (mem_univ 0)
  set a := g 0
  have ha0 : a ≠ 0 := norm_ne_zero_iff.1 (by simp [ha])
  obtain ⟨q, hq⟩ := h
  have haa : a * a = -1 := by
    refine (eq_or_eq_neg_of_forall_conj (by simp [ha]) norm_one fun v => ?_).resolve_left
      fun h1 => hq ?_
    · have h1 := hCC v
      rw [hCa, hCa] at h1
      simpa [mul_assoc] using h1
    · rw [hCa]
      rcases mul_self_eq_one_iff.1 h1 with h2 | h2 <;> simp [h2]
  have hv : a * (C q - q) = -((C q - q) * a) := by
    have h1 : C (C q - q) = -(C q - q) := by rw [map_sub, hCC, neg_sub]
    rw [hCa (C q - q)] at h1
    rw [← neg_mul, ← h1, inv_mul_cancel_right₀ ha0]
  have hv0 : C q - q ≠ 0 := sub_ne_zero.2 hq
  set v := C q - q
  have hvre : v.re = 0 := by
    have h1 : a * v * a = v := by rw [hv, neg_mul, mul_assoc, haa, mul_neg, mul_one, neg_neg]
    have h2 : (a * v * a).re = (v * (a * a)).re := by
      simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
      ring
    rw [h1, haa, mul_neg, mul_one, Quaternion.re_neg] at h2
    linarith
  have hvv : v * v = -((‖v‖ * ‖v‖ : ℝ) : ℍ[ℝ]) := by
    have h1 := Quaternion.self_mul_star v
    rw [Quaternion.star_eq_neg.2 hvre, mul_neg, Quaternion.normSq_eq_norm_mul_self] at h1
    rw [← h1, neg_neg]
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv0
  refine ⟨![a, ‖v‖⁻¹ • v], ⟨fun k => ?_, ?_⟩, hCa⟩
  · fin_cases k
    · exact haa
    · show ‖v‖⁻¹ • v * ‖v‖⁻¹ • v = -1
      rw [smul_mul_smul_comm, hvv, smul_neg, ← Quaternion.coe_smul, smul_eq_mul, ← mul_inv,
        inv_mul_cancel₀ (mul_ne_zero hn hn), Quaternion.coe_one]
  · show a * ‖v‖⁻¹ • v = -(‖v‖⁻¹ • v * a)
    rw [mul_smul_comm, hv, smul_neg, smul_mul_assoc]

/-- **Automorphisms near an axis.**  The functions `f` vanish together on the axis of the involution
`τ` only, which changes their signs. -/
theorem exists_conj_of_involution {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {τ : V →L[ℝ] V} (hτ : ∀ z, τ (τ z) = z) {f : Fin 2 → V →L[ℝ] ℝ}
    (hf : ∀ i z, f i (τ z) = -f i z) {B : Set V} (hB : IsOpen B) (hc : Convex ℝ B)
    (hBτ : ∀ z ∈ B, τ z ∈ B) {N : V → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hN : ∀ z p q, N z (p * q) = N z p * N z q)
    (hs : ∀ i, ∀ z ∈ B, f i z ≠ 0 → ∀ q, ContDiffAt ℝ ∞ (fun z => N z q) z)
    (hNτ : ∀ i, ∀ z ∈ B, f i z ≠ 0 → ∀ q, N (τ z) q = N z q) :
    ∃ (u : V → ℍ[ℝ]) (ε : ℍ[ℝ]), (ε = 1 ∨ ε = -1) ∧ ∀ i, ∀ z ∈ B, f i z ≠ 0 →
      ContinuousAt u z ∧ ‖u z‖ = 1 ∧ (∀ q, N z q = u z * q * (u z)⁻¹) ∧ u (τ z) = ε * u z := by
  have hH (i : Fin 2) : IsOpen (B ∩ {z | 0 < f i z}) :=
    hB.inter (isOpen_lt continuous_const (f i).continuous)
  have hHc (i : Fin 2) : Convex ℝ (B ∩ {z | 0 < f i z}) :=
    hc.inter (convex_halfSpace_gt (f i).isLinear 0)
  choose g hg hg' using fun i => exists_conj_of_map_mul (hH i) (hHc i) hN fun p z hz =>
    (hs i z hz.1 hz.2.ne' p).contDiffWithinAt
  have hc0 : Convex ℝ (τ ⁻¹' (B ∩ {z | 0 < f 0 z})) := (hHc 0).linear_preimage τ.toLinearMap
  -- the signs between the half-spaces
  obtain ⟨δ, hδ, h1⟩ := exists_sign_of_forall_conj ((hHc 0).inter (hHc 1)).isPreconnected
    ((hg 1).continuousOn.mono inter_subset_right) ((hg 0).continuousOn.mono inter_subset_left)
    (fun z hz => ⟨(hg' 1 z hz.2).1, (hg' 0 z hz.1).1⟩) fun z hz q => by
      rw [← (hg' 1 z hz.2).2, ← (hg' 0 z hz.1).2]
  let w : Fin 2 → V → ℍ[ℝ] := ![g 0, fun z => δ * g 1 z]
  have hw (i : Fin 2) : ContinuousOn (w i) (B ∩ {z | 0 < f i z}) ∧ ∀ z ∈ B ∩ {z | 0 < f i z},
      ‖w i z‖ = 1 ∧ ∀ q, N z q = w i z * q * (w i z)⁻¹ := by
    fin_cases i
    · exact ⟨(hg 0).continuousOn, hg' 0⟩
    · refine ⟨continuousOn_const.mul (hg 1).continuousOn, fun z hz => ?_⟩
      have h2 := hg' 1 z hz
      show ‖δ * g 1 z‖ = 1 ∧ ∀ q, N z q = δ * g 1 z * q * (δ * g 1 z)⁻¹
      rcases hδ with rfl | rfl <;> simpa using h2
  obtain ⟨ε, hε, h2⟩ := exists_sign_of_forall_conj (u := g 0 ∘ τ) (u' := w 1)
    ((hHc 1).inter hc0).isPreconnected
    ((hg 0).continuousOn.comp τ.continuous.continuousOn inter_subset_right)
    ((hw 1).1.mono inter_subset_left)
    (fun z hz => ⟨(hg' 0 _ hz.2).1, ((hw 1).2 z hz.1).1⟩) fun z hz q => by
      rw [← ((hw 1).2 z hz.1).2, Function.comp_apply, ← (hg' 0 _ hz.2).2,
        hNτ 1 z hz.1.1 hz.1.2.ne']
  have hεε (q : ℍ[ℝ]) : ε * (ε * q) = q := by rcases hε with rfl | rfl <;> simp
  let u (z : V) : ℍ[ℝ] := if 0 < f 0 z then g 0 z else if f 0 z < 0 then ε * g 0 (τ z) else
    if 0 < f 1 z then w 1 z else ε * w 1 (τ z)
  have hpos (i : Fin 2) (z : V) (hz : z ∈ B) (hi : 0 < f i z) : u z = w i z := by
    fin_cases i
    · exact if_pos hi
    · rcases lt_trichotomy (f 0 z) 0 with h3 | h3 | h3
      · have h4 := h2 z ⟨⟨hz, hi⟩, hBτ z hz, by simpa [hf] using h3⟩
        simpa [u, h3, h3.not_gt] using h4.symm
      · have hi' : 0 < f 1 z := hi
        simp [u, h3, hi']
      · have h4 : g 0 z = w 1 z := h1 z ⟨⟨hz, h3⟩, hz, hi⟩
        simpa [u, h3] using h4
  have hneg (i : Fin 2) (z : V) (hz : z ∈ B) (hi : f i z < 0) : u z = ε * w i (τ z) := by
    fin_cases i
    · exact (if_neg hi.not_gt).trans (if_pos hi)
    · have hi' : 0 < f 1 (τ z) := by simpa [hf] using hi
      rcases lt_trichotomy (f 0 z) 0 with h3 | h3 | h3
      · have h4 : g 0 (τ z) = w 1 (τ z) :=
          h1 (τ z) ⟨⟨hBτ z hz, by simpa [hf] using h3⟩, hBτ z hz, hi'⟩
        simp [u, h3, h3.not_gt, h4]
      · have hi' : ¬0 < f 1 z := not_lt.2 hi.le
        simp [u, h3, hi']
      · have h4 := h2 (τ z) ⟨⟨hBτ z hz, hi'⟩, by simpa [hτ] using hz, by simpa [hτ] using h3⟩
        rw [Function.comp_apply, hτ] at h4
        simpa [u, h3, hεε] using congrArg (ε * ·) h4.symm
  refine ⟨u, ε, hε, fun i z hz hi => ?_⟩
  rcases lt_or_gt_of_ne hi with h3 | h3
  · have h4 : τ z ∈ B ∩ {z | 0 < f i z} := ⟨hBτ z hz, by simpa [hf] using h3⟩
    have h5 := (hw i).2 _ h4
    have h6 : u =ᶠ[𝓝 z] fun z => ε * w i (τ z) := by
      filter_upwards [hB.mem_nhds hz, (isOpen_lt (f i).continuous continuous_const).mem_nhds h3]
        with y hy hy' using hneg i y hy hy'
    refine ⟨ContinuousAt.congr ?_ h6.symm, ?_, fun q => ?_, ?_⟩
    · exact continuousAt_const.mul (((hw i).1.continuousAt ((hH i).mem_nhds h4)).comp
        τ.continuous.continuousAt)
    · rw [h6.self_of_nhds]
      rcases hε with rfl | rfl <;> simp [h5.1]
    · rw [h6.self_of_nhds, ← hNτ i z hz hi, h5.2]
      rcases hε with rfl | rfl <;> simp
    · rw [h6.self_of_nhds, hεε, hpos i _ h4.1 h4.2]
  · have h4 : z ∈ B ∩ {z | 0 < f i z} := ⟨hz, h3⟩
    have h5 := (hw i).2 _ h4
    have h6 : u =ᶠ[𝓝 z] w i := by
      filter_upwards [(hH i).mem_nhds h4] with y hy using hpos i y hy.1 hy.2
    refine ⟨((hw i).1.continuousAt ((hH i).mem_nhds h4)).congr h6.symm, ?_, fun q => ?_, ?_⟩
    · rw [h6.self_of_nhds, h5.1]
    · rw [h6.self_of_nhds, h5.2]
    · rw [h6.self_of_nhds, hneg i _ (hBτ z hz) (by simpa [hf] using h3), hτ]

end FurtherProofs.InstantonKnot
