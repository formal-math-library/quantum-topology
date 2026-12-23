/-
Changes of a frame under the periods of a torus.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.Basic

/-!
# Odd tori in frames

The changes of a frame under the two periods of a torus are conjugations with unit quaternions which
commute or anticommute, everywhere or nowhere.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsFrameAlong.exists_conj_eq`: two frames differ by
  the conjugations with smooth unit quaternions.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsFrameAlong.isOddTorus`: it is enough that the
  quaternions anticommute at one point.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsOddTorus.mul_eq_neg`: then they anticommute in
  every frame.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsOddTorus.of_homotopy`: homotopies.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsOddTorus.comp_add_const`: translates.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsOddTorus.source_ne_univ`: no gauge is defined
  everywhere.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsOddTorus.of_isCovered`: isomorphic bundles.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}

namespace IsFrameAlong

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {φ : P → M}
  {V V' : P → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- Frames are pulled back. -/
theorem comp {P' : Type*} [NormedAddCommGroup P'] [NormedSpace ℝ P'] (hV : F.IsFrameAlong φ V)
    {g : P' → P} (hg : ContDiff ℝ ∞ g) : F.IsFrameAlong (fun z => φ (g z)) fun z => V (g z) where
  map_mul z := hV.map_mul (g z)
  contDiffAt {z} _ p hk := (hV.contDiffAt p hk).comp z hg.contDiffAt

/-- Translates of a frame along a periodic map. -/
theorem comp_add (hV : F.IsFrameAlong φ V) {e : P} (he : ∀ z, φ (z + e) = φ z) :
    F.IsFrameAlong φ fun z => V (z + e) := by
  simpa only [he] using hV.comp (g := fun z => z + e) (contDiff_id.add contDiff_const)

/-- **Two frames** differ by the conjugations with smooth unit quaternions. -/
theorem exists_conj_eq [FiniteDimensional ℝ P] (hV : F.IsFrameAlong φ V)
    (hV' : F.IsFrameAlong φ V') : ∃ g : P → ℍ[ℝ], ContDiff ℝ ∞ g ∧
      ∀ z, ‖g z‖ = 1 ∧ ∀ u, V' z u = V z (g z * u * (g z)⁻¹) := by
  obtain ⟨g, hg, hg1⟩ := exists_conj_of_map_mul isOpen_univ convex_univ
    (τ := fun z => (V' z).trans (V z).symm) (fun z p q => (V z).injective (by
      simp [hV.map_mul, hV'.map_mul]))
    fun p => (hV.contDiff_symm_apply fun z k hk => hV'.contDiffAt p hk).contDiffOn
  exact ⟨g, contDiffOn_univ.1 hg, fun z => ⟨(hg1 z (mem_univ z)).1, fun u => by
    rw [← (hg1 z (mem_univ z)).2, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply]⟩⟩

/-- Frames are carried to isomorphic bundles. -/
theorem of_isCovered {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold I' ∞ N] {T' : MetricFrame I' N n} {F' : QuaternionBundle T'}
    {j : OpenPartialHomeomorph M N} (hV : F.IsFrameAlong φ V) (hφ : ContMDiff 𝓘(ℝ, P) I ∞ φ)
    (hφj : ∀ z, φ z ∈ j.source) {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hU : ∀ x p q, U x (p * q) = U x p * U x q) (hc : F.IsCovered F'.toMetricBundle j U) :
    F'.IsFrameAlong (fun z => j (φ z)) fun z => (V z).trans (U (φ z)) where
  map_mul z u v := by simp [hV.map_mul, hU]
  contDiffAt {z k} u hk := by
    have hl := T.mem_source_index (φ z)
    have h1 := ((hc k _ (φ z) (hφj z) hk hl).comp z (hφ z)).contDiffAt.clm_apply
      (hV.contDiffAt u hl)
    refine h1.congr_of_eventuallyEq (.of_forall fun y => ?_)
    simp [MetricBundle.readMap]

end IsFrameAlong

/-- Quaternions with the same conjugations agree up to one sign. -/
private theorem eq_or_eq_neg_of_conj {P : Type*} [TopologicalSpace P] [PreconnectedSpace P]
    {a b : P → ℍ[ℝ]} (ha : Continuous a) (hb : Continuous b) (ha1 : ∀ z, ‖a z‖ = 1)
    (hb1 : ∀ z, ‖b z‖ = 1) (h : ∀ z u, a z * u * (a z)⁻¹ = b z * u * (b z)⁻¹) :
    (∀ z, a z = b z) ∨ ∀ z, a z = -b z := by
  have ha0 (z : P) : a z ≠ 0 := norm_ne_zero_iff.1 (by simp [ha1])
  have hb0 (z : P) : b z ≠ 0 := norm_ne_zero_iff.1 (by simp [hb1])
  let d : Fin 2 → ℍ[ℝ] := ![ofPair Complex.I 0, ofPair 0 1]
  have hd : PropertyP.IsUnitPair d :=
    ⟨fun i => by fin_cases i <;> ext <;> simp [d], by ext <;> simp [d]⟩
  have h1 (z : P) : (b z)⁻¹ * a z = 1 ∨ (b z)⁻¹ * a z = -1 :=
    hd.eq_one_or_of_commute (by rw [norm_mul, norm_inv, ha1, hb1, inv_one, one_mul]) fun k => by
      have h2 := (mul_inv_eq_iff_eq_mul₀ (ha0 z)).1 (h z (d k))
      rw [mul_assoc, h2, ← mul_assoc, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (hb0 z), one_mul,
        mul_assoc]
  refine (isPreconnected_univ.eq_one_or_eq_neg_one_of_sq_eq ((hb.inv₀ hb0).mul ha).continuousOn
    fun z _ => sq_eq_one_iff.2 (h1 z)).imp (fun h z => ?_) fun h z => ?_ <;>
  · rw [(inv_mul_eq_iff_eq_mul₀ (hb0 z)).1 (h (mem_univ z))]
    simp

private theorem neg_ne_self {a : ℍ[ℝ]} (ha : ‖a‖ = 1) : -a ≠ a := fun h => by
  have h1 : (2 : ℝ) • a = 0 := by rw [two_smul, neg_eq_iff_add_eq_zero.1 h]
  simpa [norm_smul, ha] using congrArg norm h1

/-- **The changes of a frame** under two translations commute everywhere or anticommute
everywhere. -/
theorem mul_eq_or_eq_neg {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {V : P → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {e e' : P} {p q : P → ℍ[ℝ]} (hp : Continuous p)
    (hp' : ∀ z, ‖p z‖ = 1 ∧ ∀ u, V (z + e) u = V z (p z * u * (p z)⁻¹)) (hq : Continuous q)
    (hq' : ∀ z, ‖q z‖ = 1 ∧ ∀ u, V (z + e') u = V z (q z * u * (q z)⁻¹)) :
    (∀ z, p z * q (z + e) = q z * p (z + e')) ∨ ∀ z, p z * q (z + e) = -(q z * p (z + e')) := by
  refine eq_or_eq_neg_of_conj (hp.mul (hq.comp (by fun_prop))) (hq.mul (hp.comp (by fun_prop)))
    (fun z => by simp [hp', hq']) (fun z => by simp [hp', hq']) fun z u => (V z).injective ?_
  have h1 := (hq' (z + e)).2 u
  have h2 := (hp' (z + e')).2 u
  rw [(hp' z).2] at h1
  rw [(hq' z).2, add_right_comm] at h2
  simpa only [mul_inv_rev, mul_assoc] using h1.symm.trans h2

/-- **Odd tori in a frame**: it is enough that the changes of the frame anticommute at one point. -/
theorem IsFrameAlong.isOddTorus {φ : ℝ × ℝ → M} {V : ℝ × ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hV : F.IsFrameAlong φ V) (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ φ)
    (hl : ∀ z, φ (z + (1, 0)) = φ z) (hr : ∀ z, φ (z + (0, 1)) = φ z) {p q : ℝ × ℝ → ℍ[ℝ]}
    (hp : Differentiable ℝ p)
    (hp' : ∀ z, ‖p z‖ = 1 ∧ ∀ u, V (z + (1, 0)) u = V z (p z * u * (p z)⁻¹))
    (hq : Differentiable ℝ q)
    (hq' : ∀ z, ‖q z‖ = 1 ∧ ∀ u, V (z + (0, 1)) u = V z (q z * u * (q z)⁻¹))
    (h : p 0 * q (1, 0) = -(q 0 * p (0, 1))) : F.IsOddTorus φ := by
  refine ⟨hφ, hl, hr, V, p, q, hV, ⟨hp, hp'⟩, ⟨hq, hq'⟩,
    (mul_eq_or_eq_neg hp.continuous hp' hq.continuous hq').resolve_left fun h1 => ?_⟩
  refine neg_ne_self (a := q 0 * p (0, 1)) (by simp [hp', hq']) (h.symm.trans ?_)
  simpa using h1 0

namespace IsOddTorus

variable {φ : ℝ × ℝ → M}

/-- **Odd tori in any frame**: the changes anticommute. -/
theorem mul_eq_neg (h : F.IsOddTorus φ) {V : ℝ × ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hV : F.IsFrameAlong φ V)
    {p q : ℝ × ℝ → ℍ[ℝ]} (hp : Continuous p)
    (hp' : ∀ z, ‖p z‖ = 1 ∧ ∀ u, V (z + (1, 0)) u = V z (p z * u * (p z)⁻¹)) (hq : Continuous q)
    (hq' : ∀ z, ‖q z‖ = 1 ∧ ∀ u, V (z + (0, 1)) u = V z (q z * u * (q z)⁻¹)) (z : ℝ × ℝ) :
    p z * q (z + (1, 0)) = -(q z * p (z + (0, 1))) := by
  obtain ⟨V', p', q', hV', ⟨hp₁, hp₁'⟩, ⟨hq₁, hq₁'⟩, hpq⟩ := h.exists_frame
  obtain ⟨g, hg, hg'⟩ := hV.exists_conj_eq hV'
  have hg0 (z : ℝ × ℝ) : g z ≠ 0 := norm_ne_zero_iff.1 (by simp [hg'])
  have key {e : ℝ × ℝ} {r r' : ℝ × ℝ → ℍ[ℝ]} (hr : Continuous r)
      (hr' : ∀ z, ‖r z‖ = 1 ∧ ∀ u, V (z + e) u = V z (r z * u * (r z)⁻¹)) (hs : Continuous r')
      (hs' : ∀ z, ‖r' z‖ = 1 ∧ ∀ u, V' (z + e) u = V' z (r' z * u * (r' z)⁻¹)) :
      ∃ ε : ℝ, ∀ z, r z * g (z + e) = ε • (g z * r' z) := by
    have h1 := eq_or_eq_neg_of_conj (a := fun z => r z * g (z + e)) (b := fun z => g z * r' z)
      (hr.mul (hg.continuous.comp (by fun_prop))) (hg.continuous.mul hs)
      (fun z => by simp [hr', hg']) (fun z => by simp [hs', hg']) fun z u => (V z).injective ?_
    · exact h1.elim (fun h => ⟨1, fun z => by rw [h, one_smul]⟩)
        fun h => ⟨-1, fun z => by rw [h, neg_one_smul]⟩
    · have h2 := (hs' z).2 u
      rw [(hg' (z + e)).2, (hg' z).2, (hr' z).2] at h2
      simpa only [mul_inv_rev, mul_assoc] using h2
  obtain ⟨ε, hε⟩ := key hp hp' hp₁.continuous hp₁'
  obtain ⟨δ, hδ⟩ := key hq hq' hq₁.continuous hq₁'
  refine mul_right_cancel₀ (hg0 (z + (1, 0) + (0, 1))) ?_
  rw [mul_assoc, hδ, mul_smul_comm, ← mul_assoc, hε, smul_mul_assoc, mul_assoc, hpq, neg_mul,
    mul_assoc, add_right_comm, hε, mul_smul_comm, ← mul_assoc, hδ, smul_mul_assoc, smul_comm,
    mul_neg, smul_neg, smul_neg, mul_assoc]

/-- **Oddness is kept by homotopies.** -/
theorem of_homotopy {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {Φ : W × (ℝ × ℝ) → M} {V : W × (ℝ × ℝ) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hV : F.IsFrameAlong Φ V)
    (hΦ : ContMDiff 𝓘(ℝ, W × (ℝ × ℝ)) I ∞ Φ) (hl : ∀ w z, Φ (w, z + (1, 0)) = Φ (w, z))
    (hr : ∀ w z, Φ (w, z + (0, 1)) = Φ (w, z)) {w₀ : W} (h : F.IsOddTorus fun z => Φ (w₀, z))
    (w : W) : F.IsOddTorus fun z => Φ (w, z) := by
  have hi (w : W) : ContDiff ℝ ∞ fun z : ℝ × ℝ => (w, z) := contDiff_const.prodMk contDiff_id
  have ha (w : W) (z e : ℝ × ℝ) : (w, z) + (0, e) = (w, z + e) := by simp
  obtain ⟨p, hp, hp'⟩ := hV.exists_conj_eq (hV.comp_add (e := (0, (1, 0))) fun z =>
    (congrArg Φ (ha z.1 z.2 _)).trans (hl _ _))
  obtain ⟨q, hq, hq'⟩ := hV.exists_conj_eq (hV.comp_add (e := (0, (0, 1))) fun z =>
    (congrArg Φ (ha z.1 z.2 _)).trans (hr _ _))
  have hp₁ (w : W) (z : ℝ × ℝ) : ‖p (w, z)‖ = 1 ∧ ∀ u,
      V (w, z + (1, 0)) u = V (w, z) (p (w, z) * u * (p (w, z))⁻¹) := ha w z _ ▸ hp' (w, z)
  have hq₁ (w : W) (z : ℝ × ℝ) : ‖q (w, z)‖ = 1 ∧ ∀ u,
      V (w, z + (0, 1)) u = V (w, z) (q (w, z) * u * (q (w, z))⁻¹) := ha w z _ ▸ hq' (w, z)
  have h1 := h.mul_eq_neg (hV.comp (hi w₀)) (hp.comp (hi w₀)).continuous (hp₁ w₀)
    (hq.comp (hi w₀)).continuous (hq₁ w₀) 0
  have h2 := (mul_eq_or_eq_neg hp.continuous hp' hq.continuous hq').resolve_left fun h2 => by
    refine neg_ne_self (a := q (w₀, 0) * p (w₀, 0 + (0, 1))) (by simp [hp', hq'])
      (h1.symm.trans ?_)
    simpa only [ha, Function.comp_apply] using h2 (w₀, 0)
  exact ⟨hΦ.comp (hi w).contMDiff, hl w, hr w, fun z => V (w, z), fun z => p (w, z),
    fun z => q (w, z), hV.comp (hi w), ⟨(hp.comp (hi w)).differentiable (by simp), hp₁ w⟩,
    ⟨(hq.comp (hi w)).differentiable (by simp), hq₁ w⟩, fun z => by
      simpa only [ha] using h2 (w, z)⟩

/-- Translates of an odd torus. -/
theorem comp_add_const (h : F.IsOddTorus φ) (c : ℝ × ℝ) : F.IsOddTorus fun z => φ (z + c) := by
  obtain ⟨V, p, q, hV, ⟨hp, hp'⟩, ⟨hq, hq'⟩, hpq⟩ := h.exists_frame
  have hc : ContDiff ℝ ∞ fun z : ℝ × ℝ => z + c := contDiff_id.add contDiff_const
  have hc' := hc.differentiable (by simp)
  refine ⟨h.contMDiff.comp hc.contMDiff, fun z => ?_, fun z => ?_, _, fun z => p (z + c),
    fun z => q (z + c), hV.comp hc, ⟨hp.comp hc', fun z => ?_⟩, ⟨hq.comp hc', fun z => ?_⟩,
    fun z => ?_⟩
  · rw [add_right_comm, h.apply_add_left]
  · rw [add_right_comm, h.apply_add_right]
  · rw [add_right_comm]
    exact hp' (z + c)
  · rw [add_right_comm]
    exact hq' (z + c)
  · simpa only [add_right_comm z] using hpq (z + c)

/-- **No gauge is defined on the whole manifold** if the bundle is odd over some torus. -/
theorem source_ne_univ (h : F.IsOddTorus φ) (k : T.Index) : T.source k ≠ univ := fun hk => by
  have hs (z : ℝ × ℝ) : φ z ∈ T.source k := hk ▸ mem_univ _
  have h1 := h.mul_eq_neg (V := fun z => (F.turn k (φ z)).symm) (p := 1) (q := 1)
    ⟨fun z p q => (F.turn k (φ z)).injective (by simp [F.turn_mul]), fun {z l} p hl => ?_⟩
    continuous_one (fun z => by simp [h.apply_add_left]) continuous_one
    (fun z => by simp [h.apply_add_right]) 0
  · exact neg_ne_self (a := 1) (by simp) (by simpa using h1.symm)
  · exact ((F.contMDiffOn_turn l k p).contMDiffAt (((T.isOpen_source l).inter
      (T.isOpen_source k)).mem_nhds ⟨hl, hs z⟩) |>.comp z (h.contMDiff z)).contDiffAt

/-- **Isomorphic bundles** are odd over the same tori. -/
theorem of_isCovered {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold I' ∞ N] {T' : MetricFrame I' N n} {F' : QuaternionBundle T'}
    {j : OpenPartialHomeomorph M N} (h : F.IsOddTorus φ) (hφ : ∀ z, φ z ∈ j.source)
    (hj : ContMDiffOn I I' ∞ j j.source) {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hU : ∀ x p q, U x (p * q) = U x p * U x q) (hc : F.IsCovered F'.toMetricBundle j U) :
    F'.IsOddTorus fun z => j (φ z) := by
  obtain ⟨V, p, q, hV, ⟨hp, hp'⟩, ⟨hq, hq'⟩, hpq⟩ := h.exists_frame
  have hφj (z : ℝ × ℝ) := hj.contMDiffAt (j.open_source.mem_nhds (hφ z))
  refine ⟨fun z => (hφj z).comp z (h.contMDiff z), fun z => by rw [h.apply_add_left],
    fun z => by rw [h.apply_add_right], fun z => (V z).trans (U (φ z)), p, q,
    hV.of_isCovered h.contMDiff hφ hU hc, ⟨hp, fun z => ⟨(hp' z).1, fun u => ?_⟩⟩,
    ⟨hq, fun z => ⟨(hq' z).1, fun u => ?_⟩⟩, hpq⟩
  · simp [(hp' z).2, h.apply_add_left]
  · simp [(hq' z).2, h.apply_add_right]

end IsOddTorus

end FurtherProofs.InstantonKnot.QuaternionBundle
