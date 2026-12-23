/-
Invariance of the signed count of gauge classes of solutions along a regular path of equations.
-/
import Canon.Lemmas.Analysis.OrientedZeroCount.LevelCurve
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.OrientedKernel
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.Orbits
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Signed counts of solutions along a regular path

The solutions of a path of equations form a space `S` with an isometric action of the gauge group.
Near a solution `z` the classes of solutions are given by the zeros of a map `Ψ` from `ℝ × E` to
`F` whose derivative is the linearised equation `L z`, completed by a gauge condition.  It is onto
with a kernel of dimension one.  So the classes of solutions form a curve, and its orientations are
the choices of a vector of the kernel of `L z` for each `z`.  The sign of a solution at an end of
the path is the direction of the time along the oriented curve.

## Main definitions and results

* `Invariance.pairing j k k'`: the inner product on `ℝ × E` given by that of a Hilbert space.
* `Invariance.IsZeroChart`: zeros near a solution as a chart for the classes.
* `Invariance.sum_sign_direction_eq`: the signed counts at the ends agree, if vectors `κ z` of the
  Hilbert space orient the curve.
* `Invariance.sum_sign_fst_eq`: the same for vectors of the kernels.
-/

open Set Filter Topology Module
open scoped NNReal ENNReal RealInnerProductSpace

namespace FurtherProofs.PropertyP.Invariance

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The pairing with `k`, by the inner product of the Hilbert space. -/
noncomputable def pairing (j : E →L[ℝ] H) (k : ℝ × E) : ℝ × H →L[ℝ] ℝ :=
  k.1 • .fst ℝ ℝ H + innerSL ℝ (j k.2) ∘L .snd ℝ ℝ H

@[simp]
theorem pairing_apply (j : E →L[ℝ] H) (k : ℝ × E) (w : ℝ × H) :
    pairing j k w = k.1 * w.1 + ⟪j k.2, w.2⟫ := by
  simp [pairing]

theorem tendsto_pairing_apply {α : Type*} {l : Filter α} (j : E →L[ℝ] H) {k : α → ℝ × E}
    {w : α → ℝ × H} {k₀ : ℝ × E} {w₀ : ℝ × H} (hk : Tendsto k l (𝓝 k₀)) (hw : Tendsto w l (𝓝 w₀)) :
    Tendsto (fun s => pairing j (k s) (w s)) l (𝓝 (pairing j k₀ w₀)) := by
  simp only [pairing_apply]
  exact (hk.fst_nhds.mul hw.fst_nhds).add
    (((j.continuous.tendsto k₀.2).comp hk.snd_nhds).inner hw.snd_nhds)

theorem pairing_self_pos {j : E →L[ℝ] H} (hj : Function.Injective j) {k : ℝ × E} (hk : k ≠ 0) :
    0 < pairing j k (k.1, j k.2) := by
  rw [pairing_apply]
  rcases eq_or_ne k.2 0 with h | h
  · have h1 : k.1 ≠ 0 := fun h1 => hk (Prod.ext h1 h)
    rw [h, map_zero, inner_zero_left, add_zero]
    exact mul_self_pos.2 h1
  · have h2 : j k.2 ≠ 0 := fun h2 => h (hj (by rw [h2, map_zero]))
    have := real_inner_self_pos.2 h2
    nlinarith [mul_self_nonneg k.1]

/-- The vector of length one in the direction of `k`. -/
noncomputable def unitVector (j : E →L[ℝ] H) (k : ℝ × E) : ℝ × E :=
  (√(pairing j k (k.1, j k.2)))⁻¹ • k

theorem pairing_unitVector {j : E →L[ℝ] H} (hj : Function.Injective j) {k : ℝ × E} (hk : k ≠ 0) :
    pairing j (unitVector j k) ((unitVector j k).1, j (unitVector j k).2) = 1 := by
  have hp := pairing_self_pos hj hk
  have h1 := Real.mul_self_sqrt hp.le
  rw [unitVector]
  set r := √(pairing j k (k.1, j k.2))
  have hr : 0 < r := Real.sqrt_pos.2 hp
  rw [pairing_apply] at h1 ⊢
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_smul, real_inner_smul_left,
    real_inner_smul_right]
  field_simp
  linarith

theorem unitVector_smul (j : E →L[ℝ] H) {c : ℝ} (hc : 0 < c) (k : ℝ × E) :
    unitVector j (c • k) = unitVector j k := by
  have h1 : pairing j (c • k) ((c • k).1, j (c • k).2) = c ^ 2 * pairing j k (k.1, j k.2) := by
    simp only [pairing_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_smul,
      real_inner_smul_left, real_inner_smul_right]
    ring
  rw [unitVector, h1, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, mul_inv, smul_smul,
    mul_right_comm, inv_mul_cancel₀ hc.ne', one_mul, unitVector]

theorem continuousAt_unitVector {j : E →L[ℝ] H} (hj : Function.Injective j) {k : ℝ × E}
    (hk : k ≠ 0) : ContinuousAt (unitVector j) k := by
  have h1 : ContinuousAt (fun k : ℝ × E => pairing j k (k.1, j k.2)) k :=
    tendsto_pairing_apply j tendsto_id
      ((continuous_fst.prodMk (j.continuous.comp continuous_snd)).tendsto k)
  exact (h1.sqrt.inv₀ (Real.sqrt_pos.2 (pairing_self_pos hj hk)).ne').smul continuousAt_id

/-- The vector of length one in the Hilbert space. -/
theorem unitVector_id (j : E →L[ℝ] H) (k : ℝ × E) :
    unitVector (.id ℝ H) (k.1, j k.2) = ((unitVector j k).1, j (unitVector j k).2) := by
  rw [unitVector, unitVector, Prod.smul_fst, Prod.smul_snd, map_smul, ← Prod.smul_mk]
  simp only [pairing_apply, ContinuousLinearMap.id_apply]

variable {G S : Type*} [Group G] [MulAction G S] [PseudoEMetricSpace S]

/-- **Zeros as a chart for the classes of solutions near `z`.**  The zeros `x` of the map `Ψ` in the
neighbourhood `U` of the origin give solutions `χ x`, one for each class near `z`.  The distance of
solutions is `σ`, and their difference is `D`. -/
structure IsZeroChart (G : Type*) [Group G] [MulAction G S] (σ : S → S → ℝ≥0∞) (j : E →L[ℝ] H)
    (D : S → S → ℝ × H) (z : S) (U : Set (ℝ × E)) (Ψ : ℝ × E → F) (χ : ℝ × E → S) : Prop where
  isOpen : IsOpen U
  zero_mem : 0 ∈ U
  contDiffOn : ContDiffOn ℝ 1 Ψ U
  map_zero : Ψ 0 = 0
  centre : χ 0 = z
  fst_eq : ∀ x ∈ U, Ψ x = 0 → (D z (χ x)).1 = x.1
  continuousOn : ContinuousOn χ {x ∈ U | Ψ x = 0}
  dist_le : ∃ C : ℝ≥0, ∀ x ∈ U, ∀ y ∈ U, Ψ x = 0 → Ψ y = 0 → σ (χ x) (χ y) ≤ C * edist x y
  hasFDerivWithinAt : ∃ m : ℝ × E → E →L[ℝ] H, Tendsto m (𝓝[{x | Ψ x = 0}] 0) (𝓝 j) ∧
    ∀ x ∈ U, Ψ x = 0 → HasFDerivWithinAt (fun y => D (χ x) (χ y))
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (m x)) {y | Ψ y = 0} x
  absorbing : ∀ N ∈ 𝓝 (0 : ℝ × E), ∀ᶠ y in 𝓝 z, ∃ x ∈ N, Ψ x = 0 ∧ ∃ g : G, g • χ x = y
  injective : ∀ x ∈ U, ∀ y ∈ U, Ψ x = 0 → Ψ y = 0 → (∃ g : G, g • χ x = χ y) → x = y

variable {σ : S → S → ℝ≥0∞} {j : E →L[ℝ] H} {D : S → S → ℝ × H} {z : S} {U : Set (ℝ × E)}
  {Ψ : ℝ × E → F} {χ : ℝ × E → S} {κ : S → ℝ × H} [CompleteSpace E] [CompleteSpace F]

/-- **The oriented arc of solutions through a regular solution.**  The vector `k` of the kernel
gives the vector `κ z` of the Hilbert space. -/
theorem IsZeroChart.exists_isOrientedArc (hj : Function.Injective j)
    (h : IsZeroChart G σ j D z U Ψ χ) (hreg : IsRegular (fderiv ℝ Ψ 0)) {k : ℝ × E}
    (hkz : fderiv ℝ Ψ 0 k = 0 ∧ k ≠ 0) (hκ : κ z = (k.1, j k.2))
    (hκχ : Tendsto (fun x => unitVector (.id ℝ H) (κ (χ x))) (𝓝[{x | Ψ x = 0}] 0)
      (𝓝 (unitVector (.id ℝ H) (κ z)))) :
    ∃ (γ : ℝ → S) (δ : ℝ), IsOrientedArc G σ
        (fun y w => pairing (.id ℝ H) (unitVector (.id ℝ H) (κ y)) (D y w)) γ δ z ∧
      ∃ c : ℝ, 0 < c ∧ HasDerivAt (fun u => (D z (γ u)).1) (c * (κ z).1) 0 := by
  set k₀ := unitVector j k with hk₀
  have hk1 : pairing j k₀ (k₀.1, j k₀.2) = 1 := pairing_unitVector hj hkz.2
  obtain ⟨c₀, hc₀, hc₀k⟩ : ∃ c : ℝ, 0 < c ∧ k₀ = c • k :=
    ⟨_, inv_pos.2 (Real.sqrt_pos.2 (pairing_self_pos hj hkz.2)), rfl⟩
  have hk0 : fderiv ℝ Ψ 0 k₀ = 0 ∧ k₀ ≠ 0 :=
    ⟨by rw [hc₀k, map_smul, hkz.1, smul_zero], hc₀k ▸ smul_ne_zero hc₀.ne' hkz.2⟩
  rw [hκ, unitVector_id, ← hk₀] at hκχ
  obtain ⟨m, hm, hmD⟩ := h.hasFDerivWithinAt
  set m₀ : ℝ × E →L[ℝ] ℝ × H := (ContinuousLinearMap.id ℝ ℝ).prodMap j
  have hm₀ : ∀ w, m₀ w = (w.1, j w.2) := fun _ => rfl
  obtain ⟨γ, c, δ, V, hδ, hV, h0V, hVU, hγ0, hγ, hc, hmem, hzero⟩ :=
    OrientedZeroCount.exists_levelCurve h.isOpen h.contDiffOn h.zero_mem h.map_zero hreg.1 hreg.2
      (Ω := fun _ => pairing j k₀ ∘L m₀) continuousAt_const (fun w hw hw0 h0 => by
        obtain ⟨c, rfl⟩ := hreg.exists_smul_eq hk0.1 hk0.2 hw
        rw [map_smul, ContinuousLinearMap.comp_apply, hm₀, hk1, smul_eq_mul, mul_one] at h0
        exact hw0 (by rw [h0, zero_smul]))
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have hγd : ∀ s ∈ Ioo (-δ) δ, HasDerivAt γ (deriv γ s) s := fun s hs =>
    ((hγ.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt one_ne_zero).hasDerivAt
  have hD : ∀ s ∈ Ioo (-δ) δ, HasDerivAt (fun u => D (χ (γ s)) (χ (γ u)))
      ((deriv γ s).1, m (γ s) (deriv γ s).2) s := fun s hs => by
    refine ((hmD _ (hVU (hmem s hs).1) (hmem s hs).2.1).comp_hasDerivWithinAt s
      (hγd s hs).hasDerivWithinAt (s := Ioo (-δ) δ) fun u hu => (hmem u hu).2.1).hasDerivAt
        (isOpen_Ioo.mem_nhds hs)
  -- near `z` the velocities are positive
  have hpos : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < pairing (.id ℝ H) (unitVector (.id ℝ H) (κ (χ (γ s))))
      ((deriv γ s).1, m (γ s) (deriv γ s).2) := by
    have hγt : Tendsto γ (𝓝 0) (𝓝[{x | Ψ x = 0}] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa [hγ0] using (hγd 0 h0).continuousAt.tendsto
      · filter_upwards [isOpen_Ioo.mem_nhds h0] with s hs using (hmem s hs).2.1
    have hder : ContinuousAt (deriv γ) 0 :=
      (hγ.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).continuousAt (isOpen_Ioo.mem_nhds h0)
    have h1 : Tendsto (fun s => m (γ s) (deriv γ s).2) (𝓝 0) (𝓝 (j (deriv γ 0).2)) :=
      (isBoundedBilinearMap_apply.continuous.tendsto (j, (deriv γ 0).2)).comp
        ((hm.comp hγt).prodMk_nhds hder.tendsto.snd_nhds)
    refine (tendsto_pairing_apply _ (hκχ.comp hγt)
      (hder.tendsto.fst_nhds.prodMk_nhds h1)).eventually (Ioi_mem_nhds ?_)
    have h2 := (hmem 0 h0).2.2.2.1
    rw [ContinuousLinearMap.comp_apply, hm₀, pairing_apply] at h2
    rwa [pairing_apply]
  obtain ⟨δ', hδ', hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hpos (isOpen_Ioo.mem_nhds h0))
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
  obtain ⟨C, hC⟩ := h.dist_le
  refine ⟨χ ∘ γ, δ', ⟨hδ', by rw [Function.comp_apply, hγ0, h.centre], ?_,
    fun s hs s' hs' hg => ?_, fun η hη => ?_, fun s hs => ?_, fun s hs => ?_⟩, ?_⟩
  · exact h.continuousOn.comp (fun s hs => (hγd s (hball hs).2).continuousAt.continuousWithinAt)
      fun s hs => ⟨hVU (hmem s (hball hs).2).1, (hmem s (hball hs).2).2.1⟩
  · have h1 := h.injective _ (hVU (hmem s (hball hs).2).1) _ (hVU (hmem s' (hball hs').2).1)
      (hmem s (hball hs).2).2.1 (hmem s' (hball hs').2).2.1 hg
    rw [← (hmem s (hball hs).2).2.2.1, ← (hmem s' (hball hs').2).2.2.1, h1]
  · have hc0 : c 0 = 0 := by simpa [hγ0] using (hmem 0 h0).2.2.1
    have hN : V ∩ c ⁻¹' Ioo (-η) η ∈ 𝓝 (0 : ℝ × E) := inter_mem (hV.mem_nhds h0V)
      ((hc.continuousOn.continuousAt (hV.mem_nhds h0V)).preimage_mem_nhds
        (by rw [hc0]; exact isOpen_Ioo.mem_nhds ⟨by linarith, hη⟩))
    filter_upwards [h.absorbing _ hN] with y ⟨x, hx, hx0, g, hg⟩
    exact ⟨c x, hx.2, g, by rw [Function.comp_apply, (hzero x hx.1 hx0).2, hg]⟩
  · obtain ⟨C', hC'0, hC'⟩ := (hγd s (hball hs).2).isBigO_sub.exists_nonneg
    refine ⟨C * C'.toNNReal, ?_⟩
    filter_upwards [hC'.bound, isOpen_Ioo.mem_nhds (hball hs).2] with u hu hus
    refine (hC _ (hVU (hmem u hus).1) _ (hVU (hmem s (hball hs).2).1) (hmem u hus).2.1
      (hmem s (hball hs).2).2.1).trans ?_
    rw [ENNReal.coe_mul, mul_assoc]
    gcongr
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
    refine (ENNReal.ofReal_le_ofReal hu).trans ?_
    rw [ENNReal.ofReal_mul hC'0]
    rfl
  · exact ⟨_, (hball hs).1, (pairing (.id ℝ H)
      (unitVector (.id ℝ H) (κ (χ (γ s))))).hasFDerivAt.comp_hasDerivAt s (hD s (hball hs).2)⟩
  · obtain ⟨-, -, -, h1, h2⟩ := hmem 0 h0
    rw [hγ0] at h2
    obtain ⟨c', hc'⟩ := hreg.exists_smul_eq hk0.1 hk0.2 h2
    rw [hc', map_smul, ContinuousLinearMap.comp_apply, hm₀, hk1, smul_eq_mul, mul_one] at h1
    refine ⟨c' * c₀, mul_pos h1 hc₀, ?_⟩
    have h3 : (deriv γ 0).1 = c' * c₀ * (κ z).1 := by
      rw [hc', hc₀k, smul_smul, hκ]
      rfl
    have h4 := (ContinuousLinearMap.fst ℝ ℝ H).hasFDerivAt.comp_hasDerivAt 0 (hD 0 h0)
    rw [hγ0, h.centre] at h4
    rw [← h3]
    exact h4

/-- **The signed counts of solutions at the ends of a regular path agree.**  Near each solution the
classes have a chart by zeros of a map, whose derivative is onto with a kernel of dimension one; the
vectors `κ z` are images of vectors of the kernels, depend continuously on `z` and are carried along
by the group, which acts by isometries; to first order the pairing with `κ z` is constant on orbits;
and the solutions over `[a, b]` are compact modulo the group.  The solutions over the ends are
regular, and are counted with the direction of the time along the oriented curves of solutions. -/
theorem sum_sign_direction_eq [IsIsometricSMul G S] (hκ : ∀ y, κ y ≠ 0)
    (hσ : ∀ (g : G) (y y' : S), σ (g • y) (g • y') = σ y y')
    (hchart : ∀ z, ∃ (j : E →L[ℝ] H) (U : Set (ℝ × E)) (Ψ : ℝ × E → F) (χ : ℝ × E → S) (k : ℝ × E),
      Function.Injective j ∧ IsZeroChart G σ j D z U Ψ χ ∧ IsRegular (fderiv ℝ Ψ 0) ∧
        fderiv ℝ Ψ 0 k = 0 ∧ κ z = (k.1, j k.2) ∧
        Tendsto (fun x => unitVector (.id ℝ H) (κ (χ x))) (𝓝[{x | Ψ x = 0}] 0)
          (𝓝 (unitVector (.id ℝ H) (κ z))))
    (hG : ∀ (g : G) (y : S), ∃ R : H →ₗᵢ[ℝ] H,
      (∃ c : ℝ, 0 < c ∧ κ (g • y) = c • ((κ y).1, R (κ y).2)) ∧
        ∀ y', D (g • y) (g • y') = ((D y y').1, R (D y y').2))
    (hfirst : ∀ z, ∀ c : ℝ≥0, 0 < c → ∀ᶠ p in 𝓝 (z, z), (∃ g : G, g • p.1 = p.2) →
      ENNReal.ofReal |⟪(κ z).2, (D z p.1).2 - (D z p.2).2⟫| ≤ c * (σ p.1 z + σ p.2 z))
    {τ : S → ℝ} (hτc : Continuous τ) (hτ : ∀ (g : G) (y : S), τ (g • y) = τ y)
    (hτD : ∀ z y, (D z y).1 = τ y - τ z) {a b : ℝ} (hab : a < b)
    (hcompact : ∀ y : ℕ → S, (∀ n, τ (y n) ∈ Icc a b) → ∃ (z : S) (φ : ℕ → ℕ) (g : ℕ → G),
      StrictMono φ ∧ Tendsto (fun n => g n • y (φ n)) atTop (𝓝 z))
    (hend : ∀ z, τ z = a ∨ τ z = b → (κ z).1 ≠ 0)
    {Ra Rb : Finset S} (hRa : ∀ r ∈ Ra, τ r = a) (hRb : ∀ r ∈ Rb, τ r = b)
    (hRa' : ∀ y, τ y = a → ∃! r, r ∈ Ra ∧ ∃ g : G, g • y = r)
    (hRb' : ∀ y, τ y = b → ∃! r, r ∈ Rb ∧ ∃ g : G, g • y = r) :
    ∑ r ∈ Ra, (SignType.sign (κ r).1 : ℤ) = ∑ r ∈ Rb, (SignType.sign (κ r).1 : ℤ) := by
  have hid : Function.Injective (ContinuousLinearMap.id ℝ H) := Function.injective_id
  refine sum_sign_eq
    (ω := fun y w => pairing (.id ℝ H) (unitVector (.id ℝ H) (κ y)) (D y w))
    (fun g y y' => ?_) hσ (fun z c hc => ?_) hτc hτ hab hcompact (fun z => ?_) hRa hRb hRa' hRb'
  · obtain ⟨R, ⟨c, hc, hck⟩, hD⟩ := hG g y
    have h1 : unitVector (.id ℝ H) ((κ y).1, R (κ y).2) =
        ((unitVector (.id ℝ H) (κ y)).1, R (unitVector (.id ℝ H) (κ y)).2) := by
      simp only [unitVector, pairing_apply, ContinuousLinearMap.id_apply, R.inner_map_map,
        Prod.smul_mk, Prod.smul_fst, Prod.smul_snd, map_smul]
    rw [hck, unitVector_smul _ hc, h1]
    simp only [hD, pairing_apply, ContinuousLinearMap.id_apply, R.inner_map_map]
  · set r := (√(pairing (.id ℝ H) (κ z) ((κ z).1, ContinuousLinearMap.id ℝ H (κ z).2)))⁻¹ with hr
    have hr0 : 0 < r := inv_pos.2 (Real.sqrt_pos.2 (pairing_self_pos hid (hκ z)))
    have hcr : 0 < c * r.toNNReal⁻¹ := by
      have := Real.toNNReal_pos.2 hr0
      positivity
    filter_upwards [hfirst z _ hcr] with p hp hg
    have h1 : τ p.1 = τ p.2 := by
      obtain ⟨g, hg⟩ := hg
      rw [← hg, hτ]
    have h2 : pairing (.id ℝ H) (unitVector (.id ℝ H) (κ z)) (D z p.1) -
        pairing (.id ℝ H) (unitVector (.id ℝ H) (κ z)) (D z p.2) =
          r * ⟪(κ z).2, (D z p.1).2 - (D z p.2).2⟫ := by
      rw [← map_sub, pairing_apply, Prod.fst_sub, hτD, hτD, h1, sub_self, mul_zero, zero_add,
        Prod.snd_sub, unitVector, Prod.smul_snd, map_smul, real_inner_smul_left]
      rfl
    rw [h2, abs_mul, abs_of_pos hr0, ENNReal.ofReal_mul hr0.le]
    refine (mul_le_mul' le_rfl (hp hg)).trans_eq ?_
    rw [← mul_assoc]
    congr 1
    have h3 : r.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hr0).ne'
    rw [ENNReal.ofReal, ← ENNReal.coe_mul, mul_left_comm, mul_inv_cancel₀ h3, mul_one]
  · obtain ⟨j, U, Ψ, χ, k, hj, hchart, hreg, hkz, hκz, hκχ⟩ := hchart z
    have hk0 : k ≠ 0 := fun h0 => hκ z (by
      rw [hκz, h0, Prod.snd_zero, map_zero]
      rfl)
    obtain ⟨γ, δ, hγ, c, hc, hder⟩ := hchart.exists_isOrientedArc hj hreg ⟨hkz, hk0⟩ hκz hκχ
    refine ⟨γ, δ, hγ, fun hz => ⟨?_, c * (κ z).1, ?_, ?_⟩⟩
    · rcases lt_or_gt_of_ne (hend z hz) with h3 | h3
      · simp [sign_neg h3]
      · simp [sign_pos h3]
    · refine (hder.add_const (τ z)).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
      simp [hτD]
    · rcases lt_or_gt_of_ne (hend z hz) with h3 | h3
      · simpa [sign_neg h3] using mul_neg_of_pos_of_neg hc h3
      · simpa [sign_pos h3] using mul_pos hc h3

/-- **The signed counts of solutions at the ends of a regular path agree**, if the vectors `k z`
orient the kernels continuously and are carried along by the group. -/
theorem sum_sign_fst_eq [IsIsometricSMul G S] {k : S → ℝ × E} (hj : Function.Injective j)
    (hk : ∀ y, k y ≠ 0) (hσ : ∀ (g : G) (y y' : S), σ (g • y) (g • y') = σ y y')
    (hchart : ∀ z, ∃ (U : Set (ℝ × E)) (Ψ : ℝ × E → F) (χ : ℝ × E → S),
      IsZeroChart G σ j D z U Ψ χ ∧ IsRegular (fderiv ℝ Ψ 0) ∧ fderiv ℝ Ψ 0 (k z) = 0 ∧
        Tendsto (fun x => unitVector j (k (χ x))) (𝓝[{x | Ψ x = 0}] 0) (𝓝 (unitVector j (k z))))
    (hG : ∀ (g : G) (y : S), ∃ (A : E →L[ℝ] E) (R : H →ₗᵢ[ℝ] H),
      (∃ c : ℝ, 0 < c ∧ k (g • y) = c • ((k y).1, A (k y).2)) ∧
        (∀ w, j (A w) = R (j w)) ∧ ∀ y', D (g • y) (g • y') = ((D y y').1, R (D y y').2))
    (hfirst : ∀ z, ∀ c : ℝ≥0, 0 < c → ∀ᶠ p in 𝓝 (z, z), (∃ g : G, g • p.1 = p.2) →
      ENNReal.ofReal |⟪j (k z).2, (D z p.1).2 - (D z p.2).2⟫| ≤ c * (σ p.1 z + σ p.2 z))
    {τ : S → ℝ} (hτc : Continuous τ) (hτ : ∀ (g : G) (y : S), τ (g • y) = τ y)
    (hτD : ∀ z y, (D z y).1 = τ y - τ z) {a b : ℝ} (hab : a < b)
    (hcompact : ∀ y : ℕ → S, (∀ n, τ (y n) ∈ Icc a b) → ∃ (z : S) (φ : ℕ → ℕ) (g : ℕ → G),
      StrictMono φ ∧ Tendsto (fun n => g n • y (φ n)) atTop (𝓝 z))
    (hend : ∀ z, τ z = a ∨ τ z = b → (k z).1 ≠ 0)
    {Ra Rb : Finset S} (hRa : ∀ r ∈ Ra, τ r = a) (hRb : ∀ r ∈ Rb, τ r = b)
    (hRa' : ∀ y, τ y = a → ∃! r, r ∈ Ra ∧ ∃ g : G, g • y = r)
    (hRb' : ∀ y, τ y = b → ∃! r, r ∈ Rb ∧ ∃ g : G, g • y = r) :
    ∑ r ∈ Ra, (SignType.sign (k r).1 : ℤ) = ∑ r ∈ Rb, (SignType.sign (k r).1 : ℤ) := by
  refine sum_sign_direction_eq (E := E) (F := F) (κ := fun y => ((k y).1, j (k y).2))
    (fun y h0 => ?_) hσ (fun z => ?_) (fun g y => ?_) hfirst hτc hτ hτD hab hcompact hend hRa hRb
    hRa' hRb'
  · obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 h0
    exact hk y (Prod.ext h1 (hj (h2.trans (map_zero j).symm)))
  · obtain ⟨U, Ψ, χ, h, hreg, hkz, hkχ⟩ := hchart z
    refine ⟨j, U, Ψ, χ, k z, hj, h, hreg, hkz, rfl, ?_⟩
    simp only [unitVector_id]
    exact hkχ.fst_nhds.prodMk_nhds ((j.continuous.tendsto _).comp hkχ.snd_nhds)
  · obtain ⟨A, R, ⟨c, hc, hck⟩, hjA, hD⟩ := hG g y
    refine ⟨R, ⟨c, hc, ?_⟩, hD⟩
    simp only [hck, Prod.smul_mk, map_smul, hjA]

end FurtherProofs.PropertyP.Invariance
