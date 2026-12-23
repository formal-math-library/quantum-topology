/-
Two frames of bundles over an orbifold near a point with a twisted fibre.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.HalfTurn
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Conjugation
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.TwistedFrame
import Canon.Lemmas.FurtherProofs.Orbifold.Zeros.LinearChart

/-!
# Two frames near a point with a twisted fibre

Let the local group at a point of a three-dimensional orbifold be of order two, and let bundles of
quaternion algebras have frames near the point in which the move is constant, not the identity.
Off the singular points these frames differ, after a constant conjugation, by conjugations by
continuous unit quaternions which do not change under the move.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsTwistedFrame.exists_conj`
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Set Manifold Filter Module

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]

/-- Linear functions which change their signs under a rotation of order two in dimension three. -/
private theorem exists_linearForms {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hV : finrank ℝ V = 3) {a : V →ₗ[ℝ] V} (ha : ∀ v, a (a v) = v)
    (hdet : a.det = 1) (h : ∃ v, a v ≠ v) : ∃ f : Fin 2 → V →L[ℝ] ℝ, (∀ i v, f i (a v) = -f i v) ∧
      ∀ v, a v ≠ v → ∃ i, f i v ≠ 0 := by
  set K := LinearMap.eqLocus a LinearMap.id
  have h1 : finrank ℝ (V ⧸ K) = 2 := by
    have h2 : finrank ℝ K + 2 ≤ finrank ℝ V := finrank_eqLocus_add_two_le ha hdet h
    have h3 := Submodule.finrank_quotient_add_finrank K
    obtain ⟨c, hc : finrank ℝ (V ⧸ K) = c + c⟩ := (neg_one_pow_eq_one_iff_even
      (by norm_num : (-1 : ℝ) ≠ 1)).1 ((det_eq_neg_one_pow ha).symm.trans hdet)
    omega
  let b := finBasisOfFinrankEq ℝ (V ⧸ K) h1
  refine ⟨fun i => LinearMap.toContinuousLinearMap ((b.coord i).comp K.mkQ), fun i v => ?_,
    fun v hv => ?_⟩
  · have h2 : K.mkQ (a v) = -K.mkQ v := by
      rw [eq_neg_iff_add_eq_zero, ← map_add]
      refine (Submodule.Quotient.mk_eq_zero K).2 (show a (a v + v) = a v + v from ?_)
      rw [map_add, ha, add_comm]
    simp [h2]
  · by_contra! h2
    exact hv ((Submodule.Quotient.mk_eq_zero K).1 (b.ext_elem fun i => by simpa using h2 i))

/-- Coordinates near the point in which the move is linear. -/
private theorem QuaternionBundle.IsTwistedFrame.exists_chart [I.Boundaryless]
    {T : MetricFrame I X 3} {F : QuaternionBundle T} {x : X} {m : Move I X}
    {P : Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {C : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : F.IsTwistedFrame x m P C)
    (hd : IsDoubleAt I (lift x : Cover I X)) (hX : IsSharp I X) {O : Set (Cover I X)}
    (hO : O ∈ 𝓝 (lift x)) :
    ∃ (φ : OpenPartialHomeomorph (Cover I X) (EuclideanSpace ℝ (Fin 3))) (ρ : ℝ)
      (a : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (f : Fin 2 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ), φ.source ⊆ O ∧ lift x ∈ φ.source ∧
        φ.target = Metric.ball 0 ρ ∧
        ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ.symm φ.target ∧
        (∀ z, a (a z) = z) ∧ (∀ i z, f i (a z) = -f i z) ∧
        (∀ u ∈ φ.source, move m u ∈ φ.source ∧ φ (move m u) = a (φ u)) ∧
        ∀ u ∈ φ.source, u ∈ regular ↔ ∃ i, f i (φ u) ≠ 0 := by
  have hm := h.lift_mem_source
  have hmm := h.move_move hd
  obtain ⟨L, a, hLa, hdet⟩ := T.exists_rotation hm h.move_lift
  obtain ⟨φ, ρ, hφO, hxφ, -, hφρ, -, hφ, hφa⟩ := exists_linearChart (σ := move m) (by
    filter_upwards [(move m).open_source.mem_nhds hm] with u hu using
      (contMDiffOn_move m).contMDiffAt ((move m).open_source.mem_nhds hu)) hmm h.move_lift L a hLa
    (inter_mem hO (h.move_ne.and (h.mem_regular_of_ne hd hX)))
  have haa (v) : a (a v) = v := by
    obtain ⟨v, rfl⟩ := L.surjective v
    exact (congrArg a (hLa v)).trans ((hLa _).trans (congrArg L (mfderiv_mfderiv_of_involution
      ((contMDiffOn_move m).contMDiffAt ((move m).open_source.mem_nhds hm)) hmm h.move_lift v)))
  have hreg {u} (hu : u ∈ φ.source) : u ∈ regular ↔ a (φ u) ≠ φ u := by
    rw [← (hφa u hu).2, (φ.injOn).ne_iff (hφa u hu).1 hu]
    exact ⟨(hφO hu).2.1, (hφO hu).2.2⟩
  obtain ⟨u, hur, hu⟩ := dense_regular.inter_nhds_nonempty (φ.open_source.mem_nhds hxφ)
  obtain ⟨f, hf, hf'⟩ := exists_linearForms finrank_euclideanSpace_fin haa hdet
    ⟨φ u, (hreg hu).1 hur⟩
  refine ⟨φ, ρ, a.toContinuousLinearMap, f, fun u hu => (hφO hu).1, hxφ, hφρ, hφ, haa, hf, hφa,
    fun u hu => (hreg hu).trans ⟨hf' _, fun ⟨i, hi⟩ h1 => hi ?_⟩⟩
  have h2 := hf i (φ u)
  rw [LinearIsometry.coe_toLinearMap, h1] at h2
  linarith

omit [FiniteDimensional ℝ E] in
/-- The inverses of a smooth family of isometries are smooth. -/
private theorem contMDiffAt_symm_apply {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    {M : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {k : N → ℍ[ℝ]} {y : N}
    (hM : ∀ q, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun w => M w q) y)
    (hk : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ k y) :
    ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun w => (M w).symm (k w)) y := by
  set b := stdOrthonormalBasis ℝ ℍ[ℝ]
  have h1 (w : N) : (M w).symm (k w) = ∑ a, ⟪M w (b a), k w⟫ • b a := by
    obtain ⟨v, hv⟩ := (M w).surjective (k w)
    rw [← hv, LinearIsometryEquiv.symm_apply_apply]
    conv_lhs => rw [← b.sum_repr v]
    simp [b.repr_apply_apply]
  simp only [h1]
  refine contMDiffAt_finsetSum fun a _ => ?_
  have h2 : ContMDiffAt I 𝓘(ℝ) ∞ (fun w => ⟪M w (b a), k w⟫) y :=
    (contDiff_inner.contMDiff.contMDiffAt (x := (M y (b a), k y))).comp y
      ((hM (b a)).prodMk_space hk)
  exact h2.smul contMDiffAt_const

/-- Automorphisms of the quaternions respect inverses. -/
private theorem map_conj_of_mul {U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : ∀ p q, U (p * q) = U p * U q)
    {p : ℍ[ℝ]} (hp : p ≠ 0) (q : ℍ[ℝ]) : U (p * q * p⁻¹) = U p * U q * (U p)⁻¹ := by
  have h1 : U p ≠ 0 := by simpa using hp
  rw [eq_mul_inv_iff_mul_eq₀ h1, ← h, ← h, inv_mul_cancel_right₀ hp]

/-- **Two frames near a singular point** in which a move is constant.  Off the singular points they
differ by conjugations by unit quaternions which do not change under the move, after a conjugation
which carries one of the constants to the other. -/
theorem QuaternionBundle.IsTwistedFrame.exists_conj [I.Boundaryless]
    {T : MetricFrame I X 3} {F : QuaternionBundle T} {x : X} {m : Move I X}
    {P : Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {C : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : F.IsTwistedFrame x m P C)
    (hd : IsDoubleAt I (lift x : Cover I X)) (hX : IsSharp I X)
    {M : Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {C' : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hM : ∀ y p q, M y (p * q) = M y p * M y q) (hC' : ∀ p q, C' (p * q) = C' p * C' q)
    (hC1 : ∃ q, C' q ≠ q)
    (hs : ∀ᶠ y in 𝓝 (lift x), y ∈ regular → ∀ q, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun w => P w q) y ∧
      ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun w => M w q) y ∧ M (move m y) q = C' (M y q)) :
    ∃ (c : ℍ[ℝ]) (g : Cover I X → ℍ[ℝ]), ‖c‖ = 1 ∧ ∀ᶠ y in 𝓝 (lift x), y ∈ regular →
      ContinuousAt g y ∧ ‖g y‖ = 1 ∧ g (move m y) = g y ∧
        ∀ q, c * P y q * c⁻¹ = M y (g y * q * (g y)⁻¹) := by
  have hC := h.map_mul_const
  have hCC' (q : ℍ[ℝ]) : C' (C' q) = q := by
    obtain ⟨y, hyr, hy, hy', hym, hyy⟩ := dense_regular.inter_nhds_nonempty (hs.and
      (((tendsto_move h.lift_mem_source h.move_lift).eventually hs).and
        (((move m).open_source.eventually_mem h.lift_mem_source).and (h.move_move hd))))
    obtain ⟨q, rfl⟩ := (M y).surjective q
    rw [← (hy hyr q).2.2, ← (hy' ((move_mem_regular_iff m hym).2 hyr) q).2.2, hyy]
  obtain ⟨d, hd1, hCd⟩ := InstantonKnot.exists_isUnitPair_of_involution hC (h.apply_apply hd)
    h.exists_ne
  obtain ⟨d', hd1', hCd'⟩ := InstantonKnot.exists_isUnitPair_of_involution hC' hCC' hC1
  obtain ⟨b, hb, hbd⟩ := hd1'.exists_conj_eq hd1
  have hb0 : b ≠ 0 := norm_ne_zero_iff.1 (by simp [hb])
  have hbC (q : ℍ[ℝ]) : C' (b * q * b⁻¹) = b * C q * b⁻¹ := by
    have h1 : d' 0 * b = b * d 0 := hbd 0
    have h2 : d' 0 = b * d 0 * b⁻¹ := (eq_mul_inv_iff_mul_eq₀ hb0).2 h1
    rw [hCd', hCd, h2]
    simp [mul_assoc, hb0]
  obtain ⟨φ, ρ, a, f, hφO, hxφ, hφρ, hφ, haa, hf, hφa, hreg⟩ := h.exists_chart hd hX
    (inter_mem hs h.apply_move)
  have hφz {z} (hz : z ∈ Metric.ball 0 ρ) : φ.symm z ∈ φ.source ∧ φ (φ.symm z) = z :=
    ⟨φ.map_target (hφρ ▸ hz), φ.right_inv (hφρ ▸ hz)⟩
  obtain ⟨K, hK⟩ := exists_forall_eq_mul_mul_inv hb
  let N (y : Cover I X) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := (P y).trans (K.trans (M y).symm)
  have hN (y : Cover I X) (q : ℍ[ℝ]) : M y (N y q) = b * P y q * b⁻¹ := by simp [N, hK]
  have hNmul (y : Cover I X) (p q : ℍ[ℝ]) : N y (p * q) = N y p * N y q := by
    refine (M y).injective ?_
    rw [hM, hN, hN, hN, h.map_mul]
    simp [mul_assoc, hb0]
  have hNs {y} (hy : y ∈ φ.source) (hyr : y ∈ regular) (q : ℍ[ℝ]) :
      ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun w => N w q) y :=
    contMDiffAt_symm_apply (fun q => ((hφO hy).1 hyr q).2.1)
      ((K.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffAt).comp y ((hφO hy).1 hyr q).1)
  have hNm {y} (hy : y ∈ φ.source) (hyr : y ∈ regular) (q : ℍ[ℝ]) : N (move m y) q = N y q := by
    refine (M (move m y)).injective ?_
    rw [hN, (hφO hy).2 hyr, ((hφO hy).1 hyr _).2.2, hN, hbC]
  -- the conjugations in the coordinates
  have hφs {z} (hz : z ∈ Metric.ball 0 ρ) : a z ∈ Metric.ball 0 ρ ∧
      φ.symm (a z) = move m (φ.symm z) := by
    obtain ⟨h1, h2⟩ := hφz hz
    have h3 := hφa _ h1
    rw [h2] at h3
    exact ⟨by rw [← h3.2, ← hφρ]; exact φ.map_source h3.1, by rw [← h3.2, φ.left_inv h3.1]⟩
  have hφr {i z} (hz : z ∈ Metric.ball 0 ρ) (hi : f i z ≠ 0) : φ.symm z ∈ regular :=
    (hreg _ (hφz hz).1).2 ⟨i, by rwa [(hφz hz).2]⟩
  obtain ⟨u, ε, hε, hu⟩ := InstantonKnot.exists_conj_of_involution (N := fun z => N (φ.symm z))
    (B := Metric.ball 0 ρ) haa hf Metric.isOpen_ball (convex_ball 0 ρ) (fun z hz => (hφs hz).1)
    (fun z => hNmul _) (fun i z hz hi q => ((hNs (hφz hz).1 (hφr hz hi) q).comp z
      (hφ.contMDiffAt (φ.open_target.mem_nhds (hφρ ▸ hz)))).contDiffAt) fun i z hz hi q => by
        simp only [(hφs hz).2]
        exact hNm (hφz hz).1 (hφr hz hi) q
  obtain ⟨v, hv, hCv⟩ : ∃ v : ℍ[ℝ], ‖v‖ = 1 ∧ C v = ε * v := by
    have hd0 : d 0 ≠ 0 := norm_ne_zero_iff.1 (by simp [hd1.norm_eq_one])
    rcases hε with rfl | rfl
    · exact ⟨1, norm_one, by simp [hCd, hd0]⟩
    · exact ⟨d 1, hd1.norm_eq_one 1, by simp [hCd, hd1.anticommute, hd0]⟩
  have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (by simp [hv])
  refine ⟨b * v, fun y => u (φ y) * (P y).symm v, by simp [hb, hv], ?_⟩
  filter_upwards [φ.open_source.mem_nhds hxφ] with y hy hyr
  obtain ⟨i, hi⟩ := (hreg y hy).1 hyr
  obtain ⟨h1, h2, h3, h4⟩ := hu i (φ y) (hφρ ▸ φ.map_source hy) hi
  have hβ : P y ((P y).symm v) = v := (P y).apply_symm_apply v
  have hβ0 : (P y).symm v ≠ 0 := by simpa using hv0
  refine ⟨(h1.comp (φ.continuousAt hy)).mul (contMDiffAt_symm_apply
    (fun q => ((hφO hy).1 hyr q).1) contMDiffAt_const).continuousAt, by simp [h2, hv], ?_,
    fun q => ?_⟩
  · have h5 : (P (move m y)).symm v = ε * (P y).symm v := by
      refine (P (move m y)).injective ?_
      rw [LinearIsometryEquiv.apply_symm_apply, (hφO hy).2 hyr]
      rcases hε with rfl | rfl <;> simp [hCv]
    simp only [(hφa y hy).2, h4, h5]
    rcases hε with rfl | rfl <;> simp
  · have h5 : u (φ y) * (P y).symm v * q * (u (φ y) * (P y).symm v)⁻¹ =
        N y ((P y).symm v * q * ((P y).symm v)⁻¹) := by
      have h6 := h3 ((P y).symm v * q * ((P y).symm v)⁻¹)
      rw [φ.left_inv hy] at h6
      rw [h6]
      simp [mul_assoc]
    rw [h5, hN, map_conj_of_mul (h.map_mul y) hβ0, hβ]
    simp [mul_assoc]

end FurtherProofs.Orbifold
