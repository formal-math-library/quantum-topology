import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.BundleTangents
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.ClusterEnds
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.SphereCurves
import Canon.Lemmas.FurtherProofs.SeidelSmith.Volume.PolePhase

/-!
# The phases of the spheres at their poles while a third point joins the pair

## Main definitions

* `SeidelSmith.collisionMatrix`: the matrices of the spheres in the cubic chart.

## Main results

* `SeidelSmith.IsCollision.isBundleAt`: the tangent vectors at the poles.
* `SeidelSmith.IsCollision.eventually_phase`
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Filter Function Matrix Metric Module
open FurtherProofs.SeidelSmith Set SymplecticKhovanov Topology
open scoped ComplexOrder ContDiff Matrix.Norms.Frobenius

noncomputable section

namespace SeidelSmith

/-- A property that holds near the zeros over a compact set holds for all small vectors. -/
theorem exists_forall_of_eventually {X Y M : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup M] {K : Set X} (hK : IsCompact K) {G : X × M → Y} (hG : Continuous G)
    {p : Y → Prop} (h : ∀ x ∈ K, ∀ᶠ q in 𝓝 (G (x, 0)), p q) :
    ∃ δ > 0, ∀ x ∈ K, ∀ m, ‖m‖ < δ → p (G (x, m)) := by
  obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.1
    (hK.eventually_forall_of_forall_eventually (x₀ := (0 : M)) (P := fun m x => p (G (x, m)))
      fun x hx => ((hG.comp continuous_swap).tendsto (0, x)).eventually (h x hx))
  exact ⟨δ, hδ, fun x hx m hm => H (y := m) (by simpa using hm) x hx⟩

/-- The matrices at the poles. -/
theorem blockMatrix_pole {P N : Matrix (Fin 2) (Fin 2) ℂ} (hP : P * P = P) {σ : ℝ}
    (hN : N = σ • (1 - P - P)) (a e β γ : ℝ) :
    blockMatrix P N a e β γ = a • (1 - P) + e • P := by
  have h1 : P * N * (1 - P) = 0 := by
    rw [hN, Matrix.mul_smul, Matrix.mul_sub P (1 - P), mul_one_sub_self hP, hP, zero_sub,
      Matrix.smul_mul, Matrix.neg_mul, mul_one_sub_self hP, neg_zero, smul_zero]
  have h2 : (1 - P) * N * P = 0 := by
    rw [hN, Matrix.mul_smul, Matrix.mul_sub (1 - P), one_sub_mul_self hP, sub_zero, Matrix.smul_mul,
      one_sub_mul_one_sub hP, one_sub_mul_self hP, smul_zero]
  rw [blockMatrix, h1, h2, smul_zero, smul_zero, add_zero, add_zero]

variable {n : ℕ} {ε δ η : ℝ}

/-- The matrices of the spheres in the cubic chart. -/
def collisionMatrix (ε δ η s : ℝ) (P : Matrix (Fin 2) (Fin 2) ℂ) (v : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  blockMatrix P (splitPauli P v) (ε * collisionEntry ε η (s, splitEntry P v))
    (collisionCorner ε δ η (s, splitEntry P v)) (collisionBlock ε δ η (s, splitEntry P v))
    (ε * (collisionWeight δ (s, collisionEntry ε η (s, splitEntry P v)) *
      collisionBlock ε δ η (s, splitEntry P v)))

section Sphere

variable {V : Type} {P : ℝ × V → Matrix (Fin 2) (Fin 2) ℂ}

theorem mul_collisionSphere {s : ℝ} {Q : V} (hP : P (s, Q) * P (s, Q) = P (s, Q))
    (v : EuclideanSpace ℝ (Fin 3)) :
    (P (s, Q) + ε • (1 - P (s, Q))) * collisionSphere ε δ η P (s, (Q, v)) =
      collisionMatrix ε δ η s (P (s, Q)) v :=
  mul_blockMatrix hP ε

/-- Over the tangent vectors of the base there are tangent vectors of the bundle. -/
theorem exists_fderiv_mem_tangent_collisionSphere [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (hP : ContDiff ℝ ∞ P) (hδ : 0 < δ)
    (hη : 0 < η) {Ψ : V × Matrix (Fin 2) (Fin 2) ℂ → E} (hΨ : Differentiable ℂ Ψ) {B : Set V}
    {K : Set E} {s : ℝ} {v : EuclideanSpace ℝ (Fin 3)}
    (h : ∀ Q ∈ B, Ψ (Q, (P (s, Q) + ε • (1 - P (s, Q))) * collisionSphere ε δ η P (s, (Q, v))) ∈ K)
    {Q w : V} {m : Matrix (Fin 2) (Fin 2) ℂ}
    (hm : (P (s, Q) + ε • (1 - P (s, Q))) * collisionSphere ε δ η P (s, (Q, v)) = m)
    (hw : w ∈ tangent B Q) : ∃ w', fderiv ℂ Ψ (Q, m) (w, w') ∈ tangent K (Ψ (Q, m)) := by
  subst hm
  have h1 := (contDiff_entrySphere (contDiff_collisionWeight hδ) hP (contDiff_collisionEntry ε η)
    (contDiff_collisionCorner ε δ η) (contDiff_collisionBlock (ε := ε) hδ hη)).comp
      ((contDiff_prodMk_right s).comp (contDiff_id.prodMk (contDiff_const (c := v))))
  have h2 : ContDiff ℝ ∞ fun Q => P (s, Q) := hP.comp (contDiff_prodMk_right s)
  exact exists_fderiv_mem_tangent (M := fun Q => (P (s, Q) + ε • (1 - P (s, Q))) *
    collisionSphere ε δ η P (s, (Q, v))) (hΨ _)
      (((h2.add ((contDiff_const.sub h2).const_smul ε)).mul h1).differentiable (by simp) _) h hw

end Sphere

variable {c : ℝ → Fin (2 * n) → ℂ} {k₀ : Fin (2 * n)} {κ : ℝ → ℂ} (h : IsCollision ε δ c k₀ κ)
  (hn : 1 ≤ n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
include h hn hs

theorem IsCollision.collisionPoint_eq {z : Slice n × EuclideanSpace ℝ (Fin 3)}
    (hz : z.1 ∈ fibre n (c s)) : collisionPoint ε δ η c k₀ κ s z =
      cubicChart (place (c s)) (c s k₀) (rootWeight (c s) k₀)
        (z.1, collisionMatrix ε δ η s (movingProjection c k₀ κ (s, z.1)) z.2) := by
  obtain ⟨h1, h2⟩ := h.movingProjection_spec hn hs hz
  rw [← mul_collisionSphere (mul_self_of_trace_eq_one h1 h2), ← h.weight_eq s hs]
  rfl

/-- **The bundles of spheres at their poles.** -/
theorem IsCollision.isBundleAt (hη : 0 < η) {A : Set (Slice n)} (hA : A ⊆ fibre n (c s))
    {Q : Slice n} (hQ : Q ∈ A) {P : Matrix (Fin 2) (Fin 2) ℂ}
    (hP : movingProjection c k₀ κ (s, Q) = P) {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) {σ : ℝ}
    (hσ : splitPauli P v = σ • (1 - P - P)) {c' : Fin (2 * (n + 1)) → ℂ} (hc' : Injective c')
    (hS : collisionPoint ε δ η c k₀ κ s '' A ×ˢ sphere 0 1 ⊆ fibre (n + 1) c')
    (hd : finrank ℝ (tangent (collisionPoint ε δ η c k₀ κ s '' A ×ˢ sphere 0 1)
      (collisionPoint ε δ η c k₀ κ s (Q, v))) = 2 * (n + 1)) :
    IsBundleAt (cubicChart (place (c s)) (c s k₀) (rootWeight (c s) k₀)) A
      (collisionPoint ε δ η c k₀ κ s '' A ×ˢ sphere 0 1) {m | ∃ b, P * b * (1 - P) = b ∧
        m = b + (ε * collisionWeight δ (s, collisionEntry ε η (s, σ))) • blockAdjoint P b}
      (Q, collisionMatrix ε δ η s P v) := by
  obtain ⟨hP1, hP2⟩ := h.movingProjection_spec hn hs (hA hQ)
  rw [hP] at hP1 hP2
  have hδ0 : 0 < δ := by linarith [h.mem_Icc.1]
  have hε0 : ε ≠ 0 := by rcases h.sign with rfl | rfl <;> norm_num
  have h1 : ∀ v, cubicChart (place (c s)) (c s k₀) (rootWeight (c s) k₀)
      (Q, collisionMatrix ε δ η s P v) = collisionPoint ε δ η c k₀ κ s (Q, v) := fun v => by
    rw [h.collisionPoint_eq hn hs (z := (Q, v)) (hA hQ), hP]
  have h2 := (contDiff_cubicChart_apply (n := n) (place (c s)) (c s k₀)
    (rootWeight (c s) k₀)).differentiable (by simp)
  refine ⟨(h1 v).symm ▸ mem_image_of_mem _ ⟨hQ, mem_sphere_zero_iff_norm.2 hv⟩, ⟨c', hc', hS⟩,
    (h1 v).symm ▸ hd, fun w hw => ?_, ?_⟩
  · have h3 := contDiff_of_parameters (P := ℝ) (E := Slice n) contDiff_rootProjection
      ((contDiff_place h.contDiff).prodMk
        ((contDiff_pi.1 h.contDiff k₀).prodMk h.contDiff_weight))
    refine exists_fderiv_mem_tangent_collisionSphere (P := movingProjection c k₀ κ) (ε := ε)
      (s := s) (v := v) h3 hδ0 hη h2 (fun Q' hQ' => ?_) ?_ hw
    · refine ⟨(Q', v), ⟨hQ', mem_sphere_zero_iff_norm.2 hv⟩, ?_⟩
      rw [← h.weight_eq s hs]
      rfl
    · rw [mul_collisionSphere (by rw [hP]; exact mul_self_of_trace_eq_one hP1 hP2), hP]
  · rintro _ ⟨b, hb, rfl⟩
    have h3 : ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f → Differentiable ℝ fun t => f (s, t) := fun hf =>
      (hf.comp (contDiff_prodMk_right s)).differentiable (by simp)
    have h4 := contDiff_collisionBlock (ε := ε) hδ0 hη
    have h5 := (contDiff_collisionWeight hδ0).comp
      (contDiff_fst.prodMk (contDiff_collisionEntry ε η))
    have h6 : collisionBlock ε δ η (s, σ) ≠ 0 :=
      collisionBlock_ne_zero hδ0 hη hε0 (hs.2.trans_lt one_lt_two)
    obtain ⟨γ, hγ, hγ1, hγ2⟩ := exists_curve_blockMatrix hP1 hP2 hv hσ hb
      ((h3 (contDiff_collisionEntry ε η)).const_mul ε) (h3 (contDiff_collisionCorner ε δ η)) (h3 h4)
      ((h3 (h5.mul h4)).const_mul ε) h6
    have h7 := fderiv_mem_tangent_of_hasDerivAt (K := collisionPoint ε δ η c k₀ κ s ''
      A ×ˢ sphere 0 1) (Q := Q) (m := fun t => collisionMatrix ε δ η s P (γ t))
      (h2 _) hγ2 fun t => (h1 (γ t)).symm ▸
        mem_image_of_mem _ ⟨hQ, mem_sphere_zero_iff_norm.2 (hγ1 t)⟩
    simp only [hγ] at h7
    rwa [← mul_assoc, mul_div_cancel_right₀ _ h6] at h7

omit hs in
/-- **The phases at the poles.** -/
theorem IsCollision.eventually_phase {A : Set (Slice n)} {f : ℝ → Slice n → Slice n}
    (hf : IsExactPath (2 * n) (fun s => fibre n (c s)) A f) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ σ ∈ ({1, -1} : Set ℝ), ∀ s ∈ Icc (0 : ℝ) 1, ∀ Q ∈ A,
      ∀ {c' : Fin (2 * (n + 1)) → ℂ}, Injective c' → ∀ {S : Set (Slice (n + 1))},
      S = collisionPoint ε δ η c k₀ κ s '' (f s '' A) ×ˢ sphere 0 1 → S ⊆ fibre (n + 1) c' →
      ∀ {z : Slice (n + 1)}, z = collisionPoint ε δ η c k₀ κ s
        (f s Q, poleVector σ (movingProjection c k₀ κ (s, f s Q))) →
      finrank ℝ (tangent S z) = 2 * (n + 1) → ∀ {u : Circle},
      HasSquaredPhase (fibreVolume n (f s Q)) (tangent (f s '' A) (f s Q)) u →
      ∃ τ : ℝ, |τ| ≤ r ∧ HasSquaredPhase (fibreVolume (n + 1) z) (tangent S z)
        (productPhase n * u * Circle.exp (2 * Real.pi * τ)) := by
  have hP := contDiff_of_parameters (P := ℝ) (E := Slice n) contDiff_rootProjection
    ((contDiff_place h.contDiff).prodMk ((contDiff_pi.1 h.contDiff k₀).prodMk h.contDiff_weight))
  have hfc := hf.contDiff
  have hPf := hP.comp (contDiff_fst.prodMk hfc)
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ A) := isCompact_Icc.prod hf.isCompact
  obtain ⟨δ₁, hδ₁, H⟩ := exists_forall_of_eventually hK
    (G := fun x : (ℝ × Slice n) × Matrix (Fin 2) (Fin 2) ℂ => (c x.1.1, (f x.1.1 x.1.2, x.2)))
    ((h.contDiff.continuous.comp (continuous_fst.comp continuous_fst)).prodMk
      ((hfc.continuous.comp continuous_fst).prodMk continuous_snd))
    fun x hx => eventually_phase_cubicChart hn (h.injective x.1 hx.1) (h.ne_zero x.1 hx.1)
      (hf.mapsTo x.1 hx.1 hx.2) hr
  refine (eventually_all_finite (toFinite _)).2 fun σ hσ' => ?_
  obtain ⟨M, hM⟩ := exists_norm_blockMatrix_le hK hPf ((contDiff_poleVector σ).comp hPf)
  have h2 : Tendsto (fun η : ℝ => 4 * η * M) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [h2.eventually_lt_const hδ₁, Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)]
    with η h3 hη s hs Q hQ c' hc' S hS hS' z hz hd u hu
  subst hS hz
  have hQ' := hf.mapsTo s hs hQ
  obtain ⟨h5, h6⟩ := h.movingProjection_spec hn hs hQ'
  have hσ := splitPauli_poleVector h5 h6 σ
  have hv := norm_poleVector h5 h6 hσ'
  have hα := splitEntry_pole h5 h6 hσ
  have hB := h.isBundleAt hn hs hη.1 (hf.mapsTo s hs).image_subset (mem_image_of_mem _ hQ) rfl hv hσ
    hc' hS' hd
  have h7 {t : ℝ} (ht : t = 1 ∨ t = -1) : |t| ≤ 1 := by rcases ht with rfl | rfl <;> simp
  obtain ⟨h8, h9, h10⟩ := abs_collision_le h.sign h.mem_Icc.1 hη.1 hη.2 (x := (s, σ)) hs (h7 hσ')
    h.mem_Icc.2
  have h11 := abs_collisionEntry_le h.sign hη.1 (x := (s, σ)) hs (h7 hσ')
  have h12 : ∀ {a : ℝ}, |a| ≤ 4 * η → |ε * a| ≤ 4 * η := fun {a} ha => by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg a) (h7 h.sign)).trans ha
  have h13 : collisionMatrix ε δ η s (movingProjection c k₀ κ (s, f s Q))
      (poleVector σ (movingProjection c k₀ κ (s, f s Q))) =
      (ε * collisionEntry ε η (s, σ)) • (1 - movingProjection c k₀ κ (s, f s Q)) +
        collisionCorner ε δ η (s, σ) • movingProjection c k₀ κ (s, f s Q) := by
    rw [collisionMatrix, hα, blockMatrix_pole (mul_self_of_trace_eq_one h5 h6) hσ]
  have hm : ‖collisionMatrix ε δ η s (movingProjection c k₀ κ (s, f s Q))
      (poleVector σ (movingProjection c k₀ κ (s, f s Q)))‖ < δ₁ := by
    rw [collisionMatrix, hα]
    exact (hM (s, Q) ⟨hs, hQ⟩ (h12 (h11.trans (by linarith [hη.1]))) h8 h9 (h12 h10)).trans_lt h3
  have h14 : ε * collisionWeight δ (s, collisionEntry ε η (s, σ)) ≠ 0 :=
    mul_ne_zero (by rcases h.sign with rfl | rfl <;> norm_num)
      (collisionWeight_pos (by linarith [h.mem_Icc.1]) _).ne'
  exact H (s, Q) ⟨hs, hQ⟩ _ hm (h.injective s hs) (hf.mapsTo s hs).image_subset
    (mem_image_of_mem _ hQ) (h.apply_eq s) (h.movingProjection_eq hs _) h13 h14 hB hu
    (h.collisionPoint_eq hn hs (z := (f s Q, _)) hQ')

end SeidelSmith
