import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.Composition
import Canon.Lemmas.Jordan.Arc
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.CoreCharts
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Ends
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.MirrorSphere
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.PathLinks
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.SphereStage
import Canon.Lemmas.FurtherProofs.SeidelSmith.Volume.Bundle

/-!
# Links of bundles of spheres over moving points

Two close points `-η u`, `η u` turn and the other ones move.  The bundles of small spheres over a
path of exact Lagrangian submanifolds of the smaller slice are linked, and the grading changes with
the angle of `u`.

## Main definitions

* `SeidelSmith.pairVector`: the moving vector `u`.
* `SeidelSmith.bundlePoint`: the points of the bundles.

## Main results

* `SeidelSmith.IsGradedPotentialPath.abs_sub_le_of_image`: comparison of gradings in coordinates.
* `SeidelSmith.eventually_linkedAlong_pairVector`
* `SeidelSmith.eventually_linkedAlong_insertPair`: the pair rests.
-/

open Set Function EmbeddedKahler SymplecticKhovanov FurtherProofs.SeidelSmith Filter Topology
open FurtherTheory.SymplecticKhovanov Matrix Metric Polynomial
open scoped ComplexOrder ContDiff Matrix.Norms.Frobenius

noncomputable section

namespace SeidelSmith

variable {n : ℕ}

/-- **Comparison of gradings** in coordinates. -/
theorem IsGradedPotentialPath.abs_sub_le_of_image {E Z : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [TopologicalSpace Z] {d : ℕ} {ν : E → E [⋀^Fin d]→ₗ[ℂ] ℂ}
    {F : ℝ → Set E} {Φ : ℝ → E → ℝ} {f : ℝ → E → E} {θ : E → ℝ → ℝ} {T : Set Z} {φ : Z → E}
    (h : IsGradedPotentialPath ν F Φ (φ '' T) f θ) (hT : IsCompact T) (hφ : ContinuousOn φ T)
    (hi : InjOn φ T) {g : Z → ℝ → ℝ} (hg : ContinuousOn (uncurry g) (T ×ˢ Icc 0 1)) {ε : ℝ}
    (hε : ε < 1 / 2) (h0 : ∀ z ∈ T, g z 0 = θ (φ z) 0)
    (hph : ∀ z ∈ T, ∀ r ∈ Icc (0 : ℝ) 1, ∃ t : ℝ, |t| ≤ ε ∧
      HasSquaredPhase (ν (f r (φ z))) (tangent (f r '' (φ '' T)) (f r (φ z)))
        (Circle.exp (2 * Real.pi * (g z r + t)))) :
    ∀ z ∈ T, ∀ r ∈ Icc (0 : ℝ) 1, |θ (φ z) r - g z r| ≤ ε := by
  intro z hz r hr
  have : Nonempty Z := ⟨z⟩
  have hl := hi.leftInvOn_invFunOn
  have hc : ContinuousOn (uncurry fun y r => g (invFunOn φ T y) r) ((φ '' T) ×ˢ Icc 0 1) := by
    refine hg.comp (f := fun q : E × ℝ => (invFunOn φ T q.1, q.2))
      (((Jordan.continuousOn_invFunOn hT hφ hi).comp continuousOn_fst fun q hq => hq.1).prodMk
        continuousOn_snd) ?_
    rintro ⟨_, s⟩ ⟨⟨z, hz, rfl⟩, hs⟩
    exact ⟨by simpa only [hl hz] using hz, hs⟩
  have h1 := h.abs_sub_le hc hε (by
    rintro _ ⟨z, hz, rfl⟩
    rw [hl hz, h0 z hz]) (by
    rintro _ ⟨z, hz, rfl⟩ s hs
    rw [hl hz]
    exact hph z hz s hs) (φ z) (mem_image_of_mem φ hz) r hr
  rwa [hl hz] at h1

/-! ### The spheres -/

/-- The matrices of the unit vectors have square one. -/
theorem pauli_mul_self {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ sphere 0 1) :
    pauli v * pauli v = 1 := by
  rw [mul_self_fin_two, trace_pauli, det_pauli, mem_sphere_zero_iff_norm.1 hv]
  simp

/-- They are the Hermitian matrices of trace zero and square one. -/
theorem exists_pauli_eq {N : Matrix (Fin 2) (Fin 2) ℂ} (hN : N.IsHermitian) (ht : N.trace = 0)
    (hN' : N * N = 1) : ∃ v ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, pauli v = N := by
  refine ⟨pauliCoord N, ?_, pauli_pauliCoord hN ht⟩
  have h2 := congrArg Matrix.det hN'
  rw [Matrix.det_mul, ← pauli_pauliCoord hN ht, det_pauli, Matrix.det_one] at h2
  have h4 : (‖pauliCoord N‖ ^ 2) ^ 2 = 1 := by
    rw [sq]
    exact_mod_cast (neg_mul_neg _ _).symm.trans h2
  rw [mem_sphere_zero_iff_norm]
  have h5 := (pow_eq_one_iff_of_nonneg (sq_nonneg ‖pauliCoord N‖) two_ne_zero).1 h4
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h5

/-- The bundle of spheres in coordinates. -/
theorem productSphere_eq_image (c : Fin (2 * n) → ℂ) (t : ℂ) (A : Set (Slice n)) :
    productSphere c t A = (fun z : Slice n × EuclideanSpace ℝ (Fin 3) =>
      linearChart (place c) 0 0 0 (z.1, t • pauli z.2)) '' A ×ˢ sphere 0 1 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨Q, hQ, N, hN, ht, hN', rfl⟩
    obtain ⟨v, hv, rfl⟩ := exists_pauli_eq hN ht hN'
    exact ⟨(Q, v), ⟨hQ, hv⟩, rfl⟩
  · rintro _ ⟨⟨Q, v⟩, ⟨hQ, hv⟩, rfl⟩
    exact ⟨Q, hQ, pauli v, conjTranspose_pauli v, trace_pauli v, pauli_mul_self hv, rfl⟩

/-- The bundle of spheres does not depend on the order of the pair. -/
theorem productSphere_neg (c : Fin (2 * n) → ℂ) (t : ℂ) (A : Set (Slice n)) :
    productSphere c (-t) A = productSphere c t A := by
  have h : ∀ t : ℂ, productSphere c (-t) A ⊆ productSphere c t A := by
    rintro t _ ⟨Q, hQ, N, hN, ht, hN', rfl⟩
    exact ⟨Q, hQ, -N, hN.neg, by rw [Matrix.trace_neg, ht, neg_zero], by rw [neg_mul_neg, hN'],
      by rw [neg_smul, smul_neg]⟩
  exact (h t).antisymm (by simpa only [neg_neg] using h (-t))

/-- The inserted points are not among the other ones. -/
theorem ne_of_injective_insertPair {α : Type*} {z : Fin (2 * n) → α} {u v : α}
    (h : Injective (insertPair z u v)) (k : Fin (2 * n)) : z k ≠ u ∧ z k ≠ v := by
  obtain ⟨l, hl, h1, h2⟩ : ∃ l : Fin (2 * (n + 1)), insertPair z u v l = z k ∧ l.val ≠ n ∧
      l.val ≠ n + 1 := by
    by_cases hk : k.val < n
    · exact ⟨⟨k.val, by omega⟩, by simp [insertPair, hk], by simp; omega, by simp; omega⟩
    · refine ⟨⟨k.val + 2, by omega⟩, ?_, by simp; omega, by simp; omega⟩
      have h1 : ¬ (k.val + 2 < n) := by omega
      have h2 : ¬ (k.val + 2 = n) := by omega
      have h3 : ¬ (k.val + 2 = n + 1) := by omega
      simp [insertPair, h1, h2, h3]
  have hu : insertPair z u v ⟨n, by omega⟩ = u := by simp [insertPair]
  have hv : insertPair z u v ⟨n + 1, by omega⟩ = v := by simp [insertPair]
  exact ⟨fun h3 => h1 (congrArg Fin.val (h (hl.trans (h3.trans hu.symm)))),
    fun h3 => h2 (congrArg Fin.val (h (hl.trans (h3.trans hv.symm))))⟩

/-! ### The pair -/

/-- A moving vector with the length `ρ` and the angle `π φ`. -/
def pairVector (ρ φ : ℝ → ℝ) (s : ℝ) : ℂ := ρ s * Circle.exp (Real.pi * φ s)

/-- The configurations with the pair at this vector, scaled by `η`, and its negative. -/
def movingPair (c : ℝ → Fin (2 * n) → ℂ) (ρ φ : ℝ → ℝ) (q : ℝ × ℝ) : Fin (2 * (n + 1)) → ℂ :=
  insertPair (c q.1) (-(q.2 * pairVector ρ φ q.1)) (q.2 * pairVector ρ φ q.1)

/-- The matrices of the spheres for the moving pair. -/
def pairMatrix (ρ φ : ℝ → ℝ) (η : ℝ) (q : ℝ × (Slice n × EuclideanSpace ℝ (Fin 3))) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (η * pairVector ρ φ q.1 : ℂ) • pauli q.2.2

/-- The points of the bundles of spheres. -/
def bundlePoint (c : ℝ → Fin (2 * n) → ℂ) (ρ φ : ℝ → ℝ) (η s : ℝ)
    (z : Slice n × EuclideanSpace ℝ (Fin 3)) : Slice (n + 1) :=
  linearChart (place (c s)) 0 0 0 (z.1, pairMatrix ρ φ η (s, z))

variable {c : ℝ → Fin (2 * n) → ℂ} {ρ φ : ℝ → ℝ}

/-- The polynomials of the configurations. -/
theorem prod_movingPair (c : ℝ → Fin (2 * n) → ℂ) (ρ φ : ℝ → ℝ) (q : ℝ × ℝ) :
    ∏ k, (X - C (movingPair c ρ φ q k)) =
      (X ^ 2 - C ((q.2 * pairVector ρ φ q.1 : ℂ) ^ 2)) * ∏ k, (X - C (c q.1 k)) := by
  refine (prod_insertPair (fun z : ℂ => (X - C z : ℂ[X])) _ _ _).trans ?_
  rw [C_neg, C_pow]
  ring

/-- The pair collides when its size tends to zero. -/
theorem prod_movingPair_zero (c : ℝ → Fin (2 * n) → ℂ) (ρ φ : ℝ → ℝ) (s : ℝ) :
    ∏ k, (X - C (movingPair c ρ φ (s, 0) k)) = X ^ 2 * ∏ k, (X - C (c s k)) := by
  simp [prod_movingPair]

/-- The points of the bundles depend continuously on the coordinates. -/
theorem continuous_bundlePoint (c : ℝ → Fin (2 * n) → ℂ) (ρ φ : ℝ → ℝ) (η s : ℝ) :
    Continuous (bundlePoint c ρ φ η s) := by
  have h0 := (pauli.continuous.comp (continuous_snd (X := Slice n))).const_smul
    (η * pairVector ρ φ s : ℂ)
  have h1 : Continuous fun z : Slice n × EuclideanSpace ℝ (Fin 3) =>
      (((place (c s), 0, 0, 0), (z.1, pairMatrix ρ φ η (s, z))) :
        (ℂ × ℂ × ℂ × ℂ) × (Slice n × Matrix (Fin 2) (Fin 2) ℂ)) :=
    continuous_const.prodMk (continuous_fst.prodMk h0)
  have h2 := contDiff_linearChart.continuous.comp h1
  exact h2

/-- The points lie in the fibres. -/
theorem bundlePoint_mem_fibre (hn : 1 ≤ n) {η s : ℝ} (hi : Injective (c s))
    {z : Slice n × EuclideanSpace ℝ (Fin 3)} (hz : z ∈ fibre n (c s) ×ˢ sphere 0 1) :
    bundlePoint c ρ φ η s z ∈ fibre (n + 1) (movingPair c ρ φ (s, η)) := by
  have h2 := (linearChart_mem_fibre (k₀ := ⟨0, by omega⟩) (t := 0)
    (N := pairMatrix ρ φ η (s, z)) hn hi hz.1 ?_ (η := η * pairVector ρ φ s) ?_
      (prod_movingPair c ρ φ (s, η))).2
  · simpa only [bundlePoint, linearChart, linearModel, zero_smul, map_zero, mul_zero,
      add_zero] using h2
  · simp only [pairMatrix, Matrix.trace_smul, trace_pauli, smul_zero]
  · simp only [pairMatrix, Matrix.det_smul, det_pauli, Fintype.card_fin,
      mem_sphere_zero_iff_norm.1 hz.2]
    simp

/-- The bundles of spheres consist of these points. -/
theorem image_bundlePoint (η s : ℝ) (A : Set (Slice n)) :
    bundlePoint c ρ φ η s '' A ×ˢ sphere 0 1 = productSphere (c s) (η * pairVector ρ φ s) A :=
  (productSphere_eq_image (c s) (η * pairVector ρ φ s) A).symm

section Smooth

variable (hρ : ContDiff ℝ ∞ ρ) (hφ : ContDiff ℝ ∞ φ)
include hρ hφ

/-- The moving vector is smooth. -/
theorem contDiff_pairVector : ContDiff ℝ ∞ (pairVector ρ φ) := by
  have h1 : ContDiff ℝ ∞ fun s => ((Real.pi * φ s : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hφ)
  have h2 := (Complex.ofRealCLM.contDiff.comp hρ).mul
    (h1.mul (contDiff_const (c := Complex.I))).cexp
  exact h2

/-- The configurations move smoothly. -/
theorem contDiff_movingPair (hc : ContDiff ℝ ∞ c) : ContDiff ℝ ∞ (movingPair c ρ φ) := by
  have h : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.2 * pairVector ρ φ q.1 : ℂ) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_snd).mul ((contDiff_pairVector hρ hφ).comp
      contDiff_fst)
  have h' := fun k => (contDiff_pi.1 hc k).comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  refine contDiff_pi.2 fun k => ?_
  unfold movingPair insertPair
  split_ifs
  exacts [h' _, h.neg, h, h' _]

/-- The matrices form spheres of matrices that are self-adjoint up to a phase. -/
theorem isSpherePath_pairMatrix (hρ0 : ∀ s ∈ Icc (0 : ℝ) 1, ρ s ≠ 0) {η : ℝ} (hη : η ≠ 0)
    (F : ℝ → Set (Slice n)) : IsSpherePath F (fun _ => 1) (pairMatrix ρ φ η) := by
  have hη' : ∀ s ∈ Icc (0 : ℝ) 1, (η * pairVector ρ φ s : ℂ) ≠ 0 := fun s hs =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 hη) (mul_ne_zero (Complex.ofReal_ne_zero.2 (hρ0 s hs))
      (Circle.coe_ne_zero _))
  refine ⟨?_, fun s hs => ⟨⟨(Circle.exp (Real.pi * φ s) : ℂ) ^ 2, by
    rw [norm_pow, Circle.norm_coe, one_pow], fun z _ => ?_⟩,
      fun q => pauliCoord ((η * pairVector ρ φ s : ℂ)⁻¹ • q.2), fun z _ => ⟨?_, ?_⟩⟩⟩
  · exact (contDiff_const.mul ((contDiff_pairVector hρ hφ).comp contDiff_fst)).smul
      (pauli.contDiff.comp (contDiff_snd.comp contDiff_snd))
  · simp only [pairMatrix, pairVector, Matrix.conjTranspose_smul, conjTranspose_pauli, inv_one,
      one_mul, mul_one, smul_smul]
    have h2 : (Circle.exp (Real.pi * φ s) : ℂ) * (starRingEnd ℂ) (Circle.exp (Real.pi * φ s)) =
        1 := by
      rw [Complex.mul_conj', Circle.norm_coe]
      simp
    congr 1
    simp only [Complex.star_def, map_mul, Complex.conj_ofReal]
    linear_combination -(η * ρ s * Circle.exp (Real.pi * φ s) : ℂ) * h2
  · have h2 : Differentiable ℝ fun q : Slice n × Matrix (Fin 2) (Fin 2) ℂ =>
        (η * pairVector ρ φ s : ℂ)⁻¹ • q.2 := by fun_prop
    exact (pauliCoord.differentiable.comp h2).differentiableAt
  · simp only [pairMatrix, smul_smul, inv_mul_cancel₀ (hη' s hs), one_smul, pauliCoord_pauli]

/-- The spheres are small. -/
theorem eventually_norm_pairMatrix_lt {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : Slice n × EuclideanSpace ℝ (Fin 3),
      z.2 ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ‖pairMatrix ρ φ η (s, z)‖ < δ := by
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).exists_bound_of_continuousOn
      (f := fun q => pairVector ρ φ q.1 • pauli q.2)
      (((contDiff_pairVector hρ hφ).continuous.comp continuous_fst).smul
        (pauli.continuous.comp continuous_snd)).continuousOn
  have h2 : Tendsto (fun η : ℝ => |η| * B) (𝓝[>] 0) (𝓝 0) := by
    have h3 : Tendsto (fun η : ℝ => |η| * B) (𝓝 0) (𝓝 (|0| * B)) :=
      Continuous.tendsto (by fun_prop) 0
    rw [abs_zero, zero_mul] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  filter_upwards [h2.eventually_lt_const hδ] with η hη s hs z hz
  refine lt_of_le_of_lt ?_ hη
  rw [pairMatrix, mul_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hB (s, z.2) ⟨hs, hz⟩) (abs_nonneg _)

variable (hρ0 : ∀ s ∈ Icc (0 : ℝ) 1, ρ s ≠ 0) {A : Set (Slice n)} {f : ℝ → Slice n → Slice n}
include hρ0

/-- Small bundles of spheres over a path of exact Lagrangian submanifolds are embedded. -/
theorem eventually_injOn_bundlePoint (hn : 1 ≤ n) (hc : ContDiff ℝ ∞ c)
    (hi : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, c s k ≠ 0)
    (hf : IsExactPath (2 * n) (fun s => fibre n (c s)) A f) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1,
      InjOn (bundlePoint c ρ φ η s) ((f s '' A) ×ˢ sphere 0 1) := by
  obtain ⟨R, hR⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    hf.isCompact).exists_bound_of_continuousOn hf.contDiff.continuous.continuousOn
  have hg : IsMetricFamily fun _ : ℝ × (Slice n × Matrix (Fin 2) (Fin 2) ℂ) =>
      (1 : Matrix (Fin 2) (Fin 2) ℂ) := ⟨contDiff_const, fun _ => .one⟩
  obtain ⟨δ, hδ, hΨ, -⟩ := (isCoreChart_linearChart hn hc hi contDiff_const contDiff_const
    contDiff_const).exists_isPotentialFamily hn hc (contDiff_movingPair hρ hφ hc).continuous
      (fun s _ => prod_movingPair_zero c ρ φ s) hg R
  filter_upwards [eventually_norm_pairMatrix_lt hρ hφ hδ, self_mem_nhdsWithin] with η hη hη0 s hs
  have hm : ∀ z ∈ (f s '' A) ×ˢ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (z.1, pairMatrix ρ φ η (s, z)) ∈ coreTube c R δ s := by
    rintro ⟨_, v⟩ ⟨⟨Q, hQ, rfl⟩, hv⟩
    exact ⟨hf.mapsTo s hs hQ, hR (s, Q) ⟨hs, hQ⟩, hη s hs _ hv⟩
  obtain ⟨l, hl⟩ := ((isSpherePath_pairMatrix hρ hφ hρ0 (ne_of_gt hη0)
    fun s => fibre n (c s)).isMetricSphere s hs).left_inverse
  intro z hz z' hz' h
  have h1 := hΨ.injOn s hs (hm z hz) (hm z' hz') h
  have h2 : ∀ z ∈ (f s '' A) ×ˢ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      l (z.1, pairMatrix ρ φ η (s, z)) = z.2 := fun z hz => (hl z ⟨(hm z hz).1, hz.2⟩).2
  have h3 : z.1 = z'.1 := congrArg (fun q : Slice n × Matrix (Fin 2) (Fin 2) ℂ => q.1) h1
  exact Prod.ext h3 (by rw [← h2 z hz, ← h2 z' hz', h1])

/-- **Small bundles of spheres** over a path of exact Lagrangian submanifolds form a path of
submanifolds that are exact for potentials. -/
theorem eventually_isPotentialPath_bundlePoint (hn : 1 ≤ n) (hc : ContDiff ℝ ∞ c)
    (hi : ∀ s ∈ Icc (0 : ℝ) 1, Injective (c s) ∧ ∀ k, c s k ≠ 0)
    (hf : IsExactPath (2 * n) (fun s => fibre n (c s)) A f) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∃ (Φ : ℝ → Slice (n + 1) → ℝ) (e : ℝ → Slice (n + 1) → Slice (n + 1)),
      IsPotentialFamily (fibreEquation (n + 1)) (fun s => movingPair c ρ φ (s, η)) (Icc 0 1) 1 Φ ∧
      IsPotentialPath (2 * (n + 1)) (fun s => fibre (n + 1) (movingPair c ρ φ (s, η))) Φ
        (bundlePoint c ρ φ η 0 '' A ×ˢ sphere 0 1) e ∧
      ∀ s, ∀ z ∈ A ×ˢ sphere 0 1,
        e s (bundlePoint c ρ φ η 0 z) = bundlePoint c ρ φ η s (f s z.1, z.2) := by
  have hg : IsMetricFamily fun _ : ℝ × (Slice n × Matrix (Fin 2) (Fin 2) ℂ) =>
      (1 : Matrix (Fin 2) (Fin 2) ℂ) := ⟨contDiff_const, fun _ => .one⟩
  refine (isCoreChart_linearChart hn hc (fun s hs => (hi s hs).2) contDiff_const contDiff_const
    contDiff_const).exists_isPotentialPath hn hc (contDiff_movingPair hρ hφ hc).continuous
      (fun s _ => prod_movingPair_zero c ρ φ s) hf hg (m := pairMatrix ρ φ) (fun δ hδ => ?_) ?_
  · filter_upwards [eventually_norm_pairMatrix_lt hρ hφ hδ] with η hη s hs z hz
    exact hη s hs _ hz.2
  · filter_upwards [self_mem_nhdsWithin] with η hη
    exact ⟨isSpherePath_pairMatrix hρ hφ hρ0 (ne_of_gt hη) _, fun s hs z hz =>
      bundlePoint_mem_fibre hn (hi s hs).1 hz⟩

end Smooth

/-- The squared phases of the small bundles of spheres. -/
theorem phase_bundlePoint (hn : 1 ≤ n) {η s : ℝ} (hη : η ≠ 0) (hρ : ρ s ≠ 0)
    (hi : Injective (movingPair c ρ φ (s, η))) (hc : Injective (c s)) {A : Set (Slice n)}
    (hA : A ⊆ fibre n (c s)) {z : Slice n × EuclideanSpace ℝ (Fin 3)} (hz : z ∈ A ×ˢ sphere 0 1)
    {θ : ℝ} (hu : HasSquaredPhase (fibreVolume n z.1) (tangent A z.1)
      (Circle.exp (2 * Real.pi * θ))) {t : Circle}
    (hd : HasSquaredPhase (fibreVolume (n + 1) (bundlePoint c ρ φ η s z))
      (tangent (bundlePoint c ρ φ η s '' A ×ˢ sphere 0 1) (bundlePoint c ρ φ η s z)) t) :
    t = productPhase n * Circle.exp (2 * Real.pi * (θ + φ s)) := by
  refine phase_unique hd ?_
  rw [image_bundlePoint] at hd ⊢
  obtain ⟨B, -⟩ := hd
  have h1 := hasSquaredPhase_productSphere hn hc (η := η * pairVector ρ φ s) (ρ := η * ρ s)
    (w := Circle.exp (Real.pi * φ s)) (by rw [pairVector, Complex.ofReal_mul, mul_assoc])
    (mul_ne_zero (Complex.ofReal_ne_zero.2 hη) (mul_ne_zero (Complex.ofReal_ne_zero.2 hρ)
      (Circle.coe_ne_zero _))) (fun k hk => by
    have h2 := ne_of_injective_insertPair hi k
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hk with h3 | h3
    exacts [h2.2 h3, h2.1 h3]) hA hz.1 (conjTranspose_pauli z.2) (trace_pauli z.2)
    (pauli_mul_self hz.2) hu rfl ((Module.finrank_eq_card_basis B).trans (Fintype.card_fin _))
  have h2 : productPhase n * Circle.exp (2 * Real.pi * (θ + φ s)) =
      productPhase n * Circle.exp (2 * Real.pi * θ) * Circle.exp (Real.pi * φ s) ^ 2 := by
    rw [sq, ← Circle.exp_add, mul_assoc (productPhase n), ← Circle.exp_add]
    congr 2
    ring
  rw [h2]
  exact h1

/-- **Links of bundles of spheres** over points that move, with a small pair that turns, moves and
changes its size. -/
theorem eventually_linkedAlong_pairVector (hn : 1 ≤ n) (hc : ContDiff ℝ ∞ c)
    (hi : ∀ s ∈ Icc (0 : ℝ) 1, Injective (c s) ∧ ∀ k, c s k ≠ 0) (hρ : ContDiff ℝ ∞ ρ)
    (hρ0 : ∀ s ∈ Icc (0 : ℝ) 1, ρ s ≠ 0) (hφ : ContDiff ℝ ∞ φ) {A A' : Set (Slice n)}
    {a a' : Slice n → ℝ} (h : AreJoined (fibreVolume n) (fun s => fibre n (c s)) A a A' a') :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ {x y : UnorderedConfigurationSpace (Fin (2 * (n + 1))) ℂ} {p : Path x y},
      HasTrace (fun s => movingPair c ρ φ (s, η)) p → ∀ {b : Slice (n + 1) → ℝ} {α : ℝ},
        IsSumGrading (c 0) (η * pairVector ρ φ 0) A a α b → ∃ b' : Slice (n + 1) → ℝ,
          LinkedAlong p (productSphere (c 0) (η * pairVector ρ φ 0) A) b
            (productSphere (c 1) (η * pairVector ρ φ 1) A') b' ∧
          IsSumGrading (c 1) (η * pairVector ρ φ 1) A' a' (α + φ 1 - φ 0) b' := by
  obtain ⟨f, θ, hf, hθ0, rfl, hθ1⟩ := h
  filter_upwards [eventually_isPotentialPath_bundlePoint hρ hφ hρ0 hn hc hi hf.toIsExactPath,
    eventually_injOn_bundlePoint hρ hφ hρ0 hn hc (fun s hs => (hi s hs).2) hf.toIsExactPath,
    self_mem_nhdsWithin] with η ⟨Φ, e, hΦ, he, hee⟩ hinj hη x y p hp b α hb
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  rw [← image_bundlePoint, ← image_bundlePoint]
  obtain ⟨Θ, b', hΘ, hΘ0, hb', hL⟩ := he.exists_linkedAlong (by omega)
    ((contDiff_movingPair hρ hφ hc).comp (contDiff_id.prodMk contDiff_const)) hp hΦ
    (by rw [image_bundlePoint]; exact hb.1)
  -- the images
  have hS : ∀ s, e s '' (bundlePoint c ρ φ η 0 '' A ×ˢ sphere 0 1) =
      bundlePoint c ρ φ η s '' (f s '' A) ×ˢ sphere 0 1 := fun s => by
    ext w
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨(f s z.1, z.2), ⟨mem_image_of_mem _ hz.1, hz.2⟩, (hee s z hz).symm⟩
    · rintro ⟨⟨_, v⟩, ⟨⟨Q, hQ, rfl⟩, hv⟩, rfl⟩
      exact ⟨_, ⟨(Q, v), ⟨hQ, hv⟩, rfl⟩, hee s (Q, v) ⟨hQ, hv⟩⟩
  have hb0 : ∀ z ∈ A ×ˢ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Θ (bundlePoint c ρ φ η 0 z) 0 = a z.1 + α := fun z hz =>
    (hΘ0 _ (mem_image_of_mem _ hz)).trans (hb.2 z.1 hz.1 (pauli z.2) (conjTranspose_pauli z.2)
      (trace_pauli z.2) (pauli_mul_self hz.2))
  have hph : ∀ z ∈ A ×ˢ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      Circle.exp (2 * Real.pi * Θ (bundlePoint c ρ φ η 0 z) s) =
        productPhase n * Circle.exp (2 * Real.pi * (θ z.1 s + φ s)) := fun z hz s hs => by
    have h2 := hΘ.hasSquaredPhase _ (mem_image_of_mem _ hz) s hs
    rw [hS, hee s z hz] at h2
    exact phase_bundlePoint hn (ne_of_gt hη) (hρ0 s hs) (hp ⟨s, hs⟩).1 (hi s hs).1
      (hf.mapsTo s hs).image_subset (z := (f s z.1, z.2)) ⟨mem_image_of_mem _ hz.1, hz.2⟩
      (hf.hasSquaredPhase z.1 hz.1 s hs) h2
  -- the gradings
  have hg : ContinuousOn (uncurry fun (z : Slice n × EuclideanSpace ℝ (Fin 3)) s =>
      θ z.1 s + (α + φ s - φ 0)) ((A ×ˢ sphere 0 1) ×ˢ Icc 0 1) :=
    (hf.continuousOn.comp (f := fun q : (Slice n × EuclideanSpace ℝ (Fin 3)) × ℝ => (q.1.1, q.2))
      (by fun_prop) fun q hq => ⟨hq.1.1, hq.2⟩).add
        (((hφ.continuous.comp continuous_snd).const_add α).sub continuous_const).continuousOn
  have hi0 := hinj 0 h0
  rw [image_congr hf.zero, image_id'] at hi0
  have hα : ∀ z ∈ A ×ˢ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      Θ (bundlePoint c ρ φ η 0 z) s = θ z.1 s + (α + φ s - φ 0) := fun z hz s hs => by
    refine sub_eq_zero.1 (abs_nonpos_iff.1 (hΘ.abs_sub_le_of_image (hf.isCompact.prod
      (isCompact_sphere _ _)) (continuous_bundlePoint c ρ φ η 0).continuousOn hi0 hg (by norm_num)
      (fun z hz => ?_) (fun z hz s hs => ⟨0, abs_zero.le, ?_⟩) z hz s hs))
    · rw [hb0 z hz, hθ0 z.1 hz.1, add_sub_cancel_right]
    · have h2 := hph z hz 0 h0
      rw [hb0 z hz, hθ0 z.1 hz.1] at h2
      have h3 : productPhase n = Circle.exp (2 * Real.pi * (α - φ 0)) := by
        rw [← mul_right_cancel_iff (a := Circle.exp (2 * Real.pi * (a z.1 + φ 0))), ← h2,
          ← Circle.exp_add]
        congr 1
        ring
      have h4 : Circle.exp (2 * Real.pi * (θ z.1 s + (α + φ s - φ 0) + 0)) =
          Circle.exp (2 * Real.pi * Θ (bundlePoint c ρ φ η 0 z) s) := by
        rw [hph z hz s hs, h3, ← Circle.exp_add]
        congr 1
        ring
      have h5 := hΘ.hasSquaredPhase _ (mem_image_of_mem _ hz) s hs
      rwa [← h4] at h5
  rw [hS] at hL
  refine ⟨b', hL, image_bundlePoint (c := c) (ρ := ρ) (φ := φ) η 1 _ ▸ hL.isGrading, ?_⟩
  rintro _ ⟨Q, hQ, rfl⟩ N hN ht hN'
  obtain ⟨v, hv, rfl⟩ := exists_pauli_eq hN ht hN'
  have h2 := hb' _ (mem_image_of_mem _ (⟨hQ, hv⟩ : (Q, v) ∈ A ×ˢ sphere 0 1))
  rw [hee 1 (Q, v) ⟨hQ, hv⟩, hα (Q, v) ⟨hQ, hv⟩ 1 h1] at h2
  rw [hθ1 Q hQ]
  exact h2

/-- **Links of bundles of spheres** over points that move around a resting pair. -/
theorem eventually_linkedAlong_insertPair (hn : 1 ≤ n) (hc : ContDiff ℝ ∞ c)
    (hi : ∀ s ∈ Icc (0 : ℝ) 1, Injective (c s) ∧ ∀ k, c s k ≠ 0) {A A' : Set (Slice n)}
    {a a' : Slice n → ℝ} (h : AreJoined (fibreVolume n) (fun s => fibre n (c s)) A a A' a') :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ {x y : UnorderedConfigurationSpace (Fin (2 * (n + 1))) ℂ} {p : Path x y},
      HasTrace (fun s => insertPair (c s) (-η : ℂ) η) p → ∀ {b : Slice (n + 1) → ℝ} {α : ℝ},
        IsSumGrading (c 0) η A a α b → ∃ b' : Slice (n + 1) → ℝ,
          LinkedAlong p (productSphere (c 0) η A) b (productSphere (c 1) η A') b' ∧
          IsSumGrading (c 1) η A' a' α b' := by
  filter_upwards [eventually_linkedAlong_pairVector (ρ := fun _ => 1) (φ := fun _ => 0) hn hc hi
    contDiff_const (fun _ _ => one_ne_zero) contDiff_const h] with η H x y p hp b α hb
  have h1 : ∀ s, pairVector (fun _ => 1) (fun _ => 0) s = 1 := fun s => by simp [pairVector]
  simpa only [h1, mul_one, add_zero, sub_zero] using H (p := p)
    (by simpa only [movingPair, h1, mul_one] using hp) (by simpa only [h1, mul_one] using hb)

end SeidelSmith
