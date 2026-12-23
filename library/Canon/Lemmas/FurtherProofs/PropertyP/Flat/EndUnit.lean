/-
The holonomies of a flat connection on a torus end and its parallel unit.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CircleKernel
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.ParallelJets
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.EndSpan
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.TorusTerms
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.TransportDependence
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.PathEquation

/-!
# Parallel units on torus ends

Let a flat connection have a parallel unit on which the group of a twist acts as on the quaternion
of an element `g`.  On a torus end the holonomies along `g` commute with the unit and are imaginary,
so they are the unit up to one sign.  Therefore the component along the unit of the value of a
perturbation by these holonomies is its value at the connection zero, up to a sign.

## Main results

* `FurtherProofs.PropertyP.IsParallelUnit.mul_holonomy`: the holonomies commute with the unit.
* `FurtherProofs.PropertyP.IsParallelUnit.exists_holonomy_eq_smul`: they are the unit.
* `FurtherProofs.PropertyP.IsParallelUnit.exists_twistedField_perturbationForm`: perturbations.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace ENNReal Topology
open Set Manifold MeasureTheory Gauge.CurvatureEstimates

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {B : Fin 4 → M → ℍ[ℝ]} {g g' : G} {n : M → ℍ[ℝ]}

/-- The holonomies of the connection zero. -/
theorem PathFamily.holonomy_zero (γ : PathFamily e G) (p : Fin 4 → ℝ) :
    γ.holonomy q 0 p = star (q γ.element) := by
  have h1 : (fun s => γ.along 0 (s, p)) = 0 := funext fun s => by simp [PathFamily.along]
  rw [PathFamily.holonomy, h1, transport_const_zero, mul_one]

namespace IsParallelUnit

variable [IsManifold I ∞ M]

/-- **The holonomies along `g` commute with the unit.** -/
theorem mul_holonomy (h : IsParallelUnit e q B univ g n) (he : IsLocalFrameOn I E ∞ e univ)
    (hq : ‖q g‖ = 1) (hB : IsConnection I q B) {γ : PathFamily e G} (hγ : γ.element = g)
    {p : Fin 4 → ℝ} (hp : p ∈ γ.box) :
    n (γ.coord p) * γ.holonomy q B p = γ.holonomy q B p * n (γ.coord p) := by
  have hn := contMDiffOn_univ.1 h.contMDiffOn
  have hB' := γ.isImaginaryFamily_along (fun j => (hB j).1) fun j => (hB j).2.1
  have hq' : star (q g) * q g = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hq]
    simp
  have hinv : (q g)⁻¹ = star (q g) := inv_eq_of_mul_eq_one_left hq'
  have h0 : γ.point (0, p) = γ.coord p := by simp [PathFamily.point, γ.path_zero]
  have h1 : γ.point (1, p) = g • γ.coord p := by
    rw [← hγ]
    simp [PathFamily.point, γ.coord_add_path hp]
  have hd : ∀ j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (frameDeriv e j n) := fun j =>
    contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn j)) hn
  have hpath : Continuous fun s : ℝ => γ.point (s, p) :=
    γ.contMDiff_point.continuous.comp (by fun_prop)
  have h2 := (hB'.path p).norm_mul_transport_sub_le (hB'.path p)
    (f := fun s => n (γ.point (s, p))) (f' := fun s => γ.along (fun j => frameDeriv e j n) (s, p))
    (fun s hs => PathFamily.hasDerivAt_comp (hn.mdifferentiable (by simp)) hp hs)
    (continuous_finsetSum _ fun j _ => ((γ.contDiff_velocity j).continuous.comp (by fun_prop)).smul
      ((hd j).continuous.comp hpath)).continuousOn
  have h3 : (fun s => γ.along (fun j => frameDeriv e j n) (s, p) +
      γ.along B (s, p) * n (γ.point (s, p)) - n (γ.point (s, p)) * γ.along B (s, p)) = 0 := by
    funext s
    have h3 : ∀ j, frameDeriv e j n (γ.point (s, p)) = n (γ.point (s, p)) * B j (γ.point (s, p)) -
        B j (γ.point (s, p)) * n (γ.point (s, p)) := fun j => by
      rw [eq_neg_of_add_eq_zero_left (h.covDeriv_eq_zero _ (mem_univ _) j), Ring.lie_def, neg_sub]
    simp only [PathFamily.along, h3, smul_sub, Finset.sum_sub_distrib, Finset.sum_mul,
      Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Pi.zero_apply]
    abel
  rw [h3] at h2
  have h4 := sub_eq_zero.1 (norm_le_zero_iff.1 (h2.trans_eq (by simp [pathSize])))
  simp only [h0, h1] at h4
  rw [h.smul g 1 (one_smul ℝ _).symm _ (mem_univ _), one_smul, hinv] at h4
  rw [PathFamily.holonomy, hγ, mul_assoc, ← h4]
  simp only [← mul_assoc, hq', one_mul]

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M] {he : IsLocalFrameOn I E ∞ e univ}

/-- **On a torus end the holonomies along `g` are the unit** up to one sign. -/
theorem exists_holonomy_eq_smul (h : IsParallelUnit e q B univ g n) (Φ : TorusEnd e G)
    (ht : IsTwist e q) (hgg' : q g * q g' = -(q g' * q g)) (hB : IsConnection I q B)
    (hF : ∀ i j x, curvature he B i j x = 0) {t : ℝ} (h2 : 2 ≤ t) (hg : Φ.step g ≠ 0) :
    ∃ σ : ℝ, σ ≠ 0 ∧ ∀ p ∈ Φ.cube t,
      (Φ.segments h2 hg).holonomy q B p = σ • n ((Φ.segments h2 hg).coord p) := by
  set γ := Φ.segments h2 hg
  have hg' : Φ.step g' ≠ 0 := Φ.step_ne_zero ht (h := g) (by rw [hgg', neg_neg])
  have hE : energyDensity he B = 0 := funext fun x => by simp [energyDensity, hF]
  have h1 : ∀ p ∈ Φ.cube t, γ.holonomy q B p = ⟪n (γ.coord p), γ.holonomy q B p⟫ • n (γ.coord p) :=
    fun p hp => by
    have a1 := Φ.norm_anticommutator_segments_le (he := he) (m := 0)
      (L := max (∑ i, |Φ.step g i|) (∑ i, |Φ.step g' i|)) ht hB hgg' hg hg' (le_max_left _ _)
      (le_max_right _ _) le_rfl h2 hp fun y hy i j => by
        refine (Φ.norm_curv_form_le (he := he) hB (ρ := 0) ?_ ?_ i j).trans_eq (mul_zero _)
        · rw [hy]
          exact one_pos.trans (Φ.one_lt_of_mem_closure_cube h2 (subset_closure hp))
        · simp [hE]
    rw [mul_zero, mul_zero, norm_le_zero_iff] at a1
    have a2 : (Φ.segments h2 hg').holonomy q B p ≠ 0 := norm_ne_zero_iff.1 (by
      rw [PathFamily.norm_holonomy (ht.norm_eq_one _) hB]
      exact one_ne_zero)
    have a3 : (γ.holonomy q B p).re = 0 := by
      have a3 := congrArg QuaternionAlgebra.re
        (mul_inv_eq_iff_eq_mul₀ a2 |>.2 (eq_neg_of_add_eq_zero_right a1 |>.trans
          (neg_mul _ _).symm))
      rw [re_mul_comm, inv_mul_cancel_left₀ a2, Quaternion.re_neg] at a3
      linarith
    have a4 := offLine_eq (h.mul_self (γ.coord p) (mem_univ _)) a3
    rwa [offLine_apply, h.mul_holonomy he (ht.norm_eq_one g) hB rfl hp, mul_assoc,
      h.mul_self _ (mem_univ _), mul_neg_one, add_neg_cancel, smul_zero, eq_comm, sub_eq_zero] at a4
  set f : (Fin 4 → ℝ) → ℝ := fun p => ⟪n (γ.coord p), γ.holonomy q B p⟫
  have hf : Continuous f := ((contMDiffOn_univ.1 h.contMDiffOn).continuous.comp
    γ.contMDiff_coord.continuous).inner (PathFamily.contDiff_holonomy hB).continuous
  have hf1 : ∀ p ∈ Φ.cube t, f p ^ 2 = 1 := fun p hp => by
    have a1 := congrArg (‖·‖ ^ 2) (h1 p hp)
    have a2 : ‖n (γ.coord p)‖ ^ 2 = 1 := by
      rw [sq, ← norm_mul, h.mul_self _ (mem_univ _), norm_neg, norm_one]
    simp only [PathFamily.norm_holonomy (ht.norm_eq_one _) hB, norm_smul, mul_pow, a2, one_pow,
      mul_one, Real.norm_eq_abs, sq_abs] at a1
    exact a1.symm
  obtain h3 | h3 := (convex_ball (Pi.single 0 t : Fin 4 → ℝ) Φ.radius).isPreconnected
    |>.eq_one_or_eq_neg_one_of_sq_eq hf.continuousOn hf1
  · exact ⟨1, one_ne_zero, fun p hp => (h1 p hp).trans (congrArg (· • n (γ.coord p)) (h3 hp))⟩
  · exact ⟨-1, by norm_num, fun p hp => (h1 p hp).trans (congrArg (· • n (γ.coord p)) (h3 hp))⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [Fintype G]

/-- **The component along the unit** of the value of a perturbation by the holonomies along `g` is a
multiple of its value at the connection zero. -/
theorem exists_twistedField_perturbationForm (h : IsParallelUnit e q B univ g n) (Φ : TorusEnd e G)
    (ht : IsTwist e q) (hgg' : q g * q g' = -(q g' * q g)) (hB : IsConnection I q B)
    (hF : ∀ i j x, curvature he B i j x = 0) {h0 : IsConnection I q (0 : Fin 4 → M → ℍ[ℝ])}
    (hL : IsParallelMap e q B 0 fun x => lineMap (n x) (q g))
    (hLm : MemLp (fun x => mapForm (lineMap (n x) (q g))) ∞ (frameVolume e))
    {t : ℝ} (h2 : 2 ≤ t) (hg : Φ.step g ≠ 0) {R : Perturbation (I := I) e q}
    (hR : frameVolume e R.support ≠ ⊤) {w : Fin 3 → (Fin 4 → ℝ) → ℝ} (hRw : ∀ A,
      R.toFun A = (Φ.segments h2 hg).term q w ((Φ.segments h2 hg).holonomy q A)) :
    ∃ σ : ℝ, σ ≠ 0 ∧ twistedField (frameVolume e) _ hLm hL.isTwistedField (perturbationForm hB hR) =
      σ • perturbationForm h0 hR := by
  obtain ⟨σ, hσ, h1⟩ := h.exists_holonomy_eq_smul Φ ht hgg' hB hF h2 hg
  set γ := Φ.segments h2 hg
  refine ⟨-σ, neg_ne_zero.2 hσ, Subtype.ext (Lp.ext ?_)⟩
  filter_upwards [coeFn_twistedField hLm hL.isTwistedField (perturbationForm hB hR),
    (memLp_perturbation hB hR).coeFn_toLp, (memLp_perturbation h0 hR).coeFn_toLp,
    Lp.coeFn_smul (-σ) (perturbationForm h0 hR).1] with x a1 a2 a3 a4
  refine (a1.trans (congrArg _ a2)).trans (Eq.trans ?_ (a4.trans (congrArg ((-σ) • ·) a3)).symm)
  have hre : (q g).re = 0 := Quaternion.re_eq_zero_of_mul_self
    (ht.mul_self_eq_neg_one (g' := g') (by rw [hgg', neg_neg]))
  have key : ∀ i y, lineMap (n y) (q g) (γ.push (fun p => w i p • γ.holonomy q B p) y).im =
      (-σ) • (γ.push (fun p => w i p • γ.holonomy q 0 p) y).im := fun i y => by
    by_cases hy : y ∈ γ.coord '' γ.box
    · obtain ⟨p, hp, rfl⟩ := hy
      have b1 := h.mul_self (γ.coord p) (mem_univ _)
      have b2 : ‖n (γ.coord p)‖ ^ 2 = 1 := by rw [sq, ← norm_mul, b1, norm_neg, norm_one]
      have b3 : (n (γ.coord p)).im = n (γ.coord p) := eq_im (Quaternion.re_eq_zero_of_mul_self b1)
      have b4 : γ.holonomy q 0 p = -q g := (γ.holonomy_zero p).trans (Quaternion.star_eq_neg.2 hre)
      have b5 : (-q g).im = -q g := eq_im (by rw [Quaternion.re_neg, hre, neg_zero])
      rw [γ.push_coord _ hp, γ.push_coord _ hp, h1 p hp, b4]
      simp only [Quaternion.im_smul, b3, lineMap_apply, inner_smul_right,
        real_inner_self_eq_norm_sq, b2, b5]
      module
    · rw [γ.push_eq_zero _ hy, γ.push_eq_zero _ hy]
      simp
  ext i : 1
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [selfDualForm]
  · have b1 : ∀ A, R.toFun A i x = (Fintype.card G : ℝ)⁻¹ • ∑ k : G,
        twistValue q k⁻¹ (γ.push (fun p => w i p • γ.holonomy q A p) (k • x)).im := fun A =>
      congrFun (congrFun (hRw A) i) x
    show lineMap (n x) (q g) (R.toFun B i x) = (-σ) • R.toFun 0 i x
    rw [b1, b1, map_smul, map_sum, smul_comm (-σ)]
    refine congrArg _ (Eq.trans (Finset.sum_congr rfl fun k _ => ?_) Finset.smul_sum.symm)
    have b2 := hL.smul k⁻¹ (k • x) (γ.push (fun p => w i p • γ.holonomy q B p) (k • x)).im
    rw [inv_smul_smul, key] at b2
    exact b2.trans (map_smul (twistValue q k⁻¹) _ _)

end IsParallelUnit

end FurtherProofs.PropertyP
