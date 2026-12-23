/-
Connections carried along isomorphisms of bifold bundles.
-/
import Canon.Lemmas.GaugeAnalysis.Marking.Rotations
import Canon.Lemmas.GaugeAnalysis.BifoldSigns
import Canon.Lemmas.GaugeAnalysis.FrameAlgebra

/-!
# Connections carried along isomorphisms

An isomorphism of bifold bundles carries each connection of the first to a connection of the
second.  So a sequence of connections on bundles that are eventually isomorphic to one bundle may
be moved to that bundle, as Uhlenbeck's compactness theorem does.

## Main definitions

* `GaugeAnalysis.Marking.carriedForm`: the components of the carried connection.

## Main results

* `GaugeAnalysis.Marking.carries_carriedForm`: it corresponds to the given one under the isomorphism.
* `GaugeAnalysis.Marking.isConnection_carriedForm`: it is a connection.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

noncomputable section

namespace GaugeAnalysis.Marking

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {P Q : BifoldBundle A}
  {τ : FrameZeroForm A} {B : FrameOneForm A}

open Classical in
/-- The components `(τ B - dτ) τ*` of the connection carried along the rotations `τ`, zero outside
the chart domains. -/
def carriedForm (τ : FrameZeroForm A) (B : FrameOneForm A) : FrameOneForm A :=
  fun i x μ => if x ∈ A.domain i then (τ i x * B i x μ - pderiv μ (τ i) x) * star (τ i x) else 0

/-- The partial derivative of a product of endomorphisms. -/
theorem pderiv_mul {f g : Coord n → End3} {x : Coord n} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (μ : Fin n) :
    pderiv μ (fun t => f t * g t) x = f x * pderiv μ g x + pderiv μ f x * g x := by
  unfold pderiv
  rw [fderiv_fun_mul' hf hg]
  rfl

/-- The partial derivative of the adjoint is the adjoint of the partial derivative. -/
theorem pderiv_star (f : Coord n → End3) (x : Coord n) (μ : Fin n) :
    pderiv μ (fun t => star (f t)) x = star (pderiv μ f x) := by
  unfold pderiv
  rw [show (fun t => star (f t)) = (starL' ℝ : End3 ≃L[ℝ] End3) ∘ f from rfl,
    ContinuousLinearEquiv.comp_fderiv]
  rfl

/-- The partial derivative of a composite is the Jacobian sum. -/
theorem pderiv_comp {f : Coord n → End3} {ψ : Coord n → Coord n} {x : Coord n}
    (hf : DifferentiableAt ℝ f (ψ x)) (hψ : DifferentiableAt ℝ ψ x) (μ : Fin n) :
    pderiv μ (fun t => f (ψ t)) x = ∑ ν, jacobian ψ x ν μ • pderiv ν f (ψ x) := by
  unfold pderiv
  rw [show (fun t => f (ψ t)) = f ∘ ψ from rfl, fderiv_comp x hf hψ, ContinuousLinearMap.comp_apply]
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr
    (fderiv ℝ ψ x (EuclideanSpace.single μ 1))]
  simp [map_sum, map_smul, jacobian]

/-- The carried connection corresponds to the given one under the rotations. -/
theorem carries_carriedForm (hτ : P.IsBundleIso Q τ) : Carries τ B (carriedForm τ B) := by
  intro i x hx μ
  have h := isRotation_iff_isRot.1 (hτ.2.1 i x hx)
  rw [carriedForm, if_pos hx, mul_assoc, h.star_mul_self, mul_one]

/-- The algebra of the change of frames of a carried connection. -/
theorem carried_algebra {R : Type*} [Ring R] {T T' h h' σ σ' σs' Bi Bj : R} {σs Ts : R}
    (hT : Ts * T = 1) (hσ : σs * σ = 1) (hσ' : σs' = -(σs * σ' * σs))
    (hB : Bj * h = h * Bi - h') :
    (T * Bj - T') * Ts * (T * h * σs) = T * h * σs * ((σ * Bi - σ') * σs) -
      ((T * h) * σs' + (T * h' + T' * h) * σs) := by
  rw [show (T * Bj - T') * Ts * (T * h * σs) = (T * (Bj * h) - T' * h) * σs by
      simp only [sub_mul, mul_assoc]; simp only [← mul_assoc Ts T, hT, one_mul],
    hB, hσ', show T * h * σs * ((σ * Bi - σ') * σs) =
      T * h * (σs * σ * Bi - σs * σ') * σs by simp only [mul_sub, sub_mul, mul_assoc], hσ]
  simp only [mul_sub, sub_mul, add_mul, mul_neg, mul_assoc, one_mul]
  abel

/-- The derivative of the adjoint of a field of rotations. -/
theorem pderiv_star_rotation {f : Coord n → End3} {x : Coord n} (hf : DifferentiableAt ℝ f x)
    (hr : ∀ᶠ t in 𝓝 x, IsRotation (f t)) (μ : Fin n) :
    pderiv μ (fun t => star (f t)) x = -(star (f x) * pderiv μ f x * star (f x)) := by
  have hs : DifferentiableAt ℝ (fun t => star (f t)) x :=
    ((starL' ℝ : End3 ≃L[ℝ] End3).differentiableAt).comp x hf
  have h0 : pderiv μ (fun t => star (f t) * f t) x = 0 := by
    unfold pderiv
    rw [Filter.EventuallyEq.fderiv_eq (f := fun _ => (1 : End3)) (hr.mono fun t ht => ht.1),
      fderiv_fun_const]
    rfl
  rw [pderiv_mul hs hf] at h0
  have h1 := congrArg (· * star (f x)) (eq_neg_of_add_eq_zero_right h0)
  simp only [mul_assoc, neg_mul_end3, (isRotation_iff_isRot.1 hr.self_of_nhds).self_mul_star,
    mul_one] at h1
  rw [h1, mul_assoc]

/-- **The carried connection is a connection** on the second bundle. -/
theorem isConnection_carriedForm (hτ : P.IsBundleIso Q τ) (hB : P.IsConnection B) :
    Q.IsConnection (carriedForm τ B) := by
  obtain ⟨hs, hr, hc⟩ := hτ
  obtain ⟨hBs, hB0, hBk, hBc⟩ := hB
  have hd : ∀ i, ∀ x ∈ A.domain i, DifferentiableAt ℝ (τ i) x := fun i x hx =>
    ((hs i).contDiffAt ((A.isOpen_domain i).mem_nhds hx)).differentiableAt (by simp)
  have hstar : ∀ i, ∀ x ∈ A.domain i, ∀ μ, pderiv μ (fun t => star (τ i t)) x =
      -(star (τ i x) * pderiv μ (τ i) x * star (τ i x)) := fun i x hx μ =>
    pderiv_star_rotation (hd i x hx)
      (eventually_of_mem ((A.isOpen_domain i).mem_nhds hx) fun t ht => hr i t ht) μ
  refine ⟨fun i μ => ?_, fun i x hx => ?_, fun i x μ => ?_, fun i j U ψ hψ r hr0 hfree μ => ?_⟩
  · have h1 : ContDiffOn ℝ ∞ (fun x => pderiv μ (τ i) x) (A.domain i) :=
      ((hs i).fderiv_of_isOpen (A.isOpen_domain i) (m := ∞) le_rfl).clm_apply contDiffOn_const
    exact ((((hs i).mul (hBs i μ)).sub h1).mul
      ((starL' ℝ : End3 ≃L[ℝ] End3).contDiff.comp_contDiffOn (hs i))).congr
        fun x hx => if_pos hx
  · exact funext fun μ => if_neg hx
  · by_cases hx : x ∈ A.domain i
    · rw [carriedForm, if_pos hx]
      have h := isRotation_iff_isRot.1 (hr i x hx)
      have h1 : star (pderiv μ (τ i) x) = -(star (τ i x) * pderiv μ (τ i) x * star (τ i x)) := by
        rw [← pderiv_star, hstar i x hx]
      rw [star_mul, star_star,
        show star (τ i x * B i x μ - pderiv μ (τ i) x) =
          star (τ i x * B i x μ) - star (pderiv μ (τ i) x) from
          map_sub (starL' ℝ : End3 ≃L[ℝ] End3) _ _, star_mul, hBk, h1]
      simp only [mul_sub, sub_mul, mul_neg_end3, neg_mul_end3, ← mul_assoc, h.self_mul_star,
        one_mul, neg_sub]
      abel
    · rw [carriedForm, if_neg hx, neg_zero]
      exact map_zero (starL' ℝ : End3 ≃L[ℝ] End3)
  · obtain ⟨hUo, hUd, hψm, hψs, hψc⟩ := id hψ
    have hi := hUd hr0
    have hj := hψm hr0
    have hN : ∀ᶠ t in 𝓝 r, t ∈ U ∧ IsFree (A.axes i) t :=
      ((hUo.inter (isOpen_setOf_isFree (A.axes i))).mem_nhds ⟨hr0, hfree⟩)
    have hreg : ∀ t, t ∈ U → IsFree (A.axes i) t → A.IsRegularPoint j (ψ t) := fun t ht hf =>
      ⟨hψm ht, not_not.1 fun h => ((A.chart_mem_iff i t (hUd ht)).1
        (hψc t ht ▸ (A.chart_mem_iff j _ (hψm ht)).2 h)) hf⟩
    have hQ : ∀ᶠ t in 𝓝 r, Q.transition i j t (ψ t) =
        τ j (ψ t) * P.transition i j t (ψ t) * star (τ i t) := hN.mono fun t ⟨ht, hf⟩ => by
      rw [← hc i j t (ψ t) ⟨hUd ht, hf⟩ (hreg t ht hf) (hψc t ht).symm, mul_assoc,
        (isRotation_iff_isRot.1 (hr i t (hUd ht))).self_mul_star, mul_one]
    obtain ⟨h, hh, hhP⟩ := P.exists_extension i j U ψ hψ
    have hhe : (fun t => P.transition i j t (ψ t)) =ᶠ[𝓝 r] h :=
      hN.mono fun t ⟨ht, hf⟩ => (hhP t ht hf).symm
    have hPd : DifferentiableAt ℝ (fun t => P.transition i j t (ψ t)) r :=
      ((hh.contDiffAt (hUo.mem_nhds hr0)).differentiableAt (by simp)).congr_of_eventuallyEq hhe
    have hψd : DifferentiableAt ℝ ψ r :=
      (hψs.contDiffAt (hUo.mem_nhds hr0)).differentiableAt (by simp)
    have hTd : DifferentiableAt ℝ (fun t => τ j (ψ t)) r := (hd j _ hj).comp r hψd
    have hQd : pderiv μ (fun t => Q.transition i j t (ψ t)) r =
        τ j (ψ r) * P.transition i j r (ψ r) * pderiv μ (fun t => star (τ i t)) r +
          (τ j (ψ r) * pderiv μ (fun t => P.transition i j t (ψ t)) r +
            pderiv μ (fun t => τ j (ψ t)) r * P.transition i j r (ψ r)) * star (τ i r) := by
      have e : pderiv μ (fun t => Q.transition i j t (ψ t)) r =
          pderiv μ (fun t => τ j (ψ t) * P.transition i j t (ψ t) * star (τ i t)) r := by
        unfold pderiv
        rw [Filter.EventuallyEq.fderiv_eq hQ]
      rw [e, pderiv_mul (f := fun t => τ j (ψ t) * P.transition i j t (ψ t))
        (g := fun t => star (τ i t)) (hTd.mul hPd)
        (((starL' ℝ : End3 ≃L[ℝ] End3).differentiableAt).comp r (hd i r hi)), pderiv_mul hTd hPd]
    have hsum : ∑ ν, jacobian ψ r ν μ • carriedForm τ B j (ψ r) ν =
        (τ j (ψ r) * (∑ ν, jacobian ψ r ν μ • B j (ψ r) ν) -
          pderiv μ (fun t => τ j (ψ t)) r) * star (τ j (ψ r)) := by
      rw [pderiv_comp (hd j _ hj) hψd, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [carriedForm, if_pos hj, mul_smul_end3]
      exact (smul_mul_end3 _ _ _).symm.trans
        (congrArg (fun a : End3 => a * star (τ j (ψ r))) (smul_sub _ _ _))
    rw [hsum, hQd, hQ.self_of_nhds, carriedForm, if_pos hi]
    exact carried_algebra (isRotation_iff_isRot.1 (hr j _ hj)).star_mul_self
      (hr i r hi).1 (hstar i r hi μ) (hBc i j U ψ hψ r hr0 hfree μ)

end GaugeAnalysis.Marking

/-- A connection zero off the chart to which rotations carry a connection is the carried one. -/
theorem GaugeAnalysis.eq_carriedForm_of_carries {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {τ : FrameZeroForm A}
    {B B' : FrameOneForm A} (hτ : ∀ i, ∀ x ∈ A.domain i, IsRotation (τ i x))
    (hB' : ∀ i, ∀ x ∉ A.domain i, B' i x = 0) (h : Carries τ B B') :
    B' = Marking.carriedForm τ B := by
  funext i x μ
  by_cases hx : x ∈ A.domain i
  · rw [Marking.carriedForm, if_pos hx, ← h i x hx μ, mul_assoc,
      FarTopology.Excision.FrameHolonomy.mul_star_of_isRotation (hτ i x hx), mul_one]
  · simp [Marking.carriedForm, hx, hB' i x hx]

end
