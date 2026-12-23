/-
Loops on a torus end whose transports span the quaternions, for all solutions of bounded energy.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.EndSpan
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Weights

/-!
# Loops on torus ends

On a long part of a torus end a connection of bounded energy has little energy near one of finitely
many times.  There the transports along three translations and the constant path are linearly
independent.  So finitely many loops are enough for all these connections.

## Main results

* `FurtherProofs.PropertyP.hasLoops_of_im`: three loops are enough, with the constant path.
* `FurtherProofs.PropertyP.IsTorusTime.exists_hasLoops`: loops for all these connections.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Module MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]}

/-- The path of a family from one point. -/
def PathFamily.smoothPath (γ : PathFamily e G) {p : Fin 4 → ℝ} (hp : p ∈ γ.box)
    (h : ∀ s, p + γ.path s ∈ γ.domain) : SmoothPath e (γ.coord p) (γ.element • γ.coord p) where
  point s := γ.point (s, p)
  velocity j s := γ.velocity j (s, p)
  contMDiff_point := γ.contMDiff_point.comp (contDiff_prodMk_left p).contMDiff
  contDiff_velocity j := (γ.contDiff_velocity j).comp (contDiff_prodMk_left p)
  hasVelocityAt s := by
    have h1 : HasDerivAt (fun s => p + γ.path s) (deriv γ.path s) s :=
      ((γ.contDiff_path.differentiable (by simp)) s).hasDerivAt.const_add p
    refine (HasMFDerivAt.comp s ((γ.contMDiff_coord _).mdifferentiableAt
      (by simp)).hasMFDerivAt h1.hasFDerivAt.hasMFDerivAt).congr_mfderiv
        (ContinuousLinearMap.ext_ring ?_)
    refine (congrArg (mfderiv 𝓘(ℝ, Fin 4 → ℝ) I γ.coord (p + γ.path s))
      ((one_smul ℝ _).trans (pi_eq_sum_univ' (deriv γ.path s)))).trans ?_
    refine (map_sum _ _ _).trans (Eq.trans ?_ (one_smul ℝ _).symm)
    have h2 : ∀ i, mfderiv 𝓘(ℝ, Fin 4 → ℝ) I γ.coord (p + γ.path s)
        (deriv γ.path s i • Pi.single i 1) = ∑ j, (deriv γ.path s i * γ.matrix (p + γ.path s) i j) •
          e j (γ.coord (p + γ.path s)) := fun i => by
      refine ((map_smul _ (deriv γ.path s i) _).trans (congrArg (deriv γ.path s i • ·)
        (γ.mfderiv_coord (h s) i))).trans (Finset.smul_sum.trans ?_)
      simp only [smul_smul]
    refine (Finset.sum_congr rfl fun i _ => h2 i).trans (Finset.sum_comm.trans ?_)
    exact Finset.sum_congr rfl fun j _ => (Finset.sum_smul ..).symm
  point_zero := by
    show γ.coord (p + γ.path 0) = γ.coord p
    rw [γ.path_zero, add_zero]
  point_one := γ.coord_add_path hp

variable (e) in
/-- The constant path. -/
def SmoothPath.const {x y : M} (h : y = x) : SmoothPath e x y where
  point _ := x
  velocity _ _ := 0
  contMDiff_point := contMDiff_const
  contDiff_velocity _ := contDiff_const
  hasVelocityAt s := by
    refine (hasMFDerivAt_const x s).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    simp only [zero_smul, Finset.sum_const_zero, ContinuousLinearMap.toSpanSingleton_zero]
    rfl
  point_zero := rfl
  point_one := h.symm

theorem SmoothPath.holonomy_const {x : M} (h : (1 : G) • x = x) (A : Fin 4 → M → ℍ[ℝ]) :
    (SmoothPath.const e h).holonomy q A = (q 1)⁻¹ := by
  have h1 : (SmoothPath.const e h).along A = 0 := funext fun s => by
    simp [SmoothPath.along, SmoothPath.const]
  rw [SmoothPath.holonomy, h1, transport_const_zero, mul_one]

/-- A real number and three quaternions with linearly independent imaginary parts. -/
theorem linearIndependent_cons_of_im {r : ℍ[ℝ]} (hr : r = 1 ∨ r = -1) {v : Fin 3 → ℍ[ℝ]}
    (hv : LinearIndependent ℝ fun j => (v j).im) :
    LinearIndependent ℝ (Fin.cons r v : Fin 4 → ℍ[ℝ]) := by
  have h1 : LinearIndependent ℝ v := .of_comp imaginaryPart.toLinearMap hv
  refine linearIndependent_finCons.2 ⟨h1, fun h => ?_⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h
  have h2 : ∑ j, c j • (v j).im = 0 := by
    have h3 : r.im = 0 := by rcases hr with rfl | rfl <;> simp
    rw [← h3, ← hc, ← imaginaryPart_apply, map_sum]
    simp
  have h4 := Fintype.linearIndependent_iff.1 hv c h2
  simp only [h4, zero_smul, Finset.sum_const_zero] at hc
  rcases hr with rfl | rfl <;> simp at hc

theorem PathFamily.holonomy_smoothPath (ht : IsTwist e q) (γ : PathFamily e G) {p : Fin 4 → ℝ}
    (hp : p ∈ γ.box) (h : ∀ s, p + γ.path s ∈ γ.domain) (A : Fin 4 → M → ℍ[ℝ]) :
    (γ.smoothPath hp h).holonomy q A = γ.holonomy q A p :=
  congrArg (· * _) (star_eq_inv_of_norm (ht.norm_eq_one γ.element)).symm

/-- Three loops whose transports have linearly independent imaginary parts are enough, with the
constant path. -/
theorem hasLoops_of_im (ht : IsTwist e q) {n : ℕ} {y : Fin n → M} {g : Fin n → Fin 3 → G}
    (c : ∀ l j, SmoothPath e (y l) (g l j • y l)) {O : Set M} (hc : ∀ l j s, (c l j).point s ∈ O)
    {𝒬 : Set (Fin 4 → M → ℍ[ℝ])}
    (h : ∀ A ∈ 𝒬, ∃ l, LinearIndependent ℝ fun j => ((c l j).holonomy q A).im) :
    HasLoops e q 𝒬 O := by
  let c' : ∀ l (j : Fin 4), SmoothPath e (y l) ((Fin.cons 1 (g l) : Fin 4 → G) j • y l) := fun l =>
    Fin.cases (.const e (one_smul G _)) (c l)
  refine ⟨n, y, _, c', fun l j s => ?_, fun A hA => ?_⟩
  · refine Fin.cases ?_ (fun j => hc l j s) j
    have h1 := hc l 0 0
    rwa [(c l 0).point_zero] at h1
  · obtain ⟨l, hl⟩ := h A hA
    have h1 : (fun j => (c' l j).holonomy q A) = Fin.cons (q 1)⁻¹ fun j => (c l j).holonomy q A :=
      funext (Fin.cases (SmoothPath.holonomy_const (one_smul G _) A) fun _ => rfl)
    refine ⟨l, h1 ▸ linearIndependent_cons_of_im ?_ hl⟩
    rcases ht.apply_one with h2 | h2 <;> rw [h2]
    · exact .inl inv_one
    · exact .inr (by norm_num)

/-- A function with a small integral has a very small one on one of many disjoint sets. -/
theorem exists_setIntegral_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : Integrable f μ) (h0 : ∀ x, 0 ≤ f x) {m : ℕ} {S : Fin m → Set X}
    (hS : ∀ l, MeasurableSet (S l)) (hd : Pairwise fun l l' => Disjoint (S l) (S l')) {ε : ℝ}
    (h : ∫ x, f x ∂μ < m * ε) : ∃ l, ∫ x in S l, f x ∂μ ≤ ε := by
  by_contra! hε
  refine h.not_ge (le_trans ?_ (setIntegral_le_integral hf (ae_of_all _ h0) (s := ⋃ l, S l)))
  rw [integral_iUnion_fintype hS hd fun _ => hf.integrableOn]
  simpa using Finset.card_nsmul_le_sum Finset.univ (fun l => ∫ x in S l, f x ∂μ) ε
    fun l _ => (hε l).le

variable {κ : Type*} {τ : M → ℝ} {Φ : κ → TorusEnd e G} [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [Finite κ]

/-- **Loops on a torus end.**  For all connections of bounded energy which are anti-self-dual at the
times in a set `J`, the segments at enough times in `J` are loops as required. -/
theorem IsTorusTime.exists_hasLoops (h : IsTorusTime τ Φ) (he : IsLocalFrameOn I E ∞ e univ)
    (ht : IsTwist e q) (hq : HasNoInvariants q) (k : κ) :
    ∃ (g : Fin 3 → G) (hg : ∀ j, (Φ k).step (g j) ≠ 0), ∀ E₀ : ℝ, ∃ m : ℕ, ∀ (J : Set ℝ)
      (t : Fin m → ℝ) (h2 : ∀ l, 2 ≤ t l), (∀ l, 5 < t l ∧ Icc (t l - 5) (t l + 5) ⊆ J) →
      (Pairwise fun l l' => 8 < |t l - t l'|) → ∀ (p : Fin m → Fin 4 → ℝ),
      (∀ l, p l ∈ (Φ k).cube (t l)) → ∀ O : Set M,
      (∀ l j s, ((Φ k).segments (h2 l) (hg j)).point (s, p l) ∈ O) →
      HasLoops e q {A | IsConnection I q A ∧ Integrable (energyDensity he A) (frameVolume e) ∧
        ∫ x, energyDensity he A x ∂frameVolume e ≤ E₀ ∧
        ∀ x, τ x ∈ J → ∀ i, selfDualCurvature he A i x = 0} O := by
  obtain ⟨g, hg, ε, hε, h1⟩ := h.exists_linearIndependent_holonomy he ht hq k
  refine ⟨g, hg, fun E₀ => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (E₀ / ε)
  refine ⟨m, fun J t h2 h5 hsep p hp O hpO => ?_⟩
  have hflat : ∀ l j s, p l + ((Φ k).segments (h2 l) (hg j)).path s ∈
      ((Φ k).segments (h2 l) (hg j)).domain := fun l j s => by
    have h3 : (Φ k).step (g j) 0 = 0 := torusPoint_apply_zero _
    show 1 < p l 0 + s * (Φ k).step (g j) 0
    rw [h3, mul_zero, add_zero]
    exact (Φ k).one_lt_of_mem_closure_cube (h2 l) (subset_closure (hp l))
  refine hasLoops_of_im ht (fun l j => ((Φ k).segments (h2 l) (hg j)).smoothPath (hp l)
    (hflat l j)) hpO fun A ⟨hA, hint, hE, hsd⟩ => ?_
  have hm' : ∀ l, MeasurableSet {x | τ x ∈ Icc (t l - 4) (t l + 4)} := fun l =>
    (isClosed_Icc.preimage h.contMDiff.continuous).measurableSet
  obtain ⟨l, hl⟩ := exists_setIntegral_le hint (fun x => energyDensity_nonneg he A x) hm'
    (fun l l' hll' => disjoint_left.2 fun x hx hx' => (hsep hll').not_ge (abs_le.2
      ⟨by linarith [hx.2, hx'.1], by linarith [hx.1, hx'.2]⟩)) (hE.trans_lt ((div_lt_iff₀ hε).1 hm))
  have h3 := h1 A (t l) (h2 l) hA (h5 l).1 (fun x hx => hsd x ((h5 l).2 hx))
    (fun s hs => (setIntegral_mono_set hint.integrableOn (ae_of_all _ fun x =>
      energyDensity_nonneg he A x) (ae_of_all _ fun x hx => ?_)).trans hl) (p l) (hp l)
  · refine ⟨l, ?_⟩
    convert h3 using 3 with j
    exact PathFamily.holonomy_smoothPath ht ((Φ k).segments (h2 l) (hg j)) (hp l) (hflat l j) A
  · have hx' : τ x ∈ Icc (s - 1) (s + 1) := hx
    exact ⟨by linarith [hx'.1, hs.1], by linarith [hx'.2, hs.2]⟩

end FurtherProofs.PropertyP
