/-
Flows on the product with planes that turn the planes far out.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Embedding
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.TraceGradings
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.EvenFunction
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.GrowingFlow

/-!
# Flows that turn the planes

A function on the product with planes that is half the square of the distance far out has a
Hamiltonian flow, which turns the planes there.  It can be cut off in each plane, and changed so
that the points of a small disc in each plane do not move in this plane.

## Main definitions

* `SymplecticKhovanov.planeSum q`: the sum of the values of `q` at the coordinates in the planes.
* `SymplecticKhovanov.radialPotential l`: a function of the distance in one plane.
* `SymplecticKhovanov.pinch β`: the plane, with a disc pinched to a point.
* `SymplecticKhovanov.IsPlaneFlow κ C S R l F`: the flow `F` turns the planes far out.
* `SymplecticKhovanov.IsTurningFlow κ C S R F`: such a flow that can be cut off.

## Main results

* `SymplecticKhovanov.hamiltonianField_snd`: the coordinates of Hamiltonian vectors in the planes.
* `SymplecticKhovanov.exists_isTurningFlow`: the flow of a function.
-/

open Set Filter Function EmbeddedKahler HeegaardFloer SeidelSmith
open scoped ContDiff Manifold Topology InnerProductSpace

noncomputable section

namespace SymplecticKhovanov

variable {d N : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

section Potential

variable {l : ℝ → ℝ} {q : ℂ → ℝ}

/-- The sum of the values of the function `q` at the coordinates in the planes. -/
def planeSum (q : ℂ → ℝ) (p : PlaneSpace E N) : ℝ := ∑ k, q (p.snd k)

theorem contDiff_planeSum (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (planeSum q : PlaneSpace E N → ℝ) :=
  ContDiff.sum fun k _ => hq.comp (contDiff_pi.1 contDiff_planeSnd k)

theorem fderiv_planeSum (hq : Differentiable ℝ q) (p v : PlaneSpace E N) :
    fderiv ℝ (planeSum q) p v = ∑ k, fderiv ℝ q (p.snd k) (v.snd k) := by
  let π : Fin N → PlaneSpace E N →L[ℝ] ℂ := fun k =>
    (EuclideanSpace.proj (𝕜 := ℂ) k).restrictScalars ℝ ∘L
      WithLp.sndL 2 ℝ E (EuclideanSpace ℂ (Fin N))
  have h1 (k : Fin N) : HasFDerivAt (fun p : PlaneSpace E N => q (p.snd k))
      ((fderiv ℝ q (p.snd k)).comp (π k)) p :=
    (hq _).hasFDerivAt.comp p (π k).hasFDerivAt
  have h2 : HasFDerivAt (planeSum q) (∑ k, (fderiv ℝ q (p.snd k)).comp (π k)) p :=
    HasFDerivAt.fun_sum fun k _ => h1 k
  rw [h2.fderiv, sum_apply]
  rfl

/-- The function of the plane that depends on the distance only, with the derivative `l / 2` in its
square. -/
def radialPotential (l : ℝ → ℝ) (ζ : ℂ) : ℝ := (∫ u in (0 : ℝ)..‖ζ‖ ^ 2, l u) / 2

theorem radialPotential_one (ζ : ℂ) : radialPotential 1 ζ = ‖ζ‖ ^ 2 / 2 := by
  simp [radialPotential]

theorem hasFDerivAt_radialPotential (hl : Continuous l) (ζ : ℂ) :
    HasFDerivAt (radialPotential l) (l (‖ζ‖ ^ 2) • innerSL ℝ ζ) ζ := by
  have h1 := HasDerivAt.comp_hasFDerivAt (h₂ := fun x : ℝ => (∫ u in (0 : ℝ)..x, l u) / 2) ζ
    ((hl.integral_hasStrictDerivAt 0 (‖ζ‖ ^ 2)).hasDerivAt.div_const 2) (hasFDerivAt_id ζ).norm_sq
  refine h1.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp
  ring

theorem contDiff_radialPotential (hl : ContDiff ℝ ∞ l) : ContDiff ℝ ∞ (radialPotential l) := by
  have h1 : ContDiff ℝ ∞ fun x : ℝ => ∫ u in (0 : ℝ)..x, l u := contDiff_infty_iff_deriv.2
    ⟨fun x => (hl.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt.differentiableAt, by
      rwa [show deriv (fun x : ℝ => ∫ u in (0 : ℝ)..x, l u) = l from
        funext fun x => (hl.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt.deriv]⟩
  exact (h1.comp (contDiff_id.norm_sq ℝ)).div_const 2

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {G : E → W}

/-- The inner product with a point of one plane. -/
theorem inner_planePoint_single (X : PlaneSpace E N) (k : Fin N) (c : ℂ) :
    ⟪X, planePoint 0 (Pi.single k c)⟫_ℂ = c * (starRingEnd ℂ) (X.snd k) := by
  classical
  simp only [WithLp.prod_inner_apply, PiLp.inner_apply, planePoint]
  rw [Finset.sum_eq_single k (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
  simp

theorem fderiv_comp_fst (hG : Differentiable ℂ G) (p v : PlaneSpace E N) :
    fderiv ℂ (fun p : PlaneSpace E N => G p.fst) p v = fderiv ℂ G p.fst v.fst :=
  DFunLike.congr_fun ((hG p.fst).hasFDerivAt.comp p
    (WithLp.fstL 2 ℂ E (EuclideanSpace ℂ (Fin N))).hasFDerivAt).fderiv v

variable [FiniteDimensional ℂ E] (hG : Differentiable ℂ G) {p : PlaneSpace E N}
  {ℓ : PlaneSpace E N →L[ℝ] ℝ}
include hG

/-- The coordinates in the planes of a Hamiltonian vector. -/
theorem hamiltonianField_snd (k : Fin N) :
    (hamiltonianField (fun p : PlaneSpace E N => G p.fst) p ℓ).snd k =
      ℓ (planePoint 0 (Pi.single k Complex.I)) - ℓ (planePoint 0 (Pi.single k 1)) * Complex.I := by
  have h1 (c : ℂ) := im_inner_hamiltonianField (G := fun p : PlaneSpace E N => G p.fst) (y := p)
    (ℓ := ℓ) (w := planePoint 0 (Pi.single k c))
    ((fderiv_comp_fst hG _ _).trans (map_zero (fderiv ℂ G p.fst)))
  simp only [inner_planePoint_single] at h1
  refine Complex.ext ?_ ?_
  · simp [← h1]
  · simp [← h1]

/-- Functions of the planes do not move the other coordinates. -/
theorem hamiltonianField_fst_eq_zero (h : ∀ a, ℓ (planePoint a 0) = 0) :
    (hamiltonianField (fun p : PlaneSpace E N => G p.fst) p ℓ).fst = 0 := by
  refine eq_zero_of_im_inner (G := G) (y := p.fst)
    ((fderiv_comp_fst hG _ _).symm.trans fderiv_hamiltonianField) fun w hw => ?_
  have h1 := im_inner_hamiltonianField (G := fun p : PlaneSpace E N => G p.fst) (y := p) (ℓ := ℓ)
    (w := planePoint w 0) ((fderiv_comp_fst hG _ _).trans hw)
  rw [h w] at h1
  rw [← h1]
  simp [WithLp.prod_inner_apply, planePoint]

end Potential

/-- A curve is constant if its derivative vanishes near the times at which it is at its start. -/
theorem eq_of_eventually_hasDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ → F}
    (hg : Continuous g) (h : ∀ t, g t = g 0 → ∀ᶠ u in 𝓝 t, HasDerivAt g 0 u) (t : ℝ) :
    g t = g 0 := by
  have h1 : IsClopen {t | g t = g 0} := by
    refine ⟨isClosed_eq hg continuous_const, Metric.isOpen_iff.2 fun t ht => ?_⟩
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff_ball.1 (h t ht)
    refine ⟨ε, hε, fun u hu => Eq.trans ?_ ht⟩
    exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball t ε).isPreconnected
      (fun u hu => (h2 u hu).differentiableAt.differentiableWithinAt) (fun u hu => (h2 u hu).deriv)
      hu (Metric.mem_ball_self hε)
  exact (h1.eq_univ ⟨0, rfl⟩).ge (mem_univ t)

/-- The derivative of a function with compact support is bounded. -/
theorem exists_norm_fderiv_le {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {K : F → F'} (hK : ContDiff ℝ ∞ K)
    (hKc : HasCompactSupport K) : ∃ A, ∀ p, ‖fderiv ℝ K p‖ ≤ A :=
  (hKc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous (hK.continuous_fderiv (by simp))

section Pinch

variable {c : ℂ} (β : ContDiffBump c) {ζ : ℂ} {l : ℝ → ℝ} {q : ℂ → ℝ} {B : ℝ}

/-- The plane, with the smaller disc of the bump function `β` pinched to its centre. -/
def pinch (ζ : ℂ) : ℂ := ζ - β ζ • (ζ - c)

theorem contDiff_pinch : ContDiff ℝ ∞ (pinch β) :=
  contDiff_id.sub (β.contDiff.smul (contDiff_id.sub contDiff_const))

theorem pinch_of_mem (h : ζ ∈ Metric.closedBall c β.rIn) : pinch β ζ = c := by
  rw [pinch, β.one_of_mem_closedBall h, one_smul, sub_sub_cancel]

theorem pinch_of_le (h : β.rOut ≤ dist ζ c) : pinch β ζ = ζ := by
  rw [pinch, β.zero_of_le_dist h, zero_smul, sub_zero]

theorem norm_pinch_le : ‖pinch β ζ‖ ≤ max ‖c‖ ‖ζ‖ := by
  have h1 : pinch β ζ = (1 - β ζ) • ζ + β ζ • c := by
    rw [pinch, smul_sub, sub_smul, one_smul]
    abel
  rw [h1]
  refine (convexOn_norm convex_univ).le_max_of_mem_segment (mem_univ c) (mem_univ ζ)
    (z := (1 - β ζ) • ζ + β ζ • c) ?_
  exact ⟨β ζ, 1 - β ζ, β.nonneg, sub_nonneg.2 β.le_one, by ring, add_comm _ _⟩

theorem hasFDerivAt_radialPotential_pinch (hl : Continuous l) (ζ : ℂ) :
    HasFDerivAt (radialPotential l ∘ pinch β)
      ((l (‖pinch β ζ‖ ^ 2) • innerSL ℝ (pinch β ζ)).comp (fderiv ℝ (pinch β) ζ)) ζ :=
  (hasFDerivAt_radialPotential hl _).comp ζ
    ((contDiff_pinch β).differentiable (by simp) ζ).hasFDerivAt

theorem exists_norm_fderiv_radialPotential_pinch_le (hl : Continuous l)
    (hl' : ∀ u, l u ∈ Icc 0 1) :
    ∃ B, ∀ ζ, ‖fderiv ℝ (radialPotential l ∘ pinch β) ζ‖ ≤ B * (1 + ‖ζ‖) := by
  obtain ⟨A, hA⟩ := exists_norm_fderiv_le (K := fun ζ => β ζ • (ζ - c))
    (β.contDiff.smul (contDiff_id.sub contDiff_const)) β.hasCompactSupport.smul_right
  have h1 (ζ : ℂ) : ‖fderiv ℝ (pinch β) ζ‖ ≤ 1 + A := by
    have h2 : fderiv ℝ (pinch β) ζ =
        ContinuousLinearMap.id ℝ ℂ - fderiv ℝ (fun ζ => β ζ • (ζ - c)) ζ :=
      ((hasFDerivAt_id ζ).sub (((β.contDiff (n := 1)).smul (contDiff_id.sub
        contDiff_const)).differentiable one_ne_zero ζ).hasFDerivAt).fderiv
    rw [h2]
    exact (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le (hA ζ))
  refine ⟨(1 + ‖c‖) * (1 + A), fun ζ => ?_⟩
  have hA0 : 0 ≤ 1 + A := (norm_nonneg _).trans (h1 0)
  rw [(hasFDerivAt_radialPotential_pinch β hl ζ).fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [norm_smul, innerSL_apply_norm, Real.norm_of_nonneg (hl' _).1]
  calc l (‖pinch β ζ‖ ^ 2) * ‖pinch β ζ‖ * ‖fderiv ℝ (pinch β) ζ‖
      ≤ (1 + ‖c‖) * (1 + ‖ζ‖) * (1 + A) := by
        refine mul_le_mul ?_ (h1 ζ) (norm_nonneg _) (by positivity)
        refine (mul_le_of_le_one_left (norm_nonneg _) (hl' _).2).trans
          ((norm_pinch_le β).trans (max_le ?_ ?_))
        · nlinarith [norm_nonneg c, norm_nonneg ζ]
        · nlinarith [norm_nonneg c, norm_nonneg ζ]
    _ = (1 + ‖c‖) * (1 + A) * (1 + ‖ζ‖) := by ring

theorem norm_fderiv_planeSum_le (hq : Differentiable ℝ q)
    (hB : ∀ ζ, ‖fderiv ℝ q ζ‖ ≤ B * (1 + ‖ζ‖)) (p : PlaneSpace E N) :
    ‖fderiv ℝ (planeSum q) p‖ ≤ N * B * (1 + ‖p‖) := by
  have hB0 : 0 ≤ B := by simpa using (norm_nonneg _).trans (hB 0)
  have h1 (v : PlaneSpace E N) (k : Fin N) : ‖v.snd k‖ ≤ ‖v‖ :=
    (PiLp.norm_apply_le v.snd k).trans (WithLp.norm_snd_le _ v)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [fderiv_planeSum hq]
  refine (norm_sum_le_of_le (f := fun k => fderiv ℝ q (p.snd k) (v.snd k)) Finset.univ
    fun k _ => ((fderiv ℝ q (p.snd k)).le_opNorm _).trans (mul_le_mul ((hB _).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right (h1 p k) 1) hB0)) (h1 v k) (norm_nonneg _)
        (by positivity))).trans_eq ?_
  simp [mul_assoc]

end Pinch

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]

/-- The smooth flow `F` on the product with the planes preserves the Kähler form.  Over the points
off `C`, and at the distance `R` in a plane, it moves the planes only.  From this distance on it
turns this plane, with the speeds `l`, and at the points of `S` it does not move in this plane. -/
structure IsPlaneFlow (κ : M × (Fin N → ℂ) → PlaneSpace E N) (C : Set M) (S : Set ℂ) (R : ℝ)
    (l : ℝ → ℝ) (F : ℝ → M × (Fin N → ℂ) → M × (Fin N → ℂ)) : Prop extends
    IsSymplecticFlow (d := d + N) κ F where
  fst_eq : ∀ t p, (p.1 ∉ C ∨ ∃ k, R ≤ ‖p.2 k‖) → (F t p).1 = p.1
  snd_eq_exp : ∀ t p k, R ≤ ‖p.2 k‖ →
    (F t p).2 k = Complex.exp (-(t * l ‖p.2 k‖ : ℝ) * Complex.I) * p.2 k
  snd_eq : ∀ t p k, p.2 k ∈ S → (F t p).2 k = p.2 k
  exists_velocity : ∃ X : M × (Fin N → ℂ) → Fin (d + N) → ℂ,
    ContMDiff 𝓘(ℝ, Fin (d + N) → ℂ) 𝓘(ℝ, Fin (d + N) → ℂ).tangent ∞
      (fun p => (⟨p, X p⟩ : TangentBundle 𝓘(ℝ, Fin (d + N) → ℂ) (M × (Fin N → ℂ)))) ∧
    ∀ t p, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (d + N) → ℂ) (fun t => F t p) t
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (X (F t p)))

/-- The flow `F` turns the planes with the speed one from the distance `R` on, and can be cut off:
up to any distance it agrees with a flow that does not move the planes farther out. -/
structure IsTurningFlow (κ : M × (Fin N → ℂ) → PlaneSpace E N) (C : Set M) (S : Set ℂ) (R : ℝ)
    (F : ℝ → M × (Fin N → ℂ) → M × (Fin N → ℂ)) : Prop extends
    IsPlaneFlow (d := d) κ C S R 1 F where
  exists_cutOff : ∀ R₁, R ≤ R₁ →
    ∃ (l : ℝ → ℝ) (F₁ : ℝ → M × (Fin N → ℂ) → M × (Fin N → ℂ)), ContDiff ℝ ∞ l ∧
      (∀ r, l r ∈ Icc 0 1) ∧ (∀ r, |r| ≤ R₁ → l r = 1) ∧ (∀ r, R₁ + 1 ≤ |r| → l r = 0) ∧
      IsPlaneFlow (d := d) κ C S R l F₁ ∧
      ∀ t x ζ, (∀ k, ‖ζ k‖ ≤ R₁) → F₁ t (x, ζ) = F t (x, ζ)

/-- A Morse function may be changed outside a neighbourhood of the submanifold. -/
theorem IsMorseOn.congr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V P : Set F}
    {f g : F → ℝ} {i : F → ℕ} (hf : IsMorseOn V f P i) (hg : ContDiff ℝ ∞ g)
    (h : ∀ y ∈ V, g =ᶠ[𝓝 y] f) : IsMorseOn V g P i := by
  refine ⟨hg, hf.finite, hf.subset, fun y hy => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · rw [(h y hy).fderiv_eq]
    exact hf.mem_of_forall y hy
  · rw [(h p (hf.subset hp)).fderiv_eq, hf.fderiv_eq_zero p hp]
  · rw [(h p (hf.subset hp)).fderiv.fderiv_eq]
    exact hf.hasIndex p hp

variable [FiniteDimensional ℂ E] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  [FiniteDimensional ℂ W] {G : E → W} {ι : M → E} {s R₀ R ρ : ℝ}
  {f K : PlaneSpace E N → ℝ} {C : Set M} {S : Set ℂ} {l : ℝ → ℝ} {q : ℂ → ℝ}

/-- The flow of the sum of a function with compact support and a function of the planes. -/
theorem exists_isPlaneFlow_add (hY : IsRegularFibre G (range ι)) (hι : IsKahlerEmbedding (d := d) ι)
    (hs : 0 < s) (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K)
    (hK0 : ∀ x ζ, (x ∉ C ∨ ∃ k, R ≤ ‖ζ k‖) → planesEmbedding s N ι (x, ζ) ∉ tsupport K)
    (hKS : ∀ p k, p.snd k ∈ S → ∀ v, fderiv ℝ K p (planePoint 0 (Pi.single k v)) = 0)
    (hq : ContDiff ℝ ∞ q) (hqB : ∃ B, ∀ ζ, ‖fderiv ℝ q ζ‖ ≤ B * (1 + ‖ζ‖)) (hρ : ρ < s * R)
    (hql : ∀ ζ, ρ < ‖ζ‖ → fderiv ℝ q ζ = l (‖ζ‖ ^ 2) • innerSL ℝ ζ) (hS : IsOpen S)
    (hqS : ∀ ζ ∈ S, fderiv ℝ q ζ = 0) :
    ∃ (Φ : ℝ × PlaneSpace E N → PlaneSpace E N) (F : ℝ → M × (Fin N → ℂ) → M × (Fin N → ℂ)),
      IsLevelFlow (fun p => G p.fst) (overPlanes (range ι) N) (fun p => K p + planeSum q p) Φ ∧
      IsPlaneFlow (d := d) (planesEmbedding s N ι) C ((s • ·) ⁻¹' S) R (fun r => l ((s * r) ^ 2))
        F ∧
      ∀ t p, planesEmbedding s N ι (F t p) = Φ (t, planesEmbedding s N ι p) := by
  have hY' := hY.overPlanes N
  have hκ := isKahlerEmbedding_planesEmbedding (N := N) hs hι
  have hr := range_planesEmbedding (N := N) (ι := ι) hs.ne'
  have hH : ContDiff ℝ ∞ fun p : PlaneSpace E N => K p + planeSum q p :=
    hK.add (contDiff_planeSum hq)
  have hqd : Differentiable ℝ q := hq.differentiable (by simp)
  have hHd (p v) : fderiv ℝ (fun p : PlaneSpace E N => K p + planeSum q p) p v =
      fderiv ℝ K p v + ∑ k, fderiv ℝ q (p.snd k) (v.snd k) := by
    rw [fderiv_fun_add (hK.differentiable (by simp) p)
      ((contDiff_planeSum hq).differentiable (by simp) p), add_apply, fderiv_planeSum hqd]
  obtain ⟨A, hA⟩ := exists_norm_fderiv_le hK hKc
  obtain ⟨B, hB⟩ := hqB
  obtain ⟨Φ, hΦ⟩ := hY'.exists_isLevelFlow hH (C := A + N * B) fun p => by
    rw [fderiv_fun_add (hK.differentiable (by simp) p)
      ((contDiff_planeSum hq).differentiable (by simp) p), add_mul]
    refine norm_add_le_of_le ((hA p).trans ?_) (norm_fderiv_planeSum_le hqd hB p)
    exact le_mul_of_one_le_right ((norm_nonneg _).trans (hA p))
      (le_add_of_nonneg_right (norm_nonneg p))
  have hΦ' : IsLevelFlow (fun p : PlaneSpace E N => G p.fst) (range (planesEmbedding s N ι))
      (fun p => K p + planeSum q p) Φ := by rwa [hr]
  have hY'' : IsRegularFibre (fun p : PlaneSpace E N => G p.fst)
      (range (planesEmbedding s N ι)) := by rwa [hr]
  obtain ⟨F, X, hF, hFΦ, hX, hXF⟩ := hΦ'.exists_isSymplecticFlow hY'' hH hκ
  set κ : M × (Fin N → ℂ) → PlaneSpace E N := planesEmbedding s N ι with hκ_def
  -- the velocity in the planes
  let D (y : PlaneSpace E N) (k : Fin N) : ℂ :=
    fderiv ℝ K y (planePoint 0 (Pi.single k Complex.I)) + fderiv ℝ q (y.snd k) Complex.I -
      (fderiv ℝ K y (planePoint 0 (Pi.single k 1)) + fderiv ℝ q (y.snd k) 1) * Complex.I
  have hv (p) (u : ℝ) : HasDerivAt (fun t => κ (F t p)) (hamiltonianField
      (fun p : PlaneSpace E N => G p.fst) (κ (F u p)) (fderiv ℝ (fun p => K p + planeSum q p)
        (κ (F u p)))) u := by
    have h1 := hΦ'.hasDerivAt u (κ p)
    rw [← hFΦ, hΦ'.fderiv_apply _ (mem_range_self _)] at h1
    exact h1.congr_of_eventuallyEq (.of_forall fun t => hFΦ t p)
  have hsingle (y : PlaneSpace E N) (k : Fin N) (v : ℂ) :
      fderiv ℝ (fun p => K p + planeSum q p) y (planePoint 0 (Pi.single k v)) =
        fderiv ℝ K y (planePoint 0 (Pi.single k v)) + fderiv ℝ q (y.snd k) v := by
    have h1 : ∑ j, fderiv ℝ q (y.snd j) ((Pi.single k v : Fin N → ℂ) j) =
        fderiv ℝ q (y.snd k) v := by
      rw [Finset.sum_eq_single k (fun j _ hj => by rw [Pi.single_apply, if_neg hj, map_zero])
        (by simp), Pi.single_eq_same]
    exact (hHd _ _).trans (congrArg _ h1)
  have hD (p) (k : Fin N) (u : ℝ) :
      HasDerivAt (fun t => (κ (F t p)).snd k) (D (κ (F u p)) k) u := by
    have h1 := ((EuclideanSpace.proj (𝕜 := ℂ) k).restrictScalars ℝ ∘L
      WithLp.sndL 2 ℝ E (EuclideanSpace ℂ (Fin N))).hasFDerivAt.comp_hasDerivAt u (hv p u)
    refine h1.congr_deriv ((hamiltonianField_snd hY.differentiable k).trans ?_)
    rw [hsingle, hsingle]
    simp [D]
  have hc (p) : Continuous fun t => κ (F t p) :=
    continuous_iff_continuousAt.2 fun u => (hv p u).continuousAt
  have hsnd (p) (k : Fin N) : (κ p).snd k = s • p.2 k := rfl
  have hnorm (p) (k : Fin N) : ‖(κ p).snd k‖ = s * ‖p.2 k‖ := by
    rw [hsnd, norm_smul, Real.norm_of_nonneg hs.le]
  have hnear (p) (t : ℝ) (h : (F t p).1 ∉ C ∨ ∃ k, R ≤ ‖(F t p).2 k‖) :
      ∀ᶠ u in 𝓝 t, κ (F u p) ∉ tsupport K :=
    (hc p).continuousAt.eventually ((isClosed_tsupport K).isOpen_compl.mem_nhds (hK0 _ _ h))
  have hfar (y : PlaneSpace E N) (k : Fin N) (hy : y ∉ tsupport K) (hk : ρ < ‖y.snd k‖) :
      D y k = -(l (‖y.snd k‖ ^ 2) * Complex.I) * y.snd k := by
    refine Complex.ext ?_ ?_ <;> simp [D, hql _ hk, fderiv_of_notMem_tsupport ℝ hy]
  have hn (p) (k : Fin N) (hk : R ≤ ‖p.2 k‖) (t : ℝ) : ‖(F t p).2 k‖ = ‖p.2 k‖ := by
    have h1 := eq_of_eventually_hasDerivAt (g := fun t => ‖(κ (F t p)).snd k‖ ^ 2)
      (continuous_iff_continuousAt.2 fun u => (hD p k u).continuousAt.norm.pow 2) (fun t ht => ?_) t
    · rw [hF.zero, pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, hnorm, hnorm] at h1
      exact mul_left_cancel₀ hs.ne' h1
    · rw [hF.zero, pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, hnorm, hnorm] at ht
      have h2 := mul_left_cancel₀ hs.ne' ht
      filter_upwards [hnear p t (.inr ⟨k, hk.trans_eq h2.symm⟩),
        (hD p k t).continuousAt.norm.eventually_const_lt (hρ.trans_le ((mul_le_mul_of_nonneg_left
          (hk.trans_eq h2.symm) hs.le).trans_eq (hnorm _ k).symm))] with u hu hu'
      refine (hD p k u).norm_sq.congr_deriv ?_
      rw [hfar _ k hu hu']
      simp
      ring
  have hfst (y : PlaneSpace E N) (hy : y ∉ tsupport K) : (hamiltonianField
      (fun p : PlaneSpace E N => G p.fst) y (fderiv ℝ (fun p => K p + planeSum q p) y)).fst = 0 :=
    hamiltonianField_fst_eq_zero hY.differentiable fun a => by
      rw [hHd, fderiv_of_notMem_tsupport ℝ hy]
      simp [planePoint]
  refine ⟨Φ, F, hΦ, ⟨hF, fun t p h => hι.1.isEmbedding.injective ?_, fun t p k hk => ?_,
    fun t p k hk => ?_, X, hX, hXF⟩, hFΦ⟩
  · refine (eq_of_eventually_hasDerivAt (g := fun t => (κ (F t p)).fst)
      (contDiff_planeFst.continuous.comp (hc p)) (fun t ht => ?_) t).trans (by rw [hF.zero]; rfl)
    rw [hF.zero] at ht
    filter_upwards [hnear p t (h.imp (fun h => hι.1.isEmbedding.injective ht ▸ h)
      fun ⟨k, hk⟩ => ⟨k, (hn p k hk t).symm ▸ hk⟩)] with u hu
    exact ((WithLp.fstL 2 ℝ E (EuclideanSpace ℂ (Fin N))).hasFDerivAt.comp_hasDerivAt u
      (hv p u)).congr_deriv (hfst _ hu)
  · let e (u : ℝ) : ℂ := Complex.exp ((u * l ((s * ‖p.2 k‖) ^ 2) : ℝ) * Complex.I)
    have he (u : ℝ) : HasDerivAt e (l ((s * ‖p.2 k‖) ^ 2) * Complex.I * e u) u := by
      have h1 := (((hasDerivAt_id u).mul_const (l ((s * ‖p.2 k‖) ^ 2))).ofReal_comp.mul_const
        Complex.I).cexp
      refine h1.congr_deriv ?_
      simp only [e, id_eq, one_mul]
      ring
    have h1 := eq_of_eventually_hasDerivAt (g := fun t => e t * (κ (F t p)).snd k)
      (continuous_iff_continuousAt.2 fun u => ((he u).mul (hD p k u)).continuousAt)
      (fun t _ => .of_forall fun u => ((he u).mul (hD p k u)).congr_deriv ?_) t
    · rw [hF.zero, hsnd, hsnd, mul_smul_comm, mul_smul_comm] at h1
      have h2 : e t * (F t p).2 k = p.2 k := by
        simpa [e] using smul_right_injective ℂ hs.ne' h1
      refine Eq.trans ?_ (congrArg (Complex.exp _ * ·) h2)
      rw [← mul_assoc, ← Complex.exp_add]
      simp
    · rw [hfar _ k (hK0 (F u p).1 (F u p).2 (.inr ⟨k, (hn p k hk u).symm ▸ hk⟩)), hnorm, hn p k hk]
      · ring
      · rw [hnorm, hn p k hk]
        exact hρ.trans_le (mul_le_mul_of_nonneg_left hk hs.le)
  · refine smul_right_injective ℂ hs.ne' ?_
    refine (eq_of_eventually_hasDerivAt (g := fun t => (κ (F t p)).snd k)
      (continuous_iff_continuousAt.2 fun u => (hD p k u).continuousAt) (fun t ht => ?_) t).trans
        (by rw [hF.zero]; rfl)
    rw [hF.zero] at ht
    filter_upwards [(hD p k t).continuousAt.eventually (hS.mem_nhds (ht.symm ▸ hk :
      (κ (F t p)).snd k ∈ S))] with u hu
    refine (hD p k u).congr_deriv ?_
    simp [D, hKS _ k hu, hqS _ hu]

/-- **The flow of a function** that is half the square of the distance in the planes from `R₀` on.
The function is made so as well far out in the other directions, and changed near one disc in each
plane, such that the points there do not move in this plane. -/
theorem exists_isTurningFlow (hY : IsRegularFibre G (range ι)) (hι : IsKahlerEmbedding (d := d) ι)
    (hs : 0 < s) (hf : ContDiff ℝ ∞ f) (hf₀ : ∀ p, R₀ ≤ ‖p.snd‖ → f p = ‖p.snd‖ ^ 2 / 2) {c : ℂ}
    {δ : ℝ} (hδ : 0 < δ) (hR : ‖c‖ + 2 * δ < R) (hR₀ : R₀ < s * R) {B : Set E}
    (hB : Bornology.IsBounded B) :
    ∃ (H : PlaneSpace E N → ℝ) (Φ : ℝ × PlaneSpace E N → PlaneSpace E N) (C : Set M)
      (F : ℝ → M × (Fin N → ℂ) → M × (Fin N → ℂ)), ContDiff ℝ ∞ H ∧
      (∀ p, p.fst ∈ B → (∀ k, s * (2 * δ) < dist (p.snd k) (s • c)) → H =ᶠ[𝓝 p] f) ∧
      IsCompact C ∧ IsLevelFlow (fun p => G p.fst) (overPlanes (range ι) N) H Φ ∧
      IsTurningFlow (d := d) (planesEmbedding s N ι) C (Metric.ball c δ) R F ∧
      ∀ t p, planesEmbedding s N ι (F t p) = Φ (t, planesEmbedding s N ι p) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨b, hb0, hb⟩ := hB.exists_pos_norm_lt
  let χ : ContDiffBump (0 : E) := ⟨b, b + 1, hb0, lt_add_one b⟩
  let β : ContDiffBump (s • c) := ⟨s * δ, s * (2 * δ), by positivity,
    mul_lt_mul_of_pos_left (by linarith) hs⟩
  let Ψ (p : PlaneSpace E N) : PlaneSpace E N := planePoint p.fst fun k => pinch β (p.snd k)
  have hΨ : ContDiff ℝ ∞ Ψ := contDiff_planePoint contDiff_planeFst (contDiff_pi.2 fun k =>
    (contDiff_pinch β).comp (contDiff_pi.1 contDiff_planeSnd k))
  have h1 : ContDiff ℝ ∞ (1 : ℝ → ℝ) := contDiff_const
  let g (p : PlaneSpace E N) : ℝ := f p - planeSum (radialPotential 1) p
  let K (p : PlaneSpace E N) : ℝ := χ p.fst * g (Ψ p)
  have hK : ContDiff ℝ ∞ K := (χ.contDiff.comp contDiff_planeFst).mul
    ((hf.sub (contDiff_planeSum (contDiff_radialPotential h1))).comp hΨ)
  set ρ := max R₀ (s * (‖c‖ + 2 * δ)) with hρ_def
  have hρ : ρ < s * R := max_lt hR₀ (mul_lt_mul_of_pos_left hR hs)
  have hout (ζ : ℂ) (h : ρ < ‖ζ‖) : β.rOut < dist ζ (s • c) := by
    have h2 : ‖ζ‖ ≤ ‖ζ - s • c‖ + s * ‖c‖ := by
      simpa [norm_smul, abs_of_pos hs] using norm_add_le (ζ - s • c) (s • c)
    have h3 := (le_max_right _ _).trans_lt h
    change s * (2 * δ) < _
    rw [dist_eq_norm]
    linarith
  let T : Set (PlaneSpace E N) := {p | ‖p.fst‖ ≤ b + 1 ∧ ∀ k, ‖p.snd k‖ ≤ ρ}
  have hT : IsCompact T := by
    have h2 := ((WithLp.prodContinuousLinearEquiv 2 ℝ E (EuclideanSpace ℂ (Fin N))).trans
      ((ContinuousLinearEquiv.refl ℝ E).prodCongr (PiLp.continuousLinearEquiv 2 ℝ fun _ =>
        ℂ))).toHomeomorph.isCompact_preimage.2 ((isCompact_closedBall 0 (b + 1)).prod
          (isCompact_univ_pi fun _ => isCompact_closedBall 0 ρ))
    convert h2 using 1
    ext p
    simp [T]
  have hKT (p) (hp : p ∉ T) : K p = 0 := by
    rcases lt_or_ge (b + 1) ‖p.fst‖ with h | h
    · exact mul_eq_zero_of_left (χ.zero_of_le_dist (by rw [dist_zero_right]; exact h.le)) _
    · obtain ⟨k, hk⟩ : ∃ k, ρ < ‖p.snd k‖ := by
        by_contra! h2
        exact hp ⟨h, h2⟩
      refine mul_eq_zero_of_right _ (sub_eq_zero.2 ?_)
      have h2 : ‖p.snd k‖ ≤ ‖(Ψ p).snd‖ := by
        refine Eq.trans_le ?_ (PiLp.norm_apply_le (Ψ p).snd k)
        exact congrArg norm (pinch_of_le β (hout _ hk).le).symm
      rw [hf₀ _ (((le_max_left _ _).trans hk.le).trans h2), planeSum, EuclideanSpace.norm_sq_eq,
        Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => (radialPotential_one _).symm
  have hK0 (x) (ζ : Fin N → ℂ) (h : x ∉ ι ⁻¹' Metric.closedBall 0 (b + 1) ∨ ∃ k, R ≤ ‖ζ k‖) :
      planesEmbedding s N ι (x, ζ) ∉ tsupport K := fun hx => by
    obtain ⟨h1, h2⟩ := closure_minimal (s := support K) (fun p hp => by_contra fun h =>
      hp (hKT p h)) hT.isClosed hx
    rcases h with h | ⟨k, hk⟩
    · exact h (mem_closedBall_zero_iff.2 h1)
    · have h3 : ‖s • ζ k‖ ≤ ρ := h2 k
      rw [norm_smul, Real.norm_of_nonneg hs.le] at h3
      exact (hρ.trans_le (mul_le_mul_of_nonneg_left hk hs.le)).not_ge h3
  have hKS (p : PlaneSpace E N) (k : Fin N) (hp : p.snd k ∈ Metric.ball (s • c) (s * δ)) (v : ℂ) :
      fderiv ℝ K p (planePoint 0 (Pi.single k v)) = 0 := by
    rw [← (hK.differentiable (by simp) p).lineDeriv_eq_fderiv]
    refine (Filter.EventuallyEq.deriv_eq (f := fun _ => K p) ?_).trans (deriv_const _ _)
    have h2 : ∀ᶠ t : ℝ in 𝓝 0, p.snd k + t • v ∈ Metric.ball (s • c) (s * δ) :=
      (Continuous.tendsto' (f := fun t : ℝ => p.snd k + t • v) (by fun_prop) 0 _
        (by simp)).eventually (Metric.isOpen_ball.mem_nhds hp)
    filter_upwards [h2] with t ht
    have h3 : (p + t • planePoint 0 (Pi.single k v)).fst = p.fst := by simp [planePoint]
    have h4 : Ψ (p + t • planePoint 0 (Pi.single k v)) = Ψ p :=
      congrArg₂ planePoint h3 (funext fun j => by
        change pinch β (p.snd j + t • (Pi.single k v : Fin N → ℂ) j) = _
        obtain rfl | hj := eq_or_ne j k
        · rw [Pi.single_eq_same, pinch_of_mem β (Metric.ball_subset_closedBall ht),
            pinch_of_mem β (Metric.ball_subset_closedBall hp)]
        · rw [Pi.single_apply, if_neg hj, smul_zero, add_zero])
    change χ _ * g _ = χ _ * g _
    rw [h3, h4]
  have hql (l : ℝ → ℝ) (ζ : ℂ) (h : ρ < ‖ζ‖) :
      radialPotential l ∘ pinch β =ᶠ[𝓝 ζ] radialPotential l := by
    filter_upwards [continuousAt_id.dist continuousAt_const |>.eventually_const_lt (hout ζ h)]
      with z hz
    exact congrArg (radialPotential l) (pinch_of_le β hz.le)
  have hqS (l : ℝ → ℝ) (ζ : ℂ) (h : ζ ∈ Metric.ball (s • c) (s * δ)) :
      fderiv ℝ (radialPotential l ∘ pinch β) ζ = 0 := by
    have h2 : radialPotential l ∘ pinch β =ᶠ[𝓝 ζ] fun _ => radialPotential l (s • c) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds h] with z hz
      exact congrArg (radialPotential l) (pinch_of_mem β (Metric.ball_subset_closedBall hz))
    rw [h2.fderiv_eq, fderiv_const_apply]
  have hadd (l : ℝ → ℝ) (hl : ContDiff ℝ ∞ l) (hl' : ∀ u, l u ∈ Icc 0 1) :=
    exists_isPlaneFlow_add hY hι hs hK (HasCompactSupport.intro hT hKT) hK0 hKS
      ((contDiff_radialPotential hl).comp (contDiff_pinch β))
      (exists_norm_fderiv_radialPotential_pinch_le β hl.continuous hl') hρ (fun ζ h => by
        rw [(hql l ζ h).fderiv_eq, (hasFDerivAt_radialPotential hl.continuous ζ).fderiv])
      Metric.isOpen_ball (hqS l)
  have hball : (s • · : ℂ → ℂ) ⁻¹' Metric.ball (s • c) (s * δ) = Metric.ball c δ := by
    ext ζ
    rw [mem_preimage, Metric.mem_ball, Metric.mem_ball, dist_smul₀, Real.norm_of_nonneg hs.le,
      mul_lt_mul_iff_right₀ hs]
  simp only [hball] at hadd
  obtain ⟨Φ, F', hΦ, hF', hΦF⟩ := hadd 1 h1 fun _ => right_mem_Icc.2 zero_le_one
  refine ⟨_, Φ, _, F', hK.add (contDiff_planeSum ((contDiff_radialPotential h1).comp
    (contDiff_pinch β))), fun p hp hpc => ?_, ?_, hΦ, ⟨hF', fun R₁ hR₁ => ?_⟩, hΦF⟩
  · have h2 : ∀ᶠ q : PlaneSpace E N in 𝓝 p, ∀ k, β.rOut < dist (q.snd k) (s • c) :=
      Filter.eventually_all.2 fun k => ((contDiff_pi.1 contDiff_planeSnd
        k).continuous.continuousAt.dist continuousAt_const).eventually_const_lt (hpc k)
    filter_upwards [(contDiff_planeFst.continuous.norm).continuousAt.eventually_lt_const (hb _ hp),
      h2] with q hq hqc
    have h3 : χ q.fst = 1 := χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hq.le)
    have h4 : Ψ q = q := congrArg (planePoint q.fst) (funext fun k => pinch_of_le β (hqc k).le)
    have h5 : planeSum (radialPotential 1 ∘ pinch β) q = planeSum (radialPotential 1) q :=
      Finset.sum_congr rfl fun k _ => congrArg (radialPotential 1) (pinch_of_le β (hqc k).le)
    change χ q.fst * (f (Ψ q) - planeSum (radialPotential 1) (Ψ q)) + _ = _
    rw [h3, h4, h5, one_mul, sub_add_cancel]
  · exact Topology.IsClosedEmbedding.isCompact_preimage ⟨hι.1.isEmbedding, hι.2.1⟩
      (isCompact_closedBall 0 (b + 1))
  have hR₁0 : 0 ≤ R₁ := (by positivity : 0 ≤ ‖c‖ + 2 * δ).trans (hR.le.trans hR₁)
  have hlt : (s * R₁) ^ 2 < (s * (R₁ + 1)) ^ 2 :=
    pow_lt_pow_left₀ (mul_lt_mul_of_pos_left (lt_add_one R₁) hs) (by positivity) two_ne_zero
  let l : ℝ → ℝ := fun u =>
    Real.smoothTransition (((s * (R₁ + 1)) ^ 2 - u) / ((s * (R₁ + 1)) ^ 2 - (s * R₁) ^ 2))
  have hl : ContDiff ℝ ∞ l := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub contDiff_id).div_const _)
  have hl1 : ∀ u ≤ (s * R₁) ^ 2, l u = 1 := fun u hu =>
    Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hlt)).2 (by linarith))
  obtain ⟨Φ₁, F, hΦ₁, hF, hFΦ₁⟩ := hadd l hl fun u =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  refine ⟨_, F, hl.comp ((contDiff_const.mul contDiff_id).pow 2), fun r =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun r hr => hl1 _ ?_,
      fun r hr => Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.2 ?_) (sub_pos.2 hlt).le), hF, fun t x ζ h => ?_⟩
  · rw [sq_le_sq, abs_mul, abs_mul, abs_of_nonneg hR₁0]
    exact mul_le_mul_of_nonneg_left hr (abs_nonneg s)
  · rw [sq_le_sq, abs_mul, abs_mul, abs_of_nonneg (add_nonneg hR₁0 zero_le_one)]
    exact mul_le_mul_of_nonneg_left hr (abs_nonneg s)
  · have h2 (t : ℝ) (k : Fin N) : ‖(F' t (x, ζ)).2 k‖ ≤ R₁ := by
      by_contra! hk
      have h3 := hF'.snd_eq_exp (-t) (F' t (x, ζ)) k (hR₁.trans hk.le)
      rw [← hF'.add, neg_add_cancel, hF'.zero] at h3
      have h4 := congrArg norm h3
      rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul] at h4
      exact hk.not_ge (h4.symm.trans_le (h k))
    have h3 := hΦ₁.eq_of_hasDerivAt (c := fun t => planesEmbedding s N ι (F' t (x, ζ)))
      (fun t => mem_range_self _) (fun t => ?_) t
    · rw [hF'.zero, ← hFΦ₁] at h3
      exact (isKahlerEmbedding_planesEmbedding hs hι).1.isEmbedding.injective h3
    · have h4 := hΦ.hasDerivAt t (planesEmbedding s N ι (x, ζ))
      rw [← hΦF, hΦ.fderiv_apply _ (mem_range_self _)] at h4
      have h5 (k : Fin N) (q : PlaneSpace E N) (hq : q = planesEmbedding s N ι (F' t (x, ζ))) :
          fderiv ℝ (radialPotential l ∘ pinch β) (q.snd k) =
            fderiv ℝ (radialPotential 1 ∘ pinch β) (q.snd k) := by
        rw [(hasFDerivAt_radialPotential_pinch β hl.continuous _).fderiv,
          (hasFDerivAt_radialPotential_pinch β h1.continuous _).fderiv, hl1, Pi.one_apply]
        refine pow_le_pow_left₀ (norm_nonneg _) ((norm_pinch_le β).trans (max_le ?_ ?_)) 2
        · rw [norm_smul, Real.norm_of_nonneg hs.le]
          exact mul_le_mul_of_nonneg_left (by linarith) hs.le
        · rw [hq]
          exact (norm_smul_of_nonneg hs.le _).trans_le (mul_le_mul_of_nonneg_left (h2 t k) hs.le)
      have h6 (l : ℝ → ℝ) (hl : ContDiff ℝ ∞ l) (p : PlaneSpace E N) := fderiv_fun_add
        (hK.differentiable (by simp) p) ((contDiff_planeSum ((contDiff_radialPotential hl).comp
          (contDiff_pinch β))).differentiable (by simp) p)
      refine (h4.congr_of_eventuallyEq (.of_forall fun t => hΦF t _)).congr_deriv (congrArg _ ?_)
      rw [h6 1 h1, h6 l hl]
      refine congrArg (_ + ·) (ContinuousLinearMap.ext fun v => ?_)
      have h7 (l : ℝ → ℝ) (hl : ContDiff ℝ ∞ l) := fderiv_planeSum (((contDiff_radialPotential
        hl).comp (contDiff_pinch β)).differentiable (by simp)) (planesEmbedding s N ι (F' t (x, ζ)))
          v
      rw [h7 1 h1, h7 l hl]
      exact Finset.sum_congr rfl fun k _ => by rw [h5 k _ rfl]

end SymplecticKhovanov
