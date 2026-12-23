/-
Thin solid tori with prescribed derivatives along their circles.
-/
import Canon.Lemmas.Knot.ProductCurve
import Canon.Lemmas.Knot.TubeExistence
import Canon.Lemmas.Knot.TubeTwist
import Canon.Lemmas.Links2.LevelDiagram.Curve
import Canon.Published2.LevelDiagram.FramedLink

/-!
# Thin solid tori

The discs of a framed link can be reparametrised.  In `ℝ³` discs that are transverse to the circles
of a link become a framed link, with the same derivatives along the circles, when they are made
small.

## Main results

* `Published2.Links.LevelDiagram.isFramedLink_comp_disc`: reparametrised discs.
* `Published2.Links.LevelDiagram.isFramedLink_twist`: turned solid tori.
* `Published2.Links.LevelDiagram.exists_tube`: framed links as tubular neighbourhoods of links.
* `Published2.Links.LevelDiagram.exists_isFramedLink_thin`: thin solid tori.
-/

open scoped Manifold ContDiff
open Function

noncomputable section

namespace Published2.Links.LevelDiagram

open Published2.LevelDiagram

section Disc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- The differential of a map of `ℝ × ℂ` after a change of the second variable. -/
theorem mfderiv_comp_disc {f : ℝ × ℂ → M} (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) I ∞ f)
    {g : ℂ → ℂ} {g' : ℂ →L[ℝ] ℂ} {p : ℝ × ℂ} (hg : HasFDerivAt g g' p.2) (v : ℝ × ℂ) :
    mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) I (fun q : ℝ × ℂ => f (q.1, g q.2)) p v =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) I f (p.1, g p.2) (v.1, g' v.2) := by
  have h1 : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (Prod.map id g) p
      ((ContinuousLinearMap.id ℝ ℝ).prodMap g') := by
    have h := (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) p.1).prodMap hg.hasMFDerivAt
    rwa [mfderiv_id, hg.hasMFDerivAt.mfderiv] at h
  have h2 := HasMFDerivAt.comp p ((hf.mdifferentiable (by simp)) (p.1, g p.2)).hasMFDerivAt h1
  exact congrArg (fun φ : ℝ × ℂ →L[ℝ] E => φ v) h2.mfderiv

/-- The vectors of a map of `ℝ × ℂ` in the direction of the discs after a change of the second
variable. -/
theorem tangentMap_comp_disc {f : ℝ × ℂ → M} (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) I ∞ f)
    {g : ℂ → ℂ} {g' : ℂ →L[ℝ] ℂ} {w : ℂ} (hg : HasFDerivAt g g' w) (t : ℝ) (v : ℂ) :
    tangentMap (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) I (fun q : ℝ × ℂ => f (q.1, g q.2)) ⟨(t, w), (0, v)⟩ =
      tangentMap (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) I f ⟨(t, g w), (0, g' v)⟩ :=
  congrArg (fun x : E => (⟨f (t, g w), x⟩ : TangentBundle I M))
    (mfderiv_comp_disc hf (p := (t, w)) hg (0, v))

/-- A framed link with reparametrised discs. -/
theorem isFramedLink_comp_disc {Y : Set M} {T : Fin n → ℝ × ℂ → M} (h : IsFramedLink I Y T)
    {g : Fin n → ℂ → ℂ} (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hinj : ∀ i, Injective (g i))
    (hd : ∀ i w, Injective (fderiv ℝ (g i) w)) :
    IsFramedLink I Y fun i p => T i (p.1, g i p.2) where
  contMDiff i := (h.contMDiff i).comp (contMDiff_id.prodMap (hg i).contMDiff)
  periodic i t w := h.periodic i t _
  mfderiv_injective i p := fun v w hvw => by
    have hp := ((hg i).differentiable (by simp) p.2).hasFDerivAt
    have e : ((Prod.fst (α := ℝ) (β := ℂ) v, fderiv ℝ (g i) p.2 (Prod.snd (α := ℝ) (β := ℂ) v)) :
        ℝ × ℂ) =
          (Prod.fst (α := ℝ) (β := ℂ) w, fderiv ℝ (g i) p.2 (Prod.snd (α := ℝ) (β := ℂ) w)) :=
      h.mfderiv_injective i (p.1, g i p.2) ((mfderiv_comp_disc (h.contMDiff i) hp v).symm.trans
        (hvw.trans (mfderiv_comp_disc (h.contMDiff i) hp w)))
    exact Prod.ext (α := ℝ) (β := ℂ) (Prod.mk.inj e).1 (hd i p.2 (Prod.mk.inj e).2)
  injective i j s t w w' e := by
    obtain ⟨rfl, h1, h2⟩ := h.injective i j s t _ _ e
    exact ⟨rfl, hinj i h1, h2⟩
  mem i p := h.mem i _

/-- The solid tori of a framed link, turned `k i` times along the circles. -/
theorem isFramedLink_twist {Y : Set M} {T : Fin n → ℝ × ℂ → M} (h : IsFramedLink I Y T)
    (k : Fin n → ℤ) : IsFramedLink I Y fun i p => T i (Knot.Tube.twistMap (k i) p) where
  contMDiff i := (h.contMDiff i).comp (Knot.Tube.contMDiff_twistMap (k i))
  periodic i t w := by
    have e : Complex.exp (k i * ((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp (k i * (t : ℂ) * Complex.I) :=
      Complex.exp_eq_exp_iff_exists_int.2 ⟨k i, by push_cast; ring⟩
    simp only [Knot.Tube.twistMap, e]
    exact h.periodic i t _
  mfderiv_injective i p := by
    have e := mfderiv_comp p
      ((h.contMDiff i).mdifferentiable (by simp) (Knot.Tube.twistMap (k i) p))
      ((Knot.Tube.contMDiff_twistMap (k i)).mdifferentiable (by simp) p)
    change Injective (mfderiv _ _ (T i ∘ Knot.Tube.twistMap (k i)) p)
    rw [e]
    exact (h.mfderiv_injective i _).comp (Knot.Tube.mfderiv_twistMap_injective (k i) p)
  injective i j s t w w' e := by
    obtain ⟨rfl, h1, m, hm⟩ := h.injective i j s t _ _ e
    have e1 : Complex.exp (k i * (s : ℂ) * Complex.I) = Complex.exp (k i * (t : ℂ) * Complex.I) :=
      Complex.exp_eq_exp_iff_exists_int.2 ⟨k i * m, by
        rw [eq_add_of_sub_eq hm]
        push_cast
        ring⟩
    rw [e1] at h1
    exact ⟨rfl, mul_left_cancel₀ (Complex.exp_ne_zero _) h1, m, hm⟩
  mem i p := h.mem i _

/-- In a three-manifold a framed link is a tubular neighbourhood of the link of its circles. -/
theorem exists_tube {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M] {Y : Set M} {T : Fin n → ℝ × ℂ → M}
    (h : IsFramedLink (𝓡 3) Y T) : ∃ (L : Knot.Link (𝓡 3) M n) (U : Knot.Tube L), U.toFun = T :=
  ⟨{  toFun i t := T i (t, 0)
      contMDiff' i := contMDiff_comp_curve (h.contMDiff i) contDiff_id contDiff_const
      periodic' i t := h.periodic i t 0
      mfderiv_ne_zero' i t := mfderiv_comp_curve_ne_zero (h.contMDiff i) (hasDerivAt_id t)
        (hasDerivAt_const t 0) (by simp) (h.mfderiv_injective i _)
      injective' i j s t e := ⟨(h.injective i j s t 0 0 e).1, (h.injective i j s t 0 0 e).2.2⟩ },
    ⟨T, h.contMDiff, h.periodic, h.mfderiv_injective, h.injective, fun _ _ => rfl⟩, rfl⟩

end Disc

/-- The plane, shrunk along the rays to the disc of radius `ε`, with derivative one at the centre.
-/
def thin (ε : ℝ) (w : ℂ) : ℂ := OpenPartialHomeomorph.univBall (0 : ℂ) ε (ε⁻¹ • w)

variable {ε : ℝ}

theorem thin_eq (hε : 0 < ε) (w : ℂ) : thin ε w = (√(1 + ‖ε⁻¹ • w‖ ^ 2))⁻¹ • w := by
  rw [thin, OpenPartialHomeomorph.univBall, dif_pos hε]
  change ε • OpenPartialHomeomorph.univUnitBall (ε⁻¹ • w) +ᵥ (0 : ℂ) = _
  rw [OpenPartialHomeomorph.univUnitBall_apply, smul_smul, smul_smul, vadd_eq_add, add_zero,
    mul_right_comm, mul_inv_cancel₀ hε.ne', one_mul]

/-- Rays are kept. -/
theorem exists_thin_eq_smul (hε : 0 < ε) (w : ℂ) : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ thin ε w = r • w :=
  ⟨_, inv_pos.2 (Real.sqrt_pos.2 (by positivity)), inv_le_one_of_one_le₀ (Real.one_le_sqrt.2
    (le_add_of_nonneg_right (sq_nonneg _))), thin_eq hε w⟩

theorem contDiff_thin (ε : ℝ) : ContDiff ℝ ∞ (thin ε) :=
  OpenPartialHomeomorph.contDiff_univBall.comp (contDiff_const_smul _)

theorem hasFDerivAt_thin (hε : 0 < ε) : HasFDerivAt (thin ε) (ContinuousLinearMap.id ℝ ℂ) 0 := by
  have h1 : DifferentiableAt ℝ (fun w : ℂ => (√(1 + ‖ε⁻¹ • w‖ ^ 2))⁻¹) 0 := by
    have h2 : DifferentiableAt ℝ (fun w : ℂ => 1 + ‖ε⁻¹ • w‖ ^ 2) 0 :=
      (((differentiable_id.const_smul ε⁻¹).norm_sq ℝ).const_add 1) 0
    exact (h2.sqrt (by simp)).inv (by simp)
  have h3 := h1.hasFDerivAt.smul (hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ))
  have e : thin ε = fun w : ℂ => (√(1 + ‖ε⁻¹ • w‖ ^ 2))⁻¹ • id w := funext (thin_eq hε)
  rw [e]
  refine h3.congr_fderiv ?_
  ext
  simp

theorem thin_zero (ε : ℝ) : thin ε 0 = 0 := by
  simp [thin]

/-- **Thin solid tori.** Let smooth maps of `ℝ × ℂ` to `ℝ³`, of period `2π` in the first variable,
have injective differentials along the circles `t ↦ Φ i (t, 0)`, which are disjoint, embedded and
lie in an open set. Then they become a framed link in the open set when the discs are made small. -/
theorem exists_isFramedLink_thin {n : ℕ} {Φ : Fin n → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (hΦ : ∀ i, ContDiff ℝ ∞ (Φ i)) (hper : ∀ i t w, Φ i (t + 2 * Real.pi, w) = Φ i (t, w))
    (hcore : ∀ i j s t, Φ i (s, 0) = Φ j (t, 0) → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hd : ∀ i t, Injective (fderiv ℝ (Φ i) (t, 0))) {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : IsOpen U) (hΦU : ∀ i t, Φ i (t, 0) ∈ U) :
    ∃ ε > 0, IsFramedLink (𝓡 3) U fun i p => Φ i (p.1, thin ε p.2) := by
  have hder : ∀ i t, deriv (fun t => Φ i (t, 0)) t = fderiv ℝ (Φ i) (t, 0) (1, 0) := fun i t => by
    have h1 : HasDerivAt (fun t : ℝ => (t, (0 : ℂ))) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ))
    exact (((hΦ i).differentiable (by simp) (t, 0)).hasFDerivAt.comp_hasDerivAt t h1).deriv
  let L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n :=
    Knot.Link.ofContDiff (fun i t => Φ i (t, 0))
      (fun i => (hΦ i).comp (contDiff_id.prodMk contDiff_const)) (fun i t => hper i t 0)
      (fun i t h0 => by
        rw [hder] at h0
        simpa using hd i t (h0.trans (map_zero _).symm)) hcore
  have hfin : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex,
      finrank_euclideanSpace_fin]
  have h1 : ∀ i, ∃ δ > 0, ∀ t w, ‖w‖ < δ → Φ i (t, w) ∈ U := fun i =>
    ThinTube.exists_pos_forall_mem (hΦ i).continuous (hper i) hU (hΦU i)
  choose δ hδ hδU using h1
  obtain ⟨δ₀, hδ₀, hle⟩ : ∃ δ₀ > 0, ∀ i, δ₀ ≤ δ i := by
    rcases isEmpty_or_nonempty (Fin n) with h | h
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min δ
      exact ⟨_, hδ i₀, hi₀⟩
  obtain ⟨ε, hε, hεδ, T, hT⟩ := Knot.Tube.exists_eq_comp_univBall L Φ hΦ hper (fun _ _ => rfl)
    (fun i t => ⟨(LinearMap.linearEquivOfInjective (fderiv ℝ (Φ i) (t, 0) : ℝ × ℂ →ₗ[ℝ] _) (hd i t)
      hfin).toContinuousLinearEquiv, rfl⟩) hδ₀
  have h2 : IsFramedLink (𝓡 3) U fun i => T i :=
    ⟨T.contMDiff, T.periodic, T.mfderiv_injective, T.injective', fun i p => by
      rw [hT]
      exact hδU i _ _ ((mem_ball_zero_iff.1 (ThinTube.univBall_mem_ball hε p.2)).trans_le
        (hεδ.trans (hle i)))⟩
  let σ : ℂ →L[ℝ] ℂ := ε⁻¹ • ContinuousLinearMap.id ℝ ℂ
  have h3 : Injective σ := smul_right_injective ℂ (inv_ne_zero hε.ne')
  have h4 := isFramedLink_comp_disc h2 (g := fun _ => σ) (fun _ => σ.contDiff) (fun _ => h3)
    fun _ w => by rwa [σ.fderiv]
  refine ⟨ε, hε, ?_⟩
  convert h4 using 3 with i p
  exact (hT i (p.1, σ p.2)).symm

end Published2.Links.LevelDiagram
