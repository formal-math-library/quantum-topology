import Canon.Clasper.FramedSurgery
import Canon.Lemmas.Clasper.FramedTubes
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.Gluing

/-!
# Gluing maps of a surgery along parallels and framed surgeries

`Manifold3.ParallelGluing` records the maps of a surgery along solid tori framed by their
parallels, where the old and the new solid tori are open and have infinite radius.  In the official
relation `Clasper.IsFramedSurgery` their radius is one.  The maps of the first notion are exactly
those that present a framed surgery in the official sense for the solid tori of every radius.

## Main results

* `Published2.Links.ParallelGluing.isFramedSurgery_iff`
* `Published2.Links.ParallelGluing.isFramedSurgery`: the case of radius one.
-/

open Set Function Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.ParallelGluing

open Manifold3 Clasper

/-- The solid torus `κ` with the coordinate of its discs multiplied by `R`. -/
def stretch {X : Type*} (κ : ℝ × ℂ → X) (R : ℝ) (q : ℝ × ℂ) : X := κ (q.1, (R : ℂ) * q.2)

theorem stretch_one {X : Type*} (κ : ℝ × ℂ → X) : stretch κ 1 = κ :=
  funext fun q => by simp [stretch]

theorem contDiff_stretch (R : ℝ) : ContDiff ℝ ∞ (stretch (id : ℝ × ℂ → ℝ × ℂ) R) :=
  contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)

/-- A stretch preserves the orientation of `ℝ × ℂ`. -/
theorem preserves_stretch {R : ℝ} (hR : 0 < R) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex) (stretch id R) := by
  intro x
  have hf : HasFDerivAt (stretch id R)
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod ((R : ℂ) • ContinuousLinearMap.snd ℝ ℝ ℂ)) x :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_mul (R : ℂ))
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  rw [hf.fderiv, ContinuousLinearMap.det, det_eq_det_matrix, Matrix.det_fin_three]
  simp [realComplexBasis_zero, realComplexBasis_one, realComplexBasis_two,
    realComplexBasis_repr_zero, realComplexBasis_repr_one, realComplexBasis_repr_two]
  positivity

/-- A stretch undone. -/
theorem stretch_stretch_inv {X : Type*} (κ : ℝ × ℂ → X) {R : ℝ} (hR : 0 < R) (q : ℝ × ℂ) :
    stretch κ R (stretch id R⁻¹ q) = κ q := by
  have h : ((R : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  simp only [stretch, id, Complex.ofReal_inv, mul_inv_cancel_left₀ h]

/-- A point of the solid torus of radius `R` is the stretch of one of the solid torus of radius
one. -/
theorem stretch_inv_mem {R : ℝ} {q : ℝ × ℂ} (h : ‖q.2‖ < R) :
    stretch id R⁻¹ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1 := by
  have hR : 0 < R := (norm_nonneg _).trans_lt h
  refine ⟨mem_univ _, ?_⟩
  rwa [mem_ball_zero_iff, stretch, id, norm_mul, Complex.norm_real, norm_inv, Real.norm_eq_abs,
    abs_of_pos hR, inv_mul_lt_one₀ hR]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {ι : Type*}

/-- Solid tori are smooth when all their stretches are smooth on the solid tori of radius one. -/
theorem contMDiff_iff_stretch {κ : ℝ × ℂ → M} : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ κ ↔
    ∀ R > 0, ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (stretch κ R) (univ ×ˢ ball (0 : ℂ) 1) := by
  constructor
  · exact fun h R _ => (h.comp (contDiff_stretch R).contMDiff).contMDiffOn
  · intro h x
    have hR : 0 < ‖x.2‖ + 1 := by positivity
    rw [← funext (stretch_stretch_inv κ hR)]
    exact ((h _ hR).contMDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds
      (stretch_inv_mem (lt_add_one _)))).comp x (contDiff_stretch _).contMDiff.contMDiffAt

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The cores do not change under stretches. -/
theorem tubeCores_stretch (κ : ι → ℝ × ℂ → M) (I : Set ι) (R : ℝ) :
    GraphClasper.tubeCores (fun c : I => stretch (κ c) R) = coresOn κ I := by
  simp [GraphClasper.tubeCores, coresOn, stretch, iUnion_subtype]

variable [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N]

/-- Solid tori preserve orientation when all their stretches do so on the solid tori of radius
one. -/
theorem preserves_iff_stretch {κ : ℝ × ℂ → M} (hκ : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ κ)
    {o : Manifold.Orientation (𝓡 3) M} :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves o κ ↔
      ∀ R > 0, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1,
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt o
          (stretch κ R) q := by
  have hs : ∀ R, MDifferentiable 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (stretch id R) := fun R =>
    (contDiff_stretch R).contMDiff.mdifferentiable (by simp)
  constructor
  · exact fun h R hR q _ => (h (stretch id R q)).comp (preserves_stretch hR q)
      (hκ.mdifferentiable (by simp) _) (hs R q)
  · intro h x
    have hR : 0 < ‖x.2‖ + 1 := by positivity
    rw [← funext (stretch_stretch_inv κ hR)]
    exact (h _ hR _ (stretch_inv_mem (lt_add_one _))).comp (preserves_stretch (inv_pos.2 hR) x)
      ((hκ.comp (contDiff_stretch _).contMDiff).mdifferentiable (by simp) _) (hs _ x)

/-- Two angles that differ by a multiple of `2π` are the same point of the circle. -/
theorem exp_mul_I_eq_iff {t t' : ℝ} :
    Complex.exp ((t : ℂ) * Complex.I) = Complex.exp ((t' : ℂ) * Complex.I) ↔
      ∃ k : ℤ, t - t' = k * (2 * Real.pi) := by
  rw [← Circle.coe_exp, ← Circle.coe_exp, ← Circle.ext_iff, Circle.exp_eq_exp]
  exact exists_congr fun k => ⟨fun h => by linarith, fun h => by linarith⟩

/-- **Gluing maps along parallels are framed surgeries of every radius.**  A map `f` and new solid
tori `τ` are the maps of a `ParallelGluing` along framed solid tori `κ c`, `c ∈ I`, of infinite
radius exactly when they present `N` as the official framed surgery on `M` along the solid tori
`κ c` of radius `R`, for every `R`. -/
theorem isFramedSurgery_iff [T2Space M] {oM : Manifold.Orientation (𝓡 3) M} {κ : ι → ℝ × ℂ → M}
    {I : Set ι} {oN : Manifold.Orientation (𝓡 3) N} {f : M → N} {τ : ι → ℝ × ℂ → N} :
    (∀ R > 0, IsFramedSurgery oM (fun c : I => stretch (κ c) R) oN f
        fun c : I => stretch (τ c) R) ↔
      (∀ R > 0, IsFramedTubes oM fun c : I => stretch (κ c) R) ∧
        ∃ G : ParallelGluing oM κ I oN, G.map = f ∧ G.tube = τ := by
  have hcores := tubeCores_stretch κ I
  constructor
  · intro h
    have hτ : ∀ c ∈ I, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (τ c) := fun c hc =>
      contMDiff_iff_stretch.2 fun R hR => (h R hR).2.2.2.2.1 ⟨c, hc⟩
    have hglue : ∀ c ∈ I, ∀ t θ u : ℝ, f (κ c (θ, Complex.exp (u - t * Complex.I))) =
        τ c (t, Complex.exp (u + θ * Complex.I)) := fun c hc t θ u => by
      have hR : 0 < 2 * Real.exp u := by positivity
      have h1 := (h _ hR).2.2.2.2.2.2.2.2.2 ⟨c, hc⟩ θ (-t) (1 / 2) ⟨by norm_num, by norm_num⟩
      have h2 : ∀ a : ℝ, ((2 * Real.exp u : ℝ) : ℂ) *
          (((1 / 2 : ℝ) : ℂ) * Complex.exp ((a : ℂ) * Complex.I)) =
            Complex.exp (u + a * Complex.I) := fun a => by
        rw [Complex.exp_add]
        push_cast
        ring
      simp only [stretch, h2, neg_neg] at h1
      rw [← h1]
      push_cast
      ring_nf
    have hold : ∀ c ∈ I, ∀ θ : ℝ, ∀ w : ℂ, w ≠ 0 → κ c (θ, w) ∉ coresOn κ I := by
      intro c hc θ w hw
      have hR : 0 < ‖w‖ + 1 := by positivity
      have h1 := (h _ hR).1.notMem_tubeCores ⟨c, hc⟩ θ (w := (((‖w‖ + 1)⁻¹ : ℝ) : ℂ) * w)
        (mul_ne_zero (Complex.ofReal_ne_zero.2 (inv_ne_zero hR.ne')) hw)
        (mem_ball_zero_iff.1 (stretch_inv_mem (q := (θ, w)) (lt_add_one _)).2).le
      rw [hcores] at h1
      rwa [← stretch_stretch_inv (κ c) hR (θ, w)]
    refine ⟨fun R hR => (h R hR).1, {
      map := f
      tube := τ
      isClosed_cores := hcores 1 ▸ (h 1 one_pos).1.isCompact_tubeCores.isClosed
      contMDiffOn_map := hcores 1 ▸ (h 1 one_pos).2.1
      injOn_map := hcores 1 ▸ (h 1 one_pos).2.2.1
      preservesAt_map := hcores 1 ▸ (h 1 one_pos).2.2.2.1
      contMDiff_old := fun c hc => contMDiff_iff_stretch.2 fun R hR =>
        ((h R hR).1.2.1 ⟨c, hc⟩).mono (prod_mono_right ball_subset_closedBall)
      old_notMem := hold
      contMDiff_tube := hτ
      preserves_tube := fun c hc => (preserves_iff_stretch (hτ c hc)).2 fun R hR =>
        (h R hR).2.2.2.2.2.1 ⟨c, hc⟩
      map_old := hglue
      tube_notMem := fun c hc t => ?_
      tube_periodic := fun c hc t w => ?_
      tube_injective := fun c hc c' hc' t t' w w' hx => ?_
      cover := fun y => ?_ }, rfl, rfl⟩
    · have h1 : stretch (τ c) 1 (t, 0) ∉ _ := (h 1 one_pos).2.2.2.2.2.2.2.1 ⟨c, hc⟩ t
      rwa [hcores, stretch_one] at h1
    · have hR : 0 < ‖w‖ + 1 := by positivity
      rw [← stretch_stretch_inv (τ c) hR (t, w), ← stretch_stretch_inv (τ c) hR (t + _, w)]
      exact ((h _ hR).2.2.2.2.2.2.1 ⟨c, hc⟩ ⟨c, hc⟩ _ (stretch_inv_mem (lt_add_one _)) _
        (stretch_inv_mem (lt_add_one _))).2 ⟨rfl, rfl, exp_mul_I_eq_iff.2
          ⟨1, by simp [stretch]⟩⟩
    · have hR : 0 < ‖w‖ + ‖w'‖ + 1 := by positivity
      rw [← stretch_stretch_inv (τ c) hR, ← stretch_stretch_inv (τ c') hR] at hx
      obtain ⟨h1, h2, h3⟩ := ((h _ hR).2.2.2.2.2.2.1 ⟨c, hc⟩ ⟨c', hc'⟩ _
        (stretch_inv_mem (by linarith [norm_nonneg w'])) _
        (stretch_inv_mem (by linarith [norm_nonneg w]))).1 hx
      exact ⟨congrArg Subtype.val h1,
        mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (inv_ne_zero hR.ne')) h2, exp_mul_I_eq_iff.1 h3⟩
    · rcases (h 1 one_pos).2.2.2.2.2.2.2.2.1.ge (mem_univ y) with hy | hy
      · exact Or.inl (hcores 1 ▸ hy)
      · obtain ⟨⟨c, hc⟩, ⟨t, w⟩, -, hy⟩ := mem_iUnion.1 hy
        obtain rfl : τ c (t, w) = y := (congrFun (stretch_one (τ c)) (t, w)).symm.trans hy
        by_cases hw : w = 0
        · exact Or.inr ⟨c, hc, t, by rw [hw]⟩
        · refine Or.inl ⟨_, hold c hc w.arg _ (Complex.exp_ne_zero _),
            (hglue c hc t w.arg (Real.log ‖w‖)).trans ?_⟩
          rw [← Complex.log, Complex.exp_log hw]
  · rintro ⟨hκ, G, rfl, rfl⟩ R hR
    refine ⟨hκ R hR, ?_⟩
    rw [IsTubeRegluing, hcores R]
    refine ⟨G.contMDiffOn_map, G.injOn_map, G.preservesAt_map, fun c => ?_, fun c => ?_,
      fun c c' q hq q' hq' => ?_, fun c s => ?_, ?_, fun c t φ r hr => ?_⟩
    · exact contMDiff_iff_stretch.1 (G.contMDiff_tube c c.2) R hR
    · exact (preserves_iff_stretch (G.contMDiff_tube c c.2)).1 (G.preserves_tube c c.2) R hR
    · constructor
      · intro hx
        obtain ⟨h1, h2, h3⟩ := G.tube_injective c c.2 c' c'.2 _ _ _ _ hx
        exact ⟨Subtype.ext h1, mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hR.ne') h2,
          exp_mul_I_eq_iff.2 h3⟩
      · rintro ⟨rfl, h2, h3⟩
        obtain ⟨k, hk⟩ := exp_mul_I_eq_iff.1 h3
        have hp : Periodic (fun t => G.tube c (t, (R : ℂ) * q'.2)) (2 * Real.pi) := fun t =>
          G.tube_periodic c c.2 t _
        show G.tube c (q.1, (R : ℂ) * q.2) = G.tube c (q'.1, (R : ℂ) * q'.2)
        rw [h2, show q.1 = q'.1 + k * (2 * Real.pi) by linarith]
        exact hp.int_mul k q'.1
    · have h1 := G.tube_notMem c c.2 s
      simpa [stretch] using h1
    · refine eq_univ_of_forall fun y => ?_
      rcases G.cover y with hy | ⟨c, hc, t, rfl⟩
      · exact Or.inl hy
      · exact Or.inr (mem_iUnion.2 ⟨⟨c, hc⟩, (t, 0), ⟨mem_univ _, by simp⟩, by simp [stretch]⟩)
    · have hRr : 0 < R * r := mul_pos hR hr.1
      have h1 := G.map_old c c.2 (-φ) t (Real.log (R * r))
      have h2 : ∀ a : ℝ, (R : ℂ) * ((r : ℂ) * Complex.exp ((a : ℂ) * Complex.I)) =
          Complex.exp ((Real.log (R * r) : ℝ) + a * Complex.I) := fun a => by
        rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hRr]
        push_cast
        ring
      simp only [stretch, h2]
      rw [← h1]
      push_cast
      ring_nf

/-- The maps of a surgery along the parallels of framed solid tori present the new manifold as the
official framed surgery along the solid tori of radius one. -/
theorem isFramedSurgery [T2Space M] {oM : Manifold.Orientation (𝓡 3) M} {κ : ι → ℝ × ℂ → M}
    {I : Set ι} {oN : Manifold.Orientation (𝓡 3) N} (G : ParallelGluing oM κ I oN)
    (hκ : ∀ R > 0, IsFramedTubes oM fun c : I => stretch (κ c) R) :
    IsFramedSurgery oM (fun c : I => κ c) oN G.map fun c : I => G.tube c := by
  simpa only [stretch_one] using isFramedSurgery_iff.2 ⟨hκ, G, rfl, rfl⟩ 1 one_pos

end Published2.Links.ParallelGluing

end
