/-
A map of a three-manifold that displaces the cores of a tube inside the tube.
-/
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Knot.TubeUnique
import Canon.Lemmas.Manifold.LocalRightInverse
import Canon.Lemmas.Port.Analysis.SmoothTransitionSlope
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The displacement of the binding

A smooth loop of vectors of the plane displaces the core of a solid torus: a torus eight times as
thick as the vectors are long is translated, and the translation fades out so slowly that nothing
is folded.

## Main results

* `FurtherProofs.ContactClass.contMDiff_fibrePush_family`,
  `FurtherProofs.ContactClass.injective_mfderiv_fibrePush`: smooth fibrewise maps of the tubes.
* `FurtherProofs.ContactClass.exists_tube_displacement`: the displacement.
* `FurtherProofs.ContactClass.exists_tube_displacement_isotopy`: it is the end of an isotopy.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-! ### Smooth fibrewise maps of the tubes -/

section Push

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} (T : Knot.Tube L) {φ : Fin n → ℝ → ℂ → ℂ}

/-- Fibrewise injective maps give an injective map of the manifold. -/
theorem injective_fibrePush (hφ : ∀ i t w, φ i (t + 2 * Real.pi) w = φ i t w)
    (hinj : ∀ i t, Injective (φ i t)) : Injective (T.fibrePush φ) := by
  intro x y h
  by_cases hx : ∃ i, ∃ p : ℝ × ℂ, T i p = x <;> by_cases hy : ∃ i, ∃ p : ℝ × ℂ, T i p = y
  · obtain ⟨i, ⟨t, w⟩, rfl⟩ := hx
    obtain ⟨j, ⟨s, z⟩, rfl⟩ := hy
    rw [T.fibrePush_apply hφ, T.fibrePush_apply hφ] at h
    obtain ⟨rfl, h1, k, hk⟩ := T.injective h
    have hper : Periodic (fun s => φ i s z) (2 * Real.pi) := fun s => hφ i s z
    have h2 : φ i t z = φ i s z := by
      have h3 : φ i (s + k * (2 * Real.pi)) z = φ i s z := hper.int_mul k s
      rw [← h3, ← hk, add_sub_cancel]
    exact T.apply_eq_iff.2 ⟨rfl, hinj i t (h1.trans h2.symm), k, hk⟩
  · obtain ⟨i, ⟨t, w⟩, rfl⟩ := hx
    rw [T.fibrePush_apply hφ, T.fibrePush_of_forall_ne φ fun j p hp => hy ⟨j, p, hp⟩] at h
    exact absurd ⟨i, _, h⟩ hy
  · obtain ⟨i, ⟨t, w⟩, rfl⟩ := hy
    rw [T.fibrePush_apply hφ, T.fibrePush_of_forall_ne φ fun j p hp => hx ⟨j, p, hp⟩] at h
    exact absurd ⟨i, _, h.symm⟩ hx
  · rwa [T.fibrePush_of_forall_ne φ fun j p hp => hx ⟨j, p, hp⟩,
      T.fibrePush_of_forall_ne φ fun j p hp => hy ⟨j, p, hp⟩] at h

/-- Away from the tubes a family of fibrewise maps is the identity near every point. -/
private theorem eventually_fibrePush_eq [T2Space M] {ι : Type*} {φ : ι → Fin n → ℝ → ℂ → ℂ}
    (hφ : ∀ s i t w, φ s i (t + 2 * Real.pi) w = φ s i t w) {R : ℝ}
    (hR : ∀ s i t w, R ≤ ‖w‖ → φ s i t w = w) {x : M} (hx : ¬ ∃ i, ∃ p : ℝ × ℂ, T i p = x) :
    ∀ᶠ y in 𝓝 x, ∀ s, T.fibrePush (φ s) y = y := by
  have hC : IsClosed (⋃ i, T i '' (univ ×ˢ Metric.closedBall (0 : ℂ) R)) :=
    (isCompact_iUnion fun i => T.isCompact_image_closedBall i R).isClosed
  refine mem_of_superset (hC.isOpen_compl.mem_nhds fun hxC => ?_) fun y hy s =>
    T.fibrePush_of_notMem (hφ s) (R := fun _ => R) (hR s) fun hy' => hy ?_
  · obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 hxC
    exact hx ⟨i, p, hp⟩
  · obtain ⟨i, p, ⟨-, hp⟩, rfl⟩ := mem_iUnion.1 hy'
    exact mem_iUnion.2 ⟨i, p, ⟨mem_univ _, Metric.ball_subset_closedBall hp⟩, rfl⟩

/-- A smooth family of fibrewise maps that are the identity far out gives a smooth family of maps
of the manifold. -/
theorem contMDiff_fibrePush_family [T2Space M] {φ : ℝ → Fin n → ℝ → ℂ → ℂ}
    (hφ : ∀ s i t w, φ s i (t + 2 * Real.pi) w = φ s i t w)
    (hs : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => φ q.1 i q.2.1 q.2.2) {R : ℝ}
    (hR : ∀ s i t w, R ≤ ‖w‖ → φ s i t w = w) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => T.fibrePush (φ p.1) p.2 := by
  rintro ⟨s, x⟩
  by_cases hx : ∃ i, ∃ p : ℝ × ℂ, T i p = x
  · obtain ⟨i, p, rfl⟩ := hx
    obtain ⟨g, hgp, hg, hTg⟩ := Manifold.exists_contMDiffAt_rightInverse (by simp)
      (T.contMDiff_self i p) (T.mfderiv_self_bijective i p)
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℂ) (𝓡 3) ∞ fun q : ℝ × ℝ × ℂ =>
        T i (q.2.1, φ q.1 i q.2.1 q.2.2) :=
      (T.contMDiff_self i).comp ((contDiff_fst.comp contDiff_snd).prodMk (hs i)).contMDiff
    refine ((h1 (s, g (T i p))).comp (s, T i p)
      (contMDiffAt_fst.prodMk_space (hg.comp (s, T i p) contMDiffAt_snd))).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually hTg] with q hq
    rw [comp_apply, ← T.fibrePush_apply (hφ q.1)]
    exact congrArg _ hq.symm
  · exact contMDiffAt_snd.congr_of_eventuallyEq
      (continuousAt_snd.eventually (eventually_fibrePush_eq T hφ hR hx) |>.mono fun y hy => hy _)

/-- Smooth fibrewise maps that are the identity far out give a smooth map of the manifold. -/
theorem contMDiff_fibrePush [T2Space M] (hφ : ∀ i t w, φ i (t + 2 * Real.pi) w = φ i t w)
    (hs : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℂ => φ i q.1 q.2) {R : ℝ}
    (hR : ∀ i t w, R ≤ ‖w‖ → φ i t w = w) : ContMDiff (𝓡 3) (𝓡 3) ∞ (T.fibrePush φ) :=
  (contMDiff_fibrePush_family T (fun _ => hφ) (fun i => (hs i).comp contDiff_snd)
    fun _ => hR).comp ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)

/-- Fibrewise immersions that are the identity far out give an immersion of the manifold. -/
theorem injective_mfderiv_fibrePush [T2Space M]
    (hφ : ∀ i t w, φ i (t + 2 * Real.pi) w = φ i t w)
    (hs : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℂ => φ i q.1 q.2) {R : ℝ}
    (hR : ∀ i t w, R ≤ ‖w‖ → φ i t w = w)
    (hinj : ∀ i p, Injective (fderiv ℝ (fun q : ℝ × ℂ => (q.1, φ i q.1 q.2)) p)) (x : M) :
    Injective (mfderiv (𝓡 3) (𝓡 3) (T.fibrePush φ) x) := by
  by_cases hx : ∃ i, ∃ p : ℝ × ℂ, T i p = x
  · obtain ⟨i, p, rfl⟩ := hx
    have hP : ContDiff ℝ ∞ fun q : ℝ × ℂ => (q.1, φ i q.1 q.2) := contDiff_fst.prodMk (hs i)
    have h1 := mfderiv_comp p
      ((contMDiff_fibrePush T hφ hs hR).mdifferentiable (by simp) (T i p))
      ((T.contMDiff_self i).mdifferentiable (by simp) p)
    have h2 := mfderiv_comp p ((T.contMDiff_self i).mdifferentiable (by simp) (p.1, φ i p.1 p.2))
      (hP.contMDiff.mdifferentiable (by simp) p)
    have h3 : T.fibrePush φ ∘ T i = T i ∘ fun q : ℝ × ℂ => (q.1, φ i q.1 q.2) :=
      funext fun q => T.fibrePush_apply hφ i q.1 q.2
    rw [h3, h2] at h1
    have h4 : ∀ u, mfderiv (𝓡 3) (𝓡 3) (T.fibrePush φ) (T i p)
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p u) =
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (p.1, φ i p.1 p.2)
            (fderiv ℝ (fun q : ℝ × ℂ => (q.1, φ i q.1 q.2)) p u) := fun u => by
      have h := congrArg (fun A => A u) h1
      rw [mfderiv_eq_fderiv] at h
      exact h.symm
    intro v v' hv
    obtain ⟨u, rfl⟩ := (T.mfderiv_self_bijective i p).2 v
    obtain ⟨u', rfl⟩ := (T.mfderiv_self_bijective i p).2 v'
    rw [h4, h4] at hv
    rw [hinj i p ((T.mfderiv_self_bijective i _).1 hv)]
  · have h : T.fibrePush φ =ᶠ[𝓝 x] id :=
      (eventually_fibrePush_eq T (fun _ : Unit => hφ) (fun _ => hR) hx).mono fun y hy => hy ()
    rw [h.mfderiv_eq, mfderiv_id]
    exact injective_id

end Push

/-! ### The displacement -/

variable {ε : ℝ}

/-- The factor by which a displacement fades. -/
private def tubeFade (ε s : ℝ) : ℝ := Real.smoothTransition (2 - s / (8 * ε))

private theorem contDiff_tubeFade (ε : ℝ) : ContDiff ℝ ∞ (tubeFade ε) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const _))

private theorem tubeFade_eq_one (hε : 0 < ε) {s : ℝ} (hs : s ≤ 8 * ε) : tubeFade ε s = 1 :=
  Real.smoothTransition.one_of_one_le (by
    linarith [(div_le_one (by positivity : 0 < 8 * ε)).2 hs])

private theorem tubeFade_eq_zero (hε : 0 < ε) {s : ℝ} (hs : 16 * ε ≤ s) : tubeFade ε s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by
    linarith [(le_div_iff₀ (by positivity : 0 < 8 * ε)).2 (show 2 * (8 * ε) ≤ s by linarith)])

/-- The factor changes slowly. -/
private theorem abs_tubeFade_sub_le (hε : 0 < ε) (s s' : ℝ) :
    |tubeFade ε s - tubeFade ε s'| ≤ |s - s'| / (4 * ε) := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := Real.smoothTransition)
    (s := univ) (C := 2) (x := 2 - s' / (8 * ε)) (y := 2 - s / (8 * ε))
    (fun x _ => (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) x)
    (fun x _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg Real.smoothTransition.monotone.deriv_nonneg]
      exact Port.deriv_smoothTransition_le_two x) convex_univ (mem_univ _) (mem_univ _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    show 2 - s / (8 * ε) - (2 - s' / (8 * ε)) = -((s - s') / (8 * ε)) by ring, abs_neg, abs_div,
    abs_of_pos (show 0 < 8 * ε by positivity)] at h
  refine h.trans (le_of_eq ?_)
  field_simp
  ring

/-- The factor is a smooth function on the plane. -/
private theorem contDiff_tubeFade_norm (hε : 0 < ε) : ContDiff ℝ ∞ fun w : ℂ => tubeFade ε ‖w‖ := by
  refine contDiff_iff_contDiffAt.2 fun w => ?_
  rcases eq_or_ne w 0 with rfl | hw
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (show 0 < 8 * ε by positivity)] with z hz
    exact tubeFade_eq_one hε (mem_ball_zero_iff.1 hz).le
  · exact (contDiff_tubeFade ε).contDiffAt.comp w (contDiffAt_norm ℝ hw)

/-- **The displacement of the binding as an isotopy.** Vectors of length at most `ε` that vary
smoothly along the cores displace the tori of radius `8 ε`, by injective immersions that are the
identity outside the tori of radius `16 ε`. -/
theorem exists_tube_displacement_isotopy {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}
    (T : Knot.Tube L) {D : Fin n → ℝ → ℂ}
    (hD : ∀ i, ContDiff ℝ ∞ (D i)) (hper : ∀ i t, D i (t + 2 * Real.pi) = D i t) {ε : ℝ}
    (hε : 0 < ε) (hDε : ∀ i t, ‖D i t‖ ≤ ε) :
    ∃ (f : ℝ → M → M) (β : ℝ → ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M => f p.1 p.2) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, Injective (f s) ∧ ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) (f s) x)) ∧
      ContDiff ℝ ∞ β ∧ (∀ r, β r ∈ Icc (0 : ℝ) 1) ∧ (∀ r ≤ 8 * ε, β r = 1) ∧
      (∀ r, 16 * ε ≤ r → β r = 0) ∧
      (∀ s i t w, f s (T i (t, w)) = T i (t, w + β ‖w‖ * (s * D i t))) ∧
      ∀ s x, (∀ i t w, x = T i (t, w) → 16 * ε ≤ ‖w‖) → f s x = x := by
  have hφ : ∀ (s : ℝ) i t w, w + (tubeFade ε ‖w‖ : ℂ) * (s * D i (t + 2 * Real.pi)) =
      w + (tubeFade ε ‖w‖ : ℂ) * (s * D i t) := fun s i t w => by rw [hper]
  have hR : ∀ (s : ℝ) (i : Fin n) (t : ℝ) (w : ℂ), 16 * ε ≤ ‖w‖ →
      w + (tubeFade ε ‖w‖ : ℂ) * (s * D i t) = w :=
    fun s i t w hw => by simp [tubeFade_eq_zero hε hw]
  have hs : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ =>
      q.2.2 + (tubeFade ε ‖q.2.2‖ : ℂ) * (q.1 * D i q.2.1) := fun i =>
    (contDiff_snd.comp contDiff_snd).add ((Complex.ofRealCLM.contDiff.comp
      ((contDiff_tubeFade_norm hε).comp (contDiff_snd.comp contDiff_snd))).mul
        ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
          ((hD i).comp (contDiff_fst.comp contDiff_snd))))
  have hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (i : Fin n) (t : ℝ) (w w' : ℂ),
      ‖(tubeFade ε ‖w‖ : ℂ) * (s * D i t) - (tubeFade ε ‖w'‖ : ℂ) * (s * D i t)‖ ≤
        ‖w - w'‖ / 4 := by
    intro s hs i t w w'
    have h1 : ‖(s : ℂ) * D i t‖ ≤ ε := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (hDε i t)
    rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    calc |tubeFade ε ‖w‖ - tubeFade ε ‖w'‖| * ‖(s : ℂ) * D i t‖ ≤ ‖w - w'‖ / (4 * ε) * ε := by
          gcongr
          exact (abs_tubeFade_sub_le hε _ _).trans (by gcongr; exact abs_norm_sub_norm_le w w')
      _ = ‖w - w'‖ / 4 := by field_simp
  refine ⟨fun s => T.fibrePush fun i t w => w + (tubeFade ε ‖w‖ : ℂ) * (s * D i t), tubeFade ε,
    contMDiff_fibrePush_family T hφ hs hR, fun s h => ⟨injective_fibrePush T (hφ s) ?_,
      injective_mfderiv_fibrePush T (hφ s)
        (fun i => (hs i).comp (contDiff_const.prodMk contDiff_id)) (hR s) ?_⟩,
    contDiff_tubeFade ε, fun r => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun r => tubeFade_eq_one hε, fun r => tubeFade_eq_zero hε, fun s => T.fibrePush_apply (hφ s),
    fun s x hx => ?_⟩
  · intro i t w w' h'
    have h1 := hlip s h i t w w'
    rw [← norm_neg, ← show w - w' = -((tubeFade ε ‖w‖ : ℂ) * (s * D i t) -
      (tubeFade ε ‖w'‖ : ℂ) * (s * D i t)) by linear_combination h'] at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith [norm_nonneg (w - w')]))
  · rintro i ⟨t, w⟩
    set P : ℝ × ℂ → ℝ × ℂ := fun q => (q.1, q.2 + (tubeFade ε ‖q.2‖ : ℂ) * (s * D i q.1)) with hP
    have h1 : HasFDerivAt P (fderiv ℝ P (t, w)) (t, w) :=
      ((contDiff_fst.prodMk ((hs i).comp (contDiff_const.prodMk contDiff_id))).differentiable
        (by simp) _).hasFDerivAt
    have h2 : ∀ v, (fderiv ℝ P (t, w) v).1 = v.1 := fun v =>
      congrArg (fun A : ℝ × ℂ →L[ℝ] ℝ => A v) (h1.fst.unique hasFDerivAt_fst)
    have h3 := (h1.snd.comp w (hasFDerivAt_prodMk_right (𝕜 := ℝ) t w)).sub (hasFDerivAt_id w)
    have h4 := h3.le_of_lip' (C := 1 / 4) (by norm_num) (.of_forall fun w' => by
      simpa [hP, div_eq_inv_mul] using hlip s h i t w' w)
    refine (injective_iff_map_eq_zero (fderiv ℝ P (t, w))).2 fun v hv => ?_
    have h5 : (0, v.2) = v := Prod.ext (by rw [← h2 v, hv]; rfl) rfl
    have h6 : ‖(fderiv ℝ P (t, w) (0, v.2)).2 - v.2‖ ≤ 1 / 4 * ‖v.2‖ :=
      ContinuousLinearMap.le_of_opNorm_le _ h4 v.2
    rw [h5, hv, Prod.snd_zero, zero_sub, norm_neg] at h6
    rw [← h5, norm_le_zero_iff.1 (show ‖v.2‖ ≤ 0 by linarith [norm_nonneg v.2])]
    rfl
  · refine T.fibrePush_of_notMem (hφ s) (R := fun _ => 16 * ε) (hR s) fun h => ?_
    obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 h
    exact (hx i t w rfl).not_gt (mem_ball_zero_iff.1 hw)

/-- **The displacement of the binding.** Vectors of length at most `ε` that vary smoothly along the
cores displace the tori of radius `8 ε`, by an injective immersion that is the identity outside the
tori of radius `16 ε`. -/
theorem exists_tube_displacement {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}
    (T : Knot.Tube L) {D : Fin n → ℝ → ℂ}
    (hD : ∀ i, ContDiff ℝ ∞ (D i)) (hper : ∀ i t, D i (t + 2 * Real.pi) = D i t) {ε : ℝ}
    (hε : 0 < ε) (hDε : ∀ i t, ‖D i t‖ ≤ ε) :
    ∃ (f : M → M) (β : ℝ → ℝ), ContMDiff (𝓡 3) (𝓡 3) ∞ f ∧ Injective f ∧
      (∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) f x)) ∧ ContDiff ℝ ∞ β ∧ (∀ s, β s ∈ Icc (0 : ℝ) 1) ∧
      (∀ s ≤ 8 * ε, β s = 1) ∧ (∀ s, 16 * ε ≤ s → β s = 0) ∧
      (∀ i t w, f (T i (t, w)) = T i (t, w + β ‖w‖ * D i t)) ∧
      ∀ x, (∀ i t w, x = T i (t, w) → 16 * ε ≤ ‖w‖) → f x = x := by
  obtain ⟨f, β, hf, hi, hβ, hβI, hβ1, hβ0, hT, hx⟩ :=
    exists_tube_displacement_isotopy T hD hper hε hDε
  obtain ⟨h1, h1'⟩ := hi 1 (right_mem_Icc.2 zero_le_one)
  exact ⟨f 1, β, hf.comp (contMDiff_const.prodMk contMDiff_id), h1, h1', hβ, hβI, hβ1, hβ0,
    fun i t w => by rw [hT, Complex.ofReal_one, one_mul], hx 1⟩

end FurtherProofs.ContactClass
