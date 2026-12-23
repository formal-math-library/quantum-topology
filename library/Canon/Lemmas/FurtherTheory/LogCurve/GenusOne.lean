/-
A symplectic basis of cycles on a Riemann surface of genus one.
-/
import Canon.Lemmas.FurtherTheory.LogCurve.Marking
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Boundary.Torus
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Cycles on a surface of genus one

A compact Riemann surface of genus one is the quotient of the plane by a lattice `ℤ + ℤ τ`.  The
images of the lines through `1` and `τ` are a symplectic basis of cycles.

## Main results

* `FurtherTheory.Marking.isMarking_of_isTorusMap`: the two cycles of a quotient of the plane.
* `FurtherTheory.Marking.exists_isMarking_notMem`: a surface of genus one has a symplectic basis of
  cycles, also of ones that avoid a countable set.
-/

noncomputable section

open Filter Set TopologicalRecursion RiemannSurface StableMappingClass.Moduli
open scoped Topology Manifold ContDiff

namespace FurtherTheory.Marking

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {τ : ℂ} {p : ℂ → X}

/-- The derivative of the image of a line in a chart. -/
theorem deriv_line (h : IsTorusMap τ p) (v : ℂ) (x : X) {t : ℝ}
    (ht : p (t * v) ∈ (chartAt ℂ x).source) :
    deriv (extChartAt 𝓘(ℂ) x ∘ fun s : ℝ => p (s * v)) t =
      deriv (chartAt ℂ x ∘ p) (t * v) * v := by
  have h1 := (h.differentiableAt_chart_comp ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩ ht).1.hasDerivAt
  have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * v) v t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const v
  simpa [Function.comp_def] using (h1.comp t h2).deriv

/-- The image of a line is smooth. -/
theorem contMDiff_line (h : IsTorusMap τ p) (v : ℂ) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 fun t : ℝ => p (t * v) := fun t => by
  have hc : Continuous fun t : ℝ => p (t * v) := h.mdifferentiable.continuous.comp (by fun_prop)
  refine contMDiffAt_iff.2 ⟨hc.continuousAt, ?_⟩
  set e : atlas ℂ X := ⟨chartAt ℂ (p (t * v)), chart_mem_atlas ℂ _⟩
  have ho : IsOpen (p ⁻¹' e.1.source) := e.1.open_source.preimage h.mdifferentiable.continuous
  have hd : DifferentiableOn ℂ (e.1 ∘ p) (p ⁻¹' e.1.source) := fun z hz =>
    (h.differentiableAt_chart_comp e hz).1.differentiableWithinAt
  have h1 : ContDiffAt ℝ 1 (e.1 ∘ p) (t * v) :=
    ((hd.analyticAt (ho.mem_nhds (mem_chart_source ℂ _))).contDiffAt).restrict_scalars ℝ
  have h2 : ContDiff ℝ 1 fun s : ℝ => (s : ℂ) * v := Complex.ofRealCLM.contDiff.mul contDiff_const
  simpa [Function.comp_def, e, chartAt_self_eq] using (h1.comp t h2.contDiffAt).contDiffWithinAt

/-- The image of a line through a period is a simple loop if it has no smaller period. -/
theorem isSimpleLoop_line (h : IsTorusMap τ p) {v : ℂ}
    (hv : ∀ s t : ℝ, p (s * v) = p (t * v) ↔ ∃ n : ℤ, t - s = n) :
    IsSimpleLoop fun t : ℝ => p (t * v) where
  periodic t := (hv _ _).2 ⟨-1, by simp⟩
  contMDiff := contMDiff_line h v
  injOn s hs t ht hst := by
    obtain ⟨n, hn⟩ := (hv s t).1 hst
    have h1 : ((n : ℤ) : ℝ) < 1 := by linarith [hs.1, ht.2]
    have h2 : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith [hs.2, ht.1]
    have h3 : n < 1 := by exact_mod_cast h1
    have h4 : -1 < n := by exact_mod_cast h2
    obtain rfl : n = 0 := by omega
    simpa [sub_eq_zero, eq_comm] using hn

omit [RiemannSurface X] in
/-- The periods on the lines through `1` and `τ` are the integral multiples, and the images of these
lines meet only in that of `0`. -/
theorem eq_iff_line (h : IsTorusMap τ p) (hτ : 0 < τ.im) (s t : ℝ) :
    (p (s * 1) = p (t * 1) ↔ ∃ n : ℤ, t - s = n) ∧ (p (s * τ) = p (t * τ) ↔ ∃ n : ℤ, t - s = n) ∧
      (p (s * 1) = p (t * τ) → p (s * 1) = p 0) := by
  have key : ∀ a b : ℝ, (∃ m n : ℤ, (a + b * τ : ℂ) = m + n * τ) ↔ (∃ m : ℤ, a = m) ∧
      ∃ n : ℤ, b = n := fun a b => by
    refine ⟨fun ⟨m, n, e⟩ => ?_, fun ⟨⟨m, hm⟩, n, hn⟩ => ⟨m, n, by rw [hm, hn]; norm_cast⟩⟩
    have h1 : b = n := mul_right_cancel₀ hτ.ne' (by simpa using congrArg Complex.im e)
    exact ⟨⟨m, by simpa [h1] using congrArg Complex.re e⟩, n, h1⟩
  have h0 : ∃ n : ℤ, (0 : ℝ) = n := ⟨0, by simp⟩
  refine ⟨?_, ?_, fun h1 => ?_⟩
  · rw [h.eq_iff]
    simpa [← sub_mul, h0] using key (t - s) 0
  · rw [h.eq_iff]
    simpa [← sub_mul, h0] using key 0 (t - s)
  · rw [h.eq_iff] at h1 ⊢
    obtain ⟨⟨m, hm⟩, -⟩ := (key (-s) t).1 (by simpa [neg_add_eq_sub] using h1)
    exact ⟨m, 0, by simpa using congrArg Complex.ofReal hm⟩

omit [RiemannSurface X] in
/-- A translation of the plane gives another map. -/
theorem isTorusMap_comp_add (h : IsTorusMap τ p) (c : ℂ) : IsTorusMap τ fun z => p (z + c) where
  mdifferentiable := h.mdifferentiable.comp
    (mdifferentiable_iff_differentiable.2 (differentiable_id.add_const c))
  isLocalHomeomorph := h.isLocalHomeomorph.comp (Homeomorph.addRight c).isLocalHomeomorph
  surjective := h.surjective.comp (Homeomorph.addRight c).surjective
  eq_iff z z' := by rw [h.eq_iff, add_sub_add_right_eq_sub]

omit [RiemannSurface X] in
/-- Some translates of the lines through `1` and `τ` avoid the points over a countable set. -/
theorem exists_line_notMem (h : IsTorusMap τ p) (hτ : 0 < τ.im) {F : Set X} (hF : F.Countable) :
    ∃ c, ∀ t : ℝ, p (t * 1 + c) ∉ F ∧ p (t * τ + c) ∉ F := by
  choose s hs using h.surjective
  have key : ∀ f : ℂ → ℝ, ∃ a : ℝ, ∀ q ∈ F, ∀ n : ℤ, a ≠ f (s q) - n := fun f => by
    obtain ⟨a, ha⟩ := (((hF.image (f ∘ s)).image2
      (Set.countable_range ((↑) : ℤ → ℝ)) (· - ·)).dense_compl ℝ).nonempty
    exact ⟨a, fun q hq n h0 => ha ⟨_, ⟨q, hq, rfl⟩, _, ⟨n, rfl⟩, h0.symm⟩⟩
  obtain ⟨a, ha⟩ := key fun z => z.re - z.im / τ.im * τ.re
  obtain ⟨b, hb⟩ := key fun z => z.im / τ.im
  refine ⟨a + b * τ, fun t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · obtain ⟨m, n, e⟩ := (h.eq_iff _ _).1 (hs (p (t * 1 + (a + b * τ)))).symm
    refine hb _ ht n ?_
    have e1 := congrArg Complex.im e
    simp at e1
    field_simp
    linarith
  · obtain ⟨m, n, e⟩ := (h.eq_iff _ _).1 (hs (p (t * τ + (a + b * τ)))).symm
    refine ha _ ht m ?_
    have e1 := congrArg Complex.im e
    have e2 := congrArg Complex.re e
    simp at e1 e2
    rw [show (s (p (t * τ + (a + b * τ)))).im = (t + b + n) * τ.im by linarith,
      mul_div_cancel_right₀ _ hτ.ne']
    linarith

variable [CompactSpace X] [ConnectedSpace X]

/-- The images of the lines through `1` and `τ` are a symplectic basis of cycles. -/
theorem isMarking_of_isTorusMap (h : IsTorusMap τ p) (hτ : 0 < τ.im) :
    IsMarking (fun (_ : Fin 1) (t : ℝ) => p (t * 1)) fun _ t => p (t * τ) := by
  refine isMarking_iff.2 ⟨?_, by rw [finrank_holomorphicOneForms, h.genus_eq_one]⟩
  have hne : ∀ i j : Fin 1, i ≠ j → False := fun i j hij => hij (Subsingleton.elim i j)
  exact
    { isSimpleLoop_A := fun _ => isSimpleLoop_line h fun s t => (eq_iff_line h hτ s t).1
      isSimpleLoop_B := fun _ => isSimpleLoop_line h fun s t => (eq_iff_line h hτ s t).2.1
      disjoint_A_A := fun i j hij => (hne i j hij).elim
      disjoint_B_B := fun i j hij => (hne i j hij).elim
      disjoint_A_B := fun i j hij => (hne i j hij).elim
      exists_crossing := fun _ => ⟨0, 0, by simp⟩
      crossing_unique := fun _ s t s' t' hst hst' =>
        ((eq_iff_line h hτ s t).2.2 hst).trans ((eq_iff_line h hτ s' t').2.2 hst').symm
      isPositiveCrossing := fun _ s t hst => by
        refine ⟨hst, ?_⟩
        have hs := mem_chart_source ℂ (p (s * 1))
        rw [deriv_line h 1 _ hs, deriv_line h τ _ (hst ▸ hs)]
        have hfun : (chartAt ℂ (p (s * 1)) ∘ p) =
            fun z => (chartAt ℂ (p (s * 1)) ∘ p) (z + (t * τ - s * 1)) :=
          funext fun z => congrArg (chartAt ℂ _) (h.apply_add hst).symm
        have hd : deriv (chartAt ℂ (p (s * 1)) ∘ p) (s * 1) =
            deriv (chartAt ℂ (p (s * 1)) ∘ p) (t * τ) := by
          conv_lhs => rw [hfun, deriv_comp_add_const, add_sub_cancel]
        have h0 := (h.differentiableAt_chart_comp ⟨_, chart_mem_atlas ℂ (p (s * 1))⟩ hs).2
        rw [← hd, mul_one, ← mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.im_ofReal_mul]
        exact mul_pos (Complex.normSq_pos.2 h0) hτ }

/-- A compact Riemann surface of genus one has a symplectic basis of cycles, also of ones that avoid
a countable set. -/
theorem exists_isMarking_notMem (hg : Surface.genus X = 1) {F : Set X} (hF : F.Countable) :
    ∃ A B : Fin 1 → ℝ → X, IsMarking A B ∧ ∀ i t, A i t ∉ F ∧ B i t ∉ F := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨τ, hτ, p, -, hp⟩ := exists_isTorusMap_of_genus_eq_one hg x
  obtain ⟨c, hc⟩ := exists_line_notMem hp hτ hF
  exact ⟨_, _, isMarking_of_isTorusMap (isTorusMap_comp_add hp c) hτ, fun _ => hc⟩

end FurtherTheory.Marking

end
