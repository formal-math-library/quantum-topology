/-
Holomorphic discs that have to lie in a closed subset.
-/
import Canon.HeegaardFloer.Holomorphic.Moduli
import Canon.HeegaardFloer.Holomorphic.GenericPath
import Canon.Lemmas.HeegaardFloer.MultiplicityPositive
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.BoundaryValues

/-!
# Holomorphic discs in a subset cut out by holomorphic functions

Let `J` be a path of almost complex structures on `X`, let `a : X → ℂ` be a function that is
holomorphic for all `J_s`, and let `a` be real on two subsets `Tα`, `Tβ`, with `a₀` as the only
common value.  Then `a` is equal to `a₀` on every `J`-holomorphic disc with boundary in `Tα` and
`Tβ`.  If the part of `Tα` and of `Tβ` where `a = a₀` lies in a closed set `S` which is given, near
each of its points, by the vanishing of functions holomorphic for all `J_s`, the whole disc lies in
`S`.

## Main results

* `SeidelSmith.apply_eq_of_im_eq_zero`: the function `a` is constant on discs.
* `SeidelSmith.mem_of_isHolomorphicDisk`: discs lie in `S`.
-/

open Set Metric HeegaardFloer Filter
open scoped Manifold ContDiff Topology

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- At the points of `N` the map `f` is differentiable and holomorphic for all structures of the
path `J`. -/
def IsHolomorphicForOn (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (f : X → V) (N : Set X) : Prop :=
  ∀ p ∈ N, ∃ D : (Fin d → ℂ) →L[ℝ] V, HasMFDerivAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, V) f p D ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ v : Fin d → ℂ, D (J s p v) = Complex.I • D v

theorem diskExtension_apply (u : C(closedBall (0 : ℂ) 1, X)) (z : closedBall (0 : ℂ) 1) :
    diskExtension u z = u z :=
  dif_pos z.2

theorem continuousOn_diskExtension (u : C(closedBall (0 : ℂ) 1, X)) :
    ContinuousOn (diskExtension u) (closedBall 0 1) :=
  continuousOn_iff_continuous_domRestrict.2
    (u.continuous.congr fun z => (diskExtension_apply u z).symm)

/-- A holomorphic function is holomorphic on holomorphic discs. -/
theorem IsHolomorphicForOn.differentiableAt_comp {f : X → V} {N : Set X}
    (hf : IsHolomorphicForOn J f N) {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hN : diskExtension u z ∈ N) : DifferentiableAt ℂ (f ∘ diskExtension u) z := by
  obtain ⟨D, hD, hI⟩ := hf _ hN
  have hd := ((hu.1.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt
    (by simp)).hasMFDerivAt
  refine ((hD.comp z hd).hasFDerivAt.complexOfReal_hasFDerivAt ?_).differentiableAt
  exact (congrArg D (hu.2 z hz)).trans
    (hI _ (MultiplicityPositive.stripCoordinate_mem_Icc hz) _)

/-- A holomorphic function that is real on the boundary of a holomorphic disc is constant on it. -/
theorem apply_eq_of_im_eq_zero {a : X → ℂ} {N : Set X} (ha : IsHolomorphicForOn J a N)
    {Tα Tβ : Set X} (hα : ∀ p ∈ Tα, (a p).im = 0) (hβ : ∀ p ∈ Tβ, (a p).im = 0) {x y : X}
    {u : C(closedBall (0 : ℂ) 1, X)} (hw : IsWhitneyDisk Tα Tβ x y u)
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u) (hN : ∀ z, u z ∈ N) (z : closedBall (0 : ℂ) 1) :
    a (u z) = a x := by
  have hN' : ∀ w ∈ closedBall (0 : ℂ) 1, diskExtension u w ∈ N := fun w hw => by
    have := hN ⟨w, hw⟩
    rwa [← diskExtension_apply] at this
  have h := exists_eqOn_const_of_im_eq_zero (g := a ∘ diskExtension u)
    ⟨fun w hw => (ha.differentiableAt_comp hu hw
      (hN' w (ball_subset_closedBall hw))).differentiableWithinAt, by
      rw [closure_ball _ one_ne_zero]
      intro w hw
      obtain ⟨_, hD, _⟩ := ha _ (hN' w hw)
      exact hD.continuousAt.comp_continuousWithinAt (continuousOn_diskExtension u w hw)⟩
    (fun w hw' => ?_)
  · have h1 := h z z.2
    have h2 := h (-Complex.I) (by simp)
    have h3 := hw.1 ⟨-Complex.I, by simp⟩ rfl
    simp only [Function.comp_apply] at h1 h2
    rw [diskExtension_apply] at h1
    rw [h1, ← h2, ← h3, ← diskExtension_apply]
  · have hn : ‖w‖ = 1 := by simpa using hw'
    have he := diskExtension_apply u ⟨w, sphere_subset_closedBall hw'⟩
    simp only at he
    rw [Function.comp_apply, he]
    rcases le_total 0 w.re with h0 | h0
    · exact hα _ (hw.2.2.1 _ hn h0)
    · exact hβ _ (hw.2.2.2 _ hn h0)

/-- **Discs in a subset.**  Let the closed set `S` be given near each of its points, in a set `Z`
that contains the disc, by the vanishing of a function that is holomorphic for all `J_s`.  If the
boundary of a holomorphic disc lies in `S`, so does the disc. -/
theorem mem_of_isHolomorphicDisk [CompleteSpace V] {S Z : Set X} (hS : IsClosed S)
    (hloc : ∀ p ∈ S ∩ Z, ∃ N ∈ 𝓝 p, ∃ f : X → V, IsHolomorphicForOn J f N ∧
      ∀ q ∈ N ∩ Z, q ∈ S ↔ f q = 0)
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u)
    (hZ : ∀ z, u z ∈ Z) (hb : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → u z ∈ S)
    (z : closedBall (0 : ℂ) 1) : u z ∈ S := by
  have huc := continuousOn_diskExtension u
  have huZ : ∀ w ∈ closedBall (0 : ℂ) 1, diskExtension u w ∈ Z := fun w hw => by
    have := hZ ⟨w, hw⟩
    rwa [← diskExtension_apply] at this
  have hub : ∀ w ∈ sphere (0 : ℂ) 1, diskExtension u w ∈ S := fun w hw => by
    have := hb ⟨w, sphere_subset_closedBall hw⟩ (by simpa using hw)
    rwa [← diskExtension_apply] at this
  have hcont : ∀ {N : Set X} {f : X → V}, IsHolomorphicForOn J f N → ∀ p ∈ N, ContinuousAt f p :=
    fun hf p hp => let ⟨_, hD, _⟩ := hf p hp; hD.continuousAt
  -- the disc lies in `S` near the boundary point `1`
  obtain ⟨w₀, hw₀, hev⟩ : ∃ w ∈ ball (0 : ℂ) 1, ∀ᶠ w' in 𝓝 w, diskExtension u w' ∈ S := by
    obtain ⟨N, hN, f, hf, hfS⟩ := hloc _ ⟨hub 1 (by simp), huZ 1 (by simp)⟩
    obtain ⟨r, hr, hrN⟩ := Metric.mem_nhdsWithin_iff.1
      ((huc.continuousWithinAt (x := 1) (by simp)).preimage_mem_nhdsWithin hN)
    obtain ⟨c, hc0, hc1, hcr⟩ : ∃ c : ℝ, 0 < c ∧ c < 1 ∧ 1 - r ^ 2 / 8 ≤ c :=
      ⟨max (1 / 2) (1 - r ^ 2 / 8), lt_max_of_lt_left (by norm_num),
        max_lt (by norm_num) (by nlinarith), le_max_right _ _⟩
    have hcN : ∀ w ∈ closedBall (0 : ℂ) 1, c ≤ w.re → diskExtension u w ∈ N := by
      intro w hw hcw
      refine hrN ⟨?_, hw⟩
      have h1 : ‖w - 1‖ ^ 2 ≤ r ^ 2 / 4 := by
        have h2 : Complex.normSq w ≤ 1 := by
          rw [Complex.normSq_eq_norm_sq]
          have := mem_closedBall_zero_iff.1 hw
          nlinarith [norm_nonneg w]
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
        simp only [map_one, mul_one]
        linarith
      rw [mem_ball, dist_eq_norm]
      nlinarith [norm_nonneg (w - 1)]
    have hg := eq_zero_of_eq_zero_on_arc (g := f ∘ diskExtension u) (c := c)
      ⟨fun w hw => (hf.differentiableAt_comp hu hw.1 (hcN w (ball_subset_closedBall hw.1)
        (show c < w.re from hw.2).le)).differentiableWithinAt, fun w hw => ?_⟩ fun w hw hcw => ?_
    · have hopen : IsOpen (ball (0 : ℂ) 1 ∩ {z | c < z.re}) :=
        isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
      have hmem : (((1 + c) / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 ∩ {z | c < z.re} := by
        refine ⟨?_, ?_⟩
        · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
          constructor <;> linarith
        · rw [mem_ofPred_eq, Complex.ofReal_re]
          linarith
      refine ⟨_, hmem.1, eventually_of_mem (hopen.mem_nhds hmem) fun w hw => ?_⟩
      exact (hfS _ ⟨hcN w (ball_subset_closedBall hw.1) (show c < w.re from hw.2).le,
        huZ w (ball_subset_closedBall hw.1)⟩).2 (hg w hw.1 hw.2)
    · have hw' : w ∈ closedBall (0 : ℂ) 1 ∩ {z | c ≤ z.re} :=
        closure_minimal (inter_subset_inter ball_subset_closedBall
          fun w hw => (show c < w.re from hw).le) (isClosed_closedBall.inter
            (isClosed_le continuous_const Complex.continuous_re)) hw
      refine (hcont hf _ (hcN w hw'.1 hw'.2)).comp_continuousWithinAt
        ((huc w hw'.1).mono fun v hv => ?_)
      exact (closure_minimal (inter_subset_left.trans ball_subset_closedBall)
        isClosed_closedBall) hv
    · have hw' := sphere_subset_closedBall hw
      exact (hfS _ ⟨hcN w hw' hcw, huZ w hw'⟩).1 (hub w hw)
  have hall := forall_of_eventually (V := V) (P := fun w => diskExtension u w ∈ S)
    (convex_ball (0 : ℂ) 1).isPreconnected (fun w hwb hfr => ?_) hw₀ hev
  · rcases (mem_closedBall_zero_iff.1 z.2).lt_or_eq with h | h
    · rw [← diskExtension_apply]
      exact hall z (mem_ball_zero_iff.2 h)
    · exact hb z h
  · have huw : ContinuousAt (diskExtension u) w :=
      huc.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hwb) ball_subset_closedBall)
    obtain ⟨N, hN, f, hf, hfS⟩ := hloc _ ⟨hS.mem_of_frequently_of_tendsto hfr huw,
      huZ w (ball_subset_closedBall hwb)⟩
    obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1
      (inter_mem (huw.preimage_mem_nhds hN) (isOpen_ball.mem_nhds hwb))
    exact ⟨r, hr, f ∘ diskExtension u, fun z hz => (hf.differentiableAt_comp hu (hrN hz).2
      (hrN hz).1).differentiableWithinAt, fun z hz =>
        hfS _ ⟨(hrN hz).1, huZ z (ball_subset_closedBall (hrN hz).2)⟩⟩

end SeidelSmith
