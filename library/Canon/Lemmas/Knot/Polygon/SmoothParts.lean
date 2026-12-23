/-
Links near a base path that keep its smooth parts.
-/
import Canon.Lemmas.Knot.MollifyAffine

/-!
# Links that keep the smooth parts of a base path

The mollification of a path is the path itself where the path is affine.  So if a base path is
smooth on open sets and affine near their frontiers, the family that equals the path on these
sets and its mollification elsewhere is a link near the path.

## Main results

* `Knot.Link.exists_isNear_eqOn`: the link.
-/

open scoped Manifold ContDiff InnerProductSpace
open MeasureTheory Filter Topology Set

namespace Knot

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- Where a path is differentiable its velocity points in every direction of advance. -/
theorem inner_deriv_pos_of_monoRate {q : ℝ → F} {x ρ m : ℝ} {w : F} (hq : DifferentiableAt ℝ q x)
    (hρ : 0 < ρ) (hm : 0 < m) (h : MonoRate q w m (x - ρ) (x + ρ)) :
    0 < ⟪deriv q x, w⟫_ℝ := by
  have hd : HasDerivAt (fun y => ⟪q y, w⟫_ℝ) ⟪deriv q x, w⟫_ℝ x := by
    simpa using hq.hasDerivAt.inner ℝ (hasDerivAt_const x w)
  have hlim : Tendsto (slope (fun y => ⟪q y, w⟫_ℝ) x) (𝓝[>] x) (𝓝 ⟪deriv q x, w⟫_ℝ) :=
    (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
      (nhdsWithin_mono x fun y (hy : x < y) => hy.ne')
  refine lt_of_lt_of_le hm (ge_of_tendsto hlim ?_)
  filter_upwards [Ioo_mem_nhdsGT (by linarith : x < x + ρ)] with y hy
  rw [slope_def_field, le_div_iff₀ (sub_pos.2 hy.1), ← inner_sub_left]
  exact h x y (by linarith) hy.1.le hy.2.le

variable {n : ℕ}

/-- **A link that keeps the smooth parts.**  Let the injective base path `p` be smooth on the
periodic open sets `A i` and affine within `δ` of the frontiers.  For every bump `φ` of small
radius the family that is `p` on `A` and its mollification elsewhere is a link near `p`. -/
theorem Link.exists_isNear_eqOn {p : Fin n → ℝ → F} (hc : ∀ i, Continuous (p i))
    (hper : ∀ i, Function.Periodic (p i) (2 * Real.pi)) {δ' : ℝ} (hδ' : 0 < δ')
    (hinj : ∀ i j s t, p i s = p j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hloc : ∀ i, LocDir (p i) δ') {A : Fin n → Set ℝ} (hA : ∀ i, IsOpen (A i))
    (hAper : ∀ i x, x + 2 * Real.pi ∈ A i ↔ x ∈ A i) (hsm : ∀ i, ContDiffOn ℝ ∞ (p i) (A i))
    {δ : ℝ} (hδ : 0 < δ)
    (haff : ∀ i, ∀ x ∈ frontier (A i), ∃ d, ∀ y, |y - x| < δ → p i y = p i x + (y - x) • d)
    {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ η, 0 < η ∧ ∀ φ : ContDiffBump (0 : ℝ), φ.rOut ≤ η → ∃ L : Link 𝓘(ℝ, F) F n,
      IsNear p ρ ε L ∧ (∀ i, ∀ x ∈ A i, L i x = p i x) ∧
        ∀ i, ∀ x ∉ A i, L i x = mollify φ (p i) x := by
  obtain ⟨c, hc0, hfar⟩ := exists_farSep (K := Unit) (fun _ => p)
    (fun i => (hc i).comp continuous_snd) (fun _ => hper) (fun _ => hinj) (half_pos hδ')
  have hρ₁ : 0 < min ρ (δ' / 4) := lt_min hρ (by linarith)
  have hε₁ : 0 < min ε (c / 3) := lt_min hε (by linarith)
  have hεc : min ε (c / 3) < c / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hδρ : δ' / 2 + 2 * min ρ (δ' / 4) ≤ δ' := by
    have := min_le_right ρ (δ' / 4)
    linarith
  obtain ⟨η, hη, Hη⟩ := exists_forall_norm_mollify_sub_le hc hper hε₁
  refine ⟨min η (min (δ / 2) (min ρ (δ' / 4) / 2)),
    lt_min hη (lt_min (half_pos hδ) (half_pos hρ₁)), fun φ hφ => ?_⟩
  have hr1 : φ.rOut ≤ δ / 2 := hφ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr2 : φ.rOut < min ρ (δ' / 4) := lt_of_le_of_lt
    (hφ.trans ((min_le_right _ _).trans (min_le_right _ _))) (half_lt_self hρ₁)
  classical
  set g : Fin n → ℝ → F := fun i => (A i).piecewise (p i) (mollify φ (p i)) with hg
  -- off the sets the family is the mollification, also near them
  have hmol : ∀ i, ∀ x ∉ A i, g i =ᶠ[𝓝 x] mollify φ (p i) := fun i x hx => by
    by_cases hcl : x ∈ closure (A i)
    · obtain ⟨d, hd⟩ := haff i x ⟨hcl, fun h => hx (interior_subset h)⟩
      filter_upwards [Metric.ball_mem_nhds x (half_pos hδ)] with y hy
      rw [Metric.mem_ball, Real.dist_eq] at hy
      by_cases hyA : y ∈ A i
      · rw [hg]
        simp only [Set.piecewise_eq_of_mem _ _ _ hyA]
        refine (mollify_eq_of_affine φ (u := d) fun z hz => ?_).symm
        rw [hd z (by have := abs_sub_le z y x; linarith), hd y (by linarith)]
        module
      · simp only [hg, Set.piecewise_eq_of_notMem _ _ _ hyA]
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hcl] with y hy
      simp only [hg, Set.piecewise_eq_of_notMem _ _ _ fun h => hy (subset_closure h)]
  have hin : ∀ i, ∀ x ∈ A i, g i =ᶠ[𝓝 x] p i := fun i x hx => by
    filter_upwards [(hA i).mem_nhds hx] with y hy
    simp only [hg, Set.piecewise_eq_of_mem _ _ _ hy]
  have hd : ∀ i, ∀ x ∈ A i, ContDiffAt ℝ ∞ (p i) x := fun i x hx =>
    (hsm i).contDiffAt ((hA i).mem_nhds hx)
  have hgs : ∀ i, ContDiff ℝ ∞ (g i) := fun i => contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ A i
    · exact (hd i x hx).congr_of_eventuallyEq (hin i x hx)
    · exact (contDiff_mollify φ (hc i)).contDiffAt.congr_of_eventuallyEq (hmol i x hx)
  have hgp : ∀ i, Function.Periodic (g i) (2 * Real.pi) := fun i x => by
    by_cases hx : x ∈ A i
    · simp only [hg, Set.piecewise_eq_of_mem _ _ _ hx,
        Set.piecewise_eq_of_mem _ _ _ ((hAper i x).2 hx), hper i x]
    · simp only [hg, Set.piecewise_eq_of_notMem _ _ _ hx,
        Set.piecewise_eq_of_notMem _ _ _ fun h => hx ((hAper i x).1 h)]
      exact periodic_mollify φ (hper i) x
  have hn : IsNear p (min ρ (δ' / 4)) (min ε (c / 3)) g := by
    refine ⟨fun i x => ?_, fun i x w m hm hmono => ?_⟩
    · by_cases hx : x ∈ A i
      · simp [hg, hx, hε₁.le]
      · simp only [hg, Set.piecewise_eq_of_notMem _ _ _ hx]
        exact Hη φ (hφ.trans (min_le_left _ _)) i x
    · by_cases hx : x ∈ A i
      · rw [(hin i x hx).deriv_eq]
        exact inner_deriv_pos_of_monoRate ((hd i x hx).differentiableAt (by simp)) hρ₁ hm hmono
      · rw [(hmol i x hx).deriv_eq]
        exact dirNear_mollify φ (hc i) hr2 x w m hm hmono
  obtain ⟨L, hL⟩ := Link.exists_of_isNear (half_pos hδ') hδρ (hfar ()) hloc hεc hgs hgp hn
  have hL' : (L : Fin n → ℝ → F) = g := funext fun i => funext (hL i)
  refine ⟨L, ?_, fun i x hx => ?_, fun i x hx => ?_⟩
  · rw [hL']
    exact hn.mono (min_le_left _ _) (min_le_left _ _)
  · rw [hL i x, hg]
    simp [hx]
  · rw [hL i x, hg]
    simp [hx]

end Knot
