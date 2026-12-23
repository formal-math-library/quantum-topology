/-
The far points and the domains of two steps.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepJumps
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedLevels

/-!
# Far points and domains of two steps

In a step system inside a far gap the upper families miss the compact sets of the far picture.
Where both curves keep their slots, a point of the band off the slots is joined to a far point
along a horizontal segment and a radius of the picture.  A domain without negative values that is
zero at a far point in the region of the basepoint of the picture is zero at all far points.

## Main results

* `KnotFloer.SurgeryFormula.IsFarPicture.exists_reach_above`, `exists_reach_below`: radii on the
  two sides of the longitude.
* `KnotFloer.SurgeryFormula.IsStepSystem.disjoint_compact`, `far_notMem`.
* `KnotFloer.SurgeryFormula.IsStepSystem.top_eq_far`, `radius_eq_zero`: the ways to far points.
* `KnotFloer.SurgeryFormula.IsStepSystem.eq_zero_on_far`: zero at all far points.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Diag HeegaardFloer
open FloerAnalysis.Isotopy (wave abs_wave_le)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {Ln : Knot.Link (𝓡 3) Y 1} {t : ℕ}
  {T : Knot.Tube Ln} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ}
  {η : ℝ} {e : ℕ} {cs : Fin e → Circle → S} {Q K C : Set S} {circ : S → Fin (t + 1)}
  {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {qf : S → ZMod 4 → S}
  {z : Finset S} {p : S} {R : Set ℝ}
  (P : IsFarPicture F cs Q K C circ lo hi ch qf z p R)
  (G : IsFarGap T φT ι F σ (K ∪ C) R η) (W : IsTubeFrame T φT ι F a₀ δ₀ σ)

include P G W

omit [RiemannSurface S] in
/-- **A radius above that of the longitude**, less than a turn, reached off the lower circles. -/
theorem IsFarPicture.exists_reach_above : ∃ r ∈ R, ∃ k : ℤ, F.s₀ + η ≤ r + k * (2 * π) ∧
    r + k * (2 * π) < F.s₀ + 2 * π ∧
    ∀ y ∈ Ioc F.s₀ (r + k * (2 * π)),
      (∀ i, y ∉ F.level F.μ i) ∧ ∀ l : ℤ, y ≠ F.s₀ + l * (2 * π) := by
  have hπ := Real.pi_pos
  have hη := G.pos
  set ζ := min η π / 2 with hζd
  have hζ : 0 < ζ ∧ ζ < η ∧ ζ < π := ⟨by positivity, by linarith [min_le_left η π, hζd],
    by linarith [min_le_right η π, hζd]⟩
  have hlev : ∀ y, F.s₀ < y → y < F.s₀ + η → ∀ i, y ∉ F.level F.μ i := fun y h1 h2 i hm => by
    have := G.level i y hm 0
    rw [Int.cast_zero, zero_mul, add_zero, abs_of_pos (by linarith)] at this
    linarith
  have hlat : ∀ y, F.s₀ < y → y < F.s₀ + 2 * π → ∀ l : ℤ, y ≠ F.s₀ + l * (2 * π) := by
    intro y h1 h2 l e
    rcases le_or_gt l 0 with h | h
    · have : (l : ℝ) ≤ 0 := by exact_mod_cast h
      nlinarith
    · have : (1 : ℝ) ≤ l := by exact_mod_cast h
      nlinarith
  obtain ⟨r, hr, k, hk⟩ := P.reach (F.s₀ + ζ) (hlev _ (by linarith) (by linarith))
    (hlat _ (by linarith) (by linarith))
  set r' := r + k * (2 * π)
  have hlo : F.s₀ < r' := not_le.1 fun h =>
    (hk F.s₀ (mem_uIcc.2 (Or.inr ⟨h, by linarith⟩))).2 0 (by simp)
  have hup : r' < F.s₀ + 2 * π := not_le.1 fun h =>
    (hk (F.s₀ + 2 * π) (mem_uIcc.2 (Or.inl ⟨by linarith, h⟩))).2 1 (by simp)
  have hlo' : F.s₀ + η ≤ r' := by
    have := G.le_abs_radius W hr k
    rw [abs_of_nonneg (by linarith)] at this
    linarith
  refine ⟨r, hr, k, hlo', hup, fun y hy => ?_⟩
  rcases le_or_gt y (F.s₀ + ζ) with h | h
  · exact ⟨hlev y hy.1 (by linarith), hlat y hy.1 (by linarith)⟩
  · exact hk y (mem_uIcc.2 (Or.inl ⟨h.le, hy.2⟩))

omit [RiemannSurface S] in
/-- **A radius below that of the longitude**, less than a turn, reached off the lower circles. -/
theorem IsFarPicture.exists_reach_below : ∃ r ∈ R, ∃ k : ℤ, F.s₀ - 2 * π + η ≤ r + k * (2 * π) ∧
    r + k * (2 * π) < F.s₀ ∧
    ∀ y ∈ Icc (r + k * (2 * π)) F.s₀, ∀ i, y ∉ F.level F.μ i := by
  have hπ := Real.pi_pos
  have hη := G.pos
  set ζ := min η π / 2 with hζd
  have hζ : 0 < ζ ∧ ζ < η ∧ ζ < π := ⟨by positivity, by linarith [min_le_left η π, hζd],
    by linarith [min_le_right η π, hζd]⟩
  have hlev : ∀ y, |y - F.s₀| < η → ∀ i, y ∉ F.level F.μ i := fun y hy i hm => by
    have := G.level i y hm 0
    rw [Int.cast_zero, zero_mul, add_zero] at this
    linarith
  obtain ⟨r, hr, k, hk⟩ := P.reach (F.s₀ - ζ)
    (hlev _ (by rw [abs_lt]; constructor <;> linarith))
    (fun l hl => by
      rcases lt_trichotomy l 0 with h | h | h
      · have : (l : ℝ) ≤ -1 := by exact_mod_cast (show l ≤ -1 by omega)
        nlinarith
      · subst h; simp at hl; linarith
      · have : (1 : ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
        nlinarith)
  set r' := r + k * (2 * π)
  have hlo : F.s₀ - 2 * π < r' := not_le.1 fun h =>
    (hk (F.s₀ - 2 * π) (mem_uIcc.2 (Or.inr ⟨h, by linarith⟩))).2 (-1) (by push_cast; ring)
  have hup : r' < F.s₀ := not_le.1 fun h =>
    (hk F.s₀ (mem_uIcc.2 (Or.inl ⟨by linarith, h⟩))).2 0 (by simp)
  have hlo' : F.s₀ - 2 * π + η ≤ r' := by
    have := G.le_abs_radius W hr (k + 1)
    rw [abs_of_nonneg (by push_cast; linarith)] at this
    push_cast at this
    linarith
  refine ⟨r, hr, k, hlo', hup, fun y hy => ?_⟩
  rcases le_or_gt y (F.s₀ - ζ) with h | h
  · exact (hk y (mem_uIcc.2 (Or.inr ⟨hy.1, h⟩))).1
  · exact hlev y (abs_lt.2 ⟨by linarith, by linarith [hy.2]⟩)

omit W

variable {q : ℕ} {N : ℤ} {ε b' b : ℝ} {L' L : ℤ → ℝ → ℝ} {v' v : ℝ × ℝ} {γ' γ : Circle → S}
  {d r₀ : ℤ} {l₁ h₁ l₂ h₂ : ℝ}
  (D : IsStepSystem T φT ι F a₀ δ₀ σ q N ε b' b η L' L v' v γ' γ d r₀ l₁ h₁ l₂ h₂)

include D

namespace IsStepSystem

omit [RiemannSurface S] in
/-- **The upper families miss the compact sets.** -/
theorem disjoint_compact {i : Fin 4} (hi : i ≠ 0) :
    Disjoint (circleSet (stepFamilies F v' v γ' γ i)) (K ∪ C) := by
  have hcurve : ∀ {b₀ : ℝ} {Ls : ℤ → ℝ → ℝ} {g : Circle → S},
      IsFractionalSystem T φT ι F a₀ δ₀ σ q N ε b₀ η Ls g → ∀ u, g u ∉ K ∪ C := by
    intro b₀ Ls g E u hu
    rcases E.curve.apply_cases E.strands E.frame E.injective u with ⟨s, θ, hθ, he⟩ | ⟨j, a', he⟩
    · exact P.strip F.μ (s, θ) hθ (he ▸ hu)
    · obtain ⟨k, hk⟩ := E.slots j
      exact G.avoid a' _ hk _ hu (he.trans (torusPoint_eq_iff.2 ⟨⟨0, by simp⟩, k, by ring⟩))
  refine disjoint_left.2 fun x hx => ?_
  obtain ⟨j, u, rfl⟩ := mem_iUnion.1 hx
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  have hwave : ∀ {u : ℝ × ℝ}, |u.1| + |u.2| ≤ 1 / 4 → F.band j (s, wave u s) ∉ K ∪ C := fun hu =>
    P.strip j (s, _) (((abs_wave_le _ s).trans hu).trans (by norm_num))
  fin_cases i
  · exact absurd rfl hi
  · change waveFamily F v' γ' j _ ∉ _
    rcases eq_or_ne j F.μ with rfl | hj
    · rw [waveFamily_self]
      exact hcurve D.upper _
    · rw [waveFamily_exp v' γ' hj]
      exact hwave D.waves.small'
  · change waveFamily F v γ j _ ∉ _
    rcases eq_or_ne j F.μ with rfl | hj
    · rw [waveFamily_self]
      exact hcurve D.lower _
    · rw [waveFamily_exp v γ hj]
      exact hwave D.waves.small
  · change F.core j _ ∉ _
    rw [F.core_exp]
    exact P.strip j (s, 0) (by norm_num)

omit [RiemannSurface S] in
/-- The far points are off the families. -/
theorem far_notMem {u : S} (hu : u ∈ Q) (i : Fin 4) :
    u ∉ circleSet (stepFamilies F v' v γ' γ i) := by
  rcases eq_or_ne i 0 with rfl | hi
  · exact fun h => (P.far.off hu).2 (Or.inl h)
  · exact fun h => disjoint_left.1 (D.disjoint_compact P G hi) h (Or.inl (P.far.subset hu))

variable [Nonempty S] {x : S} {hx : ∀ i, x ∉ circleSet (stepFamilies F v' v γ' γ i)} {f : S → ℤ}
  (hf : (D.quadruple x hx).IsMultiPeriodicDomain f)

include hf

omit P in
/-- **The way to a far point**: along a horizontal segment off levels and strands where the
curves keep their slots, and along a radius of the picture. -/
theorem band_eq_far {s θ r : ℝ} (hr : r ∈ R) (k : ℤ) (hθ : θ ∈ Icc (-(3 / 4) : ℝ) (-(1 / 2)))
    (hlev : ∀ y ∈ uIcc s (r + k * (2 * π)), ∀ i, y ∉ F.level F.μ i)
    (hstr : ∀ y ∈ uIcc s (r + k * (2 * π)), ∀ θ' ∈ Icc (-(3 / 4) : ℝ) (-(1 / 2)),
      ∀ j, y ≠ L' j θ' ∧ y ≠ L j θ') :
    f (F.band F.μ (s, θ)) = f (F.band F.μ (r + k * (2 * π), -(15 / 16))) := by
  set U := (⋃ i, circleSet (stepFamilies F v' v γ' γ i))ᶜ with hU
  set r' := r + k * (2 * π) with hr'
  have hcont : Continuous (F.band F.μ) := (F.isBand F.μ).contMDiff.continuous
  set Z := (fun y => F.band F.μ (y, θ)) '' uIcc s r' ∪
    (fun y => F.band F.μ (r', y)) '' Icc (-(15 / 16)) θ with hZ
  have hZc : IsPreconnected Z := by
    refine IsPreconnected.union (F.band F.μ (r', θ)) ⟨r', right_mem_uIcc, rfl⟩
      ⟨θ, right_mem_Icc.2 (by linarith [hθ.1]), rfl⟩ ?_ ?_
    · exact isPreconnected_uIcc.image _ (hcont.comp (by fun_prop)).continuousOn
    · exact isPreconnected_Icc.image _ (hcont.comp (by fun_prop)).continuousOn
  have hoff : ∀ y ∈ uIcc s r', ∀ θ' ∈ Icc (-(3 / 4) : ℝ) (-(1 / 2)),
      F.band F.μ (y, θ') ∈ U := fun y hy θ' hθ' hm => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    exact D.band_notMem_families (abs_le.2 ⟨hθ'.1, by linarith [hθ'.2]⟩)
      (show θ' ≠ 0 by linarith [hθ'.2]) (hlev y hy) (fun j => (hstr y hy θ' hθ' j).1)
      (fun j => (hstr y hy θ' hθ' j).2) i hi
  have hZU : Z ⊆ U := by
    rintro _ (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact hoff y hy θ hθ
    rcases le_or_gt (-(3 / 4)) y with h | h
    · exact hoff r' right_mem_uIcc y ⟨h, hy.2.trans hθ.2⟩
    intro hm
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    have h1 : |y| < 1 := abs_lt.2 ⟨by linarith [hy.1], by linarith⟩
    have h2 : 3 / 4 ≤ |y| := by rw [abs_of_neg (by linarith)]; linarith
    obtain ⟨j, u, hu⟩ := mem_iUnion.1 hi
    obtain ⟨w, rfl⟩ := Circle.exp_surjective u
    have hwave : ∀ {u : ℝ × ℝ} {g : Circle → S}, |u.1| + |u.2| ≤ 1 / 4 →
        F.band F.μ (r', y) ∉ range g → waveFamily F u g j (Circle.exp w) ≠ F.band F.μ (r', y) := by
      intro u g hu hg e
      rcases eq_or_ne j F.μ with rfl | hj
      · rw [waveFamily_self] at e
        exact hg ⟨_, e⟩
      · rw [waveFamily_exp u g hj] at e
        exact hj (F.band_disjoint j F.μ _ _
          (((abs_wave_le _ w).trans hu).trans_lt (by norm_num)) h1 e)
    fin_cases i
    · exact hlev r' right_mem_uIcc j (((F.isRadial F.μ).mem_iff j (r', y) h1).1 ⟨_, hu⟩)
    · exact hwave D.waves.small' (D.upper.band_radius_notMem G hr k h2 h1) hu
    · exact hwave D.waves.small (D.lower.band_radius_notMem G hr k h2 h1) hu
    · exact F.band_notMem_core (j := F.μ) (p := (r', y)) h1 (show y ≠ 0 by linarith)
        (mem_iUnion.2 ⟨j, _, hu⟩)
  have hs : F.band F.μ (s, θ) ∈ Z := Or.inl ⟨s, left_mem_uIcc, rfl⟩
  exact (D.apply_eq_of_mem_component hf _ (hZU hs) _ (hZc.subset_connectedComponentIn hs hZU
    (show F.band F.μ (r', -(15 / 16)) ∈ Z from
      Or.inr ⟨_, left_mem_Icc.2 (by linarith [hθ.1]), rfl⟩))).symm

variable {B : ℝ}
  (hrows : ∀ θ ∈ Icc (-(3 / 4) : ℝ) (-(1 / 2)), IsStepRow q ε η F.s₀ L' L 0 0 F.s₀ B θ)

include hrows

omit P in
/-- **Above the slots** a domain has its value at the far point of a radius above. -/
theorem top_eq_far {θ r : ℝ} (hθ : θ ∈ Icc (-(3 / 4) : ℝ) (-(1 / 2))) (hr : r ∈ R) (k : ℤ)
    (h1 : F.s₀ + η ≤ r + k * (2 * π)) (h2 : r + k * (2 * π) < F.s₀ + 2 * π)
    (hlev : ∀ y ∈ Ioc F.s₀ (r + k * (2 * π)), ∀ i, y ∉ F.level F.μ i) :
    f (F.band F.μ (B + ε * q, θ)) = f (F.band F.μ (r + k * (2 * π), -(15 / 16))) := by
  have hq := D.upper.strands.pos
  have R₀ := hrows θ hθ
  have hεq : 0 ≤ ε * q := mul_nonneg R₀.width.le (Nat.cast_nonneg q)
  have hle : B + ε * q ≤ r + k * (2 * π) := R₀.lt_gap.le.trans h1
  refine D.band_eq_far G hf hr k hθ (fun y hy => hlev y ?_) fun y hy θ' hθ' j => ?_
  · rw [uIcc_of_le hle] at hy
    exact ⟨by linarith [hy.1, R₀.lt], hy.2⟩
  rw [uIcc_of_le hle] at hy
  have R' := hrows θ' hθ'
  have key : ∀ {v : ℝ}, v - slotLevel q ε j ∈ Ico B (B + ε) → y ≠ v := fun {v} hv e => by
    subst e
    obtain ⟨j0, j1⟩ := R'.index_mem hq hv ⟨by linarith [hy.1, R₀.lt], by linarith [hy.2]⟩
    have h3 := ((slot_cases hq R'.width hv).2.2.2 j0 j1).2
    have : (j : ℝ) + 1 ≤ q := by exact_mod_cast j1
    nlinarith [hy.1, R'.width]
  exact ⟨key (by simpa using R'.cell' j), key (by simpa using R'.cell j)⟩

/-- **At the radius of the longitude** a domain that is zero at the far points is zero where the
curves keep their slots. -/
theorem radius_eq_zero (hfar : ∀ u ∈ Q, f u = 0) {θ : ℝ}
    (hθ : θ ∈ Icc (-(3 / 4) : ℝ) (-(1 / 2))) : f (F.band F.μ (F.s₀, θ)) = 0 := by
  have hq := D.upper.strands.pos
  obtain ⟨r, hr, k, h1, h2, hlev⟩ := P.exists_reach_below G D.upper.frame
  rw [D.band_eq_far G hf hr k hθ (fun y hy => hlev y ?_) fun y hy θ' hθ' j => ?_,
    (F.isBand F.μ).periodic_int]
  · exact hfar _ (P.radii_far r hr).1
  · rwa [uIcc_of_ge h2.le] at hy
  rw [uIcc_of_ge h2.le] at hy
  have R' := hrows θ' hθ'
  have key : ∀ {v : ℝ}, v - slotLevel q ε j ∈ Ico B (B + ε) → y ≠ v := fun {v} hv e => by
    subst e
    obtain ⟨a₁, -, a₃, -⟩ := slot_cases hq R'.width hv
    rcases lt_or_ge j 0 with hj | hj
    · linarith [a₁ hj, hy.1, R'.lt_gap]
    · linarith [a₃ hj, hy.2, R'.lt]
  exact ⟨key (by simpa using R'.cell' j), key (by simpa using R'.cell j)⟩

omit hrows

/-- **Zero at all far points**: if a domain without negative values is zero at a far point in the
region of the basepoint of the picture. -/
theorem eq_zero_on_far {b₀ : S} (hb : b₀ ∈ Q)
    (hcomp : b₀ ∈ connectedComponentIn (univ \ (circleSet F.lower ∪ circleSet cs)) p)
    (hfb : f b₀ = 0) (hpos : ∀ u ∉ ⋃ i, circleSet (stepFamilies F v' v γ' γ i), 0 ≤ f u)
    {u : S} (hu : u ∈ Q) : f u = 0 := by
  set M := D.quadruple b₀ (D.far_notMem P G hb)
  have hf₀ : M.IsMultiPeriodicDomain f := fun i =>
    ⟨(hf i).1, by rintro y ⟨_, rfl⟩; exact hfb, (hf i).2.2⟩
  obtain ⟨ψ, hψ, he⟩ := exists_periodicDomain_eqOn (M := M) (φ := f) 0 P.far
    (fun i hi => (D.disjoint_compact P G hi).mono_right subset_union_left)
    (singleton_subset_iff.2 hb) (singleton_subset_iff.2 ⟨(0 : Fin 1), rfl⟩) hf₀
  have hp0 : ψ p = 0 := by
    rw [← hψ.1 p (P.far.off P.base_mem) b₀ hcomp]
    exact hψ.2.1 b₀ rfl
  have hsum : ∑ y ∈ z, f y = 0 := by
    rw [← P.sum_eq_zero ψ ⟨hψ.1, by rintro y rfl; exact hp0, hψ.2.2⟩]
    exact Finset.sum_congr rfl fun y hy => (he (P.subset hy)).symm
  refine FloerAnalysis.Surgery.eq_zero_on_far P.far P.subset P.meets
    (D := ⋃ i ∈ {i : Fin 4 | i ≠ 0}, circleSet (stepFamilies F v' v γ' γ i))
    (by simp only [disjoint_iUnion_left]
        exact fun i hi => (D.disjoint_compact P G hi).mono_right subset_union_left) ?_
    (fun y hy => hpos y fun h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact D.far_notMem P G (P.subset hy) i hi) hsum hu
  intro y₁ hy₁ y₂ hy₂
  have hsub : (univ \ (circleSet F.lower ∪ circleSet cs)) \
      (⋃ i ∈ {i : Fin 4 | i ≠ 0}, circleSet (stepFamilies F v' v γ' γ i)) ⊆
        (⋃ i, circleSet (stepFamilies F v' v γ' γ i))ᶜ := by
    intro y hy hm
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    rcases eq_or_ne i 0 with rfl | hne
    exacts [hy.1.2 (Or.inl hi), hy.2 (mem_biUnion hne hi)]
  exact D.apply_eq_of_mem_component hf y₁ (hsub hy₁) y₂ (connectedComponentIn_mono y₁ hsub hy₂)

end IsStepSystem

omit D G [RiemannSurface S] in
/-- The far point of a radius above that of the longitude is in the region of the basepoint of a
picture with the basepoint in the quadrant above the radius of the longitude and left of the
core. -/
theorem IsFarPicture.far_mem_component
    (hquad : ∀ᶠ s in 𝓝[>] F.s₀, F.band F.μ (s, -(15 / 16)) ∈
      connectedComponentIn (univ \ (circleSet F.lower ∪ circleSet cs)) p)
    {r' : ℝ} (h : F.s₀ < r')
    (hoff : ∀ y ∈ Ioc F.s₀ r', (∀ i, y ∉ F.level F.μ i) ∧ ∀ l : ℤ, y ≠ F.s₀ + l * (2 * π)) :
    F.band F.μ (r', -(15 / 16)) ∈
      connectedComponentIn (univ \ (circleSet F.lower ∪ circleSet cs)) p := by
  obtain ⟨s, hs, hsI⟩ := (hquad.and (Ioo_mem_nhdsGT h)).exists
  have hθ : |(-(15 / 16) : ℝ)| < 1 := by norm_num
  rw [connectedComponentIn_eq hs]
  refine ((isPreconnected_Icc (a := s) (b := r')).image (fun y => F.band F.μ (y, -(15 / 16)))
    (((F.isBand F.μ).contMDiff.continuous.comp (by fun_prop)).continuousOn))
    |>.subset_connectedComponentIn ⟨s, left_mem_Icc.2 hsI.2.le, rfl⟩ ?_
    ⟨r', right_mem_Icc.2 hsI.2.le, rfl⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨hlev, hlat⟩ := hoff y ⟨hsI.1.trans_le hy.1, hy.2⟩
  refine ⟨trivial, ?_⟩
  rw [P.picture]
  rintro (hm | hm | ⟨u, hu⟩)
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hm
    exact hlev j (((F.isRadial F.μ).mem_iff j (y, _) hθ).1 hj)
  · exact F.band_notMem_core (j := F.μ) (p := (y, -(15 / 16))) hθ (by norm_num) hm
  · obtain ⟨-, l, hl⟩ := F.eq_of_long_eq (p := (y, -(15 / 16))) hθ hu
    exact hlat l (by simp only at hl; linarith)

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
