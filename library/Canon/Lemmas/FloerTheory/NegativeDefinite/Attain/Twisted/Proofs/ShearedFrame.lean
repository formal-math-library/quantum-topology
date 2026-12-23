/-
Transversality of the lower circles to the longitude of twisted coordinates.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.Attain.Twisted.StepSlope
import Canon.Lemmas.FloerAnalysis.SURG.TriangleStrands
import Canon.Lemmas.NegativeDefiniteFilling.Winding.Push

/-!
# The twisted longitude

Twist the coordinates of the torus of a frame `N` times within `W` of the integers,
`x ↦ A (x.2 + g x.1, -x.1)` with `g u = c + N * step u`.  Their meridian lies on the old longitude.
Their longitude is steep where it can meet a lower circle inside a strip and is the line `u = c`
outside, so for large `|N|` and small `c` the lower circles stay transverse to both.

## Main results

* `FloerTheory.NegativeDefinite.twisted_transverse_meridian`: the meridian.
* `FloerTheory.NegativeDefinite.twisted_transverse_longitude`: the longitude.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold Manifold3 FloerAnalysis FloerAnalysis.Surgery
  FloerAnalysis.Winding

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} {F : TriangleFrame S t}
  {g : ℝ → ℝ}

/-- Curves in translated coordinates are the same curves. -/
theorem eventuallyEq_translate {c : ℝ → S} {q : ℝ → ℝ × ℝ} {θ : ℝ} (h : c =ᶠ[𝓝 θ] F.torus ∘ q)
    (i j : ℤ) : c =ᶠ[𝓝 θ] F.torus ∘ fun φ => ((q φ).1 + i, (q φ).2 + j) :=
  h.trans (Eventually.of_forall fun φ => (F.torus_periodic (q φ) i j).symm)

/-- The lower circles cross the twisted meridian, which lies on the old longitude. -/
theorem twisted_transverse_meridian {d : ℝ} (hd : HasDerivAt g d 0) (k : Fin (t + 1)) (θ v : ℝ)
    (e : F.lower k (Circle.exp θ) = F.torus (v + g 0, -0)) :
    signedArea (curveVelocity (fun φ => F.lower k (Circle.exp φ)) θ)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (fun x : ℝ × ℝ => F.torus (x.2 + g x.1, -x.1)) (0, v)
        ((0 : ℝ), (1 : ℝ))) ≠ 0 := by
  rw [neg_zero] at e
  have hA : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) F.torus (v + g 0, 0) :=
    (F.torus_isLocalDiffeomorphAt _ (F.longitude_mem_cross (v + g 0))).mdifferentiableAt (by simp)
  have hσ : DifferentiableAt ℝ (fun x : ℝ × ℝ => (x.2 + g x.1, -x.1)) (0, v) := by
    have := hd.differentiableAt
    fun_prop
  have h1 := curveVelocity_comp (G := fun x : ℝ × ℝ => F.torus (x.2 + g x.1, -x.1))
    (q := fun s => ((0 : ℝ), s)) (θ := v) (c := fun s => F.torus (s + g 0, 0))
    (MDifferentiableAt.comp (g := F.torus) ((0 : ℝ), v) (by simpa using hA) hσ.mdifferentiableAt)
    ((hasDerivAt_const v (0 : ℝ)).prodMk (hasDerivAt_id v))
    (Eventually.of_forall fun s => by simp)
  have h2 := curveVelocity_comp (G := F.torus) (q := fun s => (s + g 0, (0 : ℝ))) (θ := v) hA
    (((hasDerivAt_id v).add_const (g 0)).prodMk (hasDerivAt_const v (0 : ℝ))) EventuallyEq.rfl
  erw [show mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (fun x : ℝ × ℝ => F.torus (x.2 + g x.1, -x.1)) (0, v)
    ((0 : ℝ), (1 : ℝ)) = _ from h1.symm.trans h2]
  exact F.lower_transverse_longitude k θ _ e

variable {W L δ L' c : ℝ} {m : ℕ} {circ : Fin m → Fin (t + 1)}
  {gam : Fin m → ℝ → ℝ}

/-- **The lower circles cross the twisted longitude.** -/
theorem twisted_transverse_longitude (hg : ContDiff ℝ ∞ g) {N : ℤ}
    (hW : W ≤ F.radius) (hc : |c| ≤ δ) (hδr : δ < F.radius) (hslope : HasStripSlope F δ L')
    (hstr : ∀ p, ∃ η, IsStrand F.torus F.lower (circ p) (gam p 0) η W L (gam p))
    (hall : ∀ x : ℝ × ℝ, |x.2| < W → F.torus x ∈ circleSet F.lower →
      ∃ p, ∃ j : ℤ, x.1 = gam p x.2 + j)
    (hout : ∀ u : ℝ, (∀ i : ℤ, W ≤ |u - i|) → (∃ i : ℤ, g u = c + N * i) ∧ deriv g u = 0)
    (hsteep : ∀ (u : ℝ) (i : ℤ), |u - i| < W → F.torus (g u, -u) ∈ circleSet F.lower →
      L < |deriv g u|)
    (k : Fin (t + 1)) (θ u : ℝ) (e : F.lower k (Circle.exp θ) = F.torus (0 + g u, -u)) :
    signedArea (curveVelocity (fun φ => F.lower k (Circle.exp φ)) θ)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (fun x : ℝ × ℝ => F.torus (x.2 + g x.1, -x.1)) (u, 0)
        ((1 : ℝ), (0 : ℝ))) ≠ 0 := by
  rw [zero_add] at e
  have hmem : F.torus (g u, -u) ∈ circleSet F.lower := mem_iUnion.2 ⟨k, _, e⟩
  have hd : HasDerivAt g (deriv g u) u := ((hg.differentiable (by simp)) u).hasDerivAt
  suffices h : ∃ (q : ℝ → ℝ × ℝ) (v : ℝ × ℝ), q θ = (g u, -u) ∧ (g u, -u) ∈ cross F.radius ∧
      HasDerivAt q v θ ∧ (fun φ => F.lower k (Circle.exp φ)) =ᶠ[𝓝 θ] F.torus ∘ q ∧
      v.1 * -1 - v.2 * deriv g u ≠ 0 by
    obtain ⟨q, v, hq0, hcr, hq, hev, hne⟩ := h
    have hA := (F.torus_isLocalDiffeomorphAt _ hcr).mdifferentiableAt
      (show (∞ : ℕ∞ω) ≠ 0 by simp)
    have hσ : DifferentiableAt ℝ (fun x : ℝ × ℝ => (x.2 + g x.1, -x.1)) (u, 0) := by
      have := hd.differentiableAt
      fun_prop
    have h1 := curveVelocity_comp (G := fun x : ℝ × ℝ => F.torus (x.2 + g x.1, -x.1))
      (q := fun s => (s, (0 : ℝ))) (θ := u)
      (MDifferentiableAt.comp (g := F.torus) (u, (0 : ℝ)) (by simpa using hA) hσ.mdifferentiableAt)
      ((hasDerivAt_id u).prodMk (hasDerivAt_const u (0 : ℝ))) EventuallyEq.rfl
    have h2 := curveVelocity_comp (G := F.torus) (q := fun s => ((0 : ℝ) + g s, -s)) (θ := u)
      (by simpa using hA) ((hd.const_add 0).prodMk (hasDerivAt_id u).neg) EventuallyEq.rfl
    rw [curveVelocity_comp (by rw [hq0]; exact hA) hq hev, hq0, show mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ)
      (fun x : ℝ × ℝ => F.torus (x.2 + g x.1, -x.1)) (u, 0) ((1 : ℝ), (0 : ℝ)) = _ from
        h1.symm.trans h2]
    rw [zero_add]
    refine fun h0 => ?_
    have := (Isotopy.signedArea_map (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) F.torus (g u, -u))
      _ _).symm.trans h0
    rcases mul_eq_zero.1 this with h' | h'
    · exact hne h'
    · exact (F.torus_pos _ hcr).ne' h'
  by_cases hin : ∃ i : ℤ, |u - i| < W
  · obtain ⟨i, hi⟩ := hin
    set y := -(u - i) with hy
    have hyW : |y| < W := by rwa [hy, abs_neg]
    have hey : F.torus (g u, y) = F.torus (g u, -u) :=
      F.torus_eq_of_sub ⟨0, by simp⟩ ⟨i, by rw [hy]; ring⟩
    obtain ⟨p, j, hj⟩ := hall (g u, y) hyW (hey ▸ hmem)
    obtain ⟨η, hs⟩ := hstr p
    have hgy : F.torus (gam p y, y) = F.lower k (Circle.exp θ) := by
      rw [e, ← hey]
      exact F.torus_eq_of_sub ⟨-j, by dsimp only at hj ⊢; rw [hj]; push_cast; ring⟩ ⟨0, by simp⟩
    have hk : k = circ p := by
      by_contra hne
      exact disjoint_left.1 (F.lower_disjoint hne) (mem_range_self _)
        (hgy ▸ hs.mem y (abs_lt.1 hyW))
    subst hk
    obtain ⟨q, μ, hμ, hq, hq0, hev⟩ := hs.velocity y (abs_lt.1 hyW) (Circle.exp θ) hgy.symm
    refine ⟨fun φ => ((q (φ - θ)).1 + j, (q (φ - θ)).2 + (-i : ℤ)),
      (μ * deriv (gam p) y, μ), ?_, mem_cross.2 (Or.inr ⟨-i, ?_⟩), ?_, ?_, ?_⟩
    · dsimp only at hj
      refine Prod.ext ?_ ?_
      · simp [hq0, hj]
      · simp [hq0, hy]; ring
    · rw [show -u - ((-i : ℤ) : ℝ) = y by rw [hy]; push_cast; ring]
      exact hyW.trans_le hW
    · have hq' := HasDerivAt.scomp_of_eq θ hq ((hasDerivAt_id θ).sub_const θ) (by simp)
      simpa [Function.comp_def] using
        ((hasFDerivAt_fst.comp_hasDerivAt θ hq').add_const (j : ℝ)).prodMk
          ((hasFDerivAt_snd.comp_hasDerivAt θ hq').add_const ((-i : ℤ) : ℝ))
    · refine eventuallyEq_translate (q := fun φ => q (φ - θ)) ?_ j (-i)
      have ht : Tendsto (fun φ : ℝ => φ - θ) (𝓝 θ) (𝓝 0) := by
        simpa using ((continuous_sub_right θ).tendsto θ)
      filter_upwards [ht.eventually hev] with φ hφ
      simp only [comp_apply] at hφ ⊢
      refine Eq.trans (congrArg (F.lower (circ p)) ?_) hφ
      rw [← Circle.exp_add, add_sub_cancel]
    · have hL := (hs.deriv_le y (abs_lt.1 hyW)).trans_lt (hsteep u i hi hmem)
      intro h0
      have h0' : μ * (deriv (gam p) y + deriv g u) = 0 := by linear_combination -h0
      have := (mul_eq_zero.1 h0').resolve_left hμ
      rw [show deriv (gam p) y = -deriv g u by linarith, abs_neg] at hL
      exact hL.false
  · push Not at hin
    obtain ⟨⟨i, hi⟩, hd0⟩ := hout u hin
    have he : F.lower k (Circle.exp θ) = F.torus (c, -u) :=
      e.trans (F.torus_eq_of_sub ⟨N * i, by rw [hi]; push_cast; ring⟩ ⟨0, by simp⟩)
    obtain ⟨q, v, hq0, hq, hev, hv1, -⟩ := hslope k θ (c, -u) hc he
    refine ⟨fun φ => ((q φ).1 + (N * i : ℤ), (q φ).2 + (0 : ℤ)), v, ?_,
      mem_cross.2 (Or.inl ⟨N * i, ?_⟩), ?_, eventuallyEq_translate hev _ _, ?_⟩
    · simp only [hq0, hi]
      exact Prod.ext (by push_cast; ring) (by simp)
    · rw [hi, show c + N * i - ((N * i : ℤ) : ℝ) = c by push_cast; ring]
      exact hc.trans_lt hδr
    · exact ((hasFDerivAt_fst.comp_hasDerivAt θ hq).add_const _).prodMk
        ((hasFDerivAt_snd.comp_hasDerivAt θ hq).add_const _)
    · rw [hd0]
      simpa using hv1

end FloerTheory.NegativeDefinite

end
