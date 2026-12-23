/-
Zigzags inserted in a straight piece of a component of a link.
-/
import Canon.Lemmas.Kontsevich.Link.WindowCurve
import Canon.Lemmas.Kontsevich.Invariance.Insert

/-!
# Zigzags inserted in a straight piece of a component of a link

A link one of whose components is straight near a parameter, and a graph with monotone height on
a window around it, can be given a small zigzag of a fixed profile there.  The link with the
zigzag exists, it is again a Morse link with pairwise different critical values, it differs from
the link only inside the window of that component, the height of the component has the pattern
of a zigzag, and the links with zigzags of two sizes are the two ends of a family of Morse links.

The statement for knots (`Kontsevich.Invariance.exists_insert`) is used on the knot of the
component, with a bound on the displacement that is also smaller than the distance between the
window and the other components.  It gives, for every size, a knot with the zigzag; this knot
follows the curve `Kontsevich.Invariance.insertCurve` over a period, so what is known of the knot
is known of the curve on the window, and the curves of the zigzags are curves on a window of the
component in the sense of `Canon/Lemmas/Kontsevich/Link/WindowCurve.lean`.

## Main results

* `Kontsevich.LinkInvariance.exists_insert`: the three statements above, for all small sizes and
  all parameters near the centre of the window.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Kontsevich

namespace LinkInvariance

open Invariance (ZigzagProfile insertCurve)

variable {k : ℕ}

/-- **Zigzags in a straight piece of a component of a link.**  Let the component `i` of the Morse
link `L` with pairwise different critical values be straight near the centre `s₀` of a window on
which it is a graph with monotone height.  Then for all small sizes `ε` and all parameters `s₁`
near `s₀`: the link `L` with a zigzag of the profile `Z` and the size `ε` inserted at the
parameter `s₁` of the component `i` exists; it is a Morse link with pairwise different critical
values, a modification of `L` inside the window, and the height of its component `i` has the
pattern of a zigzag with the critical points `s₁ + ε xP` and `s₁ + ε xQ`; and the links with
zigzags of two sizes at `s₁` are the two ends of one step. -/
theorem exists_insert (Z : ZigzagProfile) {L : Link3 k} {i : Fin k} {s₀ r ν₀ ν₁ d c₀ η σ ρK : ℝ}
    {V : EuclideanSpace ℝ (Fin 3)} (hB : IsWindowBase L i s₀ r d c₀ η) (hM : L.IsMorse)
    (hS : HasDistinctCriticalValues L) (hρK : 0 < ρK) (hρK' : ρK ≤ r / 2)
    (hV : ∀ s, |s - s₀| ≤ ρK → L i s = L i s₀ + (s - s₀) • V)
    (hg : ∀ s, |s - s₀| ≤ r →
      0 < deriv (fun x => L i x 0) s * ν₀ + deriv (fun x => L i x 1) s * ν₁)
    (hh : ∀ s, |s - s₀| ≤ r → 0 < σ * deriv (L.height i) s)
    (hl : ∀ s, |s - s₀| ≤ r → |L.height i s - c₀| < η) {κ : ℝ} (hκ : 0 < κ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ 2 * ε₀ ≤ ρK ∧ ∀ s₁ ε, 0 < ε → ε ≤ ε₀ → |s₁ - s₀| ≤ ε₀ →
      (∃ L' : Link3 k, IsInsert Z.toFun L i s₁ ε L') ∧
      (∀ L' : Link3 k, IsInsert Z.toFun L i s₁ ε L' → L'.IsMorse ∧
        HasDistinctCriticalValues L' ∧ IsWindowModif L L' i s₀ r ν₀ ν₁ κ c₀ η ∧
        Invariance.HasZigzagPattern (L'.component i) s₀ r σ (s₁ + ε * Z.xP) (s₁ + ε * Z.xQ)) ∧
      ∀ (ε' : ℝ) (L' L'' : Link3 k), 0 < ε' → ε' ≤ ε → IsInsert Z.toFun L i s₁ ε' L' →
        IsInsert Z.toFun L i s₁ ε L'' → MorseStep L' L'' := by
  have hr := hB.base.r_pos
  have hr1 := hB.base.r_lt
  have hd := hB.base.d_pos
  have hpi := Real.two_le_pi
  -- the zigzags on the knot of the component, displaced by less than `κ` and than `d`
  obtain ⟨ε₀, hε₀, hε₀ρ, hknot⟩ := Invariance.exists_insert Z (ν₀ := ν₀) (ν₁ := ν₁) (σ := σ)
    hB.base (isMorse_component hM i) (hS.component i) hρK hρK' hV hg hh hl (lt_min hκ hd)
  refine ⟨ε₀, hε₀, hε₀ρ, fun s₁ ε hε hεle hs₁ => ?_⟩
  set K : Knot3 := L.component i with hK
  set v : ℝ := deriv (K.height 0) s₁ with hv
  -- a knot with a zigzag follows the curve of the zigzag over the period around `s₀`
  have hfollow : ∀ (e : ℝ) (K' : Knot3), 0 < e → e ≤ ε → Invariance.IsInsert Z.toFun K s₁ e K' →
      ∀ s, |s - s₀| ≤ Real.pi → K' 0 s = insertCurve Z.toFun K s₁ e v s := fun e K' he0 he hK' =>
    Invariance.eq_insertCurve_of_abs_le Z K K' he0 (Invariance.isInsert_iff.1 hK')
      (by rw [abs_sub_comm]; linarith) (by rw [sub_self, abs_zero]; linarith)
  -- the curves of the zigzags of the sizes up to `ε`
  have hsm : ∀ e, 0 < e → ContDiff ℝ ∞ (insertCurve Z.toFun K s₁ e v) := fun e he =>
    (Invariance.contDiff_insertCurve Z (E := fun _ => e) contDiff_const (fun _ => he.ne') K s₁
      v).comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)
  have c_eq : ∀ e, 0 < e → e ≤ ε → ∀ s, 3 * r / 4 ≤ |s - s₀| →
      insertCurve Z.toFun K s₁ e v s = L i s := by
    intro e he0 he s hs
    refine Invariance.insertCurve_eq_self Z he0 ?_
    have h1 := abs_sub_le s s₁ s₀
    linarith
  have c_graph : ∀ e s, |s - s₀| ≤ r →
      0 < deriv (fun x => insertCurve Z.toFun K s₁ e v x 0) s * ν₀ +
        deriv (fun x => insertCurve Z.toFun K s₁ e v x 1) s * ν₁ := by
    intro e s hs
    simp only [Invariance.insertCurve_apply_zero, Invariance.insertCurve_apply_one]
    exact hg s hs
  -- what the knot with the zigzag of a size says of the curve of that size
  have hfacts : ∀ e, 0 < e → e ≤ ε →
      (∀ s, dist (insertCurve Z.toFun K s₁ e v s) (L i s) < min κ d) ∧
      (∀ s, |s - s₀| ≤ r → |insertCurve Z.toFun K s₁ e v s 2 - c₀| < η) ∧
      (∀ s, |s - s₀| ≤ r → deriv (fun x => insertCurve Z.toFun K s₁ e v x 2) s = 0 →
        deriv (deriv fun x => insertCurve Z.toFun K s₁ e v x 2) s ≠ 0) ∧
      ∀ s s', |s - s₀| ≤ r → |s' - s₀| ≤ r →
        deriv (fun x => insertCurve Z.toFun K s₁ e v x 2) s = 0 →
        deriv (fun x => insertCurve Z.toFun K s₁ e v x 2) s' = 0 →
        insertCurve Z.toFun K s₁ e v s 2 = insertCurve Z.toFun K s₁ e v s' 2 → s = s' := by
    intro e he0 he
    obtain ⟨⟨K', hK'⟩, hall, -⟩ := hknot s₁ e he0 (he.trans hεle) hs₁
    obtain ⟨hM', hS', hmod, -⟩ := hall K' hK'
    have hK'c := hfollow e K' he0 he hK'
    have hevh : ∀ s, |s - s₀| ≤ r →
        (fun x => insertCurve Z.toFun K s₁ e v x 2) =ᶠ[nhds s] K'.height 0 := by
      intro s hs
      have ho : IsOpen {t : ℝ | |t - s₀| < Real.pi} :=
        isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
      refine Filter.eventually_of_mem (ho.mem_nhds (show |s - s₀| < Real.pi by linarith))
        fun t ht => ?_
      show insertCurve Z.toFun K s₁ e v t 2 = K' 0 t 2
      rw [hK'c t (le_of_lt ht)]
    refine ⟨fun s => ?_, fun s hs => ?_, fun s hs hcrit => ?_, fun s s' hs hs' hc hc' hval => ?_⟩
    · by_cases hsπ : |s - s₀| ≤ Real.pi
      · rw [← hK'c s hsπ]
        exact hmod.close s
      · rw [c_eq e he0 he s (by linarith), dist_self]
        exact lt_min hκ hd
    · rw [← hK'c s (by linarith)]
      exact hmod.level s hs
    · rw [(hevh s hs).deriv_eq] at hcrit
      rw [(hevh s hs).deriv.deriv_eq]
      exact hM' 0 s hcrit
    · rw [(hevh s hs).deriv_eq] at hc
      rw [(hevh s' hs').deriv_eq] at hc'
      rw [← hK'c s (by linarith), ← hK'c s' (by linarith)] at hval
      obtain ⟨n, hn⟩ := hS' s s' hc hc' hval
      have hn0 : n = 0 := by
        have h1 : |s - s'| < 2 * Real.pi := by
          have h2 := abs_sub_le s s₀ s'
          rw [abs_sub_comm s₀ s'] at h2
          linarith
        rw [hn, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h1
        have h3 : |(n : ℝ)| < 1 := by
          by_contra h
          rw [not_lt] at h
          have := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
          linarith
        exact Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
      rw [hn0, Int.cast_zero, zero_mul] at hn
      linarith
  refine ⟨?_, ?_, ?_⟩
  · -- the link with the zigzag
    obtain ⟨L', hL'c, hL'o⟩ := exists_link_of_window_curve hB (hsm ε hε) (c_eq ε hε le_rfl)
      (c_graph ε) fun s => ((hfacts ε hε le_rfl).1 s).trans_le (min_le_right _ _)
    refine ⟨L', And.intro (Invariance.isInsert_iff.2 ?_) hL'o⟩
    exact Invariance.eq_insertCurve_of_abs_le Z K (L'.component i) hε hL'c (by linarith)
      (by linarith)
  · -- its properties
    intro L' hL'
    obtain ⟨-, -, hmod, hpat⟩ := (hknot s₁ ε hε hεle hs₁).2.1 (L'.component i) hL'.1
    obtain ⟨-, hlev, hnd, hdist⟩ := hfacts ε hε le_rfl
    obtain ⟨hLM, hLS⟩ := isMorse_of_window_curve hB hM hS (hsm ε hε) (c_eq ε hε le_rfl) hlev hnd
      hdist (hfollow ε (L'.component i) hε le_rfl hL'.1) hL'.2
    exact ⟨hLM, hLS, ⟨⟨hmod.eq_out, hmod.graph,
      fun s => (hmod.close s).trans_le (min_le_left _ _), hmod.level⟩, hL'.2⟩, hpat⟩
  · -- the step between two sizes
    intro ε' L' L'' hε' hε'ε hL' hL''
    have hE0 : ∀ τ, 0 < ε' + (ε - ε') * Real.smoothTransition τ := fun τ => by
      have h1 := mul_nonneg (sub_nonneg.2 hε'ε) (Real.smoothTransition.nonneg τ)
      linarith
    have hEle : ∀ τ, ε' + (ε - ε') * Real.smoothTransition τ ≤ ε := fun τ => by
      have h1 := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one τ)
        (sub_nonneg.2 hε'ε)
      linarith
    have hEsm : ContDiff ℝ ∞ fun τ => ε' + (ε - ε') * Real.smoothTransition τ :=
      contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)
    refine MorseStep.of_window_curves hB hM hS
      (c := fun τ => insertCurve Z.toFun K s₁ (ε' + (ε - ε') * Real.smoothTransition τ) v)
      (Invariance.contDiff_insertCurve Z hEsm (fun τ => (hE0 τ).ne') K s₁ v)
      (fun τ => c_eq _ (hE0 τ) (hEle τ)) (fun τ => c_graph _)
      (fun τ s => ((hfacts _ (hE0 τ) (hEle τ)).1 s).trans_le (min_le_right _ _))
      (fun τ => (hfacts _ (hE0 τ) (hEle τ)).2.1) (fun τ => (hfacts _ (hE0 τ) (hEle τ)).2.2.1)
      (fun τ => (hfacts _ (hE0 τ) (hEle τ)).2.2.2) zero_le_one ?_ hL'.2 ?_ hL''.2
    · have h0 : ε' + (ε - ε') * Real.smoothTransition 0 = ε' := by
        rw [Real.smoothTransition.zero, mul_zero, add_zero]
      rw [h0]
      exact hfollow ε' (L'.component i) hε' hε'ε hL'.1
    · have h1 : ε' + (ε - ε') * Real.smoothTransition 1 = ε := by
        rw [Real.smoothTransition.one, mul_one, add_sub_cancel]
      rw [h1]
      exact hfollow ε (L''.component i) hε le_rfl hL''.1

end LinkInvariance

end Kontsevich

end
