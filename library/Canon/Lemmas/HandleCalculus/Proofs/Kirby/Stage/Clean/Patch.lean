/-
Tubes changed in windows of their parameter.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Tubes

/-!
# Tubes changed in windows

Windows are intervals of the parameter, repeated with the period, and disjoint on each component.
Maps given in the windows replace the tubes there; they agree with them near the ends.

## Main definitions

* `HandleCalculus.Calculus.Windows`, `HandleCalculus.Calculus.Windows.patch`.

## Main results

* `HandleCalculus.Calculus.Windows.contMDiff_patch`,
  `HandleCalculus.Calculus.Windows.injective_patch`,
  `HandleCalculus.Calculus.Windows.bijective_mfderiv_patch`.
-/

noncomputable section

open Set Filter Function Real
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Calculus

/-- Windows in the parameters of `m` components, each with an inner window. -/
structure Windows (m n : ℕ) where
  /-- The component of a window. -/
  comp : Fin n → Fin m
  /-- The middle of a window. -/
  mid : Fin n → ℝ
  /-- The half of the inner width. -/
  inner : Fin n → ℝ
  /-- The half of the width. -/
  outer : Fin n → ℝ
  /-- The inner windows are not empty. -/
  inner_pos : ∀ c, 0 < inner c
  /-- The windows are wider. -/
  inner_lt : ∀ c, inner c < outer c
  /-- The windows do not meet. -/
  separated : ∀ c c' (z : ℤ), comp c = comp c' →
    |mid c - mid c' - z * (2 * π)| < outer c + outer c' → c = c' ∧ z = 0

namespace Windows

variable {m n : ℕ} (W : Windows m n)

/-- The parameter lies outside all inner windows of the component. -/
def IsOutside (i : Fin m) (s : ℝ) : Prop :=
  ∀ c (z : ℤ), W.comp c = i → W.inner c ≤ |s - W.mid c - z * (2 * π)|

open Classical in
/-- The maps `T` with `G` in the windows. -/
def patch {X : Type*} (T : Fin m → ℝ × ℂ → X) (G : Fin n → ℝ × ℂ → X) (i : Fin m) (p : ℝ × ℂ) :
    X :=
  if h : ∃ q : Fin n × ℤ, W.comp q.1 = i ∧ |p.1 - W.mid q.1 - q.2 * (2 * π)| < W.outer q.1 then
    G h.choose.1 (p.1 - W.mid h.choose.1 - h.choose.2 * (2 * π), p.2)
  else T i p

variable {X : Type*} {T : Fin m → ℝ × ℂ → X} {G : Fin n → ℝ × ℂ → X}

/-- In a window the new maps hold. -/
theorem patch_eq (c : Fin n) (z : ℤ) {t : ℝ} (ht : |t| < W.outer c) (w : ℂ) :
    W.patch T G (W.comp c) (W.mid c + t + z * (2 * π), w) = G c (t, w) := by
  have h : ∃ q : Fin n × ℤ, W.comp q.1 = W.comp c ∧
      |(W.mid c + t + z * (2 * π)) - W.mid q.1 - q.2 * (2 * π)| < W.outer q.1 :=
    ⟨(c, z), rfl, by simpa [show W.mid c + t + z * (2 * π) - W.mid c - z * (2 * π) = t by ring]⟩
  rw [patch, dif_pos h]
  obtain ⟨h1, h2⟩ := h.choose_spec
  obtain ⟨hc, hz⟩ := W.separated c h.choose.1 (h.choose.2 - z) h1.symm (by
    rw [show W.mid c - W.mid h.choose.1 - ((h.choose.2 - z : ℤ) : ℝ) * (2 * π) =
      (W.mid c + t + z * (2 * π) - W.mid h.choose.1 - h.choose.2 * (2 * π)) - t by push_cast; ring]
    refine (abs_sub _ _).trans_lt ?_
    linarith)
  rw [← hc, sub_eq_zero.1 hz]
  congr 1
  exact Prod.ext (by ring) rfl

/-- The new maps agree with the old ones off the inner windows. -/
theorem patch_eq_of_isOutside
    (hG : ∀ c t w, W.inner c ≤ |t| → |t| < W.outer c → G c (t, w) = T (W.comp c) (W.mid c + t, w))
    (hT : ∀ i t w, T i (t + 2 * π, w) = T i (t, w)) {i : Fin m} {s : ℝ} (hs : W.IsOutside i s)
    (w : ℂ) : W.patch T G i (s, w) = T i (s, w) := by
  by_cases h : ∃ q : Fin n × ℤ, W.comp q.1 = i ∧ |s - W.mid q.1 - q.2 * (2 * π)| < W.outer q.1
  · obtain ⟨⟨c, z⟩, rfl, hq⟩ := h
    obtain ⟨t, rfl⟩ : ∃ t, s = W.mid c + t + z * (2 * π) :=
      ⟨s - W.mid c - z * (2 * π), by ring⟩
    have e : W.mid c + t + z * (2 * π) - W.mid c - z * (2 * π) = t := by ring
    rw [e] at hq
    rw [W.patch_eq c z hq, Cerf.apply_add_int (hT _), hG c t w (e ▸ hs c z rfl) hq]
  · rw [patch, dif_neg h]

/-- A parameter is in an inner window or outside all. -/
theorem exists_or_isOutside (i : Fin m) (s : ℝ) :
    (∃ c t, ∃ z : ℤ, W.comp c = i ∧ |t| < W.inner c ∧ s = W.mid c + t + z * (2 * π)) ∨
      W.IsOutside i s := by
  by_cases h : W.IsOutside i s
  · exact Or.inr h
  · obtain ⟨c, z, hc, hlt⟩ : ∃ c, ∃ z : ℤ, W.comp c = i ∧
        |s - W.mid c - z * (2 * π)| < W.inner c := by
      simpa [IsOutside] using h
    exact Or.inl ⟨c, _, z, hc, hlt, by ring⟩

/-- The new maps have the period. -/
theorem patch_periodic
    (hG : ∀ c t w, W.inner c ≤ |t| → |t| < W.outer c → G c (t, w) = T (W.comp c) (W.mid c + t, w))
    (hT : ∀ i t w, T i (t + 2 * π, w) = T i (t, w)) (i : Fin m) (s : ℝ) (w : ℂ) :
    W.patch T G i (s + 2 * π, w) = W.patch T G i (s, w) := by
  rcases W.exists_or_isOutside i s with ⟨c, t, z, rfl, ht, rfl⟩ | hs
  · rw [W.patch_eq c z (ht.trans (W.inner_lt _)),
      show W.mid c + t + z * (2 * π) + 2 * π = W.mid c + t + ((z + 1 : ℤ) : ℝ) * (2 * π) by
        push_cast; ring, W.patch_eq c (z + 1) (ht.trans (W.inner_lt _))]
  · rw [W.patch_eq_of_isOutside hG hT hs,
      W.patch_eq_of_isOutside hG hT (fun c z hc => ?_), hT]
    have := hs c (z - 1) hc
    rwa [show s - W.mid c - ((z - 1 : ℤ) : ℝ) * (2 * π) = s + 2 * π - W.mid c - z * (2 * π) by
      push_cast; ring] at this

/-- Near a parameter in a window the new maps hold. -/
theorem patch_eventually_eq (c : Fin n) (z : ℤ) {t : ℝ} (ht : |t| < W.outer c) (w : ℂ) :
    W.patch T G (W.comp c) =ᶠ[𝓝 (W.mid c + t + z * (2 * π), w)]
      fun p => G c (p.1 - W.mid c - z * (2 * π), p.2) := by
  have hc : Continuous fun p : ℝ × ℂ => |p.1 - W.mid c - z * (2 * π)| := by fun_prop
  have hlt : |W.mid c + t + z * (2 * π) - W.mid c - z * (2 * π)| < W.outer c := by
    rwa [show W.mid c + t + z * (2 * π) - W.mid c - z * (2 * π) = t by ring]
  filter_upwards [(hc.continuousAt (x := (W.mid c + t + z * (2 * π), w))).eventually_lt
    continuousAt_const hlt] with p hp
  conv_lhs => rw [show p = (W.mid c + (p.1 - W.mid c - z * (2 * π)) + z * (2 * π), p.2) from
    Prod.ext (by ring) rfl]
  exact W.patch_eq c z hp p.2

/-- Near a parameter a move is shorter than each margin. -/
theorem eventually_lt_margin (s : ℝ) : ∀ᶠ s' in 𝓝 s, ∀ c, |s' - s| < W.outer c - W.inner c :=
  eventually_all.2 fun c =>
    mem_of_superset (Metric.ball_mem_nhds s (sub_pos.2 (W.inner_lt c))) fun s' hs' => by
      rw [Metric.mem_ball, Real.dist_eq] at hs'
      exact hs'

/-- Near a parameter outside the inner windows which is in no window the old maps hold. -/
theorem patch_eventually_eq_of_notMem {i : Fin m} {s : ℝ}
    (hs : ∀ c (z : ℤ), W.comp c = i → W.outer c ≤ |s - W.mid c - z * (2 * π)|)
    (hG : ∀ c t w, W.inner c ≤ |t| → |t| < W.outer c → G c (t, w) = T (W.comp c) (W.mid c + t, w))
    (hT : ∀ i t w, T i (t + 2 * π, w) = T i (t, w)) (w : ℂ) :
    W.patch T G i =ᶠ[𝓝 (s, w)] T i := by
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (x := (s, w))
    (W.eventually_lt_margin s)] with p hp
  refine W.patch_eq_of_isOutside hG hT (fun c z hc => ?_) p.2
  have h1 := hs c z hc
  have hp : |p.1 - s| < W.outer c - W.inner c := hp c
  have h2 := abs_sub_abs_le_abs_sub (s - W.mid c - z * (2 * π)) (p.1 - W.mid c - z * (2 * π))
  rw [show s - W.mid c - z * (2 * π) - (p.1 - W.mid c - z * (2 * π)) = -(p.1 - s) by ring,
    abs_neg] at h2
  linarith

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {T : Fin m → ℝ × ℂ → N}

omit [IsManifold (𝓡 3) ∞ N] in
/-- A family of patches of a fixed system is smooth. -/
theorem contMDiff_patch {K : ℝ → Fin n → ℝ × ℂ → N}
    (hT : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (T i))
    (hper : ∀ i t w, T i (t + 2 * π, w) = T i (t, w))
    (hK : ∀ c, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      (fun q : ℝ × ℝ × ℂ => K q.1 c q.2) {q | |q.2.1| < W.outer c})
    (hG : ∀ u c t w, W.inner c ≤ |t| → |t| < W.outer c →
      K u c (t, w) = T (W.comp c) (W.mid c + t, w))
    (i : Fin m) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : ℝ × ℝ × ℂ => W.patch T (K q.1) i q.2 := by
  rintro ⟨u, s, w⟩
  by_cases h : ∀ c (z : ℤ), W.comp c = i → W.outer c ≤ |s - W.mid c - z * (2 * π)|
  · refine (((hT i).comp contMDiff_snd).contMDiffAt).congr_of_eventuallyEq ?_
    have hnear : ∀ᶠ q : ℝ × ℝ × ℂ in 𝓝 (u, s, w), W.IsOutside i q.2.1 := by
      filter_upwards [(continuous_fst.comp continuous_snd).continuousAt.preimage_mem_nhds
        (x := (u, s, w)) (W.eventually_lt_margin s)] with q hq c z hc
      have h1 := h c z hc
      have hq : |q.2.1 - s| < W.outer c - W.inner c := hq c
      have h2 := abs_sub_abs_le_abs_sub (s - W.mid c - z * (2 * π))
        (q.2.1 - W.mid c - z * (2 * π))
      rw [show s - W.mid c - z * (2 * π) - (q.2.1 - W.mid c - z * (2 * π)) = -(q.2.1 - s) by ring,
        abs_neg] at h2
      linarith
    filter_upwards [hnear] with q hq
    exact W.patch_eq_of_isOutside (hG q.1) hper hq q.2.2
  · obtain ⟨c, z, rfl, hlt⟩ : ∃ c, ∃ z : ℤ, W.comp c = i ∧
        |s - W.mid c - z * (2 * π)| < W.outer c := by simpa using h
    set L : ℝ × ℝ × ℂ → ℝ × ℝ × ℂ := fun q => (q.1, q.2.1 - W.mid c - z * (2 * π), q.2.2)
    have hL : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)))
        (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) ∞ L :=
      contMDiff_fst.prodMk (((contDiff_id.sub contDiff_const).sub contDiff_const).contMDiff.comp
        (contMDiff_fst.comp contMDiff_snd) |>.prodMk (contMDiff_snd.comp contMDiff_snd))
    have hop : IsOpen {q : ℝ × ℝ × ℂ | |q.2.1| < W.outer c} :=
      isOpen_lt (continuous_fst.comp continuous_snd).abs continuous_const
    refine (((hK c).contMDiffAt (hop.mem_nhds (show L (u, s, w) ∈ _ from hlt))).comp _
      hL.contMDiffAt).congr_of_eventuallyEq ?_
    have hc : Continuous fun q : ℝ × ℝ × ℂ => |q.2.1 - W.mid c - z * (2 * π)| := by fun_prop
    filter_upwards [(hc.continuousAt (x := (u, s, w))).eventually_lt continuousAt_const hlt]
      with q hq
    show W.patch T (K q.1) (W.comp c) q.2 = K q.1 c (q.2.1 - W.mid c - z * (2 * π), q.2.2)
    conv_lhs => rw [show q.2 =
      (W.mid c + (q.2.1 - W.mid c - z * (2 * π)) + z * (2 * π), q.2.2) from Prod.ext (by ring) rfl]
    exact W.patch_eq c z hq q.2.2

section Members

variable {G : Fin n → ℝ × ℂ → N}
  (hG : ∀ c t w, W.inner c ≤ |t| → |t| < W.outer c → G c (t, w) = T (W.comp c) (W.mid c + t, w))
  (hper : ∀ i t w, T i (t + 2 * π, w) = T i (t, w))

include hG hper

omit [IsManifold (𝓡 3) ∞ N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [TopologicalSpace N] in
/-- The new maps are injective, up to the period, when the pieces in the windows are, and avoid
the rest. -/
theorem injective_patch {S : Set ℂ}
    (hT : ∀ i j s t, ∀ w ∈ S, ∀ w' ∈ S, T i (s, w) = T j (t, w') →
      i = j ∧ w = w' ∧ ∃ z : ℤ, s - t = z * (2 * π))
    (hGG : ∀ c c' t t', |t| < W.inner c → |t'| < W.inner c' → ∀ w ∈ S, ∀ w' ∈ S,
      G c (t, w) = G c' (t', w') → c = c' ∧ t = t' ∧ w = w')
    (hGT : ∀ c t i s, |t| < W.inner c → W.IsOutside i s → ∀ w ∈ S, ∀ w' ∈ S,
      G c (t, w) ≠ T i (s, w'))
    (i j : Fin m) (s t : ℝ) (w : ℂ) (hw : w ∈ S) (w' : ℂ) (hw' : w' ∈ S)
    (e : W.patch T G i (s, w) = W.patch T G j (t, w')) :
    i = j ∧ w = w' ∧ ∃ z : ℤ, s - t = z * (2 * π) := by
  rcases W.exists_or_isOutside i s with ⟨c, a, z, rfl, ha, rfl⟩ | hs <;>
    rcases W.exists_or_isOutside j t with ⟨c', a', z', rfl, ha', rfl⟩ | ht
  · rw [W.patch_eq c z (ha.trans (W.inner_lt _)), W.patch_eq c' z' (ha'.trans (W.inner_lt _))] at e
    obtain ⟨rfl, rfl, rfl⟩ := hGG c c' a a' ha ha' w hw w' hw' e
    exact ⟨rfl, rfl, z - z', by push_cast; ring⟩
  · rw [W.patch_eq c z (ha.trans (W.inner_lt _)), W.patch_eq_of_isOutside hG hper ht] at e
    exact absurd e (hGT c a j t ha ht w hw w' hw')
  · rw [W.patch_eq c' z' (ha'.trans (W.inner_lt _)), W.patch_eq_of_isOutside hG hper hs] at e
    exact absurd e.symm (hGT c' a' i s ha' hs w' hw' w hw)
  · rw [W.patch_eq_of_isOutside hG hper hs, W.patch_eq_of_isOutside hG hper ht] at e
    exact hT i j s t w hw w' hw' e

omit [IsManifold (𝓡 3) ∞ N] in
/-- The new maps have bijective differentials where both the old maps and the pieces have. -/
theorem bijective_mfderiv_patch {i : Fin m} {s : ℝ} {w : ℂ}
    (hK : ∀ c t, |t| < W.outer c →
      MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (G c) (t, w) ∧
        Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (G c) (t, w)))
    (hT : Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (s, w))) :
    Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (W.patch T G i) (s, w)) := by
  by_cases h : ∀ c (z : ℤ), W.comp c = i → W.outer c ≤ |s - W.mid c - z * (2 * π)|
  · rw [(W.patch_eventually_eq_of_notMem h hG hper w).mfderiv_eq]
    exact hT
  · obtain ⟨c, z, rfl, hlt⟩ : ∃ c, ∃ z : ℤ, W.comp c = i ∧
        |s - W.mid c - z * (2 * π)| < W.outer c := by simpa using h
    have hev := W.patch_eventually_eq (T := T) (G := G) c z hlt w
    rw [show W.mid c + (s - W.mid c - z * (2 * π)) + z * (2 * π) = s by ring] at hev
    rw [hev.mfderiv_eq]
    set Ψ : ℝ × ℂ → ℝ × ℂ := fun p => p + ((-(W.mid c + z * (2 * π)) : ℝ), (0 : ℂ))
    have hfun : (fun p : ℝ × ℂ => G c (p.1 - W.mid c - z * (2 * π), p.2)) = G c ∘ Ψ :=
      funext fun p => congrArg (G c) (Prod.ext (by simp [Ψ]; ring) (by simp [Ψ]))
    have hΨ : Ψ (s, w) = (s - W.mid c - z * (2 * π), w) :=
      Prod.ext (by simp [Ψ]; ring) (by simp [Ψ])
    obtain ⟨hd, hb⟩ := hK c _ hlt
    rw [hfun, mfderiv_comp (s, w) (by rwa [hΨ])
      ((Cerf.contMDiff_prod_of_contDiff (Ψ := Ψ) (by fun_prop)).mdifferentiable (by simp) _), hΨ]
    refine hb.comp ?_
    rw [Cerf.mfderiv_prod_eq_fderiv, fderiv_add_const, fderiv_fun_id]
    exact bijective_id

end Members

end Windows

end HandleCalculus.Calculus

end
