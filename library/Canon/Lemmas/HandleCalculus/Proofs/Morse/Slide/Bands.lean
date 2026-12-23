/-
The orbits of a pseudo-gradient through a band of values.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.MoveCut
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.Down
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.FamilyFlow
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.IsotopicTubes

/-!
# Orbits through a band

The levels of regular values of a function are cuts for its pseudo-gradients, and an orbit from
the level of one value meets that of another unless it ends between them.  So an isotopy of tubes
in one level is carried to another by a family of pseudo-gradients whose orbits from the tubes
cross the band.

## Main results

* `HandleCalculus.Cerf.isFlowCut_sub_const`, `mem_crossed_sub_iff`;
* `HandleCalculus.Cerf.HasOrbitLimits`: orbits leave every strip unless they end at zeros;
* `HandleCalculus.Cerf.mem_crossed_of_above`, `mem_crossed_of_below`: crossing a band;
* `HandleCalculus.Cerf.AreIsotopicTubes.familyCrossPoint`: isotopies carried by a family.
-/

noncomputable section

open Set Filter Function Canon Canon.FlowHandle HandleCalculus.GeneralPosition
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {g : M → ℝ} {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}
  {c c' : ℝ} {x a b : M}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] in
/-- The level of a value as the zero set of a cut. -/
theorem setOf_sub_eq_zero (g : M → ℝ) (c : ℝ) : {x | g x - c = 0} = g ⁻¹' {c} :=
  Set.ext fun _ => sub_eq_zero

/-- The level of a regular value is a cut of every pseudo-gradient. -/
theorem isFlowCut_sub_const (hg : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g) (hX : IsPseudoGradient g X)
    (hc : ∀ p, IsCriticalPoint (𝓡 4) g p → g p ≠ c) : IsFlowCut X fun x => g x - c := by
  refine ⟨hg.sub contMDiff_const, fun x hx => ?_⟩
  have hd : differential (𝓡 4) 𝓘(ℝ, ℝ) (fun y => g y - c) x (X x) =
      differential (𝓡 4) 𝓘(ℝ, ℝ) g x (X x) :=
    DFunLike.congr_fun ((((hg x).mdifferentiableAt (by simp)).hasMFDerivAt.sub
      (hasMFDerivAt_const c x)).mfderiv.trans (sub_zero _)) (X x)
  rw [hd]
  exact hX.pos x fun hp => hc x hp (sub_eq_zero.1 hx)

/-- A level is crossed exactly by the orbits which come from below it and end above it. -/
theorem mem_crossed_sub_iff (hh : IsFlowCut X fun y => g y - c) (hφ : IsFlowOf φ X)
    (ha : X a = 0) (hb : X b = 0) (hta : Tendsto (fun t => φ t x) atBot (𝓝 a))
    (htb : Tendsto (fun t => φ t x) atTop (𝓝 b)) :
    x ∈ IsFlowCut.crossed φ (fun y => g y - c) ↔ g a < c ∧ c < g b := by
  simp only [hh.mem_crossed_iff hφ ha hb hta htb, sub_neg, sub_pos]

/-- Each orbit comes from a critical point or down from below every value, and goes to a critical
point or up above every value. -/
structure HasOrbitLimits (g : M → ℝ) (φ : ℝ → M → M) : Prop where
  /-- The backward alternative. -/
  backward : ∀ x, (∃ a, IsCriticalPoint (𝓡 4) g a ∧ Tendsto (fun t => φ t x) atBot (𝓝 a)) ∨
    Tendsto (fun t => g (φ t x)) atBot atBot
  /-- The forward alternative. -/
  forward : ∀ x, (∃ b, IsCriticalPoint (𝓡 4) g b ∧ Tendsto (fun t => φ t x) atTop (𝓝 b)) ∨
    Tendsto (fun t => g (φ t x)) atTop atTop

variable [T2Space M]

/-- An orbit which moves ends above where it is. -/
theorem lt_of_tendsto_atTop (hg : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g) (hX : IsPseudoGradient g X)
    (hφ : IsFlowOf φ X) (hx : ¬IsCriticalPoint (𝓡 4) g x)
    (htb : Tendsto (fun t => φ t x) atTop (𝓝 b)) : g x < g b := by
  have hm := hX.strictMono_height hφ hg hx
  have h1 := hm zero_lt_one
  simp only [hφ.map_zero] at h1
  exact h1.trans_le (hm.monotone.ge_of_tendsto ((hg.continuous.tendsto b).comp htb) 1)

/-- An orbit which moves comes from below where it is. -/
theorem lt_of_tendsto_atBot (hg : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g) (hX : IsPseudoGradient g X)
    (hφ : IsFlowOf φ X) (hx : ¬IsCriticalPoint (𝓡 4) g x)
    (hta : Tendsto (fun t => φ t x) atBot (𝓝 a)) : g a < g x := by
  have hm := hX.strictMono_height hφ hg hx
  have h1 := hm (show (-1 : ℝ) < 0 by norm_num)
  simp only [hφ.map_zero] at h1
  exact (hm.monotone.le_of_tendsto ((hg.continuous.tendsto a).comp hta) (-1)).trans_lt h1

/-- Every orbit of a pseudo-gradient on a closed manifold has its two ends at critical points. -/
theorem hasOrbitLimits [CompactSpace M] (hg : IsMorseFunction (𝓡 4) g)
    (hX : IsPseudoGradient g X) (hφ : IsFlowOf φ X) : HasOrbitLimits g φ where
  backward x :=
    let ⟨⟨a, ha, hta⟩, _⟩ := exists_limits hg hX hφ x
    .inl ⟨a, hX.eq_zero_iff.1 ha, hta⟩
  forward x :=
    let ⟨_, b, hb, htb⟩ := exists_limits hg hX hφ x
    .inl ⟨b, hX.eq_zero_iff.1 hb, htb⟩

omit [T2Space M] in
/-- A level is crossed exactly by the orbits which do not come from above it and do not end
below it. -/
theorem HasOrbitLimits.mem_crossed_iff (L : HasOrbitLimits g φ)
    (hg : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g) (hX : IsPseudoGradient g X) (hφ : IsFlowOf φ X)
    (hc : ∀ p, IsCriticalPoint (𝓡 4) g p → g p ≠ c) :
    x ∈ IsFlowCut.crossed φ (fun y => g y - c) ↔
      (∀ a, IsCriticalPoint (𝓡 4) g a → Tendsto (fun t => φ t x) atBot (𝓝 a) → g a < c) ∧
        ∀ b, IsCriticalPoint (𝓡 4) g b → Tendsto (fun t => φ t x) atTop (𝓝 b) → c < g b := by
  have hh := isFlowCut_sub_const hg hX hc
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨fun a ha hta => (hc a ha).lt_or_gt.resolve_right fun hlt => ?_,
      fun b hb htb => (hc b hb).lt_or_gt.resolve_left fun hlt => ?_⟩
    · obtain ⟨s, hs, hst⟩ := ((((hg.continuous.tendsto a).comp hta).eventually
        (eventually_gt_nhds hlt)).and (eventually_lt_atBot t)).exists
      simp only [comp_apply] at hs
      have := hh.pos_of_lt hφ (s := s) (x := x) (sub_nonneg.2 hs.le) hst
      linarith
    · obtain ⟨s, hs, hts⟩ := ((((hg.continuous.tendsto b).comp htb).eventually
        (eventually_lt_nhds hlt)).and (eventually_gt_atTop t)).exists
      simp only [comp_apply] at hs
      have := hh.pos_of_lt hφ ht.ge hts
      linarith
  · rintro ⟨hA, hB⟩
    obtain ⟨s, hs⟩ : ∃ s, g (φ s x) < c := by
      rcases L.backward x with ⟨a, ha, hta⟩ | h
      · exact (((hg.continuous.tendsto a).comp hta).eventually
          (eventually_lt_nhds (hA a ha hta))).exists
      · exact (h.eventually_lt_atBot c).exists
    obtain ⟨t, ht⟩ : ∃ t, c < g (φ t x) := by
      rcases L.forward x with ⟨b, hb, htb⟩ | h
      · exact (((hg.continuous.tendsto b).comp htb).eventually
          (eventually_gt_nhds (hB b hb htb))).exists
      · exact (h.eventually_gt_atTop c).exists
    exact intermediate_value_univ s t
      (hh.contMDiff.continuous.comp (hφ.continuous.comp (continuous_id.prodMk continuous_const)))
      ⟨(sub_neg.2 hs).le, (sub_pos.2 ht).le⟩

/-- A point of a level crosses every higher one above which it does not end before. -/
theorem mem_crossed_of_below (L : HasOrbitLimits g φ) (hg : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g)
    (hX : IsPseudoGradient g X) (hφ : IsFlowOf φ X)
    (hc : ∀ p, IsCriticalPoint (𝓡 4) g p → g p ≠ c)
    (hc' : ∀ p, IsCriticalPoint (𝓡 4) g p → g p ≠ c') (hx : g x = c) (hcc : c ≤ c')
    (hno : ∀ p, IsCriticalPoint (𝓡 4) g p → g p ∈ Ioo c c' →
      ¬Tendsto (fun t => φ t x) atTop (𝓝 p)) :
    x ∈ IsFlowCut.crossed φ (fun y => g y - c') := by
  have hxc : ¬IsCriticalPoint (𝓡 4) g x := fun hp => hc x hp hx
  refine (L.mem_crossed_iff hg hX hφ hc').2
    ⟨fun a _ hta => (lt_of_tendsto_atBot hg hX hφ hxc hta).trans_le (hx ▸ hcc),
      fun b hb htb => ?_⟩
  by_contra! hle
  exact hno b hb ⟨hx ▸ lt_of_tendsto_atTop hg hX hφ hxc htb, hle.lt_of_ne (hc' b hb)⟩ htb

/-- A point of a level crosses every lower one below which it does not come from after. -/
theorem mem_crossed_of_above (L : HasOrbitLimits g φ) (hg : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g)
    (hX : IsPseudoGradient g X) (hφ : IsFlowOf φ X)
    (hc : ∀ p, IsCriticalPoint (𝓡 4) g p → g p ≠ c)
    (hc' : ∀ p, IsCriticalPoint (𝓡 4) g p → g p ≠ c') (hx : g x = c') (hcc : c ≤ c')
    (hno : ∀ p, IsCriticalPoint (𝓡 4) g p → g p ∈ Ioo c c' →
      ¬Tendsto (fun t => φ t x) atBot (𝓝 p)) :
    x ∈ IsFlowCut.crossed φ (fun y => g y - c) := by
  have hxc : ¬IsCriticalPoint (𝓡 4) g x := fun hp => hc' x hp hx
  refine (L.mem_crossed_iff hg hX hφ hc).2 ⟨fun a ha hta => ?_,
    fun b _ htb => (hx.symm ▸ hcc : c ≤ g x).trans_lt (lt_of_tendsto_atTop hg hX hφ hxc htb)⟩
  by_contra! hle
  exact hno a ha ⟨hle.lt_of_ne (hc a ha).symm, hx ▸ lt_of_tendsto_atBot hg hX hφ hxc hta⟩ hta

omit [T2Space M] in
/-- An isotopy in the level of a cut all of whose orbits, each under its member of a family, cross
a second cut gives there an isotopy. -/
theorem AreIsotopicTubes.familyCrossPoint {W : ℝ → M → EuclideanSpace ℝ (Fin 4)}
    {Φ : ℝ → ℝ → M → M} {h k : M → ℝ} (hh : ∀ u, IsFlowCut (W u) h)
    (hk : ∀ u, IsFlowCut (W u) k) (hΦ : ∀ u, IsFlowOf (Φ u) (W u))
    (hΦs : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 4))) (𝓡 4) ∞
      fun q : ℝ × ℝ × M => Φ q.1 q.2.1 q.2.2)
    {m : ℕ} {H : ℝ → Fin m → ℝ × ℂ → M}
    (hH : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 4) ∞
      fun q : ℝ × ℝ × ℂ => H q.1 i q.2)
    (hHt : ∀ u, IsTubeSystem ({x | k x = 0} ∩ IsFlowCut.crossed (Φ u) h) (H u)) :
    AreIsotopicTubes {x | h x = 0} (fun i p => crossPoint (Φ 0) h (H 0 i p))
      fun i p => crossPoint (Φ 1) h (H 1 i p) :=
  ⟨fun u i p => crossPoint (Φ u) h (H u i p), fun i q =>
    (contMDiffAt_familyCrossing hh hΦ hΦs ((hHt q.1).mem i q.2).2).comp q
      (f := fun q : ℝ × ℝ × ℂ => (q.1, H q.1 i q.2)) (contMDiffAt_fst.prodMk (hH i q)),
    fun u => (hHt u).crossPoint (hh u) (hk u) (hΦ u), rfl, rfl⟩

end HandleCalculus.Cerf

end
