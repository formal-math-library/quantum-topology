/-
Heights over the crossings of a moving diagram.
-/
import Canon.Lemmas.Links2.Proofs.MarkedSurface.CrossingPath
import Canon.Lemmas.Links2.Proofs.MarkedSurface.MulticurveLink
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.MetricSpace.PartitionOfUnity
import Mathlib.Analysis.Convex.PartitionOfUnity

/-!
# Heights carried along a family of diagrams

When a diagram moves, the order of the two strands of a crossing is carried along.  There are
heights of the curves at all times, continuous in the time, in which the strands are ordered in this
way: at one time such heights exist because the crossings are finitely many and simple, they serve
for the times nearby, and means of such heights are such heights.

## Main definitions and results

* `Published2.Links.MarkedSurface.CarriedOver`: the order of the strands carried along.
* `Published2.Links.MarkedSurface.carriedHeights`: the heights with this order.
* `Published2.Links.MarkedSurface.IsDiagramFamily.exists_carriedHeights`: a continuous choice.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Published2.Links.MarkedSurface

open Canon.MarkedSurface

variable {S : Canon.MarkedSurface} {n : ℕ} {a : Fin n → Bool} {Φ : Fin n → ℝ → ℝ → S.carrier}
  {i j : Fin n} {g : Fin n → ℝ → ℝ} {s : ℝ} {q : ℝ × ℝ}

/-- The same crossing with the strands in the other order. -/
theorem IsCrossing.swap (h : IsCrossing a Φ i j s q) : IsCrossing a Φ j i s q.swap :=
  ⟨h.2.1, h.1, h.2.2.1.symm, fun ⟨e, k, hk⟩ => h.2.2.2 ⟨e.symm, -k, by
    have hk : q.1 = q.2 + k := hk
    push_cast
    linarith⟩⟩

/-- The same path of crossings with the strands in the other order. -/
theorem IsCrossingPath.swap {I : Set ℝ} {σ : ℝ → ℝ × ℝ} (h : IsCrossingPath a Φ i j I σ) :
    IsCrossingPath a Φ j i I fun s => (σ s).swap :=
  ⟨continuous_swap.comp_continuousOn h.continuousOn, fun s hs => (h.isCrossing s hs).swap⟩

/-- The first strand of the crossing with the parameters `q` comes from a strand that was higher at
the time `0`. -/
def CarriedOver (a : Fin n → Bool) (Φ : Fin n → ℝ → ℝ → S.carrier) (g : Fin n → ℝ → ℝ) (i j : Fin n)
    (s : ℝ) (q : ℝ × ℝ) : Prop :=
  ∃ σ, IsCrossingPath a Φ i j (Icc 0 1) σ ∧ σ s = q ∧ g j (σ 0).2 < g i (σ 0).1

/-- The order is one of the strands of a crossing. -/
theorem CarriedOver.isCrossing (h : CarriedOver a Φ g i j s q) (hs : s ∈ Icc (0 : ℝ) 1) :
    IsCrossing a Φ i j s q :=
  let ⟨_, hσ, e, _⟩ := h
  e ▸ hσ.isCrossing s hs

/-- Of the strands of a crossing one comes from a higher strand. -/
theorem IsCrossing.carriedOver (h : IsDiagramFamily a Φ)
    (hg : ∀ i j q, IsCrossing a Φ i j 0 q → g i q.1 ≠ g j q.2) (hs : s ∈ Icc (0 : ℝ) 1)
    (hq : IsCrossing a Φ i j s q) : CarriedOver a Φ g i j s q ∨ CarriedOver a Φ g j i s q.swap := by
  obtain ⟨σ, hσ, e⟩ := hq.exists_path_Icc h hs
  rcases (hg i j _ (hσ.isCrossing 0 ⟨le_rfl, zero_le_one⟩)).lt_or_gt with h' | h'
  · exact .inr ⟨_, hσ.swap, congrArg Prod.swap e, h'⟩
  · exact .inl ⟨σ, hσ, e, h'⟩

/-- The order of the strands does not depend on the path. -/
theorem CarriedOver.not_swap (h : IsDiagramFamily a Φ) (hs : s ∈ Icc (0 : ℝ) 1)
    (hq : CarriedOver a Φ g i j s q) : ¬CarriedOver a Φ g j i s q.swap := by
  rintro ⟨σ', hσ', e', h'⟩
  obtain ⟨σ, hσ, e, hlt⟩ := hq
  have := hσ.swap.eqOn h hσ' isPreconnected_Icc hs ((congrArg Prod.swap e).trans e'.symm)
    (left_mem_Icc.2 zero_le_one)
  rw [← this] at h'
  exact hlt.not_gt h'

/-- Translated parameters. -/
theorem CarriedOver.add (h : IsDiagramFamily a Φ) (hper : ∀ i, a i = false → (g i).Periodic 1)
    (hq : CarriedOver a Φ g i j s q) {k l : ℤ} (hk : a i = true → k = 0) (hl : a j = true → l = 0) :
    CarriedOver a Φ g i j s (q + ((k : ℝ), (l : ℝ))) := by
  obtain ⟨σ, hσ, e, hlt⟩ := hq
  refine ⟨_, hσ.add h hk hl, by rw [e], ?_⟩
  show g j ((σ 0).2 + l) < g i ((σ 0).1 + k)
  rwa [apply_add_int (hper i) hk, apply_add_int (hper j) hl]

/-- The order of the strands is the same at the crossings nearby. -/
theorem CarriedOver.eventually (h : IsDiagramFamily a Φ) {s : unitInterval}
    (hq : CarriedOver a Φ g i j s q) : ∀ᶠ p : unitInterval × ℝ × ℝ in 𝓝 (s, q),
      IsCrossing a Φ i j p.1 p.2 → CarriedOver a Φ g i j p.1 p.2 := by
  obtain ⟨σ, hσ, rfl, hlt⟩ := hq
  obtain ⟨-, -, τ, -, -, hu⟩ := (hσ.isCrossing s s.2).exists_path h
  have h1 : Tendsto (fun p : unitInterval × ℝ × ℝ => ((p.1 : ℝ), p.2)) (𝓝 (s, σ s))
      (𝓝 ((s : ℝ), σ s)) :=
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).tendsto' _ _ rfl
  have hc : Continuous fun s : unitInterval => σ s := continuousOn_iff_continuous_domRestrict.1
    hσ.continuousOn
  have h2 : Tendsto (fun p : unitInterval × ℝ × ℝ => ((p.1 : ℝ), σ p.1)) (𝓝 (s, σ s))
      (𝓝 ((s : ℝ), σ s)) :=
    ((continuous_subtype_val.comp continuous_fst).prodMk (hc.comp continuous_fst)).tendsto' _ _ rfl
  filter_upwards [h1.eventually hu, h2.eventually hu] with p hp hp' hcr
  exact ⟨σ, hσ, (hp' (hσ.isCrossing _ p.1.2)).trans (hp hcr).symm, hlt⟩

/-- Two curves have finitely many crossings. -/
theorem IsDiagramFamily.finite_isCrossing (h : IsDiagramFamily a Φ) (i j : Fin n) (s : ℝ) :
    {q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 | IsCrossing a Φ i j s q}.Finite := by
  refine (isCompact_Icc.prod isCompact_Icc).induction_on (by simp)
    (fun A B hAB hB => hB.subset fun q hq => ⟨hAB hq.1, hq.2⟩)
    (fun A B hA hB => (hA.union hB).subset fun q hq => hq.1.imp (⟨·, hq.2⟩) (⟨·, hq.2⟩))
    fun q hq => ?_
  have h1 : Tendsto (fun q : ℝ × ℝ => (s, q)) (𝓝 q) (𝓝 (s, q)) :=
    (continuous_const.prodMk continuous_id).tendsto' _ _ rfl
  by_cases hc : IsCrossing a Φ i j s q
  · obtain ⟨-, -, σ, -, -, hu⟩ := hc.exists_path h
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (h1.eventually hu),
      (finite_singleton (σ s)).subset fun q' hq' => hq'.1 hq'.2⟩
  · exact ⟨_, mem_nhdsWithin_of_mem_nhds (h1.eventually
      (h.eventually_not_isCrossing (prod_mono (Icc_subset_paramDomain _)
        (Icc_subset_paramDomain _) hq) hc)),
      finite_empty.subset fun q' hq' => hq'.1 hq'.2⟩

/-- The heights at the time `s` in which the strands are ordered as they were at the time `0`. -/
def carriedHeights (a : Fin n → Bool) (Φ : Fin n → ℝ → ℝ → S.carrier) (g : Fin n → ℝ → ℝ) (s : ℝ) :
    Set (Fin n → C(ℝ, ℝ)) :=
  {c | (∀ i, a i = false → Function.Periodic (c i) 1) ∧
    (∀ i, a i = true → ∀ b, c i (endParam b) = g i (endParam b)) ∧
    ∀ i j q, CarriedOver a Φ g i j s q → c j q.2 < c i q.1}

/-- At each time there are such heights. -/
theorem IsDiagramFamily.carriedHeights_nonempty (h : IsDiagramFamily a Φ)
    (hper : ∀ i, a i = false → (g i).Periodic 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    (carriedHeights a Φ g s).Nonempty := by
  classical
  let T : Fin n → Set ℝ := fun i => Skein.HomotopicMulticurves.MarkedCurve.params (!a i) ∩
    ({0, 1} ∪ ⋃ j, Prod.fst '' {q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 | IsCrossing a Φ i j s q})
  let r : Fin n → ℝ → ℝ := fun i t => if t ∈ innerDomain (a i) then
    (if ∃ j u, CarriedOver a Φ g i j s (t, u) then 1 else 0) else g i t
  choose c hc hp hT using fun i => exists_continuous_eqOn (!a i) (T := T i)
    (((Set.toFinite _).union (finite_iUnion fun j => (h.finite_isCrossing i j s).image _)).subset
      inter_subset_right) inter_subset_left (r i)
  have hper' : ∀ i, a i = false → Function.Periodic (c i) 1 := fun i hi => hp i (by rw [hi]; rfl)
  have hval : ∀ i j q, IsCrossing a Φ i j s q →
      c i q.1 = if ∃ j u, CarriedOver a Φ g i j s (q.1, u) then 1 else 0 := by
    intro i j q hq
    obtain ⟨k, hk, hkI, hkp⟩ : ∃ k : ℤ, (a i = true → k = 0) ∧ q.1 + k ∈ Icc (0 : ℝ) 1 ∧
        q.1 + k ∈ Skein.HomotopicMulticurves.MarkedCurve.params (!a i) := by
      have h1 := hq.1
      cases hi : a i
      · refine ⟨-⌊q.1⌋, by simp, ?_⟩
        rw [Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor]
        exact ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, Int.fract_nonneg _,
          Int.fract_lt_one _⟩
      · rw [hi] at h1
        refine ⟨0, fun _ => rfl, ?_⟩
        rw [Int.cast_zero, add_zero]
        exact ⟨Ioo_subset_Icc_self h1, Ioo_subset_Icc_self h1⟩
    obtain ⟨l, hl, hlI⟩ := exists_add_mem_Icc hq.2.1
    have hcr := hq.add h hk hl
    rw [← apply_add_int (hper' i) hk,
      hT i ⟨hkp, .inr (mem_iUnion.2 ⟨j, _, ⟨⟨hkI, hlI⟩, hcr⟩, rfl⟩)⟩]
    refine (if_pos hcr.1).trans (if_congr ⟨fun ⟨j, u, hu⟩ => ⟨j, u, ?_⟩, fun ⟨j, u, hu⟩ =>
      ⟨j, u, ?_⟩⟩ rfl rfl)
    · have := hu.add h hper (k := -k) (l := 0) (fun h => by rw [hk h, neg_zero]) fun _ => rfl
      simpa using this
    · simpa using hu.add h hper (k := k) (l := 0) hk fun _ => rfl
  refine ⟨fun i => ⟨c i, hc i⟩, hper', fun i hi b => ?_, fun i j q hq => ?_⟩
  · show c i _ = _
    rw [hT i ⟨?_, .inl ?_⟩]
    · refine if_neg ?_
      rw [hi]
      cases b <;> simp [endParam, innerDomain]
    · rw [hi]
      cases b <;> simp [endParam, Skein.HomotopicMulticurves.MarkedCurve.params]
    · cases b <;> simp [endParam]
  · show c j _ < c i _
    have hcr := hq.isCrossing hs
    rw [hval i j q hcr, if_pos ⟨j, q.2, hq⟩, show c j q.2 = _ from hval j i _ hcr.swap, if_neg]
    · exact one_pos
    · rintro ⟨k, w, hw⟩
      have hcr' := hw.isCrossing hs
      rcases (h.isTransverse s).2.2.2.2.2.2.1 i j k q.1 hcr.1 q.2 hcr.2.1 w hcr'.2.1 hcr.2.2.1
        hcr'.2.2.1 with h' | h' | ⟨rfl, m, rfl⟩
      · exact hcr.2.2.2 h'
      · exact hcr'.2.2.2 h'
      · have := hw.add h hper (k := 0) (l := -m) (fun _ => rfl) fun hi => by
          rw [eq_zero_of_add_mem hcr.1 hcr'.2.1 hi, neg_zero]
        exact hq.not_swap h hs (show CarriedOver a Φ g j i s (q.2, q.1) by simpa using this)

/-- Means of such heights are such heights. -/
theorem convex_carriedHeights : Convex ℝ (carriedHeights a Φ g s) := by
  rintro c ⟨h1, h2, h3⟩ c' ⟨h1', h2', h3'⟩ x y hx hy hxy
  refine ⟨fun i hi t => ?_, fun i hi b => ?_, fun i j q hq => ?_⟩
  · show x * c i (t + 1) + y * c' i (t + 1) = x * c i t + y * c' i t
    rw [h1 i hi, h1' i hi]
  · show x * c i _ + y * c' i _ = _
    rw [h2 i hi, h2' i hi, ← add_mul, hxy, one_mul]
  · have := convex_Ioi (0 : ℝ) (sub_pos.2 (h3 i j q hq)) (sub_pos.2 (h3' i j q hq)) hx hy hxy
    show x * c j _ + y * c' j _ < x * c i _ + y * c' i _
    have h' : 0 < x * (c i q.1 - c j q.2) + y * (c' i q.1 - c' j q.2) := this
    linarith

/-- Heights of this kind at one time are so at the times nearby. -/
theorem eventually_mem_carriedHeights (h : IsDiagramFamily a Φ)
    (hper : ∀ i, a i = false → (g i).Periodic 1)
    (hg : ∀ i j q, IsCrossing a Φ i j 0 q → g i q.1 ≠ g j q.2) {s : unitInterval}
    {c : Fin n → C(ℝ, ℝ)} (hc : c ∈ carriedHeights a Φ g s) :
    ∀ᶠ s' : unitInterval in 𝓝 s, c ∈ carriedHeights a Φ g s' := by
  have key : ∀ i j, ∀ᶠ s' : unitInterval in 𝓝 s, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      CarriedOver a Φ g i j s' q → c j q.2 < c i q.1 := fun i j => by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun q hq => ?_
    have h1 : Tendsto (fun p : unitInterval × ℝ × ℝ => ((p.1 : ℝ), p.2)) (𝓝 (s, q))
        (𝓝 ((s : ℝ), q)) :=
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).tendsto' _ _ rfl
    by_cases hcr : IsCrossing a Φ i j s q
    · rcases hcr.carriedOver h hg s.2 with h' | h'
      · have h2 : Tendsto (fun p : unitInterval × ℝ × ℝ => c j p.2.2) (𝓝 (s, q)) (𝓝 (c j q.2)) :=
          ((c j).continuous.comp continuous_snd.snd).tendsto' _ _ rfl
        have h3 : Tendsto (fun p : unitInterval × ℝ × ℝ => c i p.2.1) (𝓝 (s, q)) (𝓝 (c i q.1)) :=
          ((c i).continuous.comp continuous_snd.fst).tendsto' _ _ rfl
        exact (h2.eventually_lt h3 (hc.2.2 i j q h')).mono fun _ h _ => h
      · have h2 : Tendsto (fun p : unitInterval × ℝ × ℝ => (p.1, p.2.swap)) (𝓝 (s, q))
            (𝓝 (s, q.swap)) :=
          (continuous_fst.prodMk (continuous_swap.comp continuous_snd)).tendsto' _ _ rfl
        exact (h2.eventually (h'.eventually h)).mono fun p hp hp' =>
          absurd (hp (hp'.isCrossing p.1.2).swap) (hp'.not_swap h p.1.2)
    · exact (h1.eventually (h.eventually_not_isCrossing (prod_mono (Icc_subset_paramDomain _)
        (Icc_subset_paramDomain _) hq) hcr)).mono
        fun p hp hp' => absurd (hp'.isCrossing p.1.2) hp
  refine (eventually_all.2 fun i => eventually_all.2 (key i)).mono fun s' hs' =>
    ⟨hc.1, hc.2.1, fun i j q hq => ?_⟩
  have hcr := hq.isCrossing s'.2
  obtain ⟨k, hk, hk'⟩ := exists_add_mem_Icc hcr.1
  obtain ⟨l, hl, hl'⟩ := exists_add_mem_Icc hcr.2.1
  have : c j (q.2 + l) < c i (q.1 + k) := hs' i j (q + ((k : ℝ), (l : ℝ))) ⟨hk', hl'⟩
    (hq.add h hper hk hl)
  rwa [apply_add_int (hc.1 j) hl, apply_add_int (hc.1 i) hk] at this

/-- **Heights can be carried along a family of diagrams.** -/
theorem IsDiagramFamily.exists_carriedHeights (h : IsDiagramFamily a Φ)
    (hper : ∀ i, a i = false → (g i).Periodic 1)
    (hg : ∀ i j q, IsCrossing a Φ i j 0 q → g i q.1 ≠ g j q.2) :
    ∃ H : C(unitInterval, Fin n → C(ℝ, ℝ)), ∀ s : unitInterval, H s ∈ carriedHeights a Φ g s :=
  exists_continuous_forall_mem_convex_of_local_const (fun _ => convex_carriedHeights) fun s =>
    let ⟨c, hc⟩ := h.carriedHeights_nonempty hper s.2
    ⟨c, eventually_mem_carriedHeights h hper hg hc⟩

end Published2.Links.MarkedSurface
