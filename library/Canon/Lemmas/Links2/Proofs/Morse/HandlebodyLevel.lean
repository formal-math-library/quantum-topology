/-
The lower handlebody of a gradient-like field: the notions of the proofs and the official ones.
-/
import Canon.Lemmas.BordismPresentation.Generation.MorseGeneric
import Canon.Lemmas.FloerAnalysis.SpinClass.LowerFlow
import Canon.Lemmas.Links2.Morse.Increase
import Canon.Lemmas.Links2.Morse.MorseChart
import Canon.Lemmas.Links2.Proofs.Morse.FlowLimits
import Canon.Lemmas.Links2.Proofs.Morse.HeegaardFlow
import Canon.Published2.Morse.Graph
import Canon.Published2.Morse.HandlebodyLevel

/-!
# The lower handlebody of a gradient-like field

The proofs describe the handlebody below a level of a Morse function on a three-manifold by the flow
of a gradient-like field, its zeros below the level and charts in which the field is linear there.
Such data exist exactly if the level is a handlebody level in the official sense.  The core of the
handlebody is the official lower graph if all critical points of index at most one lie below the
level, and the circles on the level are the official `α`-curves.

## Main results

* `Published2.Links.Morse.isHandlebodyLevel_iff`: the levels.
* `Published2.Links.Morse.core_eq_lowerGraph_iff`: the core.
* `Published2.Links.Morse.circle_eq_alphaCurve`: the circles.
-/

open Set Filter Manifold FloerAnalysis.SpinClass Published2.Morse
open scoped Manifold ContDiff Topology

namespace Published2.Links.Morse

variable {M : Type*} [TopologicalSpace M] [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M] {f : M → ℝ}
  {w : ∀ q : M, TangentSpace (𝓡 3) q} {g : ℕ} {c : ℝ} {p q : M} {k : ℕ}
  {e : OpenPartialHomeomorph M R3}

/-- The linear charts of the proofs with the signs of the index `k` are the official ones. -/
theorem isLinearIn_iff (hk : k ≤ 3) (hp : p ∈ e.source) (h0 : e p = 0) :
    IsLinearIn w e (fun i => if (i : ℕ) < k then -1 else 1) ↔ IsLinearChart (𝓡 3) w p k e := by
  have key : ∀ v : R3,
      (WithLp.toLp 2 fun i : Fin 3 => (if (i : ℕ) < k then (-1 : ℝ) else 1) * v i) =
        standardField k v := fun v => PiLp.ext fun i => by
    simp only [standardField]
    split_ifs <;> simp
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨isCentredChart_iff.2 ⟨h1, hp, h0⟩, hk, fun x hx => (h2 x hx).trans (key _)⟩
  · intro h
    exact ⟨(isCentredChart_iff.1 h.toIsCentredChart).1,
      fun x hx => (h.mfderiv_apply x hx).trans (key _).symm⟩

/-- The centre of a linear chart of the field is a critical point with the index of the chart. -/
private theorem critical_of_isLinearIn (h : IsGradientLike (𝓡 3) f w) (hk : k ≤ 3)
    (hp : p ∈ e.source) (h0 : e p = 0)
    (he : IsLinearIn w e fun i => if (i : ℕ) < k then -1 else 1) :
    IsCriticalPoint (𝓡 3) f p ∧ morseIndexB (𝓡 3) f p = k :=
  (isLinearZero_iff_isCriticalPoint h).1
    (isLinearZero_iff.2 ⟨3, e, (isLinearIn_iff hk hp h0).1 he⟩)

section LowerFlow

variable (F : LowerFlow w g)

/-- The source is a critical point of index zero. -/
private theorem critical₀ (h : IsGradientLike (𝓡 3) F.f w) :
    IsCriticalPoint (𝓡 3) F.f F.a₀ ∧ morseIndexB (𝓡 3) F.f F.a₀ = 0 :=
  critical_of_isLinearIn h (by simp) F.mem_e₀ F.e₀_a₀ (by simpa using F.linear₀)

/-- The saddles are critical points of index one. -/
private theorem critical₁ (h : IsGradientLike (𝓡 3) F.f w) (i : Fin g) :
    IsCriticalPoint (𝓡 3) F.f (F.a i) ∧ morseIndexB (𝓡 3) F.f (F.a i) = 1 :=
  critical_of_isLinearIn h (by simp) (F.mem_e i) (F.e_a i) <| by
    convert F.linear i using 1
    ext j
    fin_cases j <;> simp

/-- There are no other critical points up to the level. -/
private theorem eq_of_critical (h : IsGradientLike (𝓡 3) F.f w) (hp : IsCriticalPoint (𝓡 3) F.f p)
    (hle : F.f p ≤ F.c) : F.f p < F.c ∧ (p = F.a₀ ∨ ∃ i, p = F.a i) := by
  have := (F.zero_iff p hle).1 (h.eq_zero hp)
  refine ⟨?_, this⟩
  rcases this with rfl | ⟨i, rfl⟩
  exacts [F.a₀_lt, F.a_lt i]

variable [T2Space M]

/-- The circles on the level in the sense of the proofs are the official `α`-curves. -/
theorem circle_eq_alphaCurve (i : Fin g) : F.circle i = alphaCurve w F.level (F.a i) := by
  ext q
  rw [alphaCurve, mem_inter_iff, and_comm, mem_unstableManifold_iff_tendsto
    (F.field_smooth.of_le (by simp)) F.flow_zero F.integral]
  rfl

variable [CompactSpace M]

/-- The core of the handlebody below the level is the official lower graph exactly if all critical
points of index at most one lie below the level. -/
theorem core_eq_lowerGraph_iff (h : IsGradientLike (𝓡 3) F.f w) :
    F.core = lowerGraph F.f w 1 ↔
      ∀ p, IsCriticalPoint (𝓡 3) F.f p → morseIndexB (𝓡 3) F.f p ≤ 1 → F.f p < F.c := by
  have hlim {p q} := mem_stableManifold_iff_tendsto (F.field_smooth.of_le (by simp)) F.flow_zero
    F.integral (p := p) (x := q)
  constructor
  · intro he p hp hi
    have hq : p ∈ F.core := he ▸ ⟨p, hp, hi, self_mem_stableManifold (h.eq_zero hp)⟩
    exact (eq_of_critical F h hp hq.1).1
  · intro H
    ext q
    constructor
    · intro hq
      by_cases h0 : w q = 0
      · rcases (F.zero_iff q hq.1).1 h0 with rfl | ⟨i, rfl⟩
        · exact ⟨_, (critical₀ F h).1, (critical₀ F h).2.le.trans zero_le_one,
            self_mem_stableManifold h0⟩
        · exact ⟨_, (critical₁ F h i).1, (critical₁ F h i).2.le, self_mem_stableManifold h0⟩
      · obtain ⟨i, hi⟩ := F.exists_saddle_atTop hq h0
        exact ⟨_, (critical₁ F h i).1, (critical₁ F h i).2.le, hlim.2 hi⟩
    · rintro ⟨p, hp, hi, hq⟩
      have hpc := H p hp hi
      refine ⟨(h.le_of_mem_stableManifold hq).trans hpc.le, fun ⟨t, ht⟩ => hpc.not_ge ?_⟩
      rw [← ht]
      refine h.le_of_mem_stableManifold (hlim.2 ?_)
      have := (hlim.1 hq).comp (tendsto_atTop_add_const_right atTop t tendsto_id)
      simpa only [Function.comp_def, id, F.flow_add] using this

end LowerFlow

variable [T2Space M] [CompactSpace M]

/-- The data of the proofs below the level `c` exist for a gradient-like field exactly if `c` is a
handlebody level in the official sense. -/
theorem isHandlebodyLevel_iff :
    IsHandlebodyLevel f w c g ↔
      IsGradientLike (𝓡 3) f w ∧ ∃ F : LowerFlow w g, F.f = f ∧ F.c = c := by
  constructor
  · intro h
    have hw := h.isGradientLike
    refine ⟨hw, ?_⟩
    have hzero : ∀ {p}, w p = 0 → IsCriticalPoint (𝓡 3) f p :=
      (isGradientLike_iff.1 hw).2.isCriticalPoint_of_field_eq_zero
    have hfin : {p | IsCriticalPoint (𝓡 3) f p}.Finite :=
      BordismPresentation.finite_setOf_isCriticalPoint hw.contMDiff fun p hp => by
        obtain ⟨n, k, φ, hφ, -⟩ := hw.exists_chart p hp
        exact hφ.isNondegenerateCriticalPointB
    have hchart : ∀ p k, IsCriticalPoint (𝓡 3) f p → morseIndexB (𝓡 3) f p = k →
        ∃ e : OpenPartialHomeomorph M R3, p ∈ e.source ∧ e p = 0 ∧
          IsLinearIn w e fun i => if (i : ℕ) < k then -1 else 1 := by
      rintro p k hp rfl
      obtain ⟨n, k, φ, h1, h2⟩ := hw.exists_chart p hp
      obtain rfl := eq_of_isCentredChart h1.toIsCentredChart
      rw [h1.morseIndexB_eq]
      exact ⟨φ, h2.mem_source, h2.apply_eq_zero,
        (isLinearIn_iff h2.index_le h2.mem_source h2.apply_eq_zero).2 h2⟩
    obtain ⟨a₀, ⟨ha₀, ha₀c, hi₀⟩, hu⟩ := h.existsUnique_minimum
    have hS : {p | IsCriticalPoint (𝓡 3) f p ∧ f p < c ∧ morseIndexB (𝓡 3) f p = 1}.Finite :=
      hfin.subset fun p hp => hp.1
    have := hS.to_subtype
    -- the saddles are numbered
    let E := (Finite.equivFinOfCardEq (n := g) (by
      have := h.encard_saddles
      rw [← hS.cast_ncard_eq] at this
      exact_mod_cast this)).symm
    obtain ⟨e₀, h1, h2, h3⟩ := hchart a₀ 0 ha₀ hi₀
    choose e h4 h5 h6 using fun i => hchart (E i) 1 (E i).2.1 (E i).2.2.2
    obtain ⟨Θ, hΘ, hΘ0, hΘi, hΘa, -⟩ := exists_flow hw.contMDiff_field
    exact ⟨{
      Θ := Θ
      contMDiff := hΘ
      flow_zero := hΘ0
      integral := hΘi
      flow_add := hΘa
      field_smooth := hw.contMDiff_field
      f := f
      c := c
      f_smooth := hw.contMDiff
      increasing := fun q hq => hw.pos q fun hc => hq (hw.eq_zero hc)
      a₀ := a₀
      a := fun i => E i
      e₀ := e₀
      e := e
      finite := hfin.subset fun p hp => hzero hp
      zero_iff := fun q hq => by
        constructor
        · intro h0
          have hlt := hq.lt_of_ne (h.apply_ne q (hzero h0))
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (h.index_le_one q (hzero h0) hlt) with hi | hi
          · exact Or.inl (hu q ⟨hzero h0, hlt, hi⟩)
          · exact Or.inr ⟨E.symm ⟨q, hzero h0, hlt, hi⟩, by simp⟩
        · rintro (rfl | ⟨i, rfl⟩)
          exacts [hw.eq_zero ha₀, hw.eq_zero (E i).2.1]
      field_a₀ := hw.eq_zero ha₀
      field_a := fun i => hw.eq_zero (E i).2.1
      a₀_lt := ha₀c
      a_lt := fun i => (E i).2.2.1
      injective := Subtype.val_injective.comp E.injective
      a₀_ne := fun i hi => by
        have := (E i).2.2.2
        rw [hi, hi₀] at this
        exact zero_ne_one this
      mem_e₀ := h1
      e₀_a₀ := h2
      linear₀ := by simpa using h3
      mem_e := h4
      e_a := h5
      linear := fun i => by
        convert h6 i using 1
        ext j
        fin_cases j <;> simp }, rfl, rfl⟩
  · rintro ⟨h, F, rfl, rfl⟩
    obtain ⟨ha₀, hi₀⟩ := critical₀ F h
    refine ⟨h, fun p hp he => (eq_of_critical F h hp he.le).1.ne he,
      ⟨F.a₀, ⟨ha₀, F.a₀_lt, hi₀⟩, ?_⟩, ?_, fun p hp hlt => ?_⟩
    · rintro p ⟨hp, hlt, h0⟩
      rcases (eq_of_critical F h hp hlt.le).2 with rfl | ⟨i, rfl⟩
      · rfl
      · exact absurd ((critical₁ F h i).2.symm.trans h0) one_ne_zero
    · have : {p | IsCriticalPoint (𝓡 3) F.f p ∧ F.f p < F.c ∧ morseIndexB (𝓡 3) F.f p = 1} =
          range F.a := by
        ext p
        constructor
        · rintro ⟨hp, hlt, h1⟩
          rcases (eq_of_critical F h hp hlt.le).2 with rfl | ⟨i, rfl⟩
          · exact absurd (hi₀.symm.trans h1) zero_ne_one
          · exact ⟨i, rfl⟩
        · rintro ⟨i, rfl⟩
          exact ⟨(critical₁ F h i).1, F.a_lt i, (critical₁ F h i).2⟩
      rw [this, ← image_univ, F.injective.encard_image]
      simp
    · rcases (eq_of_critical F h hp hlt.le).2 with rfl | ⟨i, rfl⟩
      exacts [hi₀.le.trans zero_le_one, (critical₁ F h i).2.le]

end Published2.Links.Morse
