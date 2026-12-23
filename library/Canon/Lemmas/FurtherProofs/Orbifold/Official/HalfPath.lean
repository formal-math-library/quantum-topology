/-
Paths of pairs of forms over a bifold on a half line.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.WeightedPairs

/-!
# Paths of pairs on a half line

A path of pairs of a section and a one-form over a bifold which is defined on a half line is cut off
to one on the whole line.  It is exponentially small if and only if the path on the whole line is
bounded by an exponential weight.

## Main result

* `FurtherProofs.Orbifold.Official.isExpSmall_iff_isWeightedPair`
-/

open scoped ContDiff Topology
open Set Filter InstantonWeb
open FurtherProofs.InstantonKnot.Official (IsWeightedPair exists_bound_iff)

noncomputable section

namespace FurtherProofs.Orbifold.Official

section

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {w χ : ℝ → ℝ} {S T B O : Set ℝ} {U K : Set E} {f h : ℝ × E → G}
  {ε a b c r : ℝ}

/-- Bounds by a weight only depend on the times off a compact set. -/
private theorem derivBoundOn_of_eq (hw : Continuous w) (hw0 : ∀ t, 0 < w t) (hO : IsOpen O)
    (hTO : T ⊆ O) (hT : IsClosed T) (hB : IsCompact B) (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) (hh : ContDiffOn ℝ ∞ h (O ×ˢ U)) (he : ∀ t ∈ T, t ∉ B → ∀ x ∈ K,
      h =ᶠ[𝓝 (t, x)] 0 ∨ t ∈ S ∧ h =ᶠ[𝓝 (t, x)] f) {N : ℕ}
    (hf : DerivBoundOn N (fun z => w z.1) f (S ×ˢ K)) :
    DerivBoundOn N (fun z => w z.1) h (T ×ˢ K) := by
  refine ⟨fun k hk => ?_⟩
  obtain ⟨c, hc⟩ := hf.exists_bound k hk
  have hOU := hO.prod hU
  have h1 : ContinuousOn (fun z => ‖iteratedFDeriv ℝ k h z‖ / w z.1) ((B ∩ T) ×ˢ K) := by
    refine ContinuousOn.div ?_ (hw.comp continuous_fst).continuousOn fun z _ => (hw0 z.1).ne'
    refine (ContinuousOn.congr (hh.continuousOn_iteratedFDerivWithin (m := k) (mod_cast le_top)
      hOU.uniqueDiffOn) fun z hz => ?_).norm.mono (prod_mono (inter_subset_right.trans hTO) hKU)
    exact (iteratedFDerivWithin_of_isOpen k hOU hz).symm
  obtain ⟨d, hd⟩ := ((hB.inter_right hT).prod hK).exists_bound_of_continuousOn h1
  refine ⟨max |c| d, fun z hz => ?_⟩
  by_cases hz' : z.1 ∈ B
  · have h2 := (le_abs_self _).trans (hd z ⟨⟨hz', hz.1⟩, hz.2⟩)
    rw [div_le_iff₀ (hw0 _)] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hw0 _).le)
  · rcases he z.1 hz.1 hz' z.2 hz.2 with h2 | ⟨h2, h3⟩
    · have h3 : iteratedFDeriv ℝ k (0 : ℝ × E → G) z = 0 := congrFun iteratedFDeriv_fun_zero z
      rw [(h2.iteratedFDeriv ℝ k).eq_of_nhds, h3, norm_zero]
      exact mul_nonneg (le_max_of_le_left (abs_nonneg c)) (hw0 _).le
    · rw [(h3.iteratedFDeriv ℝ k).eq_of_nhds]
      exact (hc z ⟨h2, hz.2⟩).trans (mul_le_mul_of_nonneg_right
        ((le_abs_self c).trans (le_max_left _ _)) (hw0 _).le)

variable (hε : ε * ε = 1) (hac : a < c) (hr : a < r) (hχ : ContDiff ℝ ∞ χ)
  (h0 : ∀ t, ε * t < c → χ t = 0) (h1 : ∀ t, b < ε * t → χ t = 1)
include hε hac hr hχ h0 h1

/-- Bounds on a half line of a function which is cut off to one on the whole line. -/
private theorem isWeightedOn_iff (hw : Continuous w) (hw0 : ∀ t, 0 < w t) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f ({t | a < ε * t} ×ˢ U)) :
    InstantonKnot.IsWeightedOn w U (fun z => χ z.1 • f z) ↔ ∀ K, IsCompact K → K ⊆ U →
      ∀ k, ∃ c, ∀ t ∈ {t | r ≤ ε * t}, ∀ x ∈ K, ‖iteratedFDeriv ℝ k f (t, x)‖ ≤ c * w t := by
  have hc : Continuous fun t : ℝ => ε * t := continuous_const_mul ε
  have hc' {s : Set ℝ} (hs : IsOpen s) {z : ℝ × E} (hz : ε * z.1 ∈ s) : ∀ᶠ y in 𝓝 z, ε * y.1 ∈ s :=
    ((hs.preimage hc).preimage continuous_fst).mem_nhds hz
  have hz0 {z : ℝ × E} (hz : ε * z.1 < c) : (fun z => χ z.1 • f z) =ᶠ[𝓝 z] 0 :=
    (hc' isOpen_Iio hz).mono fun y hy => by simp [h0 y.1 hy]
  have hz1 {z : ℝ × E} (hz : b < ε * z.1) : (fun z => χ z.1 • f z) =ᶠ[𝓝 z] f :=
    (hc' isOpen_Ioi hz).mono fun y hy => by simp [h1 y.1 hy]
  have hh : ContDiffOn ℝ ∞ (fun z => χ z.1 • f z) (univ ×ˢ U) := fun z hz => by
    rcases lt_or_ge (ε * z.1) c with h2 | h2
    · exact (contDiffAt_const.congr_of_eventuallyEq (hz0 h2)).contDiffWithinAt
    · exact ((hχ.comp contDiff_fst).contDiffAt.smul (hf.contDiffAt
        (((isOpen_Ioi.preimage hc).prod hU).mem_nhds ⟨hac.trans_le h2, hz.2⟩))).contDiffWithinAt
  have hB : IsCompact ((fun t => ε * t) '' Icc a (max b r)) := isCompact_Icc.image hc
  have hB' (t : ℝ) (ht : t ∉ (fun t => ε * t) '' Icc a (max b r)) :
      ε * t < a ∨ b < ε * t ∧ r < ε * t := by
    by_contra! h2
    refine ht ⟨ε * t, ⟨h2.1, le_max_iff.2 ?_⟩, by simp [← mul_assoc, hε]⟩
    exact (le_or_gt (ε * t) b).imp_right fun h3 => h2.2 h3
  refine (and_iff_right hh).trans (forall₃_congr fun K hK hKU => ⟨fun h3 k => ?_, fun h3 N => ?_⟩)
  · obtain ⟨c, hc⟩ := (derivBoundOn_of_eq (S := univ) (T := {t | r ≤ ε * t}) hw hw0
      (isOpen_Ioi.preimage hc) (fun t ht => hr.trans_le ht) (isClosed_Ici.preimage hc) hB hU hK hKU
        hf (fun t ht ht' x _ => .inr ⟨mem_univ t,
          (hz1 ((hB' t ht').resolve_left (hr.trans_le ht).not_gt).1).symm⟩)
            (h3 k)).exists_bound k le_rfl
    exact ⟨c, fun t ht x hx => hc (t, x) ⟨ht, hx⟩⟩
  · exact derivBoundOn_of_eq (S := {t | r ≤ ε * t}) (f := f) hw hw0 isOpen_univ
      subset_rfl isClosed_univ hB hU hK hKU hh (fun t _ ht x _ => (hB' t ht).imp
        (fun h4 => hz0 (h4.trans hac)) fun h4 => ⟨h4.2.le, hz1 h4.1⟩)
          ⟨fun k _ => (h3 k).imp fun c hc z hz => hc z.1 hz.1 z.2 hz.2⟩

end

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Coord 3) H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {K : Set M} {A : BifoldAtlas 3 I M K}
  {u : ℝ → FramePair A} {χ : ℝ → ℝ} {ε a b c r : ℝ}

/-- **Paths which are exponentially small** on a half line. -/
theorem isExpSmall_iff_isWeightedPair (hε : ε * ε = 1) (hac : a < c) (hr : a < r)
    (hχ : ContDiff ℝ ∞ χ) (h0 : ∀ t, ε * t < c → χ t = 0) (h1 : ∀ t, b < ε * t → χ t = 1)
    (hu : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × Coord 3 => (u z.1).1 i z.2)
        ({t | a < ε * t} ×ˢ A.domain i) ∧
      ∀ μ, ContDiffOn ℝ ∞ (fun z : ℝ × Coord 3 => (u z.1).2 i z.2 μ)
        ({t | a < ε * t} ×ˢ A.domain i)) :
    IsExpSmall {t | r ≤ ε * t} u ↔
      ∃ δ > 0, IsWeightedPair (fun t => Real.exp (-δ * |t|)) fun t => χ t • u t := by
  refine exists_congr fun δ => and_congr_right fun hδ => ?_
  have hw : Continuous fun t : ℝ => Real.exp (-δ * |t|) := by fun_prop
  have h2 (i : A.Index) := isWeightedOn_iff hε hac hr hχ h0 h1 hw (fun t => Real.exp_pos _)
    (A.isOpen_domain i) (hu i).1
  have h3 (i : A.Index) (μ : Fin 3) := isWeightedOn_iff hε hac hr hχ h0 h1 hw
    (fun t => Real.exp_pos _) (A.isOpen_domain i) ((hu i).2 μ)
  have h4 (i : A.Index) (C : Set (Coord 3)) (k : ℕ) := exists_bound_iff (u := u)
    (S := {t | r ≤ ε * t}) (e := fun t => Real.exp (-δ * |t|)) (fun t => (Real.exp_pos _).le)
      (i := i) (C := C) (k := k)
  simp only [h4]
  exact ⟨fun h i => ⟨(h2 i).2 fun C hC hCA k => (h i C hC hCA k).1,
    fun μ => (h3 i μ).2 fun C hC hCA k => (h i C hC hCA k).2 μ⟩,
    fun h i C hC hCA k => ⟨(h2 i).1 (h i).1 C hC hCA k,
      fun μ => (h3 i μ).1 ((h i).2 μ) C hC hCA k⟩⟩

end FurtherProofs.Orbifold.Official
