/-
Spin frames under motions in time and changes of frame.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Spin.ComplexReframe
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.SpinSign

/-!
# Spin frames under changes of frame

A spin frame of a strip, moved in time and carried to another frame along the moved map, is a spin
frame there.  If the change carries the one operator to the other, the signs are the same.

## Main results

* `SpinFloer.IsSpinFrame.reframe`: moved spin frames.
* `SpinFloer.spinSign_reframe`: the signs.
-/

open Set HeegaardFloer FloerAnalysis.Orientation
open SeidelSmith (IsStraightPair)
open scoped Manifold ContDiff

noncomputable section

namespace SpinFloer

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {T₀ T₁ : Set M} {A₀ : SpinSubmanifold d T₀}
  {A₁ : SpinSubmanifold d T₁} {C : Caps A₀ A₁} {x y : ↥(T₀ ∩ T₁)}
  {φ : WhitneyClass T₀ T₁ (x : M) y} {r q : StripRep d M} {c : ℝ} {k : ℤ}
  {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hr : r.IsOver φ) (hq : q.IsOver φ)
  (hm : ∀ p ∈ strip, q.map p = r.map (p.1, p.2 - c)) (h : IsSpinFrame C r x y k G)
include hr hq hm h

/-- **Moved spin frames.**  A spin frame moved in time and carried to another frame along the moved
map is a spin frame there. -/
theorem IsSpinFrame.reframe :
    IsSpinFrame C q x y k fun p => frameChange r q c p * G (p.1, p.2 - c) := by
  have hf {p : ℝ × ℝ} (hp : p ∈ strip) (v) :
      q.frame p ((frameChange r q c p * G (p.1, p.2 - c)) v) =
        r.frame (p.1, p.2 - c) (G (p.1, p.2 - c) v) := DFunLike.congr_fun (hq.2.1 p hp).1 _
  have hedge {T : Set M} {A : SpinSubmanifold d T} {f g : A.Frame} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
      (h : A.IsSpinEdge f g (fun t => r.map (s, t)) fun t v => r.frame (s, t) (G (s, t) v)) :
      A.IsSpinEdge f g (fun t => q.map (s, t)) fun t v =>
        q.frame (s, t) ((frameChange r q c (s, t) * G (s, t - c)) v) := by
    convert h.translate (-c) using 2 with t t
    · exact hm (s, t) ⟨hs, mem_univ _⟩
    · exact funext fun v => hf (p := (s, t)) ⟨hs, mem_univ _⟩ v
  exact
    { contDiffOn := (contDiffOn_frameChange hr hq hm).clm_comp (h.contDiffOn.comp
        (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contDiffOn
        fun p hp => shift_mem_strip hp c)
      bijective := fun p hp => by
        obtain ⟨h1, h2⟩ := frameChange_mul_frameChange (c := c) hr hq hp
        exact (ContinuousLinearMap.isUnit_iff_bijective.1 ⟨⟨_, _, h1, h2⟩, rfl⟩).comp
          (h.bijective _ (shift_mem_strip hp c))
      map_smul_I := fun p hp v => by
        rw [hf hp, hf hp]
        exact h.map_smul_I _ (shift_mem_strip hp c) v
      edge_fst := hedge (right_mem_Icc.2 zero_le_one) h.edge_fst
      edge_snd := hedge (left_mem_Icc.2 zero_le_one) h.edge_snd
      left := convergesAtEnd_frameChange hq hm hq.2.2.2.2.2.1 h.left
      right := convergesAtEnd_frameChange hq hm hq.2.2.2.2.2.2 h.right }

omit h
variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M]

/-- **The spin sign is kept by changes of frame** along a map moved in time. -/
theorem spinSign_reframe (hd : 2 ≤ d) (hT : IsStraightPair (d := d) T₀ T₁)
    (hI : IsTamedPath T₀ T₁ (complexPath d M))
    {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
    (hs : IsSignSystem fun _ _ => sgn)
    (hop : ∀ ξ ∈ stripSections d, ∀ p ∈ strip,
      q.operator (complexPath d M) (r.reframe q c ξ) p =
        r.reframe q c (r.operator (complexPath d M) ξ) p)
    {b : StripBorder d} (hb : b.IsFraming (r.operator (complexPath d M)) (stripSections d)
      (stripTargets d) (stripForms d)) :
    spinSign C sgn x y q (b.transport (r.reframe q c) (q.reframe r (-c))) =
      spinSign C sgn x y r b := by
  obtain ⟨k, G, h, -⟩ := exists_isSpinFrame hI C hd hr
  have ha := C.isGeneric x
  have hk := (C.isGeneric y).shiftEnd k
  have hpot {p : ℝ × ℝ} (hp : p ∈ strip) := potential_eq_of_intertwines hr hq hm
    (hI.isTamedJoining 0) (fun ξ hξ p hp => by
      simp only [fieldOperator_familyLead_const]
      exact hop ξ hξ p hp) hp
  have hb' : (b.transport (r.reframe q c) (q.reframe r (-c))).IsFraming
      (q.operator (complexPath d M)) (stripSections d) (stripTargets d) (stripForms d) :=
    (reframeChange hr hq hm).isFraming
      (intertwines_reframeChange hT hI.1 hI hr hq hm hr fun p hp => hpot hp) hb
  have hu := (h.isStripGauge hr).isUnit
  have h' := h.reframe hr hq hm
  rw [spinSign_eq hI hq hs h' hb', spinSign_eq hI hr hs h hb]
  refine ((hs.isModelSign _ _ ha hk).congr ha hk (h'.isNormalStrip hI hq).isPotential (fun p hp =>
    (gaugePotential_reframe hr hq hm h.contDiffOn hu hp (hpot hp)).symm)
    (h'.isModelFraming hI hq hb')).symm.trans ?_
  rw [changeBorder_reframe hr hq hu hb.1 hb.2.1]
  exact hs.translate _ _ ha hk _ _ c (h.isNormalStrip hI hr).isPotential (h.isModelFraming hI hr hb)

end SpinFloer
