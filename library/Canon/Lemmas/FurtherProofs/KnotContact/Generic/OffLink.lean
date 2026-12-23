/-
Points of the lines of the Reeb flow off the Legendrian link of a knot and a point.
-/
import Canon.KnotContact.LinkChord
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Points off the link

The Legendrian link of a knot and a point is compact, and on every segment of the Reeb flow there
are points off it: the parameters of the others are critical values of a function on the knot.

## Main results

* `KnotContact.isCompact_unitConormal`: the unit conormal torus is compact.
* `KnotContact.exists_reebFlow_notMem`: a segment of the Reeb flow has points off the link.
-/

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Manifold

noncomputable section

namespace KnotContact

variable (K : SpaceKnot) (p : Space)

theorem contDiff_knot : ContDiff ℝ ∞ (K 0) :=
  contMDiff_iff_contDiff.1 (K.contMDiff 0)

theorem isCompact_unitConormal : IsCompact (unitConormal K) := by
  have hd : Continuous (deriv (K 0)) := (contDiff_knot K).continuous_deriv (by simp)
  have hper : Function.Periodic (deriv (K 0)) (2 * Real.pi) := fun s => by
    rw [← deriv_comp_add_const, funext (K.periodic 0)]
  have h1 : IsCompact ((Icc 0 (2 * Real.pi) ×ˢ Metric.sphere (0 : Space) 1) ∩
      {x : ℝ × Space | ⟪x.2, deriv (K 0) x.1⟫ = 0}) :=
    (isCompact_Icc.prod (isCompact_sphere 0 1)).inter_right
      (isClosed_eq (continuous_snd.inner (hd.comp continuous_fst)) continuous_const)
  convert h1.image (f := fun x : ℝ × Space => ((K 0 x.1, x.2) : Phase))
    (((contDiff_knot K).continuous.comp continuous_fst).prodMk continuous_snd) using 1
  ext x
  constructor
  · rintro ⟨s, hs, h2, h3⟩
    obtain ⟨t, ht, hst⟩ := Function.Periodic.exists_mem_Ico₀ (f := fun s => (K 0 s, deriv (K 0) s))
      (fun s => Prod.ext (K.periodic 0 s) (hper s)) Real.two_pi_pos s
    obtain ⟨h4, h5⟩ : K 0 s = K 0 t ∧ deriv (K 0) s = deriv (K 0) t := Prod.ext_iff.1 hst
    exact ⟨(t, x.2), ⟨⟨⟨ht.1, ht.2.le⟩, by simpa using h2⟩,
      (congrArg (fun v => ⟪x.2, v⟫) h5.symm).trans h3⟩,
      Prod.ext (h4.symm.trans hs) rfl⟩
  · rintro ⟨⟨s, e⟩, ⟨⟨-, he⟩, h2⟩, rfl⟩
    exact ⟨s, rfl, by simpa using he, h2⟩

theorem isClosed_unitFibre : IsClosed (unitFibre p) :=
  (isClosed_eq continuous_fst continuous_const).inter
    (isClosed_eq continuous_snd.norm continuous_const)

/-- On every line of the Reeb flow there are points off the link. -/
theorem exists_reebFlow_notMem {x : Phase} (hx : ‖x.2‖ = 1) {T : ℝ} (hT : 0 < T) :
    ∃ t ∈ Ioo 0 T, reebFlow t x ∉ unitConormal K ∪ unitFibre p := by
  by_contra! h
  have h1 : volume ((fun s => ⟪K 0 s - x.1, x.2⟫) '' {s | ⟪deriv (K 0) s, x.2⟫ = 0}) = 0 := by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fun _ => 0)
      (fun s hs => ?_) fun s _ => by simp [ContinuousLinearMap.det]
    have h2 : HasDerivAt (fun s => ⟪K 0 s - x.1, x.2⟫) 0 s :=
      (((((contDiff_knot K).differentiable (by simp) s).hasDerivAt.sub_const x.1).inner ℝ
        (hasDerivAt_const s x.2))).congr_deriv (by simpa using hs)
    have h3 := h2.hasFDerivAt.hasFDerivWithinAt (s := {s | ⟪deriv (K 0) s, x.2⟫ = 0})
    simpa using h3
  have h2 : volume ({⟪p - x.1, x.2⟫} : Set ℝ) = 0 := by simp
  have h3 : Ioo 0 T ⊆ (fun s => ⟪K 0 s - x.1, x.2⟫) '' {s | ⟪deriv (K 0) s, x.2⟫ = 0} ∪
      {⟪p - x.1, x.2⟫} := by
    intro t ht
    rcases h t ht with ⟨s, hs, -, h3⟩ | ⟨h3, -⟩
    · refine Or.inl ⟨s, by rwa [mem_ofPred_eq, real_inner_comm], ?_⟩
      have h4 : K 0 s = x.1 + t • x.2 := hs
      simp [h4, inner_smul_left, hx]
    · have h4 : x.1 + t • x.2 = p := h3
      right
      simp [← h4, inner_smul_left, hx]
  have h4 := measure_mono_null h3 (measure_union_null h1 h2)
  simp [hT.not_ge] at h4

end KnotContact
