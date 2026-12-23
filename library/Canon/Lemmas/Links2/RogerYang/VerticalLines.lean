import Canon.Published2.AmbientIsotopy.Preserving
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Ambient isotopies that preserve the lines over punctures

Let `Sbar` be a surface with a set `V` of punctures.  An ambient isotopy of `Sbar × ℝ` that maps the
vertical line over each puncture to itself keeps the order of the heights on these lines.

## Main results

* `Published2.RogerYang.strictMono_stage`: the order of the heights over a puncture is kept.
-/

open Set
open scoped Manifold

namespace Published2.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {F : AmbientIsotopy ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Sbar × ℝ)} {v : Sbar}

/-- A point over a puncture stays over it. -/
theorem fst_stage (hF : F.Preserves ({v} ×ˢ univ)) (t s : ℝ) : (F.stage t (v, s)).1 = v :=
  ((hF t).subset ⟨(v, s), ⟨rfl, trivial⟩, rfl⟩).1

/-- **The order of the heights** over a puncture is kept at every time: it is kept at time `0`, and
two points of the line never meet. -/
theorem strictMono_stage (hF : F.Preserves ({v} ×ˢ univ)) (t : ℝ) :
    StrictMono fun s => (F.stage t (v, s)).2 := by
  intro s s' hs
  by_contra hle
  have hc (r : ℝ) : Continuous fun t => (F.stage t (v, r)).2 := continuous_snd.comp
    (continuous_snd.comp (F.track.continuous.comp (continuous_id.prodMk continuous_const)))
  have h0 (r : ℝ) : (F.stage 0 (v, r)).2 = r := by
    change (F.track (0, (v, r))).2.2 = r
    rw [F.track_zero]
  have hs0 : (F.stage 0 (v, s)).2 ≤ (F.stage 0 (v, s')).2 := by rw [h0, h0]; exact hs.le
  obtain ⟨u, hu⟩ := mem_range_of_exists_le_of_exists_ge ((hc s').sub (hc s))
    ⟨t, sub_nonpos.2 (not_lt.1 hle)⟩ ⟨0, sub_nonneg.2 hs0⟩
  have he : F.stage u (v, s') = F.stage u (v, s) :=
    Prod.ext ((fst_stage hF u s').trans (fst_stage hF u s).symm) (sub_eq_zero.1 hu)
  exact hs.ne' (congrArg Prod.snd ((F.stage u).injective he))

/-- No point moves to a line over a puncture or off it. -/
theorem fst_stage_mem_iff {V : Set Sbar} (hF : ∀ v ∈ V, F.Preserves ({v} ×ˢ univ)) (t : ℝ)
    (p : Sbar × ℝ) : (F.stage t p).1 ∈ V ↔ p.1 ∈ V := by
  refine ⟨fun h => ?_, fun h => (fst_stage (hF _ h) t p.2).symm ▸ h⟩
  obtain ⟨q, hq, he⟩ := (hF _ h t).superset ⟨rfl, trivial⟩
  have hqp : q = p := (F.stage t).injective he
  exact hqp ▸ (show q.1 = _ from hq.1) ▸ h

end Published2.RogerYang
