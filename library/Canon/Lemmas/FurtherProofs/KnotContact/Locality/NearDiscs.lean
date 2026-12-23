/-
Where the boundaries of discs over a thin knot lie, for structures near the quadric.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TwoEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.Copies
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.NearTraces
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.ThinTraces
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.BoundaryAngles
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ModelSetting
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Boundary

/-!
# The boundaries of discs over a thin knot

The boundary of a disc for a structure near the quadric is near that of a building of discs of the
quadric.  So over a thin knot it stays near the ends of its positive chord, or over half of the
circle and a little beyond.

## Main results

* `KnotContact.Thin.IsSliced.eventually_isOver`
-/

open Filter Set Topology

noncomputable section

namespace KnotContact

open Compactness

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}

/-- If the boundary of a disc lies over a closed set, then so do the ends of its chords. -/
theorem ConeDisc.isOver_of_isClosed {U : Set Space} (hU : IsClosed U) {D : ConeDisc K J}
    (h : ∀ s : ℝ, (∀ i, s ≠ D.puncture i) → (D.toFun s).1 ∈ U) : D.IsOver U := by
  have key {F : Filter ℝ} [F.NeBot] {x : Phase} (hx : Tendsto D.boundaryPoint F (𝓝 x))
      (hF : F ≤ cofinite) : x.1 ∈ U := by
    refine hU.mem_of_tendsto hx.fst_nhds ?_
    filter_upwards [hF (eventually_all.2 fun i => eventually_cofinite_ne (D.puncture i))]
      with s hs using h s hs
  exact {
    positive := ⟨key D.tendsto_boundaryPoint_atTop atTop_le_cofinite,
      key D.tendsto_boundaryPoint_atBot atBot_le_cofinite⟩
    negative := fun i => ⟨key (D.tendsto_boundaryPoint_right i) ((nhdsWithin_mono _
      fun _ h => ne_of_gt h).trans (nhdsNE_le_cofinite _)), key (D.tendsto_boundaryPoint_left i)
        ((nhdsWithin_mono _ fun _ h => ne_of_lt h).trans (nhdsNE_le_cofinite _))⟩
    boundary := h }

namespace Thin

variable {n m : ℕ} {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}

/-- **The boundaries of discs over a thin knot** for structures near the quadric. -/
theorem IsSliced.eventually_isOver (hm : 0 < m) (h : IsSliced m ρ r z)
    (hρ : ∀ i j, ρ.SameCycle i j) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ K : SpaceKnot, IsKnot r z ε K →
      ∀ J : ℕ → Phase → Phase →L[ℝ] Phase, StructureTendsto 3 J modelStructure →
      (∀ l, IsCylindrical (J l)) →
      ∀ᶠ l in atTop, ∀ (D : ConeDisc K (J l)) (i : Fin n) (θ : ℝ),
        point r z ε i θ = D.positive.finish.1 →
        let w := Real.pi / (2 * m)
        (D.positive.length < 1 → D.IsOver (strandsOver r z ε (Icc (θ - 3 * w) (θ + 3 * w)))) ∧
        ((∃ j, 1 ≤ (D.negative j).length) → D.IsOver (strandsOver r z ε
          (Icc (θ - 3 * w) (θ + 3 * w) ∪ Icc (θ + Real.pi - 3 * w) (θ + Real.pi + 3 * w)))) ∧
        (1 ≤ D.positive.length → (∀ j, (D.negative j).length < 1) → ∃ σ : ℤˣ,
          D.IsOver (strandsOver r z ε
            ((fun a => θ + σ * a) '' Icc (-(6 * w)) (Real.pi + 6 * w)))) := by
  obtain ⟨C, -, hC⟩ := h.exists_isTame hm
  have hC' : ∀ᶠ ε : ℝ in 𝓝[>] 0, 1000 * m * C * ε < 1 :=
    nhdsWithin_le_nhds (((continuous_const.mul continuous_id).tendsto' 0 0
      (mul_zero _)).eventually_lt_const one_pos)
  filter_upwards [h.eventually_trace_subset hm (k₀ := fun a => Real.smoothTransition (5 - a))
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
    (fun a => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
    fun a ha => Real.smoothTransition.one_of_one_le (by linarith), h.exists_chords hm hρ, hC',
    self_mem_nhdsWithin] with ε h2 h0 hCε (hε : 0 < ε) K hK J hJ hJl
  have hR : ∀ x ∈ conormalCone K, ‖x.1‖ ≤ 3 := by
    rintro x ⟨-, s, hs, -⟩
    obtain ⟨i, hi⟩ := hK
    rw [← hs]
    exact ((hC.exists_torus_angles hm hε hCε K 0 i hi).1 s).trans (by norm_num)
  have hnd := (h0 K hK).1
  set w := Real.pi / (2 * m)
  have hw : 0 < w := by positivity
  filter_upwards [hJ.eventually_exists_isTrace hR (by norm_num) hJl isCylindrical_modelStructure
    (fun x hx hx' v => modelStructure_apply hx hx'.le v) (isSetting_of_tendsto hnd hR hJ hJl)
    (Chord.isNondegenerate hnd) (half_pos hw)] with l h3 D i θ hθ
  obtain ⟨B, hB, hB'⟩ := h3 (.ofReebChord D.positive) D.arity D.puncture
    (fun j => .ofReebChord (D.negative j)) D.toFun D.isDisc
  obtain ⟨h4, h5, h6⟩ := h2 K hK _ _ B hB i θ hθ
  have hmem (s : ℝ) (hs : ∀ i, s ≠ D.puncture i) : (D.toFun s).1 ∈ strandsOver r z ε univ := by
    obtain ⟨-, t, ht, -⟩ := D.boundary s hs
    obtain ⟨j, hj⟩ := hK
    exact mem_strandsOver.2 ⟨j, _, mem_univ _, (hj t).symm.trans ht⟩
  have key {I I' : Set ℝ} (hI' : IsCompact I') (hII' : ∀ a ∈ I, ∀ b, |b - a| < w → b ∈ I')
      (hI : ∀ y ∈ B, y.1 ∈ strandsOver r z ε I) : D.IsOver (strandsOver r z ε I') := by
    refine ConeDisc.isOver_of_isClosed (isClosed_strandsOver h.toIsConfLoop hI') fun s hs => ?_
    obtain ⟨y, hy, hsy⟩ := hB' s hs
    refine strandsOver_mono (fun b hb => ?_) (mem_strandsOver_of_dist_lt h.toIsConfLoop hε.le
      (hI y hy) (hmem s hs) (lt_of_le_of_lt (le_max_left _ _) ((dist_comm _ _).trans_lt hsy)))
    obtain ⟨a, ha, hab⟩ := Metric.mem_thickening_iff.1 hb
    exact hII' a ha b hab
  refine ⟨fun h7 => key isCompact_Icc (fun a ha b hb => ?_) (h4 h7),
    fun ⟨j, hj⟩ => key (isCompact_Icc.union isCompact_Icc) (fun a ha b hb => ?_)
      (h5 ⟨_, List.mem_ofFn.2 ⟨j, rfl⟩, hj⟩), fun h7 h8 => ?_⟩
  · have h8 := (reach_mem m θ).2
    rw [abs_lt] at hb
    exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  · rw [abs_lt] at hb
    exact ha.imp (fun ha => ⟨by linarith [ha.1], by linarith [ha.2]⟩)
      fun ha => ⟨by linarith [ha.1], by linarith [ha.2]⟩
  · obtain ⟨σ, hσ⟩ := h6 h7 fun e he => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 he
      exact h8 j
    refine ⟨σ, key (isCompact_Icc.image (by fun_prop)) ?_ hσ⟩
    rintro _ ⟨a, ha, rfl⟩ b hb
    have h9 : (σ : ℝ) * σ = 1 := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
    refine ⟨σ * (b - θ), ?_, by linear_combination (b - θ) * h9⟩
    have h10 : |σ * (b - θ) - a| < w := by
      have h11 : σ * (b - θ) - a = σ * (b - (θ + σ * a)) := by linear_combination a * h9
      have h12 : |(σ : ℝ)| = 1 := by
        rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
      rwa [h11, abs_mul, h12, one_mul]
    rw [abs_lt] at h10
    exact ⟨by linarith [ha.1], by linarith [ha.2]⟩

end Thin

end KnotContact
