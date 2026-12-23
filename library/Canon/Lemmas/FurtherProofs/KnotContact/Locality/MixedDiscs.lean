/-
Discs over a thin knot and the centre are near buildings, for structures near the quadric.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.MixedTraces
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.NearTraces
import Canon.Lemmas.FurtherProofs.KnotContact.Point.AxisChords
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ModelSetting

/-!
# Discs over a thin knot and the origin

The boundary of a disc for a structure near the quadric is near that of a building of discs of the
quadric.

## Main results

* `KnotContact.Thin.IsSliced.exists_eventually_isTrace`: discs near buildings.
-/

open Filter Set Topology Braid
open scoped RealInnerProductSpace

noncomputable section

namespace KnotContact.Thin

open Compactness

variable {n m : ℕ} {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}

/-- Larger bounds are bounds. -/
theorem IsTame.mono {C C' : ℝ} (h : IsTame m C ρ r z) (hC : C ≤ C') : IsTame m C' ρ r z :=
  { h with
    abs_le := fun i θ => ⟨(h.abs_le i θ).1.trans hC, (h.abs_le i θ).2.trans hC⟩
    abs_deriv_le := fun i θ => ⟨(h.abs_deriv_le i θ).1.trans (by gcongr),
      (h.abs_deriv_le i θ).2.trans (by gcongr)⟩
    abs_deriv_deriv_le := fun i θ => ⟨(h.abs_deriv_deriv_le i θ).1.trans hC,
      (h.abs_deriv_deriv_le i θ).2.trans hC⟩
    le_deriv_distance := fun i j θ hij => (h.le_deriv_distance i j θ hij).trans (by gcongr)
    le_deriv_width := fun i j θ => (h.le_deriv_width i j θ).trans (by gcongr)
    le_height := fun i j θ hij hθ => (h.le_height i j θ hij hθ).trans (by gcongr) }

/-- Sliced strands that are waves have a bound, also for how steep they are. -/
theorem IsSliced.exists_isTame_of_isWave (hm : 0 < m) (h : IsSliced m ρ r z)
    (hr : ∀ i, IsWave m (r i)) :
    ∃ C, IsTame m C ρ r z ∧ ∀ i θ, |Real.sin (2 * m * θ)| ≤ C * |deriv (r i) θ| := by
  obtain ⟨C₁, -, hC₁⟩ := h.exists_isTame hm
  obtain ⟨C, hC, hC'⟩ := ((eventually_ge_atTop C₁).and (eventually_all.2 fun i =>
    eventually_abs_sin_le (m := m) (T := {0}) isCompact_singleton (orderOf_pos ρ)
      (f := fun x => r i x.2) ((h.contDiff_r i).comp contDiff_snd)
      (fun _ _ t => show r i (t + orderOf ρ * (2 * Real.pi)) = r i t by
        rw [shift_nat_mul h.shift_r, pow_orderOf_eq_one, Equiv.Perm.one_apply])
      (fun _ _ => h.deriv_r i) fun _ _ => hr i)).exists
  exact ⟨C, hC₁.mono hC, fun i => hC' i 0 rfl⟩

/-- A thin knot lies outside the unit ball. -/
theorem IsKnot.one_lt_norm {ε : ℝ} {K : SpaceKnot} (h : IsConfLoop ρ r z) (hε : 0 < ε)
    (hK : IsKnot r z ε K) (s : ℝ) : 1 < ‖K 0 s‖ := by
  obtain ⟨i, hi⟩ := hK
  rw [hi, point]
  refine lt_of_lt_of_le ?_ (abs_fst_le_norm_cyl _ _)
  exact (lt_add_of_pos_right 1 (mul_pos hε (h.pos i (n * s)))).trans_le (le_abs_self _)

/-- **Discs for structures near the quadric are near buildings of discs of the quadric**, for a thin
knot and the origin. -/
theorem IsSliced.exists_eventually_isTrace (hm : 0 < m) (h : IsSliced m ρ r z)
    (hρ : ∀ i j, ρ.SameCycle i j) (hr : ∀ i, IsWave m (r i))
    (hz : ∀ i j t, Real.sin (2 * m * t) = 0 → z i t + z j (t + Real.pi) ≠ 0) :
    ∃ C, IsTame m C ρ r z ∧ (∀ i θ, |Real.sin (2 * m * θ)| ≤ C * |deriv (r i) θ|) ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0,
        (∀ i t, ⟪point r z ε i t, deriv (point r z ε i) t⟫ = 0 → Real.sin (2 * m * t) = 0) ∧
        ∀ K : SpaceKnot, IsKnot r z ε K → HasMorseLinkChords K 0 ∧
        ∀ J : ℕ → Phase → Phase →L[ℝ] Phase, StructureTendsto 3 J modelStructure →
        (∀ l, IsCylindrical (J l)) → ∀ δ > 0, ∀ᶠ l in atTop,
        ∀ (c : Chord (conormalCone K ∪ fibreCone 0)) (k : ℕ) (x : Fin k → ℝ)
          (e : Fin k → Chord (conormalCone K ∪ fibreCone 0)) (u : ℂ → Phase),
          IsDisc (conormalCone K ∪ fibreCone 0) (J l) x u (stripCylinder (c, false))
            (fun i => stripCylinder (e i, false)) →
          ∃ B, IsTrace modelStructure c (List.ofFn e) B ∧
            ∀ s : ℝ, (∀ i, s ≠ x i) → ∃ y ∈ B, dist (unitCovector (u s)) y < δ := by
  obtain ⟨C, hC, hC'⟩ := h.exists_isTame_of_isWave hm hr
  have hC₀ : ∀ᶠ ε : ℝ in 𝓝[>] 0, 1000 * m * C * ε < 1 :=
    nhdsWithin_le_nhds (((continuous_const.mul continuous_id).tendsto' 0 0
      (mul_zero _)).eventually_lt_const one_pos)
  refine ⟨C, hC, hC', ?_⟩
  filter_upwards [self_mem_nhdsWithin, hC₀, h.exists_isAxisNaming hm hρ hr hz fun _ => 1,
    eventually_all.2 fun i => h.eventually_slice_axis hm (hr i)]
    with ε (hε : 0 < ε) hCε h2 hcrit
  refine ⟨hcrit, fun K hK => ?_⟩
  obtain ⟨hnd, -⟩ := h2 K hK
  refine ⟨hnd, fun J hJ hJl δ hδ => ?_⟩
  obtain ⟨i₀, hi₀⟩ := hK
  have hR : ∀ x ∈ conormalCone K ∪ fibreCone 0, ‖x.1‖ ≤ 3 := by
    rintro x (⟨-, s, hs, -⟩ | hx)
    · rw [← hs]
      exact ((hC.exists_torus_angles hm hε hCε K 0 i₀ hi₀).1 s).trans (by norm_num)
    · rw [hx.1, norm_zero]
      norm_num
  exact hJ.eventually_exists_isTrace hR (by norm_num) hJl isCylindrical_modelStructure
    (fun x hx hx' v => modelStructure_apply hx hx'.le v)
    ((hJ.isFamily hJl isCylindrical_modelStructure).isSetting (by
      rintro T (hT | ⟨n, hT⟩)
      exacts [⟨isCylindrical_modelStructure.congr hT.1, hT.2⟩, ⟨(hJl n).congr hT.1, hT.2⟩])
      ⟨⟨modelStructure, fun x => ‖x.2‖⁻¹⟩, .inl ⟨eqOn_refl _ _, eqOn_refl _ _⟩⟩
      (isLagrangianCone_union hnd.notMem) hR (finite_chord_union hnd)
      (Chord.isNondegenerate_union hnd)) (Chord.isNondegenerate_union hnd) hδ

end KnotContact.Thin
