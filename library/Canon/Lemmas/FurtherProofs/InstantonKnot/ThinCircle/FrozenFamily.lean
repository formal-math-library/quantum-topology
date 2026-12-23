/-
The metrics which are flat near the circles of latitude, as a smooth family.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.Frozen
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.LatitudeSum

/-!
# The family of the metrics which are flat near the circles of latitude

For each circle of latitude on the projective plane there is a metric which is flat near it.  These
metrics depend smoothly on the circle.

## Main results

* `FurtherProofs.InstantonKnot.IsLatitudeMotion.apply_mem_latitudeTube_iff`: the tubes are moved
  into each other.
* `FurtherProofs.InstantonKnot.isSmoothFamily_of_isFrozen`: the smooth family.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Manifold Kirby Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace IsLatitudeMotion

variable {ψ : ℝ → ProjectivePlane ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ ProjectivePlane} {R t r : ℝ}
  {x : ProjectivePlane} (h : IsLatitudeMotion ψ R) (ht : t ∈ Ioo 0 1) (hr : r ≤ R) (hr' : r < 1 / 8)
include h ht hr hr'

/-- The motion keeps the place in the slice. -/
theorem latitudeCoord_apply (hx : x ∈ latitudeTube (1 / 2) r) :
    ψ t x ∈ latitudeTube t r ∧ latitudeCoord t (ψ t x) = latitudeCoord (1 / 2) x := by
  obtain ⟨s, hs⟩ := exists_latitudeMap_eq (t := 1 / 2) (by norm_num) hx.1
  have h1 : ψ t x = latitudeMap t (s, latitudeCoord (1 / 2) x) := by
    conv_lhs => rw [← hs]
    exact h.apply_latitudeMap ht (hx.2.trans hr)
  have h2 := latitudeCoord_latitudeMap ht (hx.2.trans_lt hr') s
  rw [h1, h2]
  exact ⟨⟨latitudeMap_mem_source ht (hx.2.trans_lt hr') s, (congrArg norm h2).trans_le hx.2⟩, rfl⟩

/-- **The motion carries tubes to tubes.** -/
theorem apply_mem_latitudeTube_iff : ψ t x ∈ latitudeTube t r ↔ x ∈ latitudeTube (1 / 2) r := by
  refine ⟨fun hx => ?_, fun hx => (h.latitudeCoord_apply ht hr hr' hx).1⟩
  obtain ⟨s, hs⟩ := exists_latitudeMap_eq ht hx.1
  have h0 : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  have h1 : x = latitudeMap (1 / 2) (s, latitudeCoord t (ψ t x)) :=
    (ψ t).injective (hs.symm.trans (h.apply_latitudeMap ht (hx.2.trans hr)).symm)
  have h2 := latitudeCoord_latitudeMap h0 (hx.2.trans_lt hr') s
  rw [h1]
  exact ⟨latitudeMap_mem_source h0 (hx.2.trans_lt hr') s, (congrArg norm h2).trans_le hx.2⟩

end IsLatitudeMotion

/-- The matrices of a family of metrics are smooth in every gauge if they are so in one of them. -/
private theorem contMDiffAt_turned {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {G : P → T.Stretch} {k l : T.Index} {z : P × M}
    (hk : z.2 ∈ T.source k) (hl : z.2 ∈ T.source l) (h : ∀ i j, ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ) ∞
      (fun w : P × M => (G w.1).turned l w.2 i j) z) (i j : Fin n) :
    ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ) ∞ (fun w : P × M => (G w.1).turned k w.2 i j) z := by
  have h1 (i j : Fin n) : ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ) ∞
      (fun w : P × M => T.change k l w.2 i j) z :=
    (T.contMDiffAt_change hk hl i j).comp z contMDiffAt_snd
  refine (contMDiffAt_finsetSum (t := Finset.univ) fun b _ => (contMDiffAt_finsetSum
    (t := Finset.univ) fun a _ => (h1 i a).mul (h a b)).mul (h1 j b)).congr_of_eventuallyEq
      (.of_forall fun w => ?_)
  have h2 : (G w.1).turned k w.2 =
      T.change k l w.2 * (G w.1).turned l w.2 * (T.change k l w.2)ᵀ := by
    calc _ = T.turn k w.2 * ((T.turn l w.2)ᵀ * T.turn l w.2) * (G w.1).toFun w.2 *
          ((T.turn l w.2)ᵀ * T.turn l w.2) * (T.turn k w.2)ᵀ := by
          rw [T.transpose_mul_turn, mul_one, mul_one]
          rfl
      _ = _ := by
          simp only [MetricFrame.change, MetricFrame.Stretch.turned, Matrix.transpose_mul,
            Matrix.transpose_transpose, Matrix.mul_assoc]
  show (G w.1).turned k w.2 i j = _
  rw [h2]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rfl

/-- The place in the slice depends smoothly on the circle and the point. -/
private theorem contMDiffAt_latitudeCoord {t : ℝ} (ht : t ∈ Ioo 0 1) {x : ProjectivePlane}
    (hx : x ∈ latitudeCover.source none) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ∞
      (fun w : ℝ × ProjectivePlane => (w.1, latitudeCoord w.1 w.2)) (t, x) := by
  have h1 : latitudeScale t ≠ 0 := (mul_pos (mul_pos four_pos ht.1) (sub_pos.2 ht.2)).ne'
  have hl : ContDiff ℝ ∞ latitudeScale := by
    unfold latitudeScale
    fun_prop
  have h2 (u : EuclideanSpace ℂ (Fin 3)) : ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℂ (Fin 3) =>
      (q.1, (!₂[(q.1 - ‖q.2 1‖ ^ 2) / latitudeScale q.1, (q.2 2).im / √(latitudeScale q.1),
        (q.2 2).re / √(latitudeScale q.1)] : EuclideanSpace ℝ (Fin 3)))) (t, u) := by
    have h3 : ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℂ (Fin 3) => latitudeScale q.1) (t, u) :=
      (hl.comp contDiff_fst).contDiffAt
    have hn (i : Fin 3) : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℂ (Fin 3) => q.2 i := by fun_prop
    refine contDiffAt_fst.prodMk (contDiffAt_piLp' 2 fun i => ?_)
    have h4 := Real.sqrt_ne_zero'.2 (mul_pos (mul_pos four_pos ht.1) (sub_pos.2 ht.2))
    fin_cases i
    · exact (contDiffAt_fst.sub ((hn 1).norm_sq ℝ).contDiffAt).div h3 h1
    · exact (Complex.imCLM.contDiff.comp (hn 2)).contDiffAt.div (h3.sqrt h1) h4
    · exact (Complex.reCLM.contDiff.comp (hn 2)).contDiffAt.div (h3.sqrt h1) h4
  exact (h2 _).contMDiffAt.comp (t, x) (contMDiffAt_fst.prodMk_space
    ((ProjectiveCover.contMDiffAt_lift hx planeBasis.point).comp (t, x) contMDiffAt_snd))

variable {R : ℝ} {G : ℝ → latitudeFrame.Stretch}

/-- **The metrics which are flat near the circles of latitude** are a smooth family. -/
theorem isSmoothFamily_of_isFrozen {ψ : ℝ → ProjectivePlane ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ ProjectivePlane}
    (hψ : IsLatitudeMotion ψ (4 * R)) (h0 : 0 < R) (hR : R < 1 / 32)
    (hG : ∀ s : ℝ, IsFrozen s.sigmoid R (G s)) : MetricFrame.IsSmoothFamily G := by
  have hσ (s : ℝ) : s.sigmoid ∈ Ioo 0 1 := ⟨s.sigmoid_pos, s.sigmoid_lt_one⟩
  have hσ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓘(ℝ, ℝ).prod (𝓡 4)) ∞
      fun w : ℝ × ProjectivePlane => (w.1.sigmoid, w.2) :=
    ((contDiff_sigmoid.of_le le_top).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have h1' (k : latitudeFrame.Index) {t : ℝ} {G : latitudeFrame.Stretch} {x : ProjectivePlane}
      (hG : IsFrozen t R G) (hx : x ∉ latitudeTube t (4 * R)) : G.turned k x = 1 := by
    rw [MetricFrame.Stretch.turned, hG.eq_one hx, mul_one, latitudeFrame.turn_mul_transpose]
  refine fun k i j z hz => ContMDiffAt.contMDiffWithinAt ?_
  by_cases hx : z.2 ∈ latitudeCover.source none ∧ ‖latitudeCoord z.1.sigmoid z.2‖ < 1 / 8
  · have hx' : z.2 ∈ latitudeFrame.source (none : latitudeCover.Index) := hx.1
    refine contMDiffAt_turned hz.2 hx' (fun i j => ?_) i j
    have h1 := (contMDiffAt_latitudeCoord (hσ z.1) hx.1).comp z (hσ' z)
    have h2 : ∀ᶠ w : ℝ × ProjectivePlane in 𝓝 z, w.2 ∈ latitudeCover.source none ∧
        ‖latitudeCoord w.1.sigmoid w.2‖ < 1 / 8 :=
      (continuousAt_snd.eventually ((latitudeCover.isOpen_source none).mem_nhds hx.1)).and
        (h1.continuousAt.snd.norm.eventually_lt continuousAt_const hx.2)
    have h3 : ContDiffAt ℝ ∞ (fun v : ℝ × EuclideanSpace ℝ (Fin 3) => frozenMatrix v.1 R v.2 i j)
        (z.1.sigmoid, latitudeCoord z.1.sigmoid z.2) := by
      refine (contDiffOn_frozenMatrix_prod R i j).contDiffAt (prod_mem_nhds (Icc_mem_nhds (hσ _).1
        (hσ _).2) ((isOpen_lt continuous_norm continuous_const).mem_nhds hx.2))
    refine (h3.contMDiffAt.comp z h1).congr_of_eventuallyEq ?_
    filter_upwards [h2] with w hw
    refine congrFun (congrFun ?_ i) j
    by_cases h4 : w.2 ∈ latitudeTube w.1.sigmoid (4 * R)
    · exact (hG w.1).turned_eq h4
    · refine (h1' _ (hG w.1) h4).trans (frozenMatrix_eq_one (Ioo_subset_Icc_self (hσ _)) h0
        (le_of_not_ge fun h => h4 ⟨hw.1, h⟩) hw.2).symm
  · refine (contMDiffAt_const (c := (1 : Matrix (Fin 4) (Fin 4) ℝ) i j)).congr_of_eventuallyEq ?_
    have h1 : Continuous fun w : ℝ × ProjectivePlane => (ψ w.1.sigmoid).symm w.2 :=
      (contMDiffOn_univ.1 (hψ.contMDiffOn_symm.comp hσ'.contMDiffOn
        fun w _ => ⟨hσ w.1, mem_univ _⟩)).continuous
    have h2 (w : ℝ × ProjectivePlane) : (ψ w.1.sigmoid).symm w.2 ∈ latitudeTube (1 / 2) (4 * R) ↔
        w.2 ∈ latitudeTube w.1.sigmoid (4 * R) := by
      rw [← hψ.apply_mem_latitudeTube_iff (hσ _) le_rfl (by linarith), (ψ _).apply_symm_apply]
    filter_upwards [((isClosed_latitudeTube (by norm_num) (by linarith)).preimage
      h1).isOpen_compl.mem_nhds fun h => hx (((h2 z).1 h).imp_right fun h => h.trans_lt
        (by linarith))] with w hw
    rw [h1' _ (hG w.1) (mt (h2 w).2 hw)]

end FurtherProofs.InstantonKnot
