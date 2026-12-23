/-
Limits of connections whose gradients tend to zero, on a closed three-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.CauchyGradients
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Critical
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.WeakComposites

/-!
# Limits of connections whose gradients tend to zero

On a closed three-orbifold let smooth connections converge uniformly and form a Cauchy sequence with
their first derivatives.  If the gradients of the perturbed Chern-Simons function along them tend to
zero in `L²`, then the limit has a transform by a weak gauge transformation which is a smooth
critical connection.

## Main result

* `FurtherProofs.Orbifold.SliceTerm.exists_isWeakGauge`
-/

open scoped ENNReal Topology Quaternion
open Set Filter MeasureTheory
open FurtherProofs.PropertyP (eLpNorm_le_of_convergesInMean)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T}

open QuaternionBundle

/-- **A limit of connections whose gradients tend to zero** has a weak gauge transform which is a
smooth critical connection. -/
theorem SliceTerm.exists_isWeakGauge (S : SliceTerm F) {a : ℕ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : ∀ n, F.IsConnection (a n)) (h : ∀ ε > 0, ∀ᶠ p : ℕ × ℕ in atTop, ∀ x,
      F.forms.orderSize 1 (a p.1 - a p.2) x ≤ ENNReal.ofReal ε)
    (h0 : Tendsto (fun n => ∫⁻ x, ‖S.gradient (a n) x‖ₑ ^ 2 ∂T.volume) atTop (𝓝 0))
    {b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hb : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, ‖a n x - b x‖ ≤ ε) :
    ∃ X u, S.IsCritical X ∧ F.IsWeakGauge b X u := by
  obtain ⟨X, hX, hlim⟩ := S.exists_isCritical (l := hyperfilter ℕ) ha fun ε hε =>
    (S.eventually_norm_gradient_le ha h h0 hε).filter_mono Nat.hyperfilter_le_atTop
  have h1 (j : ℕ) : ∃ g ∈ F.gaugeGroup, ∀ x,
      ‖F.gaugeTransform g b x - X x‖ ≤ 1 / ((j : ℝ) + 1) := by
    obtain ⟨n, ⟨g, hg, hn⟩, hn'⟩ := ((hlim (1 / ((j : ℝ) + 1) / 2) (by positivity)).and
      ((hb (1 / ((j : ℝ) + 1) / 2) (by positivity)).filter_mono Nat.hyperfilter_le_atTop)).exists
    refine ⟨g, hg, fun x => ?_⟩
    rw [← add_halves (1 / ((j : ℝ) + 1))]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (F.gaugeTransform g (a n) x) _).trans
      (add_le_add ?_ (hn x))
    rw [norm_gaugeTransform_sub_gaugeTransform (hg.2 x), norm_sub_rev]
    exact hn' x
  choose g hg hgX using h1
  have h2 (x : N) : Tendsto (fun n => a n x) atTop (𝓝 (b x)) :=
    Metric.tendsto_nhds.2 fun ε hε => (hb _ (half_pos hε)).mono fun n hn => by
      rw [dist_eq_norm]
      exact (hn x).trans_lt (half_lt_self hε)
  have hm {c : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hc : F.IsConnection c) :
      AEStronglyMeasurable c T.volume := (hc.1.memLp 2 (.of_compactSpace c)).1
  have hbm : AEStronglyMeasurable b T.volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => hm (ha n)) (ae_of_all _ h2)
  have hgm (j : ℕ) : AEStronglyMeasurable (F.gaugeTransform (g j) b) T.volume := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => hm ((ha n).gaugeTransform (hg j)))
      (ae_of_all _ fun x => Metric.tendsto_nhds.2 fun ε hε =>
        (Metric.tendsto_nhds.1 (h2 x) ε hε).mono fun n hn => ?_)
    rwa [dist_eq_norm, norm_gaugeTransform_sub_gaugeTransform ((hg j).2 x), ← dist_eq_norm]
  have hbL : MemLp b 2 T.volume := by
    obtain ⟨n, hn⟩ := (hb 1 one_pos).exists
    simpa using ((ha n).1.memLp 2 (.of_compactSpace _)).sub
      (.of_bound ((hm (ha n)).sub hbm) 1 (ae_of_all _ hn))
  have hgb (j : ℕ) : MemLp (fun x => F.gaugeTransform (g j) b x - X x) 2 T.volume :=
    .of_bound ((hgm j).sub (hm hX.1)) _ (ae_of_all _ (hgX j))
  have hgt (j : ℕ) (r : ℝ≥0∞) : eLpNorm (fun x => F.gaugeTransform (g j) b x - X x) r T.volume ≤
      T.volume univ ^ r.toReal⁻¹ * ENNReal.ofReal (1 / ((j : ℝ) + 1)) :=
    eLpNorm_le_of_ae_bound (ae_of_all _ (hgX j))
  have h0 (j : ℕ) : 1 / ((j : ℝ) + 1) ≤ 1 := by
    simpa using Nat.one_div_le_one_div (α := ℝ) j.zero_le
  obtain ⟨φ, w, p, v, hφ, hw, hp, -, hv⟩ := exists_weakGauge_limit (F := F) (A := X)
    (R := (T.volume univ ^ (2 : ℝ≥0∞).toReal⁻¹).toNNReal)
    (fun K hK => hbL.restrict K) (fun K hK => (hX.1.1.memLp 2 (.of_compactSpace X)).restrict K)
    hgb (fun j => by
      rw [ENNReal.coe_toNNReal (by finiteness)]
      exact (hgt j 2).trans (mul_le_of_le_one_right' (ENNReal.ofReal_le_one.2 (h0 j))))
    (fun j => by simpa using isWeakGauge_gaugeTransform (A := b) (hg j))
  have hp0 : eLpNorm p ∞ T.volume = 0 := by
    refine le_antisymm (ge_of_tendsto' (f := fun N : ℕ => ENNReal.ofReal (1 / ((N : ℝ) + 1)))
      (x := atTop) ?_ fun N => eLpNorm_le_of_convergesInMean two_ne_zero hp ?_) zero_le
    · simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · filter_upwards [eventually_ge_atTop N] with k hk
      refine (hw k).eLpNorm_sum_le le_top (fun k => (hgb (φ k)).1) fun m hm => ?_
      refine (hgt _ _).trans ?_
      simpa using ENNReal.ofReal_le_ofReal
        (Nat.one_div_le_one_div (α := ℝ) (hk.trans (hm.trans (hφ.id_le m))))
  have hp1 : p =ᵐ[T.volume] 0 := (eLpNorm_eq_zero_iff hp.2.1.1 ENNReal.top_ne_zero).1 hp0
  exact ⟨X, v, hX, by simpa using hv 0 hp1⟩

end FurtherProofs.Orbifold
