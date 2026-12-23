/-
Means of perturbations over the fibres of a quotient by finitely many moves.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Perturbation
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.Deformation
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Mean
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Perturbation
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.Push

/-!
# Means of perturbations

If finitely many moves act on the manifold over an orbifold, and the orbifold is the quotient, then
a perturbation of the equation of anti-self-duality on the manifold gives one on the orbifold: the
mean of its terms over the fibres.  The perturbation on the manifold need not be invariant.

## Main definition

* `FurtherProofs.Orbifold.meanMajorant`: the sums of averages over the fibres.

## Main result

* `FurtherProofs.Orbifold.Perturbation.exists_mean`: the mean of a perturbation.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace Majorant)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
  [MeasurableSpace M] [BorelSpace M]

section Majorant

variable {n : ℕ} {T : MetricFrame I M n} {s : Finset (Move I M)} {p : ℝ≥0∞}
  (hs : IsUniformized (univ : Set (Cover I M)) s)
include hs

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] in
private theorem measurable_move {m : Move I M} (hm : m ∈ s) : Measurable (move m) :=
  (continuousOn_univ.1 ((move m).continuousOn.mono (hs.subset_source hm))).measurable

/-- The norm of the sum of a function over the fibres. -/
private theorem eLpNorm_sum_move_le {g : Cover I M → ℝ≥0∞} (hg : Measurable g) (hp : 1 ≤ p) :
    eLpNorm (fun x => ∑ m ∈ s, g (move m (lift x))) p T.volume ≤
      s.card * eLpNorm g p T.cover.volume := by
  have h1 (m : Move I M) (hm : m ∈ s) : Measurable fun x : M => g (move m (lift x)) :=
    hg.comp ((measurable_move hs hm).comp measurable_lift)
  have h2 : (fun x : M => ∑ m ∈ s, g (move m (lift x))) = ∑ m ∈ s, fun x => g (move m (lift x)) :=
    funext fun x => by rw [Finset.sum_apply]
  rw [h2, ← nsmul_eq_mul]
  refine (eLpNorm_sum_le (fun m hm => (h1 m hm).aestronglyMeasurable) hp).trans
    (Finset.sum_le_card_nsmul _ _ _ fun m hm => ?_)
  have h3 : eLpNorm (fun x : M => g (move m (lift x))) p T.volume =
      eLpNorm (g ∘ move m) p (T.volume.map lift) :=
    (eLpNorm_map_measure (hg.comp (measurable_move hs hm)).aestronglyMeasurable
      measurable_lift.aemeasurable).symm
  have h4 := T.map_move_restrict hs hm
  rw [Measure.restrict_univ] at h4
  rw [h3, T.map_lift_volume]
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_eq ?_
  rw [← eLpNorm_map_measure hg.aestronglyMeasurable (measurable_move hs hm).aemeasurable, h4]

/-- The norm of a function on the manifold over the orbifold. -/
private theorem eLpNorm_comp_proj_le {f : M → ℝ≥0∞} (hf : Measurable f) (hp : 1 ≤ p) :
    eLpNorm (f ∘ proj) p T.cover.volume ≤ (s.card + 1) * eLpNorm f p T.volume := by
  have h1 := T.map_restrict_of_isUniformized hs
  rw [Measure.restrict_univ, image_univ, (Function.LeftInverse.surjective proj_lift).range_eq,
    Measure.restrict_univ] at h1
  have h2 : (s.card : ℝ≥0∞) ^ (1 / p).toReal ≤ s.card + 1 := by
    have h3 : (s.card : ℝ≥0∞) ≤ s.card + 1 := le_self_add
    refine (ENNReal.rpow_le_rpow h3 ENNReal.toReal_nonneg).trans ?_
    refine (ENNReal.rpow_le_rpow_of_exponent_le le_add_self
      (ENNReal.toReal_le_of_le_ofReal zero_le_one ?_)).trans_eq (ENNReal.rpow_one _)
    rw [one_div, ENNReal.ofReal_one, ENNReal.inv_le_one]
    exact hp
  rw [← eLpNorm_map_measure hf.aestronglyMeasurable continuous_proj.aemeasurable, h1]
  exact (eLpNorm_smul_measure_le _ _ _ _).trans (mul_le_mul_left h2 _)

omit hs [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] in
private theorem measurable_comp_proj {f : M → ℝ≥0∞} (hf : Measurable f) :
    Measurable (f ∘ (proj : Cover I M → M)) := hf.comp continuous_proj.measurable

/-- **Sums of averages over the fibres.** -/
def meanMajorant (J : Majorant T.cover.volume) : Majorant T.volume where
  toFun f x := ∑ m ∈ s, J.toFun (f ∘ proj) (move m (lift x))
  bound := s.card * (J.bound * (s.card + 1))
  mono h x := Finset.sum_le_sum fun m _ => J.mono (fun u => h (proj u)) _
  add_le {f g} hf hg x := by
    rw [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun m _ =>
      J.add_le (measurable_comp_proj hf) (measurable_comp_proj hg) _
  smul c f hf := funext fun x => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => congrFun (J.smul c (measurable_comp_proj hf)) _
  measurable hf := Finset.measurable_fun_sum s fun m hm =>
    (J.measurable (measurable_comp_proj hf)).comp ((measurable_move hs hm).comp measurable_lift)
  eLpNorm_le {f p} hf hp := by
    have h1 := measurable_comp_proj (I := I) hf
    refine (eLpNorm_sum_move_le hs (J.measurable h1) hp).trans ?_
    rw [ENNReal.coe_mul, ENNReal.coe_mul, mul_assoc, mul_assoc]
    refine mul_le_mul_right ((J.eLpNorm_le h1 hp).trans (mul_le_mul_right ?_ _)) _
    exact_mod_cast eLpNorm_comp_proj_le hs hf hp

end Majorant

private theorem sum_mul_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ≥0∞) :
    ∑ i ∈ s, f i * g i ≤ (∑ i ∈ s, f i) * ∑ i ∈ s, g i := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_right
    (Finset.single_le_sum (fun _ _ => zero_le) hi) _

variable [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {s : Finset (Move I M)}

/-- **The mean of a perturbation over the fibres** of a quotient is a perturbation over the
quotient. -/
theorem Perturbation.exists_mean (hs : IsUniformized (univ : Set (Cover I M)) s)
    (Q : InstantonKnot.Perturbation F.onCover) :
    ∃ P : Perturbation F, P.support ⊆ proj '' Q.support ∧
      (Q.HasCompactDomain → P.HasCompactDomain) ∧
      (∀ π : M → ℝ, Q.IsLocalOver (π ∘ proj) → P.IsLocalOver π) ∧
      ∀ A, F.IsConnection A → ∀ y ∈ regular,
        P.toFun A (proj y) = (s.card : ℝ)⁻¹ • ∑ m ∈ s, Q.toFun (A ∘ proj) (move m y) := by
  have hc {A : M → FormSpace} (hA : F.IsConnection A) : F.onCover.IsConnection (A ∘ proj) :=
    QuaternionBundle.isConnection_comp_proj_iff.2 hA
  have ho {A : M → FormSpace} (hA : F.IsConnection A) (k : ℕ) :
      F.forms.orderSize k A ∘ proj = F.onCover.forms.orderSize k (A ∘ proj) :=
    funext (hA.1.orderSize_proj k)
  have hQ {A : M → FormSpace} (hA : F.IsConnection A) :
      F.values.cover.IsSmooth (Q.toFun (A ∘ proj)) := Q.isSmooth (hc hA)
  have hQ' {A a : M → FormSpace} (hA : F.IsConnection A) (ha : F.IsConnection a) :
      F.values.cover.IsSmooth (Q.deriv (A ∘ proj) (a ∘ proj)) := Q.isSmooth_deriv (hc hA) (hc ha)
  have hp {m : Move I M} (hm : m ∈ s) {x : M} : proj (move m (lift x)) = x :=
    (proj_move m (hs.subset_source hm (mem_univ _))).trans (proj_lift x)
  have hb : s.card • (Q.bound : ℝ≥0∞) ≤ (s.card * (Q.bound * (s.card + 1)) : ℝ≥0) := by
    rw [nsmul_eq_mul]
    push_cast
    exact mul_le_mul_right (le_mul_of_one_le_right zero_le le_add_self) _
  have h1 := (one_mem F.gaugeGroup).1
  refine ⟨{
    toFun := fun A => F.values.mean s (Q.toFun (A ∘ proj))
    deriv := fun A a => F.values.mean s (Q.deriv (A ∘ proj) (a ∘ proj))
    majorant := meanMajorant hs Q.majorant
    bound := s.card * (Q.bound * (s.card + 1))
    support := proj '' Q.support
    isSmooth := fun hA => MetricBundle.isSmooth_mean hs (hQ hA)
    apply_zero := fun {A} x hA => by
      have h2 := (F.isParallelPairing_mul.comp F.isParallel_values_proj).mean hs (hQ hA) h1 x
      have h3 : (fun u => (LinearMap.mul ℝ ℍ[ℝ] ∘ₗ PiLp.projₗ 2 (fun _ : Fin 4 => ℍ[ℝ]) 0)
          (Q.toFun (A ∘ proj) u) ((1 : M → ℍ[ℝ]) (proj u))) = 0 := funext fun u => by
        simp [Q.apply_zero u (hc hA)]
      rw [h3, map_zero] at h2
      simpa using h2
    re_eq_zero := fun {A} x i hA => by
      have h2 := (F.isParallelPairing_inner.tensor T.values).mean hs (hQ hA) h1 x
      have h3 : (fun u => (InstantonKnot.mapForm 4 ∘ₗ (innerₗ ℍ[ℝ]).flip).flip
          (Q.toFun (A ∘ proj) u) ((1 : M → ℍ[ℝ]) (proj u))) = 0 := funext fun u => by
        ext j
        simp [Quaternion.inner_def, Q.re_eq_zero u j (hc hA)]
      rw [h3, map_zero] at h2
      simpa [Quaternion.inner_def] using congrArg (fun a : PiLp 2 fun _ : Fin 4 => ℝ => a i) h2
    eq_zero := fun {A x} hx => by
      refine enorm_eq_zero.1 (nonpos_iff_eq_zero.1 ((MetricBundle.enorm_mean_le _ x).trans_eq
        (Finset.sum_eq_zero fun m hm => ?_)))
      rw [Q.eq_zero fun h => hx ⟨_, h, by rw [hp hm]⟩, enorm_zero]
    enorm_mul_sub_le := fun {A B f} x hA hB hf => by
      have h2 := (F.isParallelPairing_mul.flip.tensor T.values).mean hs (hQ hB) hf x
      have h3 := (F.isParallelPairing_mul.tensor T.values).mean hs (hQ hA) hf x
      have h4 := (congrArg₂ (· - ·) h2 h3).trans (congrFun (map_sub (F.values.mean s) _ _) x).symm
      refine (congrArg enorm h4).trans_le ((MetricBundle.enorm_mean_le _ x).trans
        (Finset.sum_le_sum fun m _ => (Q.enorm_mul_sub_le _ (hc hA) (hc hB) hf).trans_eq ?_))
      refine congrFun (congrArg Q.majorant.toFun (funext fun u => congrArg enorm
        (PiLp.ext fun i => ?_))) _
      exact congrArg (· + A (proj u) i * f (proj u) - f (proj u) * B (proj u) i)
        (congrFun (hf.deriv_comp_proj i) u).symm
    enorm_le := fun {A} x hA => ((MetricBundle.enorm_mean_le _ x).trans
      (Finset.sum_le_card_nsmul _ _ _ fun m _ => Q.enorm_le _ (hc hA))).trans hb
    enorm_gradient_le := fun {A} x hA => by
      rw [MetricBundle.gradient_mean hs (hQ hA)]
      refine (MetricBundle.enorm_mean_le _ x).trans ((Finset.sum_le_sum fun m _ =>
        Q.enorm_gradient_le _ (hc hA)).trans ?_)
      rw [Finset.sum_add_distrib, Finset.sum_const, ← ho hA]
      exact add_le_add_left hb _
    isSmooth_deriv := fun hA ha => MetricBundle.isSmooth_mean hs (hQ' hA ha)
    deriv_add := fun {A a b} hA ha hb => by
      rw [← map_add, ← Q.deriv_add (hc hA) (hc ha) (hc hb)]
      rfl
    deriv_smul := fun {A a} c hA ha => by
      rw [← map_smul, ← Q.deriv_smul c (hc hA) (hc ha)]
      rfl
    enorm_deriv_le := fun {A a} x hA ha => (MetricBundle.enorm_mean_le _ x).trans
      (Finset.sum_le_sum fun m _ => Q.enorm_deriv_le _ (hc hA) (hc ha))
    enorm_sub_le := fun {A a} x hA ha => by
      rw [← Pi.sub_apply, ← Pi.sub_apply, ← map_sub, ← map_sub, sq]
      refine (MetricBundle.enorm_mean_le _ x).trans (le_trans (Finset.sum_le_sum fun m _ =>
        (Q.enorm_sub_le _ (hc hA) (hc ha)).trans_eq (sq _)) (sum_mul_le _ _ _))
    enorm_deriv_sub_le := fun {A a b} x hA ha hb => by
      rw [← Pi.sub_apply, ← map_sub]
      exact (MetricBundle.enorm_mean_le _ x).trans (le_trans (Finset.sum_le_sum fun m _ =>
        Q.enorm_deriv_sub_le _ (hc hA) (hc ha) (hc hb)) (sum_mul_le _ _ _))
    enorm_gradient_deriv_le := fun {A a} x hA ha => by
      rw [MetricBundle.gradient_mean hs (hQ' hA ha)]
      refine (MetricBundle.enorm_mean_le _ x).trans ((Finset.sum_le_sum fun m _ =>
        Q.enorm_gradient_deriv_le _ (hc hA) (hc ha)).trans ?_)
      rw [Finset.sum_add_distrib, ← ho hA, ← ho ha]
      exact add_le_add_right (sum_mul_le _ _ _) _
    enorm_secondDifference_le := fun {A a b c} x hA ha hb hc' => by
      rw [← Pi.sub_apply, ← Pi.sub_apply, ← Pi.add_apply, ← map_sub, ← map_sub, ← map_add]
      exact (MetricBundle.enorm_mean_le _ x).trans (le_trans (Finset.sum_le_sum fun m _ =>
        Q.enorm_secondDifference_le _ (hc hA) (hc ha) (hc hb) (hc hc')) ((sum_mul_le _ _ _).trans
          (mul_le_mul_left (sum_mul_le _ _ _) _)))
    exists_isCompact := fun {K} hK => by
      have h2 := hs.isCompact_inter_preimage hK fun x _ => ⟨lift x, mem_univ _, proj_lift x⟩
      obtain ⟨L, hL, h⟩ := Q.exists_isCompact h2
      exact ⟨proj '' L, hL.image continuous_proj, fun f g e x hx => Finset.sum_congr rfl
        fun m hm => h _ _ (fun u hu => e ⟨u, hu, rfl⟩) ⟨mem_univ _, by rwa [mem_preimage, hp hm]⟩⟩
    eLpNorm_six_le := fun {a} ha => by
      have h2 : Measurable (F.forms.orderSize 1 a) := by
        rw [funext (ha.1.orderSize_eq 1)]
        exact (InstantonKnot.MetricBundle.measurable_orderSize 1 ha.1).comp measurable_lift
      have h3 : Measurable fun u => ‖(a ∘ proj) u‖ₑ :=
        (InstantonKnot.MetricBundle.IsSmooth.stronglyMeasurable ha.1).enorm
      refine (eLpNorm_sum_move_le hs (Q.majorant.measurable h3) (by norm_num)).trans ?_
      push_cast
      rw [mul_assoc, mul_assoc]
      refine mul_le_mul_right ((Q.eLpNorm_six_le (hc ha)).trans (mul_le_mul_right ?_ _)) _
      rw [← ho ha]
      exact eLpNorm_comp_proj_le hs h2 (by norm_num)
    orderSize_le := fun k => by
      obtain ⟨C, hC⟩ := Q.orderSize_le k
      refine ⟨s.card * C, fun A x R hA hR h => ?_⟩
      refine (MetricBundle.orderSize_mean_le hs (hQ hA) k x).trans
        ((Finset.sum_le_card_nsmul _ _ _ fun m hm => hC _ _ R (hc hA) hR fun i h2 h3 => ?_).trans_eq
          ?_)
      · rw [← ho hA]
        exact (Finset.single_le_sum (fun _ _ => zero_le) hm).trans (h i h2 h3)
      · rw [nsmul_eq_mul, ENNReal.coe_mul, mul_assoc]
        rfl
    orderSize_deriv_le := fun k => by
      obtain ⟨C, hC⟩ := Q.orderSize_deriv_le k
      refine ⟨s.card * C, fun A a x R B hA ha hR h h' => ?_⟩
      refine (MetricBundle.orderSize_mean_le hs (hQ' hA ha) k x).trans
        ((Finset.sum_le_card_nsmul _ _ _ fun m hm => hC _ _ _ R B (hc hA) (hc ha) hR
          (fun i h2 h3 => ?_) fun i h2 => ?_).trans_eq ?_)
      · rw [← ho hA]
        exact (Finset.single_le_sum (fun _ _ => zero_le) hm).trans (h i h2 h3)
      · rw [← ho ha]
        exact (Finset.single_le_sum (fun _ _ => zero_le) hm).trans (h' i h2)
      · rw [nsmul_eq_mul, ENNReal.coe_mul, mul_assoc, mul_assoc, mul_assoc]
        rfl }, subset_rfl, ?_, fun π hπ f g x e => Finset.sum_congr rfl fun m hm =>
          hπ _ _ _ fun u hu => e (proj u) (hu.trans (congrArg π (hp hm))),
            fun A hA y hy => MetricBundle.mean_proj hs (hQ hA) hy⟩
  rintro ⟨L, hL, h⟩
  exact ⟨proj '' L, hL.image continuous_proj, fun f g e => funext fun x =>
    Finset.sum_congr rfl fun m hm => congrFun (h _ _ fun u hu => e ⟨u, hu, rfl⟩) _⟩

end FurtherProofs.Orbifold
