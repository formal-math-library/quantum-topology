/-
Covariant derivatives of all orders in a gauge.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FormsParallel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OrderSize
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.PieceWeak
import Canon.Lemmas.FurtherProofs.PropertyP.Regularity.Approximation

/-!
# Covariant derivatives of all orders in a gauge

In a gauge a section of a metric bundle is a function on a manifold with a smooth frame.  On compact
sets its derivatives along the frame and the covariant derivatives of the section bound each other,
order by order.

## Main results

* `FurtherProofs.InstantonKnot.exists_enorm_foldr_field_le`: derivatives of images under fields of
  linear maps.
* `FurtherProofs.InstantonKnot.MetricBundle.exists_enorm_foldr_read_le`,
  `FurtherProofs.InstantonKnot.MetricBundle.exists_orderSize_le_of_read`: the comparison.
* `FurtherProofs.InstantonKnot.MetricBundle.orderSize_add_le`: sums.
* `FurtherProofs.InstantonKnot.IsParallel.orderSize_le`: images under parallel maps.
* `FurtherProofs.InstantonKnot.MetricBundle.measurable_orderSize`: measurability.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (foldr_frameDeriv_add foldr_frameDeriv_clm_apply)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **Derivatives of images** under a smooth field of linear maps: on compact sets a bound of the
derivatives of a function up to an order is one of those of its image, up to a constant. -/
theorem exists_enorm_foldr_field_le {ι V W : Type*} [Fintype ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {e : ι → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) {L : Set M} (hL : IsCompact L) (m : ℕ) {Φ : M → V →L[ℝ] W}
    (hΦ : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ Φ) : ∃ C : ℝ≥0, ∀ u : M → V, ContMDiff I 𝓘(ℝ, V) ∞ u →
      ∀ x ∈ L, ∀ B : ℝ≥0∞, (∀ l : List ι, l.length ≤ m → ‖l.foldr (frameDeriv e) u x‖ₑ ≤ B) →
        ∀ l : List ι, l.length ≤ m →
          ‖l.foldr (frameDeriv e) (fun y => Φ y (u y)) x‖ₑ ≤ C * B := by
  induction m generalizing Φ with
  | zero =>
    obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn hΦ.continuous.continuousOn
    refine ⟨C.toNNReal, fun u _ x hx B hB l hl => ?_⟩
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    refine ((Φ x).le_opENorm (u x)).trans (mul_le_mul' ?_ (hB [] le_rfl))
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC x hx)
  | succ m ih =>
    have hd (i : ι) : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ (frameDeriv e i Φ) :=
      contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hΦ
    obtain ⟨C, hC⟩ := ih hΦ
    choose D hD using fun i => ih (hd i)
    refine ⟨C + ∑ i, D i, fun u hu x hx B hB l hl => ?_⟩
    obtain rfl | ⟨l, i, rfl⟩ := l.eq_nil_or_concat'
    · exact (hC u hu x hx B (fun l hl => hB l (by omega)) [] (Nat.zero_le m)).trans
        (mul_le_mul' (by simp) le_rfl)
    · rw [List.length_append, List.length_singleton] at hl
      have hdu : ContMDiff I 𝓘(ℝ, V) ∞ (frameDeriv e i u) :=
        contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hu
      have h1 : frameDeriv e i (fun y => Φ y (u y)) =
          fun y => Φ y (frameDeriv e i u y) + frameDeriv e i Φ y (u y) := funext fun y => by
        rw [add_comm]
        exact frameDeriv_fun_bilin e i (ContinuousLinearMap.id ℝ (V →L[ℝ] W))
          (hΦ.mdifferentiableAt (by simp)) (hu.mdifferentiableAt (by simp))
      rw [List.foldr_append, List.foldr_cons, List.foldr_nil, h1,
        foldr_frameDeriv_add he l (hΦ.clm_apply hdu) ((hd i).clm_apply hu), ENNReal.coe_add,
        ENNReal.ofNNReal_finsetSum, add_mul]
      refine (enorm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact hC _ hdu x hx B (fun l' hl' => by simpa using hB (l' ++ [i]) (by simpa using hl')) l
          (by omega)
      · exact (hD i u hu x hx B (fun l hl => hB l (by omega)) l (by omega)).trans
          (mul_le_mul' (Finset.single_le_sum (f := fun i => (D i : ℝ≥0∞)) (fun _ _ => zero_le)
            (Finset.mem_univ i)) le_rfl)

namespace MetricBundle

variable [FiniteDimensional ℝ E] {n : ℕ} {T : MetricFrame I M n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
  {f g : M → V} {k : T.Index} {L : Set (T.piece k)}

/-- **Sums.** -/
theorem orderSize_add_le (m : ℕ) (hf : F.IsSmooth f) (hg : F.IsSmooth g) (x : M) :
    F.orderSize m (fun y => f y + g y) x ≤ F.orderSize m f x + F.orderSize m g x := by
  induction m generalizing V with
  | zero => exact enorm_add_le _ _
  | succ m ih =>
    have h1 : F.gradient (fun y => f y + g y) = fun y => F.gradient f y + F.gradient g y :=
      funext fun y => gradient_add (hf.isDiffAt y) (hg.isDiffAt y)
    rw [orderSize_succ, orderSize_succ, orderSize_succ, h1, add_add_add_comm]
    exact add_le_add (enorm_add_le _ _) (ih (isSmooth_gradient hf) (isSmooth_gradient hg))

/-- **Measurability.** -/
theorem measurable_orderSize [MeasurableSpace M] [BorelSpace M] (m : ℕ) (hf : F.IsSmooth f) :
    Measurable (F.orderSize m f) := by
  induction m generalizing V with
  | zero => exact hf.stronglyMeasurable.enorm
  | succ m ih => exact hf.stronglyMeasurable.enorm.add (ih (isSmooth_gradient hf))

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- The norm of a function on the domain of a gauge. -/
theorem _root_.FurtherProofs.InstantonKnot.MetricFrame.eLpNorm_restrict_source [MeasurableSpace E]
    [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M]
    [SigmaCompactSpace M] (T : MetricFrame I M n) (k : T.Index) {W : Type*} [TopologicalSpace W]
    [ContinuousENorm W] (f : M → W) (p : ℝ≥0∞) : eLpNorm f p (T.volume.restrict (T.source k)) =
      eLpNorm (fun x : T.piece k => f x) p (frameVolume (T.gaugeFrame k)) := by
  rw [← T.map_frameVolume_gaugeFrame]
  exact (T.measurableEmbedding_val k).eLpNorm_map_measure

private theorem enorm_read_le_orderSize (F : MetricBundle T V) (m : ℕ) (f : M → V) (x : M) :
    ‖F.read k f x‖ₑ ≤ F.orderSize m f x :=
  ((F.turn k x).enorm_map (f x)).trans_le (F.enorm_le_orderSize m f x)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
private theorem IsSmooth.contMDiff_read (hf : F.IsSmooth f) :
    ContMDiff I 𝓘(ℝ, V) ∞ fun x : T.piece k => F.read k f x := fun x =>
  contMDiffAt_subtype_iff.2 (hf.contMDiffAt x.2)

/-- **Derivatives in a gauge** are bounded by covariant derivatives on compact sets. -/
theorem exists_enorm_foldr_read_le (F : MetricBundle T V) (hL : IsCompact L) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ f, F.IsSmooth f → ∀ x ∈ L, ∀ l : List (Fin n), l.length ≤ m →
      ‖l.foldr (frameDeriv (T.gaugeFrame k)) (fun y : T.piece k => F.read k f y) x‖ₑ ≤
        C * F.orderSize m f x := by
  have he := T.isLocalFrameOn_gaugeFrame k
  induction m generalizing V with
  | zero =>
    refine ⟨1, fun f _ x _ l hl => ?_⟩
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    rw [ENNReal.coe_one, one_mul]
    exact enorm_read_le_orderSize F 0 f x
  | succ m ih =>
    obtain ⟨C, hC⟩ := ih F
    obtain ⟨D, hD⟩ := ih F.forms
    choose P hP using fun i => exists_enorm_foldr_field_le he hL m
      (F.contMDiff_piecePotential k i).neg
    refine ⟨1 + (D + (∑ i, P i) * C), fun f hf x hx l hl => ?_⟩
    obtain rfl | ⟨l, i, rfl⟩ := l.eq_nil_or_concat'
    · refine (enorm_read_le_orderSize F (m + 1) f x).trans (le_mul_of_one_le_left zero_le ?_)
      exact_mod_cast (le_self_add : (1 : ℝ≥0) ≤ _)
    rw [List.length_append, List.length_singleton] at hl
    have hr := hf.contMDiff_read (k := k)
    have hg := (isSmooth_gradient hf).contMDiff_read (k := k)
    set p : (PiLp 2 fun _ : Fin n => V) →L[ℝ] V := PiLp.proj 2 (fun _ : Fin n => V) i
    have h1 : frameDeriv (T.gaugeFrame k) i (fun y : T.piece k => F.read k f y) =
        fun y : T.piece k => p (F.forms.read k (F.gradient f) y) +
          (-F.piecePotential k i y) (F.read k f y) := funext fun y =>
      (add_neg_eq_of_eq_add (read_gradient (k := k) (hf.isDiffAt y) i)).symm
    rw [List.foldr_append, List.foldr_cons, List.foldr_nil, h1, foldr_frameDeriv_add he l
      (f := fun y : T.piece k => p (F.forms.read k (F.gradient f) y))
      (p.contMDiff.comp hg) ((F.contMDiff_piecePotential k i).neg.clm_apply hr),
      foldr_frameDeriv_clm_apply he l p hg]
    refine (enorm_add_le _ _).trans ?_
    rw [ENNReal.coe_add, add_mul, ENNReal.coe_add, add_mul]
    refine le_trans (add_le_add ?_ ?_) le_add_self
    · exact ((PiLp.enorm_apply_le _ i).trans (hD _ (isSmooth_gradient hf) x hx l (by omega))).trans
        (mul_le_mul' le_rfl le_add_self)
    · refine (hP i _ hr x hx _ (hC f hf x hx) l (by omega)).trans ?_
      rw [ENNReal.coe_mul, mul_assoc]
      refine mul_le_mul' ?_ (mul_le_mul' le_rfl (orderSize_le_orderSize (Nat.le_succ m)))
      exact_mod_cast Finset.single_le_sum (f := P) (fun _ _ => zero_le) (Finset.mem_univ i)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem enorm_le_sum {ι : Type*} [Fintype ι] (v : PiLp 2 fun _ : ι => V) :
    ‖v‖ₑ ≤ ∑ i, ‖v i‖ₑ := by
  have h : ‖v‖ ≤ ∑ i, ‖v i‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      two_ne_zero).1 ?_
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
  simp only [← ofReal_norm, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
  exact ENNReal.ofReal_le_ofReal h

/-- **Covariant derivatives** are bounded by derivatives in a gauge on compact sets. -/
theorem exists_orderSize_le_of_read (F : MetricBundle T V) (hL : IsCompact L) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ f, F.IsSmooth f → ∀ x ∈ L, ∀ B : ℝ≥0∞, (∀ l : List (Fin n), l.length ≤ m →
      ‖l.foldr (frameDeriv (T.gaugeFrame k)) (fun y : T.piece k => F.read k f y) x‖ₑ ≤ B) →
        F.orderSize m f x ≤ C * B := by
  have he := T.isLocalFrameOn_gaugeFrame k
  induction m generalizing V with
  | zero =>
    refine ⟨1, fun f _ x _ B hB => ?_⟩
    rw [ENNReal.coe_one, one_mul]
    exact ((F.turn k x).enorm_map (f x)).symm.trans_le (hB [] le_rfl)
  | succ m ih =>
    obtain ⟨D, hD⟩ := ih F.forms
    choose P hP using fun i => exists_enorm_foldr_field_le he hL m (F.contMDiff_piecePotential k i)
    refine ⟨1 + D * ∑ i, (1 + P i), fun f hf x hx B hB => ?_⟩
    have hr := hf.contMDiff_read (k := k)
    have hg := (isSmooth_gradient hf).contMDiff_read (k := k)
    rw [ENNReal.coe_add, add_mul, ENNReal.coe_one, one_mul, ENNReal.coe_mul, mul_assoc]
    refine add_le_add (((F.turn k x).enorm_map (f x)).symm.trans_le (hB [] (Nat.zero_le _)))
      (hD _ (isSmooth_gradient hf) x hx _ fun l hl => (enorm_le_sum _).trans ?_)
    rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : (fun y : T.piece k => F.forms.read k (F.gradient f) y i) =
        fun y => frameDeriv (T.gaugeFrame k) i (fun y : T.piece k => F.read k f y) y +
          F.piecePotential k i y (F.read k f y) := funext fun y => read_gradient (hf.isDiffAt y) i
    have h2 := (congrArg (fun u => l.foldr (frameDeriv (T.gaugeFrame k)) u x) h1).symm.trans
      (congrFun (foldr_frameDeriv_clm_apply he l (PiLp.proj 2 (fun _ : Fin n => V) i) hg) x)
    rw [foldr_frameDeriv_add he l
      (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hr)
      ((F.contMDiff_piecePotential k i).clm_apply hr)] at h2
    refine (congrArg (‖·‖ₑ) h2.symm).trans_le ((enorm_add_le _ _).trans ?_)
    rw [ENNReal.coe_add, add_mul, ENNReal.coe_one, one_mul]
    refine add_le_add ?_ (hP i _ hr x hx B (fun l hl => hB l (by omega)) l hl)
    simpa using hB (l ++ [i]) (by simpa using hl)

/-- **Images** under parallel maps which do not increase norms. -/
theorem _root_.FurtherProofs.InstantonKnot.IsParallel.orderSize_le {V' : Type*}
    [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
    {F' : MetricBundle T V'} {L : V →ₗ[ℝ] V'} (hL : IsParallel F F' L) (h1 : ∀ v, ‖L v‖ ≤ ‖v‖)
    (m : ℕ) (hf : F.IsSmooth f) (x : M) :
    F'.orderSize m (fun y => L (f y)) x ≤ F.orderSize m f x := by
  induction m generalizing V V' with
  | zero => exact enorm_le_iff_norm_le.2 (h1 (f x))
  | succ m ih =>
    have h2 : F'.gradient (fun y => L (f y)) = fun y => mapForm n L (F.gradient f y) :=
      funext fun y => PiLp.ext (hL.deriv (hf.isDiffAt y))
    rw [orderSize_succ, orderSize_succ, h2]
    refine add_le_add (enorm_le_iff_norm_le.2 (h1 (f x))) (ih hL.forms (fun a => ?_)
      (isSmooth_gradient hf))
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h1 (a i)) 2

end MetricBundle

end FurtherProofs.InstantonKnot
