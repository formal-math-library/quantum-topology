/-
One-forms with values in the quaternion algebras of a line bundle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ImaginaryForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineBundle
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.ParallelMap
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.DiracOperator

/-!
# One-forms with values in `ℂ + L j`

The imaginary part of the quaternion algebras `ℂ + L j` of a line bundle `L` is the sum of a trivial
line and of `L`.  So the one-forms with values in it are sums of real forms and of forms with values
in `L`.

## Main definitions

* `FurtherProofs.InstantonKnot.realForm`: the multiples of the imaginary unit.
* `FurtherProofs.InstantonKnot.lineForm`: the multiples of `j`.

## Main results

* `FurtherProofs.InstantonKnot.LineBundle.isParallel_realForm`,
  `FurtherProofs.InstantonKnot.LineBundle.isParallel_lineForm`: the two maps are parallel.
* `FurtherProofs.InstantonKnot.LineBundle.exists_sumJets`: forms of class `L²_1`.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (norm_sq_eq_integral)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The quaternion `r i` of a real number `r`. -/
private def timesI : ℝ →ₗ[ℝ] ℍ[ℝ] where
  toFun r := ofPair ⟨0, r⟩ 0
  map_add' r s := by ext <;> simp
  map_smul' c r := by ext <;> simp

/-- The coefficient of `i`. -/
private def partI : ℍ[ℝ] →ₗ[ℝ] ℝ where
  toFun p := p.imI
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem norm_map_forms {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {L : V →ₗ[ℝ] ℍ[ℝ]} (h : ∀ p, ‖L p‖ = ‖p‖) (h0 : ∀ p, (L p).re = 0)
    (a : PiLp 2 fun _ : Fin 4 => V) : ‖imaginaryPart (mapForm 4 L a)‖ = ‖a‖ := by
  rw [← toForm.norm_map, toForm_imaginaryPart fun i => h0 (a i), PiLp.norm_eq_of_L2,
    PiLp.norm_eq_of_L2]
  simp only [mapForm_apply, h]

private theorem norm_ofPair_sq (r : ℝ) (w : ℂ) : ‖ofPair ⟨0, r⟩ w‖ ^ 2 = ‖r‖ ^ 2 + ‖w‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Quaternion.inner_self, Quaternion.normSq_def',
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [sq, add_assoc]

private theorem timesI_add_timesJ (r : ℝ) (w : ℂ) : timesI r + timesJ w = ofPair ⟨0, r⟩ w := by
  ext <;> simp [timesI, timesJ]

/-- The multiples of the imaginary unit, as one-forms with imaginary values. -/
def realForm : (PiLp 2 fun _ : Fin 4 => ℝ) →ₗᵢ[ℝ] ImaginaryForm 4 where
  toLinearMap := imaginaryPart.toLinearMap ∘ₗ mapForm 4 timesI
  norm_map' := norm_map_forms (fun r => (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    ((norm_ofPair_sq r 0).trans (by simp))) fun _ => rfl

/-- The multiples of `j`, as one-forms with imaginary values. -/
def lineForm : (PiLp 2 fun _ : Fin 4 => ℂ) →ₗᵢ[ℝ] ImaginaryForm 4 where
  toLinearMap := imaginaryPart.toLinearMap ∘ₗ mapForm 4 timesJ
  norm_map' := norm_map_forms norm_ofPair_zero fun _ => rfl

theorem toForm_realForm (a : PiLp 2 fun _ : Fin 4 => ℝ) (i : Fin 4) :
    toForm (realForm a) i = (⟨0, a i, 0, 0⟩ : ℍ[ℝ]) :=
  congrArg (fun b : PiLp 2 fun _ : Fin 4 => ℍ[ℝ] => b i)
    (toForm_imaginaryPart (a := mapForm 4 timesI a) fun _ => rfl)

theorem toForm_lineForm (b : PiLp 2 fun _ : Fin 4 => ℂ) (i : Fin 4) :
    toForm (lineForm b) i = timesJ (b i) :=
  congrArg (fun a : PiLp 2 fun _ : Fin 4 => ℍ[ℝ] => a i)
    (toForm_imaginaryPart (a := mapForm 4 timesJ b) fun _ => rfl)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

private theorem norm_sq_eq_add {X V V' W : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {A : V →ₗ[ℝ] W} {A' : V' →ₗ[ℝ] W}
    (hn : ∀ v v', ‖A v + A' v'‖ ^ 2 = ‖v‖ ^ 2 + ‖v'‖ ^ 2) {f : Lp V 2 μ} {f' : Lp V' 2 μ}
    {g : Lp W 2 μ} (h : g =ᵐ[μ] fun x => A (f x) + A' (f' x)) : ‖g‖ ^ 2 = ‖f‖ ^ 2 + ‖f'‖ ^ 2 := by
  rw [norm_sq_eq_integral h, norm_sq_eq_integral (ae_eq_refl f),
    norm_sq_eq_integral (ae_eq_refl f')]
  simp only [hn]
  exact integral_add ((Lp.memLp f).integrable_norm_pow two_ne_zero)
    ((Lp.memLp f').integrable_norm_pow two_ne_zero)

/-- If the fibres of a bundle are orthogonal sums, so are the spaces of sections of class `L²_1`. -/
private theorem exists_jetEquiv_add [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
    [BorelSpace M] {n : ℕ} {T : MetricFrame I M n} {V V' W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
    [FiniteDimensional ℝ V'] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {F : MetricBundle T V} {F' : MetricBundle T V'} {G : MetricBundle T W} {A : V →ₗ[ℝ] W}
    {A' : V' →ₗ[ℝ] W} {B : W →ₗ[ℝ] V} {B' : W →ₗ[ℝ] V'} (hA : IsParallel F G A)
    (hA' : IsParallel F' G A') (hn : ∀ v v', ‖A v + A' v'‖ ^ 2 = ‖v‖ ^ 2 + ‖v'‖ ^ 2)
    (hB : IsParallel G F B) (hB' : IsParallel G F' B') (h : ∀ w, A (B w) + A' (B' w) = w) :
    ∃ e : WithLp 2 (F.jets × F'.jets) ≃ₗᵢ[ℝ] G.jets, ∀ J,
      e J = MetricBundle.mapJets hA J.fst + MetricBundle.mapJets hA' J.snd := by
  let f : WithLp 2 (F.jets × F'.jets) →L[ℝ] G.jets :=
    MetricBundle.mapJets hA ∘L WithLp.fstL 2 ℝ _ _ + MetricBundle.mapJets hA' ∘L WithLp.sndL 2 ℝ _ _
  have h1 (J : WithLp 2 (F.jets × F'.jets)) :
      ((f J).1.fst =ᵐ[T.volume] fun x => A (J.fst.1.fst x) + A' (J.snd.1.fst x)) ∧
        (f J).1.snd =ᵐ[T.volume] fun x =>
          mapForm n A (J.fst.1.snd x) + mapForm n A' (J.snd.1.snd x) := by
    constructor
    · filter_upwards [Lp.coeFn_add (MetricBundle.mapJets hA J.fst).1.fst
        (MetricBundle.mapJets hA' J.snd).1.fst, MetricBundle.coeFn_jetValue_mapJets hA J.fst,
        MetricBundle.coeFn_jetValue_mapJets hA' J.snd] with x h1 h2 h3
      exact h1.trans (congrArg₂ (· + ·) h2 h3)
    · filter_upwards [Lp.coeFn_add (MetricBundle.mapJets hA J.fst).1.snd
        (MetricBundle.mapJets hA' J.snd).1.snd, MetricBundle.coeFn_jetGradient_mapJets hA J.fst,
        MetricBundle.coeFn_jetGradient_mapJets hA' J.snd] with x h1 h2 h3
      exact h1.trans (congrArg₂ (· + ·) h2 h3)
  have h2 (J : WithLp 2 (F.jets × F'.jets)) : ‖f J‖ = ‖J‖ := by
    have h3 := norm_sq_eq_add hn (h1 J).1
    have h4 := norm_sq_eq_add (fun v v' => ?_) (h1 J).2
    · refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      have h5 := WithLp.prod_norm_sq_eq_of_L2 (f J).1
      have h6 := WithLp.prod_norm_sq_eq_of_L2 J.fst.1
      have h7 := WithLp.prod_norm_sq_eq_of_L2 J.snd.1
      have h8 := WithLp.prod_norm_sq_eq_of_L2 J
      simp only [Submodule.coe_norm] at h8 ⊢
      linarith
    · simp only [PiLp.norm_sq_eq_of_L2, PiLp.add_apply, mapForm_apply, hn, Finset.sum_add_distrib]
  have h3 : Function.Surjective f := fun K => by
    obtain ⟨h3, h4⟩ := h1 (WithLp.toLp 2 (MetricBundle.mapJets hB K, MetricBundle.mapJets hB' K))
    refine ⟨_, Subtype.ext (MetricBundle.jetSpace_ext (h3.trans ?_) (h4.trans ?_))⟩
    · filter_upwards [MetricBundle.coeFn_jetValue_mapJets hB K,
        MetricBundle.coeFn_jetValue_mapJets hB' K] with x h5 h6
      exact (congrArg₂ (fun v v' => A v + A' v') h5 h6).trans (h _)
    · filter_upwards [MetricBundle.coeFn_jetGradient_mapJets hB K,
        MetricBundle.coeFn_jetGradient_mapJets hB' K] with x h5 h6
      exact (congrArg₂ (fun v v' => mapForm n A v + mapForm n A' v') h5 h6).trans
        (PiLp.ext fun i => h _)
  exact ⟨LinearIsometryEquiv.ofSurjective ⟨f.toLinearMap, h2⟩ h3, fun J => rfl⟩

variable {T : MetricFrame I M 4} (L : LineBundle T)

namespace LineBundle

theorem isParallel_realForm : IsParallel (MetricBundle.trivial T ℝ).forms
    L.toQuaternionBundle.imaginaryForms realForm.toLinearMap := by
  have h : IsParallel (MetricBundle.trivial T ℝ) L.toQuaternionBundle.toMetricBundle timesI :=
    { turn := fun {k x} _ r => by
        show lineTurn (L.phase k x) (timesI r) = timesI r
        rw [lineTurn_apply]
        ext <;> simp [timesI]
      form := fun {k x} _ i r => by
        show (L.rate k i x • timesJ (Complex.I * partJ (timesI r)) : ℍ[ℝ]) = timesI 0
        ext <;> simp [timesI, timesJ, partJ] }
  exact QuaternionBundle.isParallel_imaginaryPart.comp h.forms

theorem isParallel_lineForm : IsParallel L.toMetricBundle.forms
    L.toQuaternionBundle.imaginaryForms lineForm.toLinearMap := by
  have h : IsParallel L.toMetricBundle L.toQuaternionBundle.toMetricBundle timesJ :=
    { turn := fun _ _ => rfl
      form := fun {k x} _ i w => (map_smul timesJ (L.rate k i x) (Complex.I * w)).symm }
  exact QuaternionBundle.isParallel_imaginaryPart.comp h.forms

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- **The forms of class `L²_1`** are the sums of real forms and of forms with values in `L`. -/
theorem exists_sumJets : ∃ e : WithLp 2 ((MetricBundle.trivial T ℝ).forms.jets ×
    L.toMetricBundle.forms.jets) ≃ₗᵢ[ℝ] L.toQuaternionBundle.imaginaryForms.jets, ∀ J,
      e J = MetricBundle.mapJets L.isParallel_realForm J.fst +
        MetricBundle.mapJets L.isParallel_lineForm J.snd := by
  have hI : IsParallel L.toQuaternionBundle.toMetricBundle (MetricBundle.trivial T ℝ) partI :=
    { turn := fun _ _ => rfl
      form := fun {k x} _ i p => by
        show (0 : ℝ) = (L.rate k i x • timesJ (Complex.I * partJ p) : ℍ[ℝ]).imI
        simp [timesJ] }
  have hJ : IsParallel L.toQuaternionBundle.toMetricBundle L.toMetricBundle partJ :=
    { turn := fun _ _ => rfl
      form := fun {k x} _ i p =>
        (map_smul partJ (L.rate k i x) (timesJ (Complex.I * partJ p))).symm }
  refine exists_jetEquiv_add L.isParallel_realForm L.isParallel_lineForm (fun a b => ?_)
    (hI.forms.comp QuaternionBundle.isParallel_toForm)
    (hJ.forms.comp QuaternionBundle.isParallel_toForm) fun v => ?_
  · rw [← toForm.norm_map, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, PiLp.add_apply]
    exact (congrArg (‖·‖ ^ 2) ((congrArg₂ (· + ·) (toForm_realForm a i)
      (toForm_lineForm b i)).trans (timesI_add_timesJ _ _))).trans (norm_ofPair_sq _ _)
  · refine toForm.injective (PiLp.ext fun i => ?_)
    rw [map_add, PiLp.add_apply]
    exact (congrArg₂ (· + ·) (toForm_realForm _ i) (toForm_lineForm _ i)).trans
      ((timesI_add_timesJ _ _).trans (QuaternionAlgebra.ext (re_toForm v i).symm rfl rfl rfl))

end LineBundle

end FurtherProofs.InstantonKnot
