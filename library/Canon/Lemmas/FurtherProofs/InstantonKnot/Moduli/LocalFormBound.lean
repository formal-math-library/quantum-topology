/-
Forms on connections are bounded along solutions which converge.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.LocalTransforms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.MovedDualBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.EventualTangent
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.ConnectionContinuity

/-!
# Forms along solutions which converge

Solutions of the perturbed equation of anti-self-duality converge to a solution, uniformly on
compact sets and modulo gauge transformations.  Solutions of the linearised equations at them are
bounded in `L²` on compact sets.  Then the values of a basic form on the connections are bounded.

## Main result

* `FurtherProofs.InstantonKnot.Perturbation.IsSliceBound.exists_eventually_enorm_le`: the bound.
-/

open scoped Manifold ContDiff Topology Quaternion ENNReal NNReal
open Set Manifold MeasureTheory Module Filter
open FurtherProofs.PropertyP (FormSpace IsExhaustion)

noncomputable section

namespace FurtherProofs.InstantonKnot.Perturbation

open QuaternionBundle (conjForm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {P : Perturbation F}

/-- **The derivative of a perturbation at a gauge transform**, for forms in `L²`. -/
theorem deriv_gaugeTransform_of_ne_top {A a : M → FormSpace} {u : M → ℍ[ℝ]} (hA : F.IsConnection A)
    (ha : F.IsConnection a) (hu : u ∈ F.gaugeGroup) (h2 : eLpNorm a 2 T.volume ≠ ⊤) :
    P.deriv (F.gaugeTransform u A) (conjForm u a) = conjForm u (P.deriv A a) := by
  have h1 : F.values.IsSmooth (conjForm u (P.deriv A a)) := by
    have h2 := (F.isParallelPairing_mul.tensor T.values).isSmooth
      ((F.isParallelPairing_mul.flip.tensor T.values).isSmooth (P.isSmooth_deriv hA ha)
        (QuaternionBundle.inv_mem_gaugeGroup hu).1) hu.1
    exact (congrArg F.values.IsSmooth (funext fun x => PiLp.ext fun i => rfl)).mp h2
  have h3 := P.isSmooth_deriv (hA.gaugeTransform hu) (ha.conjForm hu)
  refine (eqOn_univ _ _).1 (MetricBundle.eqOn_of_ae_eq isOpen_univ (fun x _ => h3.isSmoothAt x)
    (fun x _ => h1.isSmoothAt x) ?_)
  filter_upwards [ae_majorant_ne_top (P := P) ha.1 h2] with x hx _
  exact deriv_gaugeTransform hA ha hu hx

variable [SigmaCompactSpace M] {B : M → FormSpace} {K : ℝ≥0} {ι : Type*} {l : Ultrafilter ι}
  {A : ι → M → FormSpace} {k : ℕ} {b : ι → Fin k → M → FormSpace}

/-- **Forms are bounded along solutions which converge**, on solutions of the linearised equations
which are bounded on compact sets. -/
theorem IsSliceBound.exists_eventually_enorm_le (h : P.IsSliceBound B K) (hE : finrank ℝ E = 4)
    {χ : ℕ → M → ℝ} (hχ : T.IsSlowCutoff χ) {τ : M → ℝ} (hτ : IsExhaustion T.frame τ)
    (hB : F.IsSolution P.toFun B) {ρ : ι → ℝ} (hρ : Tendsto ρ l atTop)
    (hA : ∀ i, F.IsConnection (A i))
    (hA0 : ∀ K, IsCompact K → ∀ᶠ i in l, ∀ x ∈ K, P.equation (A i) x = 0)
    (hAB : ∀ K, IsCompact K → ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, ∃ g ∈ F.gaugeGroup, ∀ x ∈ K,
      ‖F.gaugeTransform g (A i) x - B x‖ ≤ δ)
    (hb : ∀ i j, F.IsConnection (b i j)) (hb2 : ∀ i j, eLpNorm (b i j) 2 T.volume ≠ ⊤)
    (hbK : ∀ K, IsCompact K → ∃ C : ℝ≥0, ∀ᶠ i in l, ∀ j,
      eLpNorm (b i j) 2 (T.volume.restrict K) ≤ C)
    (hb0 : ∀ K, IsCompact K → ∀ᶠ i in l, ∀ j, ∀ x ∈ K,
      F.deformation (A i) (b i j) x + P.deriv (A i) (b i j) x = 0)
    {𝒟 : Set (M → FormSpace)} {Ω : SectionForm M FormSpace k} {Ω' : SectionForm M FormSpace (k + 1)}
    (hΩ : F.forms.IsExtDeriv 𝒟 Ω Ω') (hΩ' : F.IsBasic 𝒟 Ω) (h𝒟 : F.IsNeighbourhood 𝒟 B) :
    ∃ C : ℝ≥0, ∀ᶠ i in l, ‖Ω (A i) (b i)‖ₑ ≤ C := by
  obtain ⟨u, hu, hlim⟩ := h.exists_isSmoothLimit_of_norm_sub_le hE hχ hτ hB hρ hA hA0 hAB
  have hC (i : ι) := (hA i).gaugeTransform (hu i)
  have hc (i : ι) (j : Fin k) := (hb i j).conjForm (hu i)
  have hn (i : ι) (j : Fin k) (x : M) : ‖conjForm (u i) (b i j) x‖ = ‖b i j x‖ := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    simp [conjForm, (hu i).2 x]
  -- the connections and the variations have bounded derivatives
  have h1 (m : ℕ) (K : Set M) (hK : IsCompact K) : ∃ C : ℝ≥0, ∀ᶠ i in l, ∀ x ∈ K,
      F.forms.orderSize m (F.gaugeTransform (u i) (A i)) x ≤ C := by
    obtain ⟨C, hC'⟩ := hB.1.1.exists_orderSize_le_of_isCompact hK m
    refine ⟨1 + C, (hlim K hK m 1 one_pos).mono fun i hi x hx => ?_⟩
    have h2 := MetricBundle.orderSize_add_le m ((hC i).sub hB.1).1 hB.1.1 x
    simp only [Pi.sub_apply, sub_add_cancel] at h2
    rw [ENNReal.coe_add, ENNReal.coe_one]
    exact h2.trans (add_le_add (hi x hx) (hC' x hx))
  have h2 (j : Fin k) (m : ℕ) (K : Set M) (hK : IsCompact K) : ∃ C : ℝ≥0, ∀ᶠ i in l, ∀ x ∈ K,
      F.forms.orderSize m (conjForm (u i) (b i j)) x ≤ C := by
    refine exists_eventually_orderSize_tangent_le (P := P) hC h1 (fun i => hc i j)
      (fun K hK => (hbK K hK).imp fun C hC => hC.mono fun i hi =>
        (eLpNorm_congr_norm_ae (ae_of_all _ (hn i j))).trans_le (hi j))
      (fun K hK => (hb0 K hK).mono fun i hi x hx => ?_) m hK
    have h3 := hi j x hx
    rw [deriv_gaugeTransform_of_ne_top (hA i) (hb i j) (hu i) (hb2 i j),
      QuaternionBundle.deformation_gaugeTransform ((hu i).1.isSmoothAt x)
        (QuaternionBundle.ne_zero_of_mem_gaugeGroup (hu i) x) ((hb i j).1.isDiffAt x)]
    refine PiLp.ext fun m => ?_
    show (u i x)⁻¹ * F.deformation (A i) (b i j) x m * u i x +
      (u i x)⁻¹ * P.deriv (A i) (b i j) x m * u i x = 0
    rw [← add_mul, ← mul_add, show F.deformation (A i) (b i j) x m + P.deriv (A i) (b i j) x m = 0
      from congrArg (fun v : FormSpace => v m) h3, mul_zero, zero_mul]
  choose c hc' hclim using fun j => MetricBundle.exists_isSmoothLimit (l := l)
    (fun i => (hc i j).1) (h2 j)
  have hc0 (j : Fin k) : F.IsConnection (c j) := ⟨hc' j, fun x m => by
    have h3 : Tendsto (fun i => conjForm (u i) (b i j) x) l (𝓝 (c j x)) :=
      EMetric.tendsto_nhds.2 fun ε hε => by
        obtain ⟨ε', h0, hε'⟩ := exists_between hε
        filter_upwards [hclim j {x} isCompact_singleton 0 ε' h0] with i hi
        have h4 := hi x rfl
        rw [MetricBundle.orderSize_zero] at h4
        exact (edist_eq_enorm_sub _ _).trans_le h4 |>.trans_lt hε'
    have h4 : Continuous fun v : FormSpace => (v m).re :=
      Quaternion.continuous_re.comp (by fun_prop)
    exact tendsto_nhds_unique ((h4.tendsto _).comp h3)
      (tendsto_const_nhds.congr fun i => ((hc i j).2 x m).symm)⟩
  have h3 := QuaternionBundle.tendsto_of_isSmoothLimit hΩ hC hB.1 hc hc0 hlim hclim h𝒟
  -- the values do not change under gauge transformations
  obtain ⟨K, hK, m, δ, hδ, h𝒟⟩ := h𝒟
  refine ⟨‖Ω B c‖₊ + 1, ?_⟩
  filter_upwards [hlim K hK m δ hδ, h3.nnnorm.eventually_le_const (lt_add_one _)] with i h4 h5
  have h6 := hΩ'.apply_gaugeTransform (h𝒟 _ (hC i) h4) (hC i)
    (QuaternionBundle.inv_mem_gaugeGroup (hu i)) (hc i)
  have h0 := QuaternionBundle.ne_zero_of_mem_gaugeGroup (hu i)
  have h7 : F.gaugeTransform (fun x => (u i x)⁻¹) (F.gaugeTransform (u i) (A i)) = A i := by
    rw [← QuaternionBundle.gaugeTransform_mul (hu i) (QuaternionBundle.inv_mem_gaugeGroup (hu i)),
      show (u i * fun x => (u i x)⁻¹) = 1 from funext fun x => mul_inv_cancel₀ (h0 x),
      QuaternionBundle.gaugeTransform_one]
  have h8 (j : Fin k) : conjForm (fun x => (u i x)⁻¹) (conjForm (u i) (b i j)) = b i j :=
    funext fun x => PiLp.ext fun m => by
      show (u i x)⁻¹⁻¹ * ((u i x)⁻¹ * b i j x m * u i x) * (u i x)⁻¹ = b i j x m
      simp [mul_assoc, h0 x]
  simp only [h7, h8] at h6
  rw [h6]
  exact ENNReal.coe_le_coe.2 h5

end FurtherProofs.InstantonKnot.Perturbation
