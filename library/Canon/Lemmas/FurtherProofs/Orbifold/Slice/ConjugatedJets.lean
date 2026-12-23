/-
Conjugation of one-forms of class `L²_1` over an orbifold by weak gauge transformations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.Conjugation
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.SliceZero
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.RoughTransform

/-!
# Conjugation by weak gauge transformations

Let a weak gauge transformation `u` carry the connection `A` to the connection `B`, and let both be
bounded.  Then `a ↦ u a u⁻¹` acts on one-forms of class `L²_1`.  It carries the deformation operator
of `B` to that of `A`.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsWeakGauge.exists_jet_twistForm`: the conjugates.
* `FurtherProofs.Orbifold.QuaternionBundle.IsWeakGauge.toForm_deformationOperator`: **the
  deformation operators.**
-/

open scoped Quaternion ENNReal Topology
open Filter Manifold MeasureTheory
open FurtherProofs.InstantonKnot (ImaginaryForm convergesInMean_piLp convergesInMean_top_bilin
  imaginaryPart re_toForm toForm toForm_conjugate toForm_imaginaryPart valueSymbol
  valueSymbol_quaternion)
open FurtherProofs.PropertyP (FormSpace bracketWith deformationSymbol_mapForm formBracket
  formBracket_eq_sum mapForm re_mul_comm twistForm)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]

/-- Limits of sections of class `L²_1` are so. -/
private theorem exists_jet_of_tendsto {n : ℕ} {T : MetricFrame I M n} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {G : MetricBundle T V}
    {K : ℕ → G.jets} {f : M → V} {a : M → PiLp 2 fun _ : Fin n => V}
    (h1 : ConvergesInMean 2 T.volume (fun m => G.jetValue (K m)) f)
    (h2 : ConvergesInMean 2 T.volume (fun m => G.jetGradient (K m)) a) :
    ∃ J : G.jets, G.jetValue J =ᵐ[T.volume] f ∧ G.jetGradient J =ᵐ[T.volume] a := by
  have hlim : Tendsto (fun m => (K m).1) atTop
      (𝓝 (WithLp.toLp 2 (h1.2.1.toLp f, h2.2.1.toLp a) : MetricBundle.JetSpace T V)) := by
    refine MetricBundle.tendsto_jetSpace ?_ ?_
    · refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2 (h1.2.2.congr fun k => eLpNorm_congr_ae ?_)
      exact (ae_eq_refl _).sub h1.2.1.coeFn_toLp.symm
    · refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2 (h2.2.2.congr fun k => eLpNorm_congr_ae ?_)
      exact (ae_eq_refl _).sub h2.2.1.coeFn_toLp.symm
  exact ⟨⟨_, (G.compactJets.isClosed_topologicalClosure).mem_of_tendsto hlim
    (Eventually.of_forall fun k => (K k).2)⟩, h1.2.1.coeFn_toLp, h2.2.1.coeFn_toLp⟩

namespace QuaternionBundle

variable {T : MetricFrame I M 4} {F : QuaternionBundle T} {A B a b : M → FormSpace} {u : M → ℍ[ℝ]}
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

/-- Conjugates of bounded forms. -/
private theorem isLocalJet_twistForm (hu : F.IsWeakGauge A B u) (hA : ∀ x i, (A x i).re = 0)
    (hB : ∀ x i, (B x i).re = 0) {g : M → PiLp 2 fun _ : Fin 4 => FormSpace}
    (ha : F.forms.IsLocalJet a g) {R : ℝ} (hR : ∀ x, ‖a x‖ ≤ R) :
    F.forms.IsLocalJet (fun x => twistForm u x (a x)) fun x => WithLp.toLp 2 fun k =>
      twistForm u x (g x k + mapForm (bracketWith (B x k)) (a x)) -
        mapForm (bracketWith (A x k)) (twistForm u x (a x)) := by
  have hs := hu.symm hA hB
  have h0 (x : M) : (u x)⁻¹ = star (u x) := inv_eq_of_mul_eq_one_right <| by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hu.norm_eq_one, mul_one,
      Quaternion.coe_one]
  have h1 := ha.pairing F.isParallelPairing_mul.flip.forms.flip hs.isLocalJet (C := max R 1)
    (fun x => (hR x).trans (le_max_left _ _))
    fun x => (hs.norm_eq_one x).le.trans (le_max_right _ _)
  refine (hu.isLocalJet.pairing F.isParallelPairing_mul.forms h1 (C := max R 1)
    (fun x => (hu.norm_eq_one x).le.trans (le_max_right _ _)) fun x => ?_).congr
      (ae_of_all _ fun x => PiLp.ext fun i => ?_)
      (ae_of_all _ fun x => PiLp.ext fun k => PiLp.ext fun i => ?_)
  · refine le_trans (le_of_eq ?_) ((hR x).trans (le_max_left _ _))
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    show ‖a x i * star (u x)‖ ^ 2 = _
    rw [norm_mul, hs.norm_eq_one, mul_one]
  · show u x * (a x i * star (u x)) = u x * a x i * (u x)⁻¹
    rw [h0, mul_assoc]
  · show (u x * B x k - A x k * u x) * (a x i * star (u x)) +
      u x * (g x k i * star (u x) + a x i * (star (u x) * A x k - B x k * star (u x))) =
        u x * (g x k i + (B x k * a x i - a x i * B x k)) * (u x)⁻¹ -
          (A x k * (u x * a x i * (u x)⁻¹) - u x * a x i * (u x)⁻¹ * A x k)
    rw [h0]
    noncomm_ring

/-- The conjugate of a form of class `L²_1` and its covariant derivative. -/
private theorem exists_jet (hu : F.IsWeakGauge A B u) (hA : ∀ x i, (A x i).re = 0)
    (hB : ∀ x i, (B x i).re = 0) (hA' : MemLp A ∞ T.volume) (hB' : MemLp B ∞ T.volume)
    (K : F.imaginaryForms.jets) : ∃ K' : F.imaginaryForms.jets,
      (∀ᵐ x ∂T.volume, toForm (F.imaginaryForms.jetValue K' x) =
        twistForm u x (toForm (F.imaginaryForms.jetValue K x))) ∧
      ∀ᵐ x ∂T.volume, ∀ k, toForm (F.imaginaryForms.jetGradient K' x k) =
        twistForm u x (toForm (F.imaginaryForms.jetGradient K x k) +
          mapForm (bracketWith (B x k)) (toForm (F.imaginaryForms.jetValue K x))) -
            mapForm (bracketWith (A x k)) (twistForm u x
              (toForm (F.imaginaryForms.jetValue K x))) := by
  obtain ⟨w, hw, hc, h1, h2⟩ := F.imaginaryForms.exists_seq_convergesInMean K
  have hu' : MemLp u ∞ T.volume :=
    memLp_top_of_bound hu.aestronglyMeasurable 1 (ae_of_all _ fun x => (hu.norm_eq_one x).le)
  have hi : MemLp (fun x => (u x)⁻¹) ∞ T.volume :=
    memLp_top_of_bound hu.aestronglyMeasurable.inv₀ 1 (ae_of_all _ fun x => by
      rw [norm_inv, hu.norm_eq_one, inv_one])
  -- conjugates and brackets of convergent sequences
  have h3 {f : ℕ → M → FormSpace} {f₀ : M → FormSpace} (hf : ConvergesInMean 2 T.volume f f₀) :
      ConvergesInMean 2 T.volume (fun n x => twistForm u x (f n x))
        fun x => twistForm u x (f₀ x) :=
    convergesInMean_piLp fun i => convergesInMean_top_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip hi
      (convergesInMean_top_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hu'
        (hf.clm (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i)))
  have h4 {C : M → FormSpace} (hC : MemLp C ∞ T.volume) (k : Fin 4) {f : ℕ → M → FormSpace}
      {f₀ : M → FormSpace} (hf : ConvergesInMean 2 T.volume f f₀) :
      ConvergesInMean 2 T.volume (fun n x => mapForm (bracketWith (C x k)) (f n x))
        fun x => mapForm (bracketWith (C x k)) (f₀ x) :=
    convergesInMean_piLp fun i => convergesInMean_top_bilin
      (ContinuousLinearMap.mul ℝ ℍ[ℝ] - (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip)
        (memLp_piLp_iff.1 hC k) (hf.clm (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i))
  -- the conjugates of smooth forms with compact support
  have h5 (n : ℕ) : ∃ J : F.imaginaryForms.jets,
      F.imaginaryForms.jetValue J =ᵐ[T.volume] (fun x =>
        imaginaryPart (twistForm u x (toForm (w n x)))) ∧
      F.imaginaryForms.jetGradient J =ᵐ[T.volume] fun x => WithLp.toLp 2 fun k =>
        imaginaryPart (twistForm u x (toForm (F.imaginaryForms.gradient (w n) x k) +
          mapForm (bracketWith (B x k)) (toForm (w n x))) -
            mapForm (bracketWith (A x k)) (twistForm u x (toForm (w n x)))) := by
    obtain ⟨θ, hθ, hθc, hθ1⟩ := T.exists_testCutoff (hc n)
    obtain ⟨R, hR⟩ := (hc n).norm.exists_bound_of_continuous (hw n).continuous_norm
    have h6 := isLocalJet_twistForm hu hA hB (IsParallel.isLocalJet
      (L := (toForm (n := 4)).toContinuousLinearMap) isParallel_toForm (hw n).isLocalJet)
        fun x => (toForm.norm_map (w n x)).trans_le ((norm_norm _).symm.trans_le (hR x))
    obtain ⟨J, hJ, hJ'⟩ := (IsParallel.isLocalJet (L := imaginaryPart (n := 4))
      isParallel_imaginaryPart h6).exists_jet_smul hθ hθc
    refine ⟨J, hJ.trans (ae_of_all _ fun x => ?_),
      hJ'.trans (ae_of_all _ fun x => PiLp.ext fun k => ?_)⟩
    · by_cases hx : x ∈ tsupport (w n)
      · exact (congrArg (· • _) (hθ1 x hx).1).trans (one_smul _ _)
      · simp [image_eq_zero_of_notMem_tsupport hx]
    · rw [PiLp.add_apply, T.tensorDeriv_apply, PiLp.smul_apply, PiLp.toLp_apply]
      by_cases hx : x ∈ tsupport (w n)
      · rw [(hθ1 x hx).1, (hθ1 x hx).2 k, zero_smul, add_zero, one_smul]
        rfl
      · simp [MetricBundle.gradient_eq_zero_of_notMem_tsupport hx,
          MetricBundle.deriv_eq_zero_of_notMem_tsupport k hx, image_eq_zero_of_notMem_tsupport hx]
  choose J hJ hJ' using h5
  have h6 := h1.clm (toForm (n := 4)).toContinuousLinearMap
  have h7 (k : Fin 4) : ConvergesInMean 2 T.volume (fun n x => imaginaryPart (n := 4)
      (twistForm u x (toForm (F.imaginaryForms.gradient (w n) x k) +
        mapForm (bracketWith (B x k)) (toForm (w n x))) -
          mapForm (bracketWith (A x k)) (twistForm u x (toForm (w n x))))) fun x => imaginaryPart
      (twistForm u x (toForm (F.imaginaryForms.jetGradient K x k) +
        mapForm (bracketWith (B x k)) (toForm (F.imaginaryForms.jetValue K x))) -
          mapForm (bracketWith (A x k)) (twistForm u x
            (toForm (F.imaginaryForms.jetValue K x)))) :=
    (((h3 ((h2.clm ((toForm (n := 4)).toContinuousLinearMap ∘L
      PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ImaginaryForm 4) k)).add (h4 hB' k h6))).add
        ((h4 hA' k (h3 h6)).clm (-ContinuousLinearMap.id ℝ FormSpace))).clm
          (imaginaryPart (n := 4))).congr
      (fun n => ae_of_all _ fun x => congrArg imaginaryPart (sub_eq_add_neg _ _).symm)
      (ae_of_all _ fun x => congrArg imaginaryPart (sub_eq_add_neg _ _).symm)
  obtain ⟨K', hK, hK'⟩ := exists_jet_of_tendsto (K := J)
    (((h3 h6).clm (imaginaryPart (n := 4))).congr (fun n => (hJ n).symm) .rfl)
    ((convergesInMean_piLp (a := fun n x => WithLp.toLp 2 fun k => _)
      (b := fun x => WithLp.toLp 2 fun k => _) h7).congr (fun n => (hJ' n).symm) .rfl)
  refine ⟨K', hK.mono fun x hx => (congrArg toForm hx).trans (toForm_conjugate u x _), ?_⟩
  filter_upwards [hK'] with x hx k
  rw [hx]
  refine toForm_imaginaryPart fun i => ?_
  have h0 : u x ≠ 0 := norm_ne_zero_iff.1 (hu.norm_eq_one x ▸ one_ne_zero)
  show (u x * (toForm (F.imaginaryForms.jetGradient K x k) i + (B x k * _ - _ * B x k)) *
    (u x)⁻¹ - (A x k * _ - _ * A x k)).re = 0
  rw [Quaternion.re_sub, Quaternion.re_sub, re_mul_comm (A x k), sub_self, sub_zero, re_mul_comm,
    ← mul_assoc, inv_mul_cancel₀ h0, one_mul, Quaternion.re_add, re_toForm, Quaternion.re_sub,
    re_mul_comm (B x k), sub_self, add_zero]

/-- **Conjugation acts on one-forms of class `L²_1`.** -/
theorem IsWeakGauge.exists_jet_twistForm (hu : F.IsWeakGauge A B u) (hA : ∀ x i, (A x i).re = 0)
    (hB : ∀ x i, (B x i).re = 0) (hA' : MemLp A ∞ T.volume) (hB' : MemLp B ∞ T.volume)
    (K : F.imaginaryForms.jets) : ∃ K' : F.imaginaryForms.jets, ∀ᵐ x ∂T.volume,
      toForm (F.imaginaryForms.jetValue K' x) =
        twistForm u x (toForm (F.imaginaryForms.jetValue K x)) :=
  (exists_jet hu hA hB hA' hB' K).imp fun _ h => h.1

/-- **Conjugation carries the deformation operators to each other.**  The connections are sums of
smooth ones and bounded forms. -/
theorem IsWeakGauge.toForm_deformationOperator (hu : F.IsWeakGauge (A + a) (B + b) u)
    (hA : F.IsConnection A) (hA' : ∃ C, ∀ x, ‖A x‖ ≤ C) (hB : F.IsConnection B)
    (hB' : ∃ C, ∀ x, ‖B x‖ ≤ C) (ha : ∀ x i, (a x i).re = 0) (ha' : MemLp a ∞ T.volume)
    (hb : ∀ x i, (b x i).re = 0) (hb' : MemLp b ∞ T.volume) {K K' : F.imaginaryForms.jets}
    (h : ∀ᵐ x ∂T.volume, toForm (F.imaginaryForms.jetValue K' x) =
      twistForm u x (toForm (F.imaginaryForms.jetValue K x))) : ∀ᵐ x ∂T.volume,
    toForm (F.deformationOperator hA hA' K' x) +
        formBracket (a x) (toForm (F.imaginaryForms.jetValue K' x)) =
      twistForm u x (toForm (F.deformationOperator hB hB' K x) +
        formBracket (b x) (toForm (F.imaginaryForms.jetValue K x))) := by
  have hm {C : M → FormSpace} (hC : F.IsConnection C) (hC' : ∃ c, ∀ x, ‖C x‖ ≤ c) :
      MemLp C ∞ T.volume :=
    hC'.elim fun c hc => memLp_top_of_bound hC.1.stronglyMeasurable.aestronglyMeasurable c
      (ae_of_all _ hc)
  obtain ⟨K₀, h1, h2⟩ := exists_jet hu (fun x i => by simp [hA.2 x i, ha x i])
    (fun x i => by simp [hB.2 x i, hb x i]) ((hm hA hA').add ha') ((hm hB hB').add hb') K
  obtain rfl : K₀ = K' := F.imaginaryForms.injective_jetValue <| Lp.ext <| by
    filter_upwards [h, h1] with x hx hx'
    exact toForm.injective (hx'.trans hx.symm)
  filter_upwards [h1, h2, toForm_deformationOperator_apply hA hA' K₀,
    toForm_deformationOperator_apply hB hB' K] with x h3 h4 h5 h6
  have h7 (k : Fin 4) (v : FormSpace) : valueSymbol ℍ[ℝ] k (twistForm u x v) =
      twistForm u x (valueSymbol ℍ[ℝ] k v) := by
    rw [valueSymbol_quaternion]
    exact deformationSymbol_mapForm _ k _
  have h8 (C v : FormSpace) : formBracket C v =
      ∑ k, valueSymbol ℍ[ℝ] k (mapForm (bracketWith (C k)) v) := by
    rw [formBracket_eq_sum]
    simp only [valueSymbol_quaternion]
  rw [h5, h6, h3, add_assoc, add_assoc, ← add_apply, ← add_apply, ← map_add, ← map_add, h8, h8]
  simp only [h4, map_sub, map_add, h7, map_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  exact sub_add_cancel _ _

end QuaternionBundle

end FurtherProofs.Orbifold
