/-
Perturbations of the equation of anti-self-duality as smooth maps of sections of class `L²_2`,
over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.Represents
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.SmoothExtension
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.PerturbationMap
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.Symbol
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.PerturbationSum
import Canon.Lemmas.FurtherProofs.Orbifold.SecondOrder.JetSize
import Canon.Lemmas.FurtherProofs.Orbifold.SecondOrder.TestJets
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.JetMap
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.SmoothFamily

/-!
# Smooth perturbations on forms of class `L²_2` over orbifolds

The curvature is a polynomial in the connection, so its part of the equation of anti-self-duality is
smooth on every Sobolev space.  A perturbation is a smooth function of smooth connections only, and
the bounds of its second derivatives make it of class `C²` on forms of class `L²_1`.  Derivatives of
all orders are bounded in `L²_1` if the averages of the form are bounded, as they are for forms of
class `L²_2`.

## Main definitions

* `Perturbation.IsSmoothTerm`: perturbations which are smooth maps from the forms of class `L²_2` to
  sections of class `L²_1`.
* `Perturbation.HasSmoothBounds`: perturbations with bounded derivatives of all orders.
* `Perturbation.variation`: the change of the perturbation at a form.

## Main results

* `Perturbation.HasSmoothBounds.isSmoothTerm`: perturbations with bounded derivatives are smooth.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (ImaginaryForm Represents exists_contDiff_extension_of_denseRange imaginaryPart
  norm_le_norm_fst_add_norm_snd toForm toForm_imaginaryPart)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T}

namespace Perturbation

open MetricBundle (JetSpace SecondJetSpace)

/-- **Smooth perturbations**: near each connection with bounded first derivatives the perturbation
is a smooth map from the forms of class `L²_2` to sections of class `L²_1`. -/
structure IsSmoothTerm (P : Perturbation F) : Prop where
  exists_contDiff {A : M → FormSpace} (hA : F.IsConnection A) {k C : ℝ≥0}
    (hk : ∀ x, F.forms.orderSize 1 A x ≤ k) (hC : F.imaginaryForms.IsEmbedded C) :
    ∃ Ψ : F.imaginaryForms.secondJets → F.imaginaryValues.jets, ContDiff ℝ ∞ Ψ ∧
      ∀ J, F.imaginaryValues.jetValue (Ψ J) = P.jetMap hA hC (F.imaginaryForms.toJet J)

/-- **Sums of smooth perturbations** are smooth. -/
theorem IsSmoothTerm.add [I.Boundaryless] {P Q : Perturbation F} (hP : P.IsSmoothTerm)
    (hQ : Q.IsSmoothTerm) : (P + Q).IsSmoothTerm := ⟨fun {A} hA {k C} hk hC => by
  obtain ⟨Φ, hΦ, h1⟩ := hP.exists_contDiff hA hk hC
  obtain ⟨Ψ, hΨ, h2⟩ := hQ.exists_contDiff hA hk hC
  refine ⟨fun J => Φ J + Ψ J, hΦ.add hΨ, fun J => ?_⟩
  have hc (R : Perturbation F) : Continuous (R.jetMap hA hC) :=
    continuous_iff_continuousAt.2 fun J => (hasFDerivAt_jetMap hA hC J).continuousAt
  rw [map_add, h1, h2]
  refine F.imaginaryForms.denseRange_smoothJet.induction_on (F.imaginaryForms.toJet J)
    (isClosed_eq ((hc P).add (hc Q)) (hc (P + Q))) fun w => ?_
  have hw := MetricBundle.isJet_smoothJet w
  refine Represents.eq (g := fun x => P.toFun (A + fun y => toForm (w.1 y)) x - P.toFun A x +
    (Q.toFun (A + fun y => toForm (w.1 y)) x - Q.toFun A x))
      (Represents.add (toForm_jetMap hA hC hw) (toForm_jetMap hA hC hw)) ?_
  exact (toForm_jetMap (P := P + Q) hA hC hw).mono fun x hx => hx.trans (add_sub_add_comm _ _ _ _)⟩

/-- The perturbation is a smooth function of the connection.  Its derivatives of all orders are
bounded by the averages of the direction. -/
structure HasSmoothBounds (P : Perturbation F) : Prop where
  isSmoothFamily {d : ℕ} {A : (Fin d → ℝ) → M → FormSpace} : F.forms.IsSmoothFamily univ A →
    (∀ c, F.IsConnection (A c)) → F.values.IsSmoothFamily univ fun c => P.toFun (A c)
  exists_isCompact {K : Set M} : IsCompact K → ∃ L : Set M, IsCompact L ∧
    ∀ f : M → ℝ≥0∞, (∀ x ∉ K, f x = 0) → ∀ x ∉ L, P.majorant.toFun f x = 0
  exists_iteratedDeriv_le (m : ℕ) : ∃ C : ℝ≥0, ∀ (A a : M → FormSpace) (x : M),
    F.IsConnection A → F.IsConnection a →
      ‖iteratedDeriv (m + 1) (fun s : ℝ => P.toFun (A + s • a) x) 0‖ₑ ≤
        C * P.majorant.toFun (fun y => ‖a y‖ₑ) x ^ (m + 1)
  exists_gradient_iteratedDeriv_le (m : ℕ) : ∃ C : ℝ≥0, ∀ (A a : M → FormSpace) (x : M),
    F.IsConnection A → F.IsConnection a → ‖F.values.gradient (fun y =>
        iteratedDeriv (m + 1) (fun s : ℝ => P.toFun (A + s • a) y) 0) x‖ₑ ≤
      C * P.majorant.toFun (fun y => ‖a y‖ₑ) x ^ m * (P.majorant.toFun (F.forms.orderSize 1 a) x +
        P.majorant.toFun (F.forms.orderSize 1 A) x * P.majorant.toFun (fun y => ‖a y‖ₑ) x)
  exists_majorant_le : ∃ C : ℝ≥0, ∀ (a : M → FormSpace) (x : M), F.IsConnection a →
    P.majorant.toFun (fun y => ‖a y‖ₑ) x ≤ C * eLpNorm (F.forms.orderSize 2 a) 2 T.volume

/-- The perturbation zero has bounded derivatives. -/
theorem hasSmoothBounds_zero : (0 : Perturbation F).HasSmoothBounds := by
  refine ⟨fun _ _ => MetricBundle.isSmooth_zero.isSmoothFamily,
    fun _ => ⟨∅, isCompact_empty, fun _ _ _ _ => rfl⟩, fun m => ⟨0, fun A a x _ _ => by simp⟩,
    fun m => ⟨0, fun A a x _ _ => ?_⟩, ⟨0, fun _ _ _ => zero_le⟩⟩
  have h0 : F.values.gradient (fun _ => (0 : FormSpace)) x = 0 :=
    F.values.gradient_eq_zero_of_notMem_tsupport (by simp [tsupport])
  simp [h0]

/-- The variation of the perturbation at the connection `A` as a section. -/
def variation (P : Perturbation F) (A : M → FormSpace) (w : M → ImaginaryForm 4) (x : M) :
    ImaginaryForm 4 :=
  imaginaryPart (P.toFun (A + fun y => toForm (w y)) x - P.toFun A x)

variable {P : Perturbation F} {A : M → FormSpace} {w v : M → ImaginaryForm 4} {K : Set M}

theorem variation_eq (hA : F.IsConnection A) (hw : F.imaginaryForms.IsSmooth w) (x : M) :
    toForm (P.variation A w x) = P.toFun (A + fun y => toForm (w y)) x - P.toFun A x := by
  refine toForm_imaginaryPart fun i => ?_
  rw [PiLp.sub_apply, Quaternion.re_sub,
    P.re_eq_zero x i (hA.add (QuaternionBundle.isConnection_toForm hw)), P.re_eq_zero x i hA,
    sub_zero]

/-- The variation vanishes where the averages of the form do. -/
theorem variation_eq_zero (hA : F.IsConnection A)
    (hw : F.imaginaryForms.IsSmooth w) {x : M} (hx : P.majorant.toFun (fun y => ‖w y‖ₑ) x = 0) :
    P.variation A w x = 0 := by
  have h := enorm_toFun_add_sub_le (P := P) hA (QuaternionBundle.isConnection_toForm hw) x
  have h1 : P.toFun (A + fun y => toForm (w y)) x - P.toFun A x = 0 :=
    enorm_eq_zero.1 (nonpos_iff_eq_zero.1 (h.trans_eq hx))
  rw [variation, h1, map_zero]

namespace HasSmoothBounds

variable (hP : P.HasSmoothBounds)
include hP

section Variation

variable (hA : F.IsConnection A)
include hA

/-- The variations of a smooth family of forms are a smooth family. -/
theorem isSmoothFamily_variation {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [FiniteDimensional ℝ Q] {w : Q → M → ImaginaryForm 4}
    (hw : F.imaginaryForms.IsSmoothFamily univ w) :
    F.imaginaryValues.IsSmoothFamily univ fun c => P.variation A (w c) := by
  let e : Q ≃L[ℝ] (Fin (Module.finrank ℝ Q) → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have h1 : F.forms.IsSmoothFamily univ
      fun c : Fin (Module.finrank ℝ Q) → ℝ => A + fun y => toForm (w (e.symm c) y) :=
    hA.1.isSmoothFamily.add (QuaternionBundle.isParallel_toForm.isSmoothFamily
      (hw.comp_param e.symm.contDiff.contDiffOn (mapsTo_univ _ _)))
  have h2 := (hP.isSmoothFamily h1 fun c => hA.add (QuaternionBundle.isConnection_toForm
    (hw.isSmooth (mem_univ _)))).comp_param e.contDiff.contDiffOn (mapsTo_univ _ univ)
  have h3 := (MetricBundle.isParallel_projection
    (F.isInvariant_imaginary.tensor T.values)).isSmoothFamily
      (h2.sub (P.isSmooth hA).isSmoothFamily)
  refine h3.congr fun c _ x => ?_
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  rfl

/-- The derivatives of the variation along a line. -/
theorem toForm_iteratedDeriv_variation (hw : F.imaginaryForms.IsSmooth w)
    (hv : F.imaginaryForms.IsSmooth v) (m : ℕ) (x : M) :
    toForm (iteratedDeriv (m + 1) (fun s : ℝ => P.variation A (fun y => w y + s • v y) x) 0) =
      iteratedDeriv (m + 1) (fun s : ℝ => P.toFun
        (A + (fun y => toForm (w y)) + s • fun y => toForm (v y)) x) 0 := by
  have hf : F.imaginaryForms.IsSmoothFamily univ fun (s : ℝ) y => w y + s • v y :=
    hw.isSmoothFamily.add (hv.isSmoothFamily_smul contDiff_id)
  have h1 := ((hP.isSmoothFamily_variation hA hf).contDiffOn x).contDiffAt (x := 0) univ_mem
  have h2 (s : ℝ) : P.toFun (A + (fun y => toForm (w y)) + s • fun y => toForm (v y)) x =
      P.toFun A x + toForm (P.variation A (fun y => w y + s • v y) x) := by
    rw [variation_eq hA (hf.isSmooth (mem_univ s)), add_sub_cancel]
    congr 1
    funext y
    simp [add_assoc]
  simp only [h2]
  rw [iteratedDeriv_const_add m.succ_pos, iteratedDeriv_eq_iteratedFDeriv,
    iteratedDeriv_eq_iteratedFDeriv]
  exact (congrArg (fun L => L fun _ => 1) ((toForm (n := 4)).toContinuousLinearMap
    |>.iteratedFDeriv_comp_left h1 (i := m + 1) (by exact_mod_cast le_top))).symm

end Variation

/-- The derivatives of the variation along lines are bounded in `L²_1` on bounded sets of forms of
class `L²_2`, and of connections. -/
theorem exists_enorm_le [I.Boundaryless] (k : ℝ≥0) (m : ℕ) (R : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (A : M → FormSpace) (J K : SecondJetSpace T (ImaginaryForm 4))
      (L : JetSpace T (ImaginaryForm 4)) (w v : M → ImaginaryForm 4), F.IsConnection A →
      (∀ x, F.forms.orderSize 1 A x ≤ k) → F.imaginaryForms.IsSecondJet J w →
      F.imaginaryForms.IsSecondJet K v → ‖J‖ₑ ≤ R → ‖K‖ₑ ≤ R → F.imaginaryValues.IsJet L
        (fun x => iteratedDeriv (m + 1)
          (fun s : ℝ => P.variation A (fun y => w y + s • v y) x) 0) → ‖L‖ₑ ≤ C := by
  obtain ⟨C₀, h0⟩ := hP.exists_majorant_le
  obtain ⟨C₁, h1⟩ := hP.exists_iteratedDeriv_le m
  obtain ⟨C₂, h2⟩ := hP.exists_gradient_iteratedDeriv_le m
  set B := C₀ * (3 * R)
  set b := P.majorant.bound
  refine ⟨(C₁ * B ^ m + C₂ * B ^ m * (1 + k * b + B)) * (5 * b * R),
    fun A J K L w v hA hk hJ hK hJR hKR hL => ?_⟩
  set a := fun y => toForm (w y)
  set c := fun y => toForm (v y)
  have hw := hJ.fst.isSmooth
  have hv := hK.fst.isSmooth
  have ha : F.IsConnection a := QuaternionBundle.isConnection_toForm hw
  have hc : F.IsConnection c := QuaternionBundle.isConnection_toForm hv
  set j := P.majorant.toFun fun y => ‖c y‖ₑ
  set jc := P.majorant.toFun (F.forms.orderSize 1 c)
  set ja := P.majorant.toFun (F.forms.orderSize 1 a)
  have hle (u : M → ImaginaryForm 4) (hu : F.imaginaryForms.IsSmooth u) (l : ℕ) (x : M) :
      F.forms.orderSize l (fun y => toForm (u y)) x ≤ F.imaginaryForms.orderSize l u x :=
    QuaternionBundle.isParallel_toForm.orderSize_le (fun p => (toForm.norm_map p).le) l hu x
  have hjB (x : M) : j x ≤ B := by
    refine (h0 c x hc).trans ((mul_le_mul_right ((eLpNorm_mono_enorm (hle v hv 2)).trans
      (hK.eLpNorm_orderSize_le.trans (mul_le_mul_right hKR 3))) _).trans_eq ?_)
    simp [B]
  have hj : eLpNorm j 2 T.volume ≤ b * R := by
    have h3 : eLpNorm (fun y => ‖c y‖ₑ) 2 T.volume = ‖K.fst.fst‖ₑ := by
      rw [Lp.enorm_def, eLpNorm_congr_ae hK.fst.fst_ae_eq]
      exact eLpNorm_congr_enorm_ae (ae_of_all _ fun y => rfl)
    refine (P.majorant.eLpNorm_le hc.1.stronglyMeasurable.enorm one_le_two).trans
      (mul_le_mul_right (h3.trans_le (le_trans ?_ hKR)) _)
    exact enorm_le_iff_norm_le.2 ((WithLp.norm_fst_le _ K.fst).trans (WithLp.norm_fst_le _ K))
  have hjc : eLpNorm jc 2 T.volume ≤ b * (2 * R) :=
    (P.majorant.eLpNorm_le (MetricBundle.measurable_orderSize 1 hc.1) one_le_two).trans
      (mul_le_mul_right ((eLpNorm_mono_enorm (hle v hv 1)).trans
        (hK.fst.eLpNorm_orderSize_le.trans (mul_le_mul_right
          ((enorm_le_iff_norm_le.2 (WithLp.norm_fst_le _ K)).trans hKR) 2))) _)
  have hja : eLpNorm ja 2 T.volume ≤ b * (2 * R) :=
    (P.majorant.eLpNorm_le (MetricBundle.measurable_orderSize 1 ha.1) one_le_two).trans
      (mul_le_mul_right ((eLpNorm_mono_enorm (hle w hw 1)).trans
        (hJ.fst.eLpNorm_orderSize_le.trans (mul_le_mul_right
          ((enorm_le_iff_norm_le.2 (WithLp.norm_fst_le _ J)).trans hJR) 2))) _)
  have hA1 : ∀ᵐ x ∂T.volume, P.majorant.toFun (F.forms.orderSize 1 (A + a)) x ≤ k * b + ja x := by
    have h3 : eLpNorm (P.majorant.toFun fun _ => 1) ∞ T.volume ≤ b :=
      (P.majorant.eLpNorm_le measurable_const le_top).trans
        ((mul_le_mul_right (eLpNormEssSup_le_of_ae_enorm_bound (C := 1) (by simp)) _).trans_eq
          (mul_one _))
    filter_upwards [ae_le_eLpNormEssSup (f := P.majorant.toFun fun _ => 1) (μ := T.volume)]
      with x hx
    have h4 := P.majorant.add_le (f := fun _ => k * 1) (h := F.forms.orderSize 1 a)
      measurable_const (MetricBundle.measurable_orderSize 1 ha.1) x
    refine (P.majorant.mono (fun y => ?_) x).trans (h4.trans (add_le_add_left ?_ _))
    · refine (MetricBundle.orderSize_add_le 1 hA.1 ha.1 y).trans (add_le_add_left ?_ _)
      rw [mul_one]
      exact hk y
    · rw [P.majorant.smul k measurable_const]
      exact mul_le_mul_right (hx.trans h3) _
  set g := fun x => jc x + (j x + ja x)
  have hg : eLpNorm g 2 T.volume ≤ (5 * b * R : ℝ≥0) := by
    have h3 := P.majorant.measurable hc.1.stronglyMeasurable.enorm
    have h4 := P.majorant.measurable (MetricBundle.measurable_orderSize 1 hc.1)
    have h5 := P.majorant.measurable (MetricBundle.measurable_orderSize 1 ha.1)
    refine (eLpNorm_add_le h4.aestronglyMeasurable (h3.add h5).aestronglyMeasurable
      one_le_two).trans ((add_le_add hjc ((eLpNorm_add_le h3.aestronglyMeasurable
        h5.aestronglyMeasurable one_le_two).trans (add_le_add hj hja))).trans_eq ?_)
    push_cast
    ring
  set u := fun x => iteratedDeriv (m + 1)
    (fun s : ℝ => P.variation A (fun y => w y + s • v y) x) 0
  have hu (x : M) : toForm (u x) =
      iteratedDeriv (m + 1) (fun s : ℝ => P.toFun (A + a + s • c) x) 0 :=
    hP.toForm_iteratedDeriv_variation hA hw hv m x
  have h3 : ‖L.fst‖ₑ ≤ (C₁ * B ^ m : ℝ≥0) * (5 * b * R : ℝ≥0) := by
    rw [Lp.enorm_def, eLpNorm_congr_ae hL.fst_ae_eq]
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (g := g) (ae_of_all _ fun x => ?_)
      2).trans ((ENNReal.smul_def _ _).trans_le (mul_le_mul_right hg _))
    refine (Eq.trans_le ?_ (h1 (A + a) c x (hA.add ha) hc)).trans ?_
    · rw [← hu]
      exact enorm_eq_iff_norm_eq.2 (toForm.norm_map _).symm
    · rw [pow_succ, ← mul_assoc, ENNReal.coe_mul, ENNReal.coe_pow]
      exact mul_le_mul' (mul_le_mul_right (pow_le_pow_left' (hjB x) m) _)
        (le_self_add.trans (le_add_self (b := jc x)))
  have h4 : ‖L.snd‖ₑ ≤ (C₂ * B ^ m * (1 + k * b + B) : ℝ≥0) * (5 * b * R : ℝ≥0) := by
    rw [Lp.enorm_def, eLpNorm_congr_ae hL.snd_ae_eq]
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (g := g) (hA1.mono fun x hx => ?_)
      2).trans ((ENNReal.smul_def _ _).trans_le (mul_le_mul_right hg _))
    refine (Eq.trans_le ?_ (h2 (A + a) c x (hA.add ha) hc)).trans ?_
    · simp only [← hu]
      exact enorm_eq_iff_norm_eq.2 (MetricBundle.norm_gradient_restrict
        (F.isInvariant_imaginary.tensor T.values) u x)
    · rw [ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_pow]
      refine (mul_le_mul' (mul_le_mul_right (pow_le_pow_left' (hjB x) m) _)
        (add_le_add_right (mul_le_mul_left hx _) _)).trans ?_
      refine (mul_le_mul_right ?_ _).trans_eq (mul_assoc _ _ _).symm
      have h5 : (k * b + ja x) * j x ≤ k * b * g x + B * g x := by
        rw [add_mul, mul_comm (ja x)]
        exact add_le_add (mul_le_mul_right (le_self_add.trans le_add_self) _)
          (mul_le_mul' (hjB x) (le_add_self.trans le_add_self))
      refine (add_le_add (le_self_add : jc x ≤ g x) h5).trans_eq ?_
      rw [enorm_eq_self]
      push_cast
      ring
  calc ‖L‖ₑ ≤ ‖L.fst‖ₑ + ‖L.snd‖ₑ := by
        have h5 := ENNReal.ofReal_le_ofReal (norm_le_norm_fst_add_norm_snd L)
        rwa [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm,
          ofReal_norm] at h5
    _ ≤ _ := (add_le_add h3 h4).trans_eq (by push_cast; ring)

open MetricBundle in
/-- The variations along finitely many directions. -/
private theorem exists_family (hA : F.IsConnection A) {Q : Type*} [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] (l : Q →ₗ[ℝ] F.imaginaryForms.testSections)
    (a : F.imaginaryForms.testSections) : ∃ L : Set M, IsCompact L ∧
      F.imaginaryValues.IsSmoothFamily univ (fun q => P.variation A (a + l q).1) ∧
      ∀ q, ∀ x ∉ L, P.variation A (a + l q).1 x = 0 := by
  set b := Module.finBasis ℝ Q
  have h1 (q : Q) : (a + l q).1 = fun x => a.1 x + ∑ i, b.equivFunL q i • (l (b i)).1 x := by
    have h2 : l q = ∑ i, b.equivFunL q i • l (b i) := by
      conv_lhs => rw [← b.sum_equivFun q, map_sum]
      exact Finset.sum_congr rfl fun i _ => map_smul l _ _
    funext x
    rw [h2]
    simp
  obtain ⟨L, hL, h2⟩ := hP.exists_isCompact (a.2.2.isCompact.union
    (isCompact_iUnion fun i => (l (b i)).2.2.isCompact))
  have h3 : F.imaginaryForms.IsSmoothFamily univ fun q => (a + l q).1 := by
    simp only [h1]
    exact a.2.1.isSmoothFamily.add (MetricBundle.IsSmoothFamily.sum fun i _ =>
      (l (b i)).2.1.isSmoothFamily_smul
        ((ContinuousLinearMap.proj i ∘L b.equivFunL.toContinuousLinearMap).contDiff))
  refine ⟨L, hL, hP.isSmoothFamily_variation hA h3, fun q x hx =>
    variation_eq_zero hA (h3.isSmooth (mem_univ q)) (h2 _ (fun y hy => ?_) x hx)⟩
  rw [mem_union, not_or, mem_iUnion, not_exists] at hy
  rw [congrFun (h1 q) y, image_eq_zero_of_notMem_tsupport hy.1, zero_add, Finset.sum_eq_zero,
    enorm_zero]
  exact fun i _ => by rw [image_eq_zero_of_notMem_tsupport (hy.2 i), smul_zero]

variable [I.Boundaryless] [T2Space M]

/-- **The variations as sections of class `L²_1`.**  Their derivatives along lines are bounded in
terms of the connection and of the forms of class `L²_2`. -/
theorem exists_variationJets : ∃ K : ℝ≥0 → ℕ → ℝ≥0 → ℝ≥0, ∀ A : M → FormSpace, F.IsConnection A →
    ∃ f : F.imaginaryForms.testSections → F.imaginaryValues.jets,
      (∀ a, F.imaginaryValues.IsJet (f a).1 (P.variation A a.1)) ∧
      (∀ (n : ℕ) (a) (b : Fin n → F.imaginaryForms.testSections),
        ContDiff ℝ ∞ fun s : Fin n → ℝ => f (a + ∑ k, s k • b k)) ∧
      ∀ k : ℝ≥0, (∀ x, F.forms.orderSize 1 A x ≤ k) → ∀ (m : ℕ) (R : ℝ≥0) (a b),
        ‖F.imaginaryForms.testJet a‖ ≤ R → ‖F.imaginaryForms.testJet b‖ ≤ R →
          ‖iteratedDeriv (m + 1) (fun s : ℝ => f (a + s • b)) 0‖ ≤ K k m R := by
  choose K hK using hP.exists_enorm_le
  refine ⟨K, fun A hA => ?_⟩
  have hjet (a : F.imaginaryForms.testSections) : ∃ J : F.imaginaryValues.jets,
      F.imaginaryValues.IsJet J.1 (P.variation A a.1) := by
    obtain ⟨L, hL, h1, h2⟩ := hP.exists_family hA (0 : ℝ →ₗ[ℝ] _) a
    simpa using h1.exists_isJet hL h2 0
  choose f hf using hjet
  refine ⟨f, hf, fun n a b => ?_, fun k hk m R a b ha hb => ?_⟩
  · obtain ⟨L, hL, h1, h2⟩ := hP.exists_family hA (Fintype.linearCombination ℝ b) a
    exact h1.contDiff_jets hL h2 fun s => hf _
  · have hR {Y : Type _} [NormedAddCommGroup Y] {y : Y} (h : ‖y‖ ≤ R) : ‖y‖ₑ ≤ R :=
      enorm_le_coe.2 h
    obtain ⟨L, hL, h3, h4⟩ := hP.exists_family hA (LinearMap.toSpanSingleton ℝ _ b) a
    exact enorm_le_coe.1 (hK k m R A _ _ _ a.1 b.1 hA hk (MetricBundle.isSecondJet_testJet a)
      (MetricBundle.isSecondJet_testJet b) (hR ha) (hR hb)
      (h3.isJet_iteratedDeriv hL h4 (J := fun s => f (a + s • b)) (fun s => hf _) (m + 1) 0))

/-- The variation is a smooth map on the forms of class `L²_2`. -/
private theorem exists_contDiff_variation (hA : F.IsConnection A) {k : ℝ≥0}
    (hk : ∀ x, F.forms.orderSize 1 A x ≤ k) :
    ∃ Ψ : F.imaginaryForms.secondJets → F.imaginaryValues.jets, ContDiff ℝ ∞ Ψ ∧
      ∀ a, F.imaginaryValues.IsJet (Ψ (F.imaginaryForms.testJet a)).1 (P.variation A a.1) := by
  obtain ⟨K, hK⟩ := hP.exists_variationJets
  obtain ⟨f, hf, h1, h2⟩ := hK A hA
  obtain ⟨Ψ, hΨ, hΨf⟩ := exists_contDiff_extension_of_denseRange F.imaginaryForms.denseRange_testJet
    h1 fun m R => ⟨_, fun a b ha hb => h2 k hk m R.toNNReal a b
      (ha.trans (Real.le_coe_toNNReal R)) (hb.trans (Real.le_coe_toNNReal R))⟩
  exact ⟨Ψ, hΨ, fun a => (hΨf a).symm ▸ hf a⟩

/-- **Perturbations with bounded derivatives of all orders are smooth.** -/
theorem isSmoothTerm : P.IsSmoothTerm := ⟨fun {A} hA {k C} hk hC => by
  obtain ⟨Ψ, hΨ, hf⟩ := hP.exists_contDiff_variation hA hk
  refine ⟨Ψ, hΨ, fun J => F.imaginaryForms.denseRange_testJet.induction_on J (isClosed_eq
    (F.imaginaryValues.jetValue.continuous.comp hΨ.continuous) (Continuous.comp
      (continuous_iff_continuousAt.2 fun J => (hasFDerivAt_jetMap hA hC J).continuousAt)
        F.imaginaryForms.toJet.continuous)) fun a => ?_⟩
  refine Lp.ext ((hf a).fst_ae_eq.trans ?_)
  filter_upwards [toForm_jetMap (P := P) hA hC (J := F.imaginaryForms.toJet
    (F.imaginaryForms.testJet a)) (MetricBundle.isSecondJet_testJet a).fst] with x hx
  exact toForm.injective ((variation_eq hA a.2.1 x).trans hx.symm)⟩

end HasSmoothBounds

end Perturbation

end FurtherProofs.Orbifold
