/-
Families of equations with variable perturbations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.Family
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.SeriesMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.PerturbationSpace

/-!
# Variable perturbations

The perturbations in a Banach space are added to a family of equations as further parameters.  The
slice equation is of class `C²` in all parameters, and the perturbations are directions of its
derivative.

## Main definitions

* `FurtherProofs.InstantonKnot.Family.addTerms`: further perturbations off the core.
* `FurtherProofs.InstantonKnot.Family.universal P D b c`: the problem with variable perturbations
  from `D`.
* `FurtherProofs.InstantonKnot.Family.withTerms P D w`: the family for fixed perturbations `w`.

## Main results

* `FurtherProofs.InstantonKnot.Family.exists_isSliceMap_universal`: the slice equation.
* `FurtherProofs.InstantonKnot.Family.isLinearization_withTerms`,
  `FurtherProofs.InstantonKnot.Family.linearization_universal_apply`: the linearised problem in
  the directions of the variations and of the perturbations.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot.Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {Λ X Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {ι : Type} [Fintype ι]

section Terms

variable [T2Space M]

/-- **The family with further perturbations** `R i` off its core, with the coefficients `b i`. -/
def addTerms (P : Family F Λ) {R : ι → Perturbation F} (hR : ∀ i, (R i).HasCompactDomain)
    {K : Set M} (hK : IsCompact K) (hRK : ∀ i, (R i).support ⊆ K) (hPK : Disjoint P.core K)
    {b : ι → Λ → ℝ} (hb : ∀ i, ContDiff ℝ ∞ (b i)) : Family F Λ where
  metric := P.metric
  isSmoothFamily_metric := P.isSmoothFamily_metric
  core := P.core ∪ K
  isCompact_core := P.isCompact_core.union hK
  metric_eq_one l _ hx := P.metric_eq_one l fun h => hx (.inl h)
  fixedTerm := P.fixedTerm
  Index := P.Index ⊕ ι
  localTerm := Sum.elim P.localTerm R
  hasCompactDomain := Sum.rec P.hasCompactDomain hR
  support_subset := Sum.rec (fun m => (P.support_subset m).trans subset_union_left)
    fun i => (hRK i).trans subset_union_right
  coefficient := Sum.elim P.coefficient b
  contDiff_coefficient := Sum.rec P.contDiff_coefficient hb
  isSeparated l x := by
    by_cases hx : x ∈ K
    · have h1 : ∀ᶠ z : Λ × M in 𝓝 (l, x), z.2 ∉ P.core :=
        (P.isCompact_core.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds
          fun h => hPK.notMem_of_mem_left h hx
      exact .inl (h1.mono fun z hz => (P.metric_eq_one _ hz).trans (P.metric_eq_one _ hz).symm)
    · have h1 : ∀ᶠ z : Λ × M in 𝓝 (l, x), z.2 ∉ K :=
        (hK.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds hx
      refine (P.isSeparated l x).imp id fun h => ?_
      filter_upwards [h1, h] with z h2 h3
      exact ⟨h3.1, Sum.rec h3.2 fun i => .inr fun h => h2 (hRK i h)⟩

variable (P : Family F Λ) {R : ι → Perturbation F} (hR : ∀ i, (R i).HasCompactDomain)
    {K : Set M} (hK : IsCompact K) (hRK : ∀ i, (R i).support ⊆ K) (hPK : Disjoint P.core K)
    {b : ι → Λ → ℝ} (hb : ∀ i, ContDiff ℝ ∞ (b i))

theorem addTerms_term (l : Λ) (A : M → FormSpace) :
    (P.addTerms hR hK hRK hPK hb).term l A = P.term l A + ∑ i, b i l • (R i).toFun A := by
  funext x
  have h := Fintype.sum_sum_type fun m : P.Index ⊕ ι => (Sum.elim P.coefficient b m : Λ → ℝ) l •
    (Sum.elim P.localTerm R m).toFun A x
  rw [Pi.add_apply, Finset.sum_apply]
  exact (congrArg (P.fixedTerm.toFun A x + ·) h).trans (add_assoc _ _ _).symm

end Terms

variable [BoundarylessManifold I M]

/-- **The problem with variable perturbations**: the family `P` with the further perturbations
`w i`, which are parameters, and with their coefficients `b i`. -/
@[simps]
def universal (P : Family F Λ) (D : PerturbationSpace F X) (b : ι → Λ → ℝ)
    (c : Λ → (M → FormSpace) → Φ) : Problem F.theory (Λ × (ι → X)) Φ where
  metric l := P.metric l.1
  term l A := P.term l.1 A + ∑ i, b i l.1 • (D.perturbation (l.2 i)).toFun A
  condition l := c l.1

variable [T2Space M] {P : Family F Λ} {D : PerturbationSpace F X} {b : ι → Λ → ℝ}
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {c : Λ → (M → FormSpace) → Φ}

section Slice

variable (P D) (w : ι → X) (hPD : Disjoint P.core D.domain) (hb : ∀ i, ContDiff ℝ ∞ (b i))

/-- The family with the perturbations `w i`. -/
def withTerms : Family F Λ :=
  P.addTerms (R := fun i => D.perturbation (w i)) (fun _ => D.hasCompactDomain_perturbation)
    D.isSummable.isCompact (fun _ => subset_rfl) hPD hb

omit [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] in
theorem withTerms_equation (l : Λ) (A : M → FormSpace) :
    ((P.withTerms D w hPD hb).problem c).equation (l, A) =
      (P.universal D b c).equation ((l, w), A) := by
  funext x
  exact congrArg (_ + ·) (congrFun (P.addTerms_term _ _ _ _ _ l A) x)

end Slice

variable (hPD : Disjoint P.core D.domain) (hb : ∀ i, ContDiff ℝ ∞ (b i))
include hPD hb

omit [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] in
private theorem universal_sliceEquation (l l' : Λ) (w u : ι → X) {A a : M → FormSpace}
    (hA : F.IsConnection (A + a)) (x : M) :
    (P.universal D b c).sliceEquation ((l, w), A) ((l', u), a) x =
      ((P.withTerms D w hPD hb).problem c).sliceEquation (l, A) (l', a) x +
        ∑ i, b i (l + l') • (D.perturbation (u i)).toFun (A + a) x := by
  have h1 := congrFun (P.withTerms_equation (c := c) D w hPD hb (l + l') (A + a)) x
  have h2 : (P.universal D b c).equation ((l + l', w + u), A + a) x =
      (P.universal D b c).equation ((l + l', w), A + a) x +
        ∑ i, b i (l + l') • (D.perturbation (u i)).toFun (A + a) x := by
    simp only [Problem.equation, universal_metric, universal_term, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, D.perturbation_add_toFun hA, smul_add, Finset.sum_add_distrib, add_assoc]
  show (P.universal D b c).equation ((l + l', w + u), A + a) x + _ =
    ((P.withTerms D w hPD hb).problem c).equation (l + l', A + a) x + _ + _
  rw [h1, h2]
  exact add_right_comm _ _ _

/-- **The slice equation with variable perturbations** is a map of class `C²`. -/
theorem exists_isSliceMap_universal [SigmaCompactSpace M] [FiniteDimensional ℝ Λ]
    (hc : F.theory.IsCondition c) {z : (Λ × (ι → X)) × (M → FormSpace)} (hz : F.theory.IsField z.2)
    (h : MemLp ((P.universal D b c).equation z) 2 T.volume) {C : ℝ≥0}
    (hC : F.imaginaryForms.IsEmbedded C) :
    ∃ S : (Λ × (ι → X)) × F.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T.volume × Φ,
      ContDiff ℝ 2 S ∧ (P.universal D b c).IsSliceMap z S := by
  obtain ⟨⟨l, w⟩, A⟩ := z
  have hA : F.IsConnection A := hz.1
  obtain ⟨S, hS, hS'⟩ := (P.withTerms D w hPD hb).exists_isSliceMap hc (z := (l, A)) hz
    (by rwa [withTerms_equation]) hC
  obtain ⟨R, hR, hR'⟩ := D.isSummable.exists_contDiff (X := X) D.norm_coordinate_le hA hC
  have h1 : ContDiff ℝ 2 fun y : (Λ × (ι → X)) × F.imaginaryForms.jets =>
      ((S (y.1.1, y.2)).1 + ∑ i, b i (l + y.1.1) • R y.2 (y.1.2 i), (S (y.1.1, y.2)).2) := by
    have h2 : ContDiff ℝ 2 fun y : (Λ × (ι → X)) × F.imaginaryForms.jets => S (y.1.1, y.2) :=
      hS.comp (by fun_prop)
    have h3 (i : ι) : ContDiff ℝ 2 fun y : (Λ × (ι → X)) × F.imaginaryForms.jets =>
        b i (l + y.1.1) := ((hb i).of_le ENat.LEInfty.out).comp (by fun_prop)
    have h4 (i : ι) : ContDiff ℝ 2 fun y : (Λ × (ι → X)) × F.imaginaryForms.jets =>
        R y.2 (y.1.2 i) := (hR.comp contDiff_snd).clm_apply (by fun_prop)
    exact (h2.fst.add (.sum fun i _ => (h3 i).smul (h4 i))).prodMk h2.snd
  refine ⟨_, h1, h1.continuous, fun ⟨l', u⟩ J w' hJ => ⟨?_, (hS'.apply_eq l' hJ).2⟩⟩
  have h2 : Represents (S (l', J)).1 (((P.withTerms D w hPD hb).problem c).sliceEquation (l, A)
    (l', fun x => toForm (w' x))) := (hS'.apply_eq l' hJ).1
  have h3 (i : ι) : Represents (R J (u i))
    ((D.perturbation (u i)).toFun (A + fun x => toForm (w' x))) := hR' J w' hJ (u i)
  refine (h2.add (.sum Finset.univ fun i => (h3 i).smul (b i (l + l')))).mono fun x hx =>
    hx.trans ?_
  have h4 := universal_sliceEquation (c := c) hPD hb l l' w u
    (hA.add (QuaternionBundle.isConnection_toForm (F := F) hJ.isSmooth)) x
  rw [Pi.add_apply, Finset.sum_apply]
  exact h4.symm

/-- **The derivative of the slice equation** is the linearised problem. -/
theorem isLinearization_universal
    {z : (Λ × (ι → X)) × (M → FormSpace)} (hz : F.theory.IsField z.2)
    {S : (Λ × (ι → X)) × F.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T.volume × Φ}
    (hS : (P.universal D b c).IsSliceMap z S) (hS' : DifferentiableAt ℝ S 0) :
    (P.universal D b c).IsLinearization z (fderiv ℝ S 0) := by
  obtain ⟨⟨l, w⟩, A⟩ := z
  have hA : F.IsConnection A := hz.1
  refine hS.isLinearization hS'.hasFDerivAt fun ⟨l', u⟩ J w' hJ => ?_
  have ha := QuaternionBundle.isConnection_toForm (F := F) hJ.isSmooth
  have h2 : eLpNorm (fun x => toForm (w' x)) 2 T.volume ≠ ⊤ :=
    (toForm.toContinuousLinearMap.comp_memLp'
      ((memLp_congr_ae hJ.fst_ae_eq).1 (Lp.memLp J.1.fst))).eLpNorm_ne_top
  filter_upwards [(P.withTerms D w hPD hb).ae_differentiableAt_sliceEquation (c := c) (l₀ := l) hA
    l' hJ, ae_all_iff.2 fun i => Perturbation.ae_majorant_ne_top (P := D.perturbation (u i)) ha.1
      h2] with x h3 h4
  have h5 (s : ℝ) := universal_sliceEquation (c := c) hPD hb l (s • l') w (s • u)
    (hA.add (ha.const_smul s)) x
  refine DifferentiableAt.congr_of_eventuallyEq ?_ (.of_forall h5)
  refine h3.add (DifferentiableAt.fun_sum fun i _ => ?_)
  have h6 (s : ℝ) : (D.perturbation ((s • u) i)).toFun (A + s • fun x => toForm (w' x)) x =
      s • (D.perturbation (u i)).toFun (A + s • fun x => toForm (w' x)) x :=
    congrFun (D.perturbation_smul_toFun (hA.add (ha.const_smul s)) s (u i)) x
  simp only [h6]
  refine DifferentiableAt.fun_smul ?_ (differentiableAt_id.smul
    (Perturbation.hasDerivAt_toFun hA ha x (h4 i)).differentiableAt)
  exact ((hb i).differentiable (by simp)).differentiableAt.comp _ (by fun_prop)

variable {l : Λ} {w : ι → X} {A : M → FormSpace}
  {L : (Λ × (ι → X)) × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ}

/-- **The linearised problem for fixed perturbations.** -/
theorem isLinearization_withTerms (hA : F.IsConnection A)
    (hL : (P.universal D b c).IsLinearization ((l, w), A) L) :
    ((P.withTerms D w hPD hb).problem c).IsLinearization (l, A)
      (L ∘L (ContinuousLinearMap.inl ℝ Λ (ι → X)).prodMap (.id ℝ F.imaginaryForms.jets)) := by
  intro l' J w' hJ y
  have ha := QuaternionBundle.isConnection_toForm (F := F) hJ.isSmooth
  have h1 (s : ℝ) (x : M) : (P.universal D b c).sliceEquation ((l, w), A)
      (s • ((l', 0), fun x => toForm (w' x))) x =
        ((P.withTerms D w hPD hb).problem c).sliceEquation (l, A) (s • y) x := by
    refine (universal_sliceEquation (c := c) hPD hb l (s • l') w (s • 0)
      (hA.add (ha.const_smul s)) x).trans ?_
    refine add_eq_left.2 (Finset.sum_eq_zero fun i _ => ?_)
    have h2 := D.perturbation_smul_toFun (hA.add (ha.const_smul s)) 0 0
    simp only [zero_smul] at h2
    simp [h2]
  obtain ⟨h2, h3⟩ := hL (l', 0) J w' hJ
  exact ⟨h2.mono fun x hx => hx.congr_of_eventuallyEq (.of_forall fun s => (h1 s x).symm), h3⟩

/-- **The linearised problem in the directions of the perturbations.** -/
theorem linearization_universal_apply (hA : F.IsConnection A)
    (hL : (P.universal D b c).IsLinearization ((l, w), A) L) (u : ι → X) :
    Represents (L ((0, u), 0)).1 (∑ i, b i l • (D.perturbation (u i)).toFun A) ∧
      (L ((0, u), 0)).2 = 0 := by
  obtain ⟨h1, h2⟩ := hL (0, u) 0 0 .zero
  have h0 : (fun x => F.theory.inclusion ((0 : M → ImaginaryForm 4) x)) = 0 :=
    funext fun x => map_zero _
  rw [h0] at h1 h2
  refine ⟨h1.mono fun x hx => hx.unique ?_, h2.unique ?_⟩
  · have h3 (s : ℝ) : (P.universal D b c).sliceEquation ((l, w), A) (s • ((0, u), 0)) x =
        ((P.withTerms D w hPD hb).problem c).sliceEquation (l, A) (0, 0) x +
          s • (∑ i, b i l • (D.perturbation (u i)).toFun A) x := by
      have h4 := universal_sliceEquation (c := c) (a := 0) hPD hb l 0 w (s • u)
        (by rwa [add_zero]) x
      simp only [Pi.smul_apply, D.perturbation_smul_toFun hA, add_zero] at h4
      rw [Prod.smul_mk, Prod.smul_mk, smul_zero, smul_zero, h4, Finset.sum_apply, Finset.smul_sum]
      simp only [Pi.smul_apply, smul_comm s]
    simp only [h3]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((∑ i, b i l •
      (D.perturbation (u i)).toFun A) x)).const_add
        (((P.withTerms D w hPD hb).problem c).sliceEquation (l, A) (0, 0) x)
  · simpa using hasDerivAt_const (0 : ℝ) (c l A)

end FurtherProofs.InstantonKnot.Family
