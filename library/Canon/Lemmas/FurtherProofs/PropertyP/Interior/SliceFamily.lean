/-
Solutions of the equation of anti-self-duality where the perturbation vanishes.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.PerturbationSum
import Canon.Lemmas.FurtherProofs.PropertyP.Interior.Convergence
import Canon.Lemmas.FurtherProofs.PropertyP.Regularity.SliceEquation
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Nearby
import Canon.Lemmas.FurtherProofs.PropertyP.UniqueContinuation.Jets

/-!
# Solutions where the perturbation vanishes

On an open set on which the perturbation vanishes the equation of anti-self-duality is a
differential equation.  So the elements of the kernel of the linearised equation are smooth there,
and families of solutions together with elements of the kernel are as regular in the point and the
parameter together as they are as families of classes.

## Main definitions

* `FurtherProofs.PropertyP.IsKernelValue he A O K l`: the twisted jet `K` has on `O` the smooth
  value `l`, which solves the linearised equation there.
* `FurtherProofs.PropertyP.IsSlicePair he A O J K w l`: a solution in the slice through `A`
  together with such a twisted jet.

## Main results

* `FurtherProofs.PropertyP.ae_perturbationDeriv_eq_zero`: the derivative of a perturbation.
* `FurtherProofs.PropertyP.exists_isKernelValue`: elements of the kernel are smooth.
* `FurtherProofs.PropertyP.IsSlicePair.eventually_norm_sub_le`: limits.
* `FurtherProofs.PropertyP.contMDiffOn_sliceFamily`: families.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion RealInnerProductSpace
open MeasureTheory Set Filter Manifold
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

section Pair

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Two maps applied to the parts of a pair. -/
private def pairMap :
    (V →L[ℝ] W) × (V →L[ℝ] W) →L[ℝ] WithLp 2 (V × V) →L[ℝ] WithLp 2 (W × W) :=
  ContinuousLinearMap.compL ℝ (WithLp 2 (V × V)) (W × W) (WithLp 2 (W × W))
      (WithLp.prodContinuousLinearEquiv 2 ℝ W W).symm ∘L
    (ContinuousLinearMap.compL ℝ (WithLp 2 (V × V)) (V × V) (W × W)).flip
      (WithLp.prodContinuousLinearEquiv 2 ℝ V V) ∘L ContinuousLinearMap.prodMapL ℝ V W V W

private theorem pairMap_apply (f g : V →L[ℝ] W) (p : WithLp 2 (V × V)) :
    pairMap (f, g) p = WithLp.toLp 2 (f p.fst, g p.snd) := rfl

/-- Two copies of a symbol of Dirac type. -/
private theorem isDiracSymbol_pairMap {γ : Fin 4 → V →L[ℝ] W} (hγ : IsDiracSymbol γ) :
    IsDiracSymbol fun i => pairMap (γ i, γ i) where
  inner_add_inner i j p q := by
    have h1 := hγ.inner_add_inner i j p.fst q.fst
    have h2 := hγ.inner_add_inner i j p.snd q.snd
    have h3 : ∀ i j p q, ⟪pairMap (γ i, γ i) p, pairMap (γ j, γ j) q⟫ =
        ⟪γ i p.fst, γ j q.fst⟫ + ⟪γ i p.snd, γ j q.snd⟫ := fun i j p q =>
      WithLp.prod_inner_apply _ _
    have h4 : ⟪p, q⟫ = ⟪p.fst, q.fst⟫ + ⟪p.snd, q.snd⟫ := WithLp.prod_inner_apply _ _
    simp only [h3, h4]
    split_ifs at h1 h2 ⊢ <;> linarith
  surjective i q := by
    obtain ⟨a, ha⟩ := hγ.surjective i q.fst
    obtain ⟨b, hb⟩ := hγ.surjective i q.snd
    exact ⟨WithLp.toLp 2 (a, b), WithLp.ofLp_injective 2 (Prod.ext ha hb)⟩

end Pair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  {P : Perturbation (I := I) e q} {A : Fin 4 → M → ℍ[ℝ]} {O : Set M}

/-- Where the perturbation vanishes, the equation is that without a perturbation. -/
theorem sliceEquation_of_notMem (w : M → FormSpace) {x : M} (hx : x ∉ P.support) :
    sliceEquation he P A w x = sliceEquation he (0 : Perturbation (I := I) e q) A w x := by
  ext i : 1
  refine Fin.cases rfl (fun i => ?_) i
  exact congrArg (selfDualCurvature he (A + components w) i x + ·) (P.eq_zero i hx)

section Kernel

variable [BoundarylessManifold I M] {C : ℝ≥0} (hA : IsConnection I q A)
  (hC : IsEmbedded he q C) (ht : IsTwist e q)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))

/-- **The derivative of a perturbation** vanishes where the perturbation does. -/
theorem ae_perturbationDeriv_eq_zero (hO : IsOpen O) (hP : Disjoint O P.support)
    (J K : TwistedJets (twistForm q) imaginaryForms he) :
    ∀ᵐ x ∂frameVolume e, x ∈ O → (perturbationDeriv P hA hC ht hd J K).1 x = 0 := by
  set R := LpToLpRestrictCLM M FormSpace ℝ (frameVolume e) 2 O ∘L
    (twistedLp (twistForm q) imaginaryForms 2 (frameVolume e)).subtypeL
  have hR : ∀ f, R f =ᵐ[(frameVolume e).restrict O] f.1 := fun f =>
    LpToLpRestrictCLM_coeFn ℝ O f.1
  have h1 : R ∘ perturbationMap P hA hC ht hd = fun _ => 0 := by
    refine hd.equalizer (R.continuous.comp (continuous_iff_continuousAt.2 fun J =>
      (hasFDerivAt_perturbationMap hA hC ht hd J).continuousAt)) continuous_const
      (funext fun w => Lp.ext ?_)
    filter_upwards [hR (perturbationMap P hA hC ht hd (smoothJet _ _ he w)),
      ae_restrict_of_ae (coeFn_perturbationMap (P := P) hA hC ht hd (isSmoothJet_smoothJet w)),
      ae_restrict_mem hO.measurableSet, Lp.coeFn_zero FormSpace 2 ((frameVolume e).restrict O)]
      with x h1 h2 h3 h4
    refine (h1.trans h2).trans (Eq.trans ?_ h4.symm)
    have h5 : ∀ (B : Fin 4 → M → ℍ[ℝ]) i, P.toFun B i x = 0 := fun B i =>
      P.eq_zero i (disjoint_left.1 hP h3)
    ext i : 1
    refine Fin.cases rfl (fun i => ?_) i
    exact (congrArg₂ (· - ·) (h5 _ i) (h5 _ i)).trans (sub_zero 0)
  have h2 : R ∘L perturbationDeriv P hA hC ht hd J = 0 :=
    (R.hasFDerivAt.comp J (hasFDerivAt_perturbationMap (P := P) hA hC ht hd J)).unique
      (by rw [h1]; exact hasFDerivAt_const 0 J)
  refine (ae_restrict_iff' hO.measurableSet).1 ?_
  filter_upwards [hR (perturbationDeriv P hA hC ht hd J K),
    Lp.coeFn_zero FormSpace 2 ((frameVolume e).restrict O)] with x h3 h4
  exact h3.symm.trans ((congrArg (fun f => f x) (DFunLike.congr_fun h2 K)).trans h4)

variable (he A O) in
/-- On the open set `O` the twisted jet `K` has the smooth value `l`, which solves the linearised
equation at `A` without a perturbation. -/
structure IsKernelValue (K : TwistedJets (twistForm q) imaginaryForms he) (l : M → FormSpace) :
    Prop where
  contMDiffOn : ContMDiffOn I 𝓘(ℝ, FormSpace) ∞ l O
  ae_eq : ∀ᵐ x ∂frameVolume e, x ∈ O → K.1.1 x = (l x, fun i => frameDeriv e i l x)
  eq : ∀ x ∈ O,
    ∑ k, deformationSymbol k (frameDeriv e k l x) + deformationPotential he A x (l x) = 0

/-- **Elements of the kernel are smooth** where the perturbation vanishes. -/
theorem exists_isKernelValue [SigmaCompactSpace M] [T2Space M] [Fintype G]
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) (hO : IsOpen O)
    {K : TwistedJets (twistForm q) imaginaryForms he}
    (hK : ∀ᵐ x ∂frameVolume e, x ∈ O → (deformationOperator ht hA hm K).1 x = 0) :
    ∃ l, IsKernelValue he A O K l := by
  have := isOpenPosMeasure_frameVolume he
  have hB := (contMDiff_deformationPotential he fun i => (hA i).1).contMDiffOn (s := O)
  obtain ⟨l, hl, hlK⟩ := isDiracSymbol_deformationSymbol.exists_contMDiffOn_of_jet hO hB (J := K.1)
    (by
      filter_upwards [hK, coeFn_deformationOperator ht hA hm K] with x h1 h2 hx
      exact h2.symm.trans (h1 hx))
  have hd := fun i => continuousOn_frameDeriv he hO hl i
  refine ⟨l, hl, hlK, Measure.eqOn_open_of_ae_eq (μ := frameVolume e)
    ((ae_restrict_iff' hO.measurableSet).2 ?_) hO ((continuousOn_finsetSum _ fun i _ =>
      (deformationSymbol i).continuous.comp_continuousOn (hd i)).add
        (hB.continuousOn.clm_apply hl.continuousOn)) continuousOn_const⟩
  filter_upwards [hK, coeFn_deformationOperator ht hA hm K, hlK] with x h1 h2 h3 hx
  have h4 := h2.symm.trans (h1 hx)
  rwa [h3 hx] at h4

/-- Pairs of forms. -/
private abbrev FormPair : Type := WithLp 2 (FormSpace × FormSpace)

private def toPair : FormSpace × FormSpace →L[ℝ] FormPair :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ FormSpace FormSpace).symm

/-- The bilinear part of the equations for a solution and an element of the kernel. -/
private def pairBracket : FormPair →L[ℝ] FormPair →L[ℝ] FormPair :=
  pairMap (V := FormSpace) (W := FormSpace) ∘L
    ((-(1 / 2 : ℝ) • formBracket).prod (-formBracket)) ∘L WithLp.fstL 2 ℝ FormSpace FormSpace

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] in
/-- The derivative of a pair of functions. -/
private theorem frameDeriv_toPair {w l : M → FormSpace} {x : M}
    (hw : MDifferentiableAt I 𝓘(ℝ, FormSpace) w x) (hl : MDifferentiableAt I 𝓘(ℝ, FormSpace) l x)
    (k : Fin 4) : frameDeriv e k (fun x => toPair (w x, l x)) x =
      toPair (frameDeriv e k w x, frameDeriv e k l x) := by
  have h := hw.prodMk_space hl
  refine (frameDeriv_clm_apply e k toPair h).trans (congrArg toPair (Prod.ext ?_ ?_))
  · exact (frameDeriv_clm_apply e k (ContinuousLinearMap.fst ℝ FormSpace FormSpace) h).symm
  · exact (frameDeriv_clm_apply e k (ContinuousLinearMap.snd ℝ FormSpace FormSpace) h).symm

omit [BoundarylessManifold I M] in
include hA in
private theorem isQuadraticEquation_pair (hO : IsOpen O) : IsQuadraticEquation I O
    (fun x => toPair (-sliceEquation he (0 : Perturbation (I := I) e q) A 0 x, 0))
    (fun x => pairMap (-deformationPotential he A x, -deformationPotential he A x))
    fun _ => pairBracket := by
  have hpot := (contMDiff_deformationPotential he fun i => (hA i).1).neg
  refine ⟨hO, ?_, ?_, contMDiffOn_const⟩
  · have h1 : ContMDiff I 𝓘(ℝ, FormSpace) ∞
        (sliceEquation he (0 : Perturbation (I := I) e q) A 0) := by
      rw [sliceEquation_zero]
      refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm.contDiff.comp_contMDiff
        (contMDiff_pi_space.2 (Fin.cases contMDiff_const fun i => ?_))
      have h2 := fun i j => contMDiff_curvature he (fun i => (hA i).1) i j
      exact ((h2 _ _).add (h2 _ _)).add contMDiff_const
    exact toPair.contMDiff.comp_contMDiffOn (h1.neg.prodMk_space contMDiff_const).contMDiffOn
  · have h1 : ContDiff ℝ ∞ fun f : (FormSpace →L[ℝ] FormSpace) × (FormSpace →L[ℝ] FormSpace) =>
        pairMap f := ContinuousLinearMap.contDiff _
    exact (h1.comp_contMDiff (hpot.prodMk_space hpot)).contMDiffOn

private theorem eq_of_add_eq_zero {S a b c : FormSpace} (h : a + (S + b + c) = 0) :
    S = -a + -b + -c := by
  rw [← sub_eq_zero, ← h]
  abel

include hA in
private theorem isFrameSolution_pair (hO : IsOpen O) {w l : M → FormSpace}
    {K : TwistedJets (twistForm q) imaginaryForms he} (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w)
    (h0 : ∀ x ∈ O, sliceEquation he (0 : Perturbation (I := I) e q) A w x = 0)
    (hl : IsKernelValue he (A + components w) O K l) :
    IsFrameSolution (fun i => pairMap (deformationSymbol i, deformationSymbol i)) e O
      (fun x => toPair (-sliceEquation he (0 : Perturbation (I := I) e q) A 0 x, 0))
      (fun x => pairMap (-deformationPotential he A x, -deformationPotential he A x))
      (fun _ => pairBracket) fun x => toPair (w x, l x) := by
  refine ⟨toPair.contMDiff.comp_contMDiffOn (hw.contMDiffOn.prodMk_space hl.contMDiffOn),
    fun x hx => ?_⟩
  have h1 := frameDeriv_toPair (e := e) (hw.mdifferentiableAt (x := x) (by simp))
    ((hl.contMDiffOn.contMDiffAt (hO.mem_nhds hx)).mdifferentiableAt (by simp))
  have h2 : ∑ k, deformationSymbol k (frameDeriv e k w x) =
      -sliceEquation he (0 : Perturbation (I := I) e q) A 0 x +
        -deformationPotential he A x (w x) + -(1 / 2 : ℝ) • formBracket (w x) (w x) := by
    have h3 := sliceEquation_eq (he := he) (P := 0) hA hw x
    have h4 : variation (0 : Perturbation (I := I) e q) A w x = 0 := by
      rw [variation, Perturbation.zero_toFun, Perturbation.zero_toFun, sub_zero,
        selfDualForm_zero]
    rw [h0 x hx, h4, add_zero] at h3
    rw [neg_smul]
    exact eq_of_add_eq_zero h3.symm
  have h3 : ∑ k, deformationSymbol k (frameDeriv e k l x) =
      -0 + -deformationPotential he A x (l x) + -formBracket (w x) (l x) := by
    have h4 : deformationPotential he (A + components w) x =
        deformationPotential he A x + formBracket (w x) := by
      rw [deformationPotential_eq, deformationPotential_eq he A, add_assoc, ← map_add]
      rfl
    have h5 := hl.eq x hx
    rw [h4, add_apply, ← add_assoc] at h5
    exact eq_of_add_eq_zero ((zero_add _).trans h5)
  have h4 : ∑ k, pairMap (deformationSymbol k, deformationSymbol k)
      (frameDeriv e k (fun x => toPair (w x, l x)) x) =
      toPair (∑ k, deformationSymbol k (frameDeriv e k w x),
        ∑ k, deformationSymbol k (frameDeriv e k l x)) := by
    simp only [h1]
    exact (map_sum toPair (fun k => (deformationSymbol k (frameDeriv e k w x),
      deformationSymbol k (frameDeriv e k l x))) Finset.univ).symm.trans
        (congrArg toPair (Prod.ext Prod.fst_sum Prod.snd_sum))
  rw [h4, h2, h3, neg_zero]
  rfl

section Limit

variable {α : Type*} {𝓕 : Filter α} {J K : α → TwistedJets (twistForm q) imaginaryForms he}
  {w l : α → M → FormSpace} {J₀ K₀ : TwistedJets (twistForm q) imaginaryForms he}
  {w₀ l₀ : M → FormSpace}

include hC in
/-- Forms which converge as jets converge in `L⁴`. -/
private theorem tendsto_eLpNorm_pair (hO : IsOpen O) (hJ : Tendsto J 𝓕 (𝓝 J₀))
    (hK : Tendsto K 𝓕 (𝓝 K₀))
    (hw : ∀ᶠ a in 𝓕, ∀ᵐ x ∂frameVolume e, x ∈ O → ((J a).1.1 x).1 = w a x)
    (hl : ∀ᶠ a in 𝓕, ∀ᵐ x ∂frameVolume e, x ∈ O → ((K a).1.1 x).1 = l a x)
    (hw₀ : ∀ᵐ x ∂frameVolume e, x ∈ O → (J₀.1.1 x).1 = w₀ x)
    (hl₀ : ∀ᵐ x ∂frameVolume e, x ∈ O → (K₀.1.1 x).1 = l₀ x) :
    Tendsto (fun a => eLpNorm ((fun x => toPair (w a x, l a x)) - fun x => toPair (w₀ x, l₀ x)) 4
      ((frameVolume e).restrict O)) 𝓕 (𝓝 0) := by
  have hlim : ∀ {J : α → TwistedJets (twistForm q) imaginaryForms he} {J₀}, Tendsto J 𝓕 (𝓝 J₀) →
      Tendsto (fun a => C * ‖J a - J₀‖ₑ) 𝓕 (𝓝 0) := fun {J J₀} hJ => by
    have h1 : Tendsto (fun a => ‖J a - J₀‖ₑ) 𝓕 (𝓝 0) := by
      simpa only [edist_eq_enorm_sub] using tendsto_iff_edist_tendsto_0.1 hJ
    simpa using ENNReal.Tendsto.const_mul h1 (Or.inr ENNReal.coe_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (hlim hJ).add (hlim hK)) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hw, hl] with a hw hl
  have hm : ∀ (L : FormSpace →L[ℝ] FormPair) (J : TwistedJets (twistForm q) imaginaryForms he),
      AEStronglyMeasurable (fun x => L (J.1.1 x).1) (frameVolume e) := fun L J =>
    L.continuous.comp_aestronglyMeasurable
      (continuous_fst.comp_aestronglyMeasurable (Lp.aestronglyMeasurable J.1.1))
  have h1 : ((fun x => toPair (w a x, l a x)) - fun x => toPair (w₀ x, l₀ x))
      =ᵐ[(frameVolume e).restrict O] fun x => (toPair ∘L .inl ℝ _ _) ((J a - J₀).1.1 x).1 +
        (toPair ∘L .inr ℝ _ _) ((K a - K₀).1.1 x).1 := by
    refine (ae_restrict_iff' hO.measurableSet).2 ?_
    filter_upwards [hw, hw₀, hl, hl₀, Lp.coeFn_sub (J a).1.1 J₀.1.1,
      Lp.coeFn_sub (K a).1.1 K₀.1.1] with x h1 h2 h3 h4 h5 h6 hx
    have h7 : ((J a - J₀).1.1 x).1 = w a x - w₀ x := by
      rw [← h1 hx, ← h2 hx]
      exact congrArg Prod.fst h5
    have h8 : ((K a - K₀).1.1 x).1 = l a x - l₀ x := by
      rw [← h3 hx, ← h4 hx]
      exact congrArg Prod.fst h6
    rw [h7, h8]
    refine (map_sub toPair (w a x, l a x) (w₀ x, l₀ x)).symm.trans (Eq.trans ?_
      (map_add toPair (w a x - w₀ x, 0) (0, l a x - l₀ x)))
    rw [Prod.mk_add_mk, add_zero, zero_add, Prod.mk_sub_mk]
  rw [eLpNorm_congr_ae h1]
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    ((eLpNorm_add_le (hm _ _) (hm _ _) (by norm_num)).trans (add_le_add ?_ ?_))
  · refine (eLpNorm_congr_norm_ae (ae_of_all _ fun x => ?_)).trans_le (hC (J a - J₀))
    exact WithLp.norm_toLp_fst 2 FormSpace FormSpace _
  · refine (eLpNorm_congr_norm_ae (ae_of_all _ fun x => ?_)).trans_le (hC (K a - K₀))
    exact WithLp.norm_toLp_snd 2 FormSpace FormSpace _

variable (he A O) in
/-- The jet `J` of a smooth form `w` which solves the equation in the slice on `O`, and a jet `K`
with the value `l`, which solves the linearised equation there. -/
structure IsSlicePair (J K : TwistedJets (twistForm q) imaginaryForms he) (w l : M → FormSpace) :
    Prop where
  isSmoothJet : IsSmoothJet J w
  sliceEquation_eq_zero : ∀ x ∈ O, sliceEquation he (0 : Perturbation (I := I) e q) A w x = 0
  isKernelValue : IsKernelValue he (A + components w) O K l

include hA hC in
/-- **Solutions in the slice and elements of the kernel which converge** do so uniformly with their
derivatives on compact sets where the perturbation vanishes. -/
theorem IsSlicePair.eventually_norm_sub_le [T2Space M] (hO : IsOpen O) (hJ : Tendsto J 𝓕 (𝓝 J₀))
    (hK : Tendsto K 𝓕 (𝓝 K₀)) (h : ∀ᶠ a in 𝓕, IsSlicePair he A O (J a) (K a) (w a) (l a))
    (h₀ : IsSlicePair he A O J₀ K₀ w₀ l₀) {L : Set M} (hL : IsCompact L) (hLO : L ⊆ O) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ a in 𝓕, ∀ x ∈ L,
      (‖w a x - w₀ x‖ ≤ ε ∧ ∀ i, ‖frameDeriv e i (w a) x - frameDeriv e i w₀ x‖ ≤ ε) ∧
      ‖l a x - l₀ x‖ ≤ ε ∧ ∀ i, ‖frameDeriv e i (l a) x - frameDeriv e i l₀ x‖ ≤ ε := by
  have hw : ∀ {J K : TwistedJets (twistForm q) imaginaryForms he} {w l : M → FormSpace},
      IsSlicePair he A O J K w l → (∀ᵐ x ∂frameVolume e, x ∈ O → (J.1.1 x).1 = w x) ∧
        ∀ᵐ x ∂frameVolume e, x ∈ O → (K.1.1 x).1 = l x := fun h =>
    ⟨h.isSmoothJet.ae_eq.mono fun x h _ => by rw [h],
      h.isKernelValue.ae_eq.mono fun x h hx => by rw [h hx]⟩
  have hsol : ∀ {J K : TwistedJets (twistForm q) imaginaryForms he} {w l : M → FormSpace}
      (h : IsSlicePair he A O J K w l), _ := fun h =>
    isFrameSolution_pair hA hO h.isSmoothJet.contMDiff h.sliceEquation_eq_zero h.isKernelValue
  obtain ⟨δ, hδ, h1⟩ := (hsol h₀).exists_norm_sub_le
    (isDiracSymbol_pairMap isDiracSymbol_deformationSymbol) he (isQuadraticEquation_pair hA hO) hL
      hLO hε
  have h2 := tendsto_eLpNorm_pair hC hO hJ hK (h.mono fun a ha => (hw ha).1)
    (h.mono fun a ha => (hw ha).2) (hw h₀).1 (hw h₀).2
  filter_upwards [h, h2.eventually (ge_mem_nhds (ENNReal.coe_pos.2 hδ))] with a ha hδa x hx
  obtain ⟨h3, h4⟩ := h1 _ (hsol ha) hδa x hx
  have hpair : ∀ {a b c d : FormSpace}, ‖toPair (a, b) - toPair (c, d)‖ ≤ ε →
      ‖a - c‖ ≤ ε ∧ ‖b - d‖ ≤ ε := fun {a b c d} h =>
    ⟨(WithLp.norm_fst_le _ (toPair (a - c, b - d))).trans h,
      (WithLp.norm_snd_le _ (toPair (a - c, b - d))).trans h⟩
  have hdiff : ∀ {J K : TwistedJets (twistForm q) imaginaryForms he} {w l : M → FormSpace},
      IsSlicePair he A O J K w l → ∀ i, frameDeriv e i (fun x => toPair (w x, l x)) x =
        toPair (frameDeriv e i w x, frameDeriv e i l x) := fun h =>
    frameDeriv_toPair (h.isSmoothJet.contMDiff.mdifferentiableAt (by simp))
      ((h.isKernelValue.contMDiffOn.contMDiffAt (hO.mem_nhds (hLO hx))).mdifferentiableAt (by simp))
  have h5 := fun i =>
    hpair ((congrArg₂ (fun a b => ‖a - b‖) (hdiff ha i) (hdiff h₀ i)).symm.trans_le (h4 i))
  exact ⟨⟨(hpair h3).1, fun i => (h5 i).1⟩, (hpair h3).2, fun i => (h5 i).2⟩

end Limit

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] {Ω : Set Z}
  {n : ℕ} {J K : Z → TwistedJets (twistForm q) imaginaryForms he} {w l : Z → M → FormSpace}

include hA hC in
/-- **Families of solutions in the slice and of elements of the kernel** are regular in the
parameter and the point where the perturbation vanishes. -/
theorem contMDiffOn_sliceFamily [T2Space M] (hO : IsOpen O) (hΩ : IsOpen Ω)
    (hJ : ContDiffOn ℝ n J Ω) (hK : ContDiffOn ℝ n K Ω) (hw : ∀ z ∈ Ω, IsSmoothJet (J z) (w z))
    (h0 : ∀ z ∈ Ω, ∀ x ∈ O, sliceEquation he (0 : Perturbation (I := I) e q) A (w z) x = 0)
    (hl : ∀ z ∈ Ω, IsKernelValue he (A + components (w z)) O (K z) (l z)) :
    ContMDiffOn (𝓘(ℝ, Z).prod I) 𝓘(ℝ, FormSpace) n (fun y => w y.1 y.2) (Ω ×ˢ O) ∧
      ContMDiffOn (𝓘(ℝ, Z).prod I) 𝓘(ℝ, FormSpace) n (fun y => l y.1 y.2) (Ω ×ˢ O) := by
  have hwJ : ∀ z ∈ Ω, ∀ᵐ x ∂frameVolume e, x ∈ O → ((J z).1.1 x).1 = w z x := fun z hz =>
    (hw z hz).ae_eq.mono fun x h _ => by rw [h]
  have hlK : ∀ z ∈ Ω, ∀ᵐ x ∂frameVolume e, x ∈ O → ((K z).1.1 x).1 = l z x := fun z hz =>
    (hl z hz).ae_eq.mono fun x h hx => by rw [h hx]
  have h : ContMDiffOn (𝓘(ℝ, Z).prod I) 𝓘(ℝ, FormPair) n
      (fun y => toPair (w y.1 y.2, l y.1 y.2)) (Ω ×ˢ O) := by
    refine contMDiffOn_family (isDiracSymbol_pairMap isDiracSymbol_deformationSymbol) he
      (isQuadraticEquation_pair hA hO) hΩ (w := fun z x => toPair (w z x, l z x)) (f := fun z =>
        (toPair ∘L .inl ℝ _ _).compLpL 2 (frameVolume e) (jetValue he FormSpace (J z).1) +
        (toPair ∘L .inr ℝ _ _).compLpL 2 (frameVolume e) (jetValue he FormSpace (K z).1)) ?_
      (fun z hz => isFrameSolution_pair hA hO (hw z hz).contMDiff (h0 z hz) (hl z hz))
      (fun z hz => ?_) fun z hz => tendsto_eLpNorm_pair hC hO (hJ.continuousOn z hz)
        (hK.continuousOn z hz) (eventually_mem_nhdsWithin.mono hwJ)
          (eventually_mem_nhdsWithin.mono hlK) (hwJ z hz) (hlK z hz)
    · have h1 := fun (L : FormSpace →L[ℝ] FormPair) => ((L.compLpL 2 (frameVolume e)) ∘L
        jetValue he FormSpace ∘L
          (twistedJets (twistForm q) imaginaryForms he).subtypeL).contDiff (n := n)
      exact ((h1 _).comp_contDiffOn hJ).add ((h1 _).comp_contDiffOn hK)
    · refine (ae_restrict_iff' hO.measurableSet).2 ?_
      filter_upwards [Lp.coeFn_add ((toPair ∘L .inl ℝ _ _).compLpL 2 (frameVolume e)
          (jetValue he FormSpace (J z).1)) ((toPair ∘L .inr ℝ _ _).compLpL 2 (frameVolume e)
          (jetValue he FormSpace (K z).1)),
        (toPair ∘L .inl ℝ _ _).coeFn_compLpL (jetValue he FormSpace (J z).1),
        (toPair ∘L .inr ℝ _ _).coeFn_compLpL (jetValue he FormSpace (K z).1),
        coeFn_jetValue he (J z).1, coeFn_jetValue he (K z).1, hwJ z hz, hlK z hz]
        with x h1 h2 h3 h4 h5 h6 h7 hx
      rw [h1, Pi.add_apply, h2, h3, h4, h5, h6 hx, h7 hx]
      refine (map_add toPair (w z x, 0) (0, l z x)).symm.trans (congrArg toPair ?_)
      rw [Prod.mk_add_mk, add_zero, zero_add]
  exact ⟨(WithLp.fstL 2 ℝ FormSpace FormSpace).contMDiff.comp_contMDiffOn h,
    (WithLp.sndL 2 ℝ FormSpace FormSpace).contMDiff.comp_contMDiffOn h⟩

theorem isKernelValue_zero :
    IsKernelValue he A O (0 : TwistedJets (twistForm q) imaginaryForms he) 0 where
  contMDiffOn := contMDiffOn_const
  ae_eq := (IsSmoothJet.zero (twistForm q) imaginaryForms he).ae_eq.mono fun _ h _ => h
  eq x _ := by
    have h : ∀ k, frameDeriv e k (0 : M → FormSpace) x = 0 := fun k => frameDeriv_fun_const e k 0 x
    simp [h]

include hA hC in
/-- **Families of solutions in the slice** are regular in the parameter and the point where the
perturbation vanishes. -/
theorem contMDiffOn_sliceSolutions [T2Space M] (hO : IsOpen O) (hΩ : IsOpen Ω)
    (hJ : ContDiffOn ℝ n J Ω) (hw : ∀ z ∈ Ω, IsSmoothJet (J z) (w z))
    (h0 : ∀ z ∈ Ω, ∀ x ∈ O, sliceEquation he (0 : Perturbation (I := I) e q) A (w z) x = 0) :
    ContMDiffOn (𝓘(ℝ, Z).prod I) 𝓘(ℝ, FormSpace) n (fun y => w y.1 y.2) (Ω ×ˢ O) :=
  (contMDiffOn_sliceFamily hA hC hO hΩ hJ contDiffOn_const hw h0 fun _ _ => isKernelValue_zero).1

end Kernel

end FurtherProofs.PropertyP
