/-
The linearised equation on a manifold with a long neck and on its halves.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.SliceMap
import Canon.Lemmas.FurtherProofs.PropertyP.Gluing.UniformInverse
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Perturbation

/-!
# The linearised equation and cutting off

The linearised equation is a constant symbol in the derivatives along the frame plus a part of order
zero.  If two connections on framed manifolds agree under an identification where a cut-off does not
vanish, and the perturbations do, then the parts of order zero commute with cutting off.

## Main definitions

* `FurtherProofs.PropertyP.symbolSum`: the symbol in all derivatives.
* `FurtherProofs.PropertyP.slicePotential P ht hA hm hC hd`: the part of order zero.

## Main results

* `FurtherProofs.PropertyP.hasSymbol_sliceDeriv`: the two parts.
* `FurtherProofs.PropertyP.commutesUpTo_slicePotential`: cutting off.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

/-- The symbol of the linearised equation in all derivatives. -/
def symbolSum : (Fin 4 → FormSpace) →L[ℝ] FormSpace :=
  ∑ k, deformationSymbol k ∘L .proj k

theorem symbolSum_apply (a : Fin 4 → FormSpace) :
    symbolSum a = ∑ k, deformationSymbol k (a k) := by
  simp [symbolSum]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] {e' : Fin 4 → (x : N) → TangentSpace I x} {he' : IsLocalFrameOn I E ∞ e' univ}
  {G : Type*} [Group G] [MulAction G M] [MulAction G N] {q : G → ℍ[ℝ]}
  {A : Fin 4 → M → ℍ[ℝ]} {B : Fin 4 → N → ℍ[ℝ]} {j : OpenPartialHomeomorph N M}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N]
  [BorelSpace N] in
/-- The parts of order zero agree under an identification. -/
theorem deformationPotential_comp (hj : IsFrameIdentification e' e j) {x : N} (hx : x ∈ j.source)
    (h : ∀ i, A i (j x) = B i x) :
    deformationPotential he' B x = deformationPotential he A (j x) := by
  have := FiniteDimensional.complete ℝ E
  ext a i : 2
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [deformationPotential_apply_zero, h, hj.frameDivergence_eq (he := he) hx]
  · simp only [deformationPotential_apply_succ, h, hj.structureFunction_eq (he := he) hx]

section Cut

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {χ : N → ℝ} {χ' : M → ℝ} {δ : ℝ}
  {w : M → V}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace N] [BorelSpace N] [IsManifold I ∞ M] [IsManifold I ∞ N]

/-- Smooth functions stay smooth if they are cut off. -/
theorem IsTwistedCutoff.contMDiff_smul_comp (h : IsTwistedCutoff G e' e j δ χ χ')
    (hw : ContMDiff I 𝓘(ℝ, V) ∞ w) : ContMDiff I 𝓘(ℝ, V) ∞ fun x => χ x • w (j x) := fun x => by
  by_cases hx : x ∈ tsupport χ
  · have hs := h.identification.contMDiffOn.contMDiffAt
      (j.open_source.mem_nhds (h.cutoff.tsupport_subset hx))
    exact (h.cutoff.contMDiff x).smul (hw.contMDiffAt.comp x hs)
  · refine (contMDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]

/-- Their derivatives. -/
theorem IsTwistedCutoff.frameDeriv_smul_comp (h : IsTwistedCutoff G e' e j δ χ χ')
    (hw : ContMDiff I 𝓘(ℝ, V) ∞ w) (i : Fin 4) (x : N) :
    frameDeriv e' i (fun x => χ x • w (j x)) x =
      χ x • frameDeriv e i w (j x) + frameDeriv e' i χ x • w (j x) := by
  by_cases hx : x ∈ tsupport χ
  · have hs := h.cutoff.tsupport_subset hx
    rw [← h.identification.frameDeriv_comp hs i (hw.mdifferentiableAt (by simp))]
    exact frameDeriv_fun_smul e' i (h.cutoff.contMDiff.mdifferentiableAt (by simp))
      ((hw.mdifferentiableAt (by simp)).comp x (h.identification.mdifferentiableAt hs))
  · rw [image_eq_zero_of_notMem_tsupport hx, frameDeriv_eq_zero_of_notMem_tsupport e' i hx,
      zero_smul, zero_smul, add_zero]
    exact frameDeriv_eq_zero_of_notMem_tsupport e' i fun h' =>
      hx (tsupport_smul_subset_left χ (fun x => w (j x)) h')

end Cut

section Part

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G]
  (P : Perturbation (I := I) e q) {C : ℝ≥0} (ht : IsTwist e q) (hA : IsConnection I q A)
  (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) (hC : IsEmbedded he q C)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))

/-- The part of order zero of the linearised equation. -/
def slicePotential : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) :=
  twistedField (frameVolume e) _ hm (ht.isTwistedField_deformationPotential hA) ∘L
    twistedValue (twistForm q) imaginaryForms he + perturbationDeriv P hA hC ht hd 0

/-- **The linearised equation** is its symbol plus a part of order zero. -/
theorem hasSymbol_sliceDeriv :
    HasSymbol (sliceDeriv P ht hA hm hC hd 0) symbolSum (slicePotential P ht hA hm hC hd) :=
  fun J => by
  set D := deformationOperator ht hA hm J
  set K := perturbationDeriv P hA hC ht hd 0 J
  set F := fieldMulL (frameVolume e) _ hm (jetValue he FormSpace J.1)
  set S := jetMap he (symbolSum.comp (.snd ℝ FormSpace (Fin 4 → FormSpace))) J.1
  have h1 : (sliceDeriv P ht hA hm hC hd 0 J).1 = D.1 + K.1 := by
    simp [sliceDeriv]
    rfl
  have h2 : (slicePotential P ht hA hm hC hd J).1 = F + K.1 := rfl
  have h3 : D.1 = S + F := by
    refine Lp.ext ?_
    filter_upwards [coeFn_deformationOperator ht hA hm J, Lp.coeFn_add S F,
      coeFn_jetMap he (symbolSum.comp (.snd ℝ FormSpace (Fin 4 → FormSpace))) J.1,
      coeFn_fieldMulL hm (jetValue he FormSpace J.1), coeFn_jetValue he J.1] with x h3 h4 h5 h6 h7
    rw [h3, h4, Pi.add_apply, h5, h6, h7]
    exact congrArg (· + _) (symbolSum_apply _).symm
  refine h1.trans ((congrArg (· + K.1) h3).trans ((add_assoc _ _ _).trans ?_))
  exact congrArg (S + ·) h2.symm

omit [SigmaCompactSpace M] [T2Space M] [Fintype G] in
variable {P} in
/-- Its values at smooth forms. -/
theorem coeFn_slicePotential {J : TwistedJets (twistForm q) imaginaryForms he} {w : M → FormSpace}
    (h : IsSmoothJet J w) : (slicePotential P ht hA hm hC hd J).1 =ᵐ[frameVolume e] fun x =>
      deformationPotential he A x (w x) + selfDualForm (P.deriv A (components w)) x := by
  set K := perturbationDeriv P hA hC ht hd 0 J
  set F := fieldMulL (frameVolume e) _ hm (jetValue he FormSpace J.1)
  have h1 : (slicePotential P ht hA hm hC hd J).1 = F + K.1 := rfl
  have h2 : A + components (0 : M → FormSpace) = A := add_zero A
  rw [h1]
  filter_upwards [Lp.coeFn_add F K.1, coeFn_fieldMulL hm (jetValue he FormSpace J.1),
    coeFn_jetValue he J.1, h.ae_eq, coeFn_perturbationDeriv (P := P) hA hC ht hd (.zero _ _ he) h]
    with x h3 h4 h5 h6 h7
  rw [h3, Pi.add_apply, h4, h5, h6, h7, variationDeriv, h2]

end Part

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I N]
  [SigmaCompactSpace N] {P : Perturbation (I := I) e q}
  {P' : Perturbation (I := I) e' q} {C C' : ℝ≥0} {π : M → ℝ} {π' : N → ℝ} {χ : N → ℝ} {χ' : M → ℝ}
  {δ : ℝ}

/-- **The parts of order zero commute with cutting off** if the connections and the perturbations
agree where the cut-off does not vanish, and it is constant on the fibres on which the perturbations
depend. -/
theorem commutesUpTo_slicePotential (ht : IsTwist e q) (hA : IsConnection I q A)
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) (hC : IsEmbedded he q C)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) (ht' : IsTwist e' q)
    (hB : IsConnection I q B) (hm' : MemLp (deformationPotential he' B) ∞ (frameVolume e'))
    (hC' : IsEmbedded he' q C') (hd' : DenseRange (smoothJet (twistForm q) imaginaryForms he'))
    (hj : IsTwistedCutoff G e' e j δ χ χ') (hP : P.IsLocalOver π) (hP' : P'.IsLocalOver π')
    (hχ' : ∀ x y, π y = π x → χ' y = χ' x) (hχ : ∀ x y, π' y = π' x → χ y = χ x)
    (hPP' : P'.IsCarriedBy P π' j) (hAB : ∀ x, χ x ≠ 0 → ∀ i, A i (j x) = B i x) :
    CommutesUpTo j χ (slicePotential P ht hA hm hC hd)
      (slicePotential P' ht' hB hm' hC' hd') 0 := by
  obtain ⟨K, -, hK⟩ := hj.exists_cutJets (r := twistForm q) (V₀ := imaginaryForms) ht' he he'
  obtain ⟨F, -, hF⟩ := hj.exists_cutLp (s := twistForm q) (W₀ := imaginaryForms)
  let K₁ : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
    TwistedJets (twistForm q) imaginaryForms he' := K
  let F₁ : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e') := F
  have key : ∀ J, slicePotential P' ht' hB hm' hC' hd' (K₁ J) =
      F₁ (slicePotential P ht hA hm hC hd J) := by
    refine congrFun (hd.equalizer ((slicePotential P' ht' hB hm' hC' hd').continuous.comp
      K₁.continuous) (F₁.continuous.comp (slicePotential P ht hA hm hC hd).continuous)
      (funext fun w => ?_))
    have hw := isSmoothJet_smoothJet w
    set J := smoothJet (twistForm q) imaginaryForms he w
    have h0 : ∀ x ∉ j.source, χ x = 0 ∧ ∀ i, frameDeriv e' i χ x = 0 := fun x hx =>
      ⟨hj.cutoff.eq_zero hx, fun i => frameDeriv_eq_zero_of_notMem_tsupport e' i fun h' =>
        hx (hj.cutoff.tsupport_subset h')⟩
    have hw' : IsSmoothJet (K₁ J) fun x => χ x • w.1 (j x) := by
      refine ⟨hj.contMDiff_smul_comp hw.contMDiff,
        ⟨fun x => imaginaryForms.smul_mem _ (hw.isCarried.mem _), fun g x => ?_⟩, ?_⟩
      · by_cases hx : x ∈ j.source
        · simp only [hj.left_smul, hj.map_smul g x hx, hw.isCarried.smul, map_smul]
        · simp only [hj.left_smul, hj.cutoff.eq_zero hx, zero_smul, map_zero]
      · filter_upwards [hK J, hj.identification.ae_eq_comp hw.ae_eq] with x h1 h2
        refine h1.trans ?_
        simp only [hj.frameDeriv_smul_comp hw.contMDiff]
        by_cases hx : x ∈ j.source
        · rw [h2 hx]
        · simp [h0 x hx]
    refine Subtype.ext (Lp.ext ?_)
    have h5 := coeFn_slicePotential ht hA hm hC hd (P := P) hw
    filter_upwards [coeFn_slicePotential ht' hB hm' hC' hd' (P := P') hw',
      hF (slicePotential P ht hA hm hC hd J), hj.identification.ae_eq_comp h5] with x h1 h2 h3
    refine h1.trans (Eq.trans ?_ h2.symm)
    by_cases hx : χ x = 0
    · have h4 : ∀ i, P'.deriv B (components fun x => χ x • w.1 (j x)) i x = 0 :=
        hP'.deriv_eq_zero hB hw'.isConnection fun y hy i => by
          simp [components, hχ x y hy, hx]
      rw [hx, zero_smul, zero_smul, map_zero, zero_add]
      ext i : 1
      exact Fin.cases rfl h4 i
    · have hs : ∀ y, π' y = π' x → y ∈ j.source := fun y hy => by_contra fun h' =>
        hx (by rw [← hχ x y hy, hj.cutoff.eq_zero h'])
      have h4 : ∀ i, P'.deriv B (components fun x => χ x • w.1 (j x)) i x =
          χ x • P.deriv A (components w.1) i (j x) := fun i => by
        rw [← hPP'.deriv_eq (a := fun i y => χ' y • components w.1 i y) i hA
          (hw.isConnection.fun_smul hj.cutoff.contMDiff' hj.apply_smul) hB hw'.isConnection
          (hs x rfl) (fun y hy i => hAB y (by rwa [hχ x y hy]) i) fun y hy i => by
            rw [hj.cutoff.apply_eq y (hs y hy)]
            rfl, hP.deriv_smul hA hw.isConnection hj.cutoff.contMDiff' hj.apply_smul
              (hχ' (j x)), hj.cutoff.apply_eq x (hs x rfl)]
      rw [h3 (hs x rfl), deformationPotential_comp (he := he) hj.identification (hs x rfl)
        (hAB x hx), map_smul, smul_add]
      congr 1
      ext i : 1
      refine Fin.cases ?_ (fun i => h4 i) i
      exact (smul_zero (χ x)).symm
  intro J J' F' hJ' hF'
  have h1 : J' = K₁ J := by
    refine Subtype.ext (Subtype.ext (Lp.ext ?_))
    exact hJ'.trans (hK J).symm
  have h2 : F' = F₁ (slicePotential P ht hA hm hC hd J) := by
    refine Subtype.ext (Lp.ext ?_)
    exact hF'.trans (hF _).symm
  have h3 := key J
  rw [zero_mul, h1, h2]
  refine (congrArg norm (sub_eq_zero.2 h3)).trans_le ?_
  exact norm_zero.le

end FurtherProofs.PropertyP
