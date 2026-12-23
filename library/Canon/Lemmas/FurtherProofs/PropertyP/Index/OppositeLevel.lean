/-
The levels of connections on the slices for the opposite frame.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Flow.Negative
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.ReversedTerm
import Canon.Lemmas.FurtherProofs.PropertyP.Index.OppositeFlow
import Canon.Lemmas.FurtherProofs.PropertyP.Index.ScalarTerm
import Canon.Lemmas.FurtherProofs.PropertyP.Index.SliceLevel

/-!
# Levels for the opposite frame

With the opposite frame a three-manifold has the opposite orientation, and the operators on the
slices and the Chern-Simons function change their signs.  So the levels do, too.

## Main results

* `FurtherProofs.PropertyP.exists_intertwines_neg_frame`: the operators on the slices.
* `FurtherProofs.PropertyP.SliceTerm.level_neg`: the levels.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace ENNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame chernSimons)

section Hilbert

variable {X 𝓗 X' 𝓗' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X']
  [NormedAddCommGroup 𝓗'] [InnerProductSpace ℝ 𝓗'] [CompleteSpace 𝓗']
  {j T : X →L[ℝ] 𝓗} {j' T' : X' →L[ℝ] 𝓗'} {U : 𝓗 ≃ₗᵢ[ℝ] 𝓗'} {K L : 𝓗 →L[ℝ] 𝓗}
  {K' L' : 𝓗' →L[ℝ] 𝓗'}

omit [CompleteSpace X] [CompleteSpace 𝓗] [CompleteSpace X'] [CompleteSpace 𝓗'] in
/-- Negative operators without kernel. -/
theorem injective_perturbed_neg (hT' : CompactResolvent j' T') (hi : Intertwines j (-T) j' T' U 0)
    (hK : ∀ v, K' (U v) = -U (K v)) (h : Function.Injective (perturbed j T K)) :
    Function.Injective (perturbed j' T' K') := by
  refine (injective_iff_map_eq_zero _).2 fun a' ha => ?_
  obtain ⟨a, h1⟩ := hi.inv a'
  obtain ⟨a'', h2, h3⟩ := hi.map a
  obtain rfl : a'' = a' := hT'.injective (h2.trans h1.symm)
  rw [perturbed_apply, h3, h1, hK, _root_.zero_apply, add_zero, _root_.neg_apply, map_neg,
    ← neg_add, neg_eq_zero, ← map_add, ← perturbed_apply] at ha
  have h4 := (injective_iff_map_eq_zero _).1 h a (U.map_eq_zero_iff.1 ha)
  refine hT'.injective ?_
  rw [h1, h4, map_zero, map_zero, map_zero]

omit [CompleteSpace 𝓗] [CompleteSpace 𝓗'] in
theorem neg_smul_id_apply (U : 𝓗 ≃ₗᵢ[ℝ] 𝓗') (δ : ℝ) (v : 𝓗) :
    (-δ • ContinuousLinearMap.id ℝ 𝓗') (U v) = -U ((δ • ContinuousLinearMap.id ℝ 𝓗) v) := by
  simp

end Hilbert

section Frame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N]
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}

section Jets

variable {ι : Type*} [Fintype ι] {e e' : ι → (x : N) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
  (h : e' = fun i y => -e i y)
include h

/-- Weak derivatives along the opposite frame. -/
theorem isWeakFrameDeriv_neg_frame {i : ι} {f g : N → V} (hw : IsWeakFrameDeriv he i f g) :
    IsWeakFrameDeriv he' i f fun x => -g x := by
  have := FiniteDimensional.complete ℝ E
  subst h
  intro w hw1 hw2
  obtain ⟨h1, h2, h3⟩ := hw w hw1 hw2
  have h4 : ∀ x, (frameDeriv (fun i y => -e i y) i w x + frameDivergence he' i x * w x) • f x =
      -((frameDeriv e i w x + frameDivergence he i x * w x) • f x) := fun x => by
    simp only [frameDeriv_neg_frame, frameDivergence, structureFunction_neg_frame he he',
      Finset.sum_neg_distrib, neg_mul, ← neg_add, neg_smul]
  simp only [frameVolume_neg_frame he, h4, smul_neg, integral_neg, neg_neg]
  exact ⟨h1.neg, h2.neg, neg_eq_iff_eq_neg.2 h3⟩

/-- Twisted functions of class `L²_1` for the opposite frame. -/
theorem exists_jet_neg_frame {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V} (J : ↥(twistedJets r V₀ he)) :
    ∃ J' : ↥(twistedJets r V₀ he'), (J'.1.1 : N → V × (ι → V)) =ᵐ[frameVolume e]
      fun x => ((J.1.1 x).1, fun i => -(J.1.1 x).2 i) := by
  have hv : frameVolume e' = frameVolume e := by rw [h, frameVolume_neg_frame he]
  let L : V × (ι → V) →L[ℝ] V × (ι → V) :=
    (ContinuousLinearMap.fst ℝ V (ι → V)).prod (-ContinuousLinearMap.snd ℝ V (ι → V))
  have hF : MemLp (L ∘ J.1.1) 2 (frameVolume e') := by
    rw [hv]
    exact L.comp_memLp' (Lp.memLp J.1.1)
  have hF' : (hF.toLp _ : N → V × (ι → V)) =ᵐ[frameVolume e'] L ∘ J.1.1 := hF.coeFn_toLp
  obtain ⟨j, hj, hjr⟩ := J.2
  refine ⟨⟨⟨hF.toLp _, fun i => ?_⟩, L ∘ j, hF'.trans ?_, fun x => ?_, fun g x => ?_⟩, ?_⟩
  · exact (isWeakFrameDeriv_neg_frame he he' h (J.1.2 i)).congr
      (hF'.mono fun x hx => (congrArg Prod.fst hx).symm)
      (hF'.mono fun x hx => (congrFun (congrArg Prod.snd hx) i).symm)
  · rw [hv]
    exact hj.mono fun x hx => congrArg L hx
  · have h1 := mem_jetSubspace.1 (hjr.mem x)
    exact mem_jetSubspace.2 ⟨h1.1, fun i => V₀.neg_mem (h1.2 i)⟩
  · show L (j (g • x)) = jetAction r g (L (j x))
    rw [hjr.smul]
    exact Prod.ext rfl (funext fun i => (map_neg (r g) _).symm)
  · exact hF'.filter_mono (congrArg ae hv).ge

end Jets

variable [CompactSpace N] [T2Space N] [Fintype G] {e e' : Fin 3 → (x : N) → TangentSpace I x}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N]
  [BoundarylessManifold I N] [CompactSpace N] [T2Space N] [Fintype G] in
/-- Twisted functions do not depend on the name of the measure. -/
theorem exists_isometry_of_measure_eq {X V : Type*} [MeasurableSpace X] [MulAction G X]
    {μ ν : Measure X} (h : ν = μ) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (r : G → V →L[ℝ] V) (V₀ : Submodule ℝ V) :
    ∃ U : ↥(twistedLp r V₀ 2 μ) ≃ₗᵢ[ℝ] ↥(twistedLp r V₀ 2 ν), ∀ w, (U w).1 =ᵐ[μ] w.1 := by
  subst h
  exact ⟨.refl ℝ _, fun w => .rfl⟩

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N] [Fintype G] in
/-- The part of order zero of the operators on the slices for the opposite frame. -/
theorem halfField_add_sliceField_neg_frame (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (h : e' = fun i y => -e i y) (y : N) :
    halfField he' sliceSymbol y + sliceField he' y =
      -(halfField he sliceSymbol y + sliceField he y) := by
  have := FiniteDimensional.complete ℝ E
  subst h
  rw [sliceField, sliceField, add_sub_cancel, add_sub_cancel]
  refine ContinuousLinearMap.ext fun a => ?_
  rw [_root_.neg_apply, deformationPotential_cylinderFrame he',
    deformationPotential_cylinderFrame he]
  ext i : 1
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [frameDivergence, structureFunction_neg_frame he he']
  · simp [structureFunction_neg_frame he he']

/-- **The operators on the slices for the opposite frame** are minus the given ones. -/
theorem exists_intertwines_neg_frame (ht : IsTwist e q) (ht' : IsTwist e' q)
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (h : e' = fun i y => -e i y) :
    ∃ U : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e)) ≃ₗᵢ[ℝ]
        ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e')),
      (∀ w, (U w).1 =ᵐ[frameVolume e] w.1) ∧
      Intertwines (twistedValue (twistForm q) imaginaryForms he) (-sliceOperator ht he)
        (twistedValue (twistForm q) imaginaryForms he') (sliceOperator ht' he') U 0 := by
  have := FiniteDimensional.complete ℝ E
  have hv : frameVolume e' = frameVolume e := by rw [h, frameVolume_neg_frame he]
  have hv' : ae (frameVolume e') = ae (frameVolume e) := congrArg ae hv
  obtain ⟨U, hU⟩ := exists_isometry_of_measure_eq hv (twistForm q) imaginaryForms
  have key : ∀ (J : ↥(twistedJets (twistForm q) imaginaryForms he))
      (J' : ↥(twistedJets (twistForm q) imaginaryForms he')),
      (fun x => (J'.1.1 x).1) =ᵐ[frameVolume e] (fun x => (J.1.1 x).1) →
      twistedValue (twistForm q) imaginaryForms he' J' =
        U (twistedValue (twistForm q) imaginaryForms he J) := fun J J' hJ =>
    Subtype.ext (Lp.ext (by
      have h1 := SeibergWitten.coeFn_jetValue he' J'.1
      rw [Filter.EventuallyEq, hv'] at h1 ⊢
      filter_upwards [h1, hJ, hU (twistedValue (twistForm q) imaginaryForms he J),
        SeibergWitten.coeFn_jetValue he J.1] with x h1 h2 h3 h4
      exact h1.trans (h2.trans (h4.symm.trans h3.symm))))
  refine ⟨U, hU, fun J => ?_, fun J' => ?_⟩
  · obtain ⟨J', hJ'⟩ := exists_jet_neg_frame he he' h J
    refine ⟨J', key J J' (hJ'.mono fun x hx => ?_), Subtype.ext (Lp.ext ?_)⟩
    · have h1 := congrArg Prod.fst hx
      exact h1
    have h1 := coeFn_sliceOperator_jet ht' he' J'
    rw [Filter.EventuallyEq, hv'] at h1 ⊢
    filter_upwards [h1, hJ', hU (-sliceOperator ht he J + 0), coeFn_sliceOperator_jet ht he J,
      Lp.coeFn_neg (sliceOperator ht he J).1] with x h1 h2 h3 h4 h5
    refine h1.trans (Eq.trans ?_ h3.symm)
    rw [add_zero]
    refine Eq.trans ?_ (h5.trans (congrArg Neg.neg h4)).symm
    rw [h2, halfField_add_sliceField_neg_frame he he' h, neg_add (∑ _, _)]
    simp only [map_neg, Finset.sum_neg_distrib, _root_.neg_apply]
  · obtain ⟨J, hJ⟩ := exists_jet_neg_frame he' he (by rw [h]; simp) J'
    exact ⟨J, key J J' ((hJ.filter_mono hv'.ge).mono fun x hx => (congrArg Prod.fst hx).symm)⟩

variable {he : IsLocalFrameOn I E ∞ e univ} {he' : IsLocalFrameOn I E ∞ e' univ}
  {S : SliceTerm he q} {S' : SliceTerm he' q} {β : Fin 3 → N → ℍ[ℝ]}
  {U : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e)) ≃ₗᵢ[ℝ]
    ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e'))}

/-- The part of the operators which belongs to a connection and a term, for the opposite frame. -/
theorem connectionTerm_add_operator_neg (ht : IsTwist e q) (ht' : IsTwist e' q)
    (h : e' = fun i y => -e i y) (hS : ∀ A a, S'.deriv (-A) (-a) = S.deriv A a)
    (hU : ∀ w, (U w).1 =ᵐ[frameVolume e] w.1) (hβ : IsConnection I q β)
    (v : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume e))) :
    (connectionTerm ht' he' hβ.neg + S'.operator hβ.neg) (U v) =
      -U ((connectionTerm ht he hβ + S.operator hβ) v) := by
  have hv' : ae (frameVolume e') = ae (frameVolume e) := by rw [h, frameVolume_neg_frame he]
  set K := connectionTerm ht he hβ + S.operator hβ
  set K' := connectionTerm ht' he' hβ.neg + S'.operator hβ.neg
  refine (SliceTerm.denseRange_smoothForm (he := he) ht).induction_on
    (p := fun v => K' (U v) = -U (K v)) v
    (isClosed_eq (K'.continuous.comp U.continuous) (U.continuous.comp K.continuous).neg)
    fun w => Subtype.ext (Lp.ext ?_)
  have hw : w.1 ∈ smoothTwisted (twistForm q) imaginaryForms he' := by
    obtain ⟨J, hJ⟩ := w.2
    exact mem_smoothTwisted ht' (isTwistedSymbol_sliceSymbol ht').source hJ.contMDiff
      hJ.isCarried
  set u := SliceTerm.smoothForm he q w
  have hu : u.1 =ᵐ[frameVolume e] w.1 := SliceTerm.coeFn_smoothForm w
  have h1 : (S'.operator hβ.neg (U u)).1 =ᵐ[frameVolume e'] S'.formDeriv (-β) w.1 :=
    SliceTerm.coeFn_operator ht' hβ.neg hw (((hU u).trans hu).filter_mono hv'.le)
  have h2 := coeFn_connectionTerm ht' he' hβ.neg (U u)
  have h3 := Lp.coeFn_add (connectionTerm ht' he' hβ.neg (U u)).1 (S'.operator hβ.neg (U u)).1
  have h4 := Lp.coeFn_neg (U (K u)).1
  rw [Filter.EventuallyEq, hv'] at h1 h2 h3 h4 ⊢
  filter_upwards [h1, h2, h3, h4, hU u, hU (K u), hu, coeFn_connectionTerm ht he hβ u,
    SliceTerm.coeFn_operator (S := S) ht hβ w.2 hu,
    Lp.coeFn_add (connectionTerm ht he hβ u).1 (S.operator hβ u).1]
    with y h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have h11 : sliceBracket (-β) y (w.1 y) = -sliceBracket β y (w.1 y) := by
    have h12 : toForm (Fin.cons 0 (-β)) y = -toForm (Fin.cons 0 β) y := by
      ext i : 1
      exact Fin.cases (by simp [toForm]) (fun i => rfl) i
    rw [sliceBracket, sliceBracket, h12, map_neg, _root_.neg_apply]
  have h12 : S'.formDeriv (-β) w.1 y = -S.formDeriv β w.1 y := by
    have h13 := S.deriv_smul (-1) hβ (isConnection_succ w.2)
    have h14 := hS β (-fun i => components w.1 i.succ)
    rw [neg_neg, ← neg_one_smul ℝ (fun i : Fin 3 => components w.1 i.succ), h13] at h14
    rw [SliceTerm.formDeriv, h14, selfDualForm_smul, neg_one_smul]
    rfl
  refine h3.trans (Eq.trans ?_ h4.symm)
  rw [Pi.add_apply, h1, h2, h5, h7, h11, h12, ← neg_add]
  refine congrArg Neg.neg (Eq.trans ?_ h6.symm)
  refine Eq.trans ?_ h10.symm
  rw [Pi.add_apply, h8, h9, h7]

end Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N]
  {o o' : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o} {f' : OrientedFrame o'}

/-- **The Chern-Simons function** for the opposite frame. -/
theorem chernSimons_neg_frame (h : f'.toFun = fun i y => -f.toFun i y) (A : Fin 3 → N → ℍ[ℝ]) :
    chernSimons f' (-A) = -chernSimons f A := by
  obtain ⟨e', he', h'⟩ := f'
  obtain rfl : e' = _ := h
  have h1 : InstantonFloer.Closed.starCurvature ⟨_, he', h'⟩ (-A) =
      InstantonFloer.Closed.starCurvature f A :=
    funext fun a => funext fun x => curvature_neg_frame f.isFrame he' A (a + 1) (a + 2) x
  have h2 : ∀ a b : ℍ[ℝ], ⁅-a, -b⁆ = ⁅a, b⁆ := fun a b => by simp [Ring.lie_def]
  have h3 : ∀ B, InstantonFloer.Closed.l2Inner ⟨_, he', h'⟩ (-A) B =
      -InstantonFloer.Closed.l2Inner f A B := fun B => by
    simp only [InstantonFloer.Closed.l2Inner, frameVolume_neg_frame f.isFrame, Pi.neg_apply,
      inner_neg_left, Finset.sum_neg_distrib, integral_neg]
  simp only [chernSimons, h1, h3, Pi.neg_apply, h2, mul_neg]

variable [CompactSpace N] [T2Space N] {G : Type*} [Group G] [MulAction G N] [Fintype G]
  {q : G → ℍ[ℝ]} {β : Fin 3 → N → ℍ[ℝ]} {S : SliceTerm f.isFrame q} {S' : SliceTerm f'.isFrame q}
  {ht : IsTwist f.toFun q} {ht' : IsTwist f'.toFun q} {δ : ℝ}

/-- Operators on the slices without kernel for the opposite frame. -/
theorem injective_sliceOperator_add_neg (h : f'.toFun = fun i y => -f.toFun i y)
    (hδ : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms f.isFrame)
      (sliceOperator ht f.isFrame) (δ • ContinuousLinearMap.id ℝ _))) :
    Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms f'.isFrame)
      (sliceOperator ht' f'.isFrame) (-δ • ContinuousLinearMap.id ℝ _)) := by
  obtain ⟨U, -, hi⟩ := exists_intertwines_neg_frame ht ht' f.isFrame f'.isFrame h
  exact injective_perturbed_neg (compactResolvent_sliceOperator ht' f'.isFrame) hi
    (neg_smul_id_apply U δ) hδ

namespace SliceTerm

theorem HasNoKernel.neg {hβ : IsConnection (𝓡 3) q β} (hk : S.HasNoKernel ht hβ)
    (h : f'.toFun = fun i y => -f.toFun i y) (hS : ∀ A a, S'.deriv (-A) (-a) = S.deriv A a) :
    S'.HasNoKernel ht' hβ.neg := by
  obtain ⟨U, hU, hi⟩ := exists_intertwines_neg_frame ht ht' f.isFrame f'.isFrame h
  exact injective_perturbed_neg (compactResolvent_sliceOperator ht' f'.isFrame) hi
    (connectionTerm_add_operator_neg ht ht' h hS hU hβ) hk

private theorem level_neg_aux {hβ : IsConnection (𝓡 3) q β} (hk : S.HasNoKernel ht hβ)
    (h : f'.toFun = fun i y => -f.toFun i y) (hS : ∀ A a, S'.deriv (-A) (-a) = S.deriv A a)
    {K : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
      ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f.toFun))}
    {K' : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f'.toFun)) →L[ℝ]
      ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f'.toFun))}
    (hK : K ∈ symmOps _) (hK' : K' ∈ symmOps _)
    (hKK' : ∀ (U : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f.toFun)) ≃ₗᵢ[ℝ]
      ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f'.toFun))) v, K' (U v) = -U (K v))
    (hδ : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms f.isFrame)
      (sliceOperator ht f.isFrame) K)) : S'.level ht' K' hβ.neg = -S.level ht K hβ := by
  obtain ⟨U, hU, hi⟩ := exists_intertwines_neg_frame ht ht' f.isFrame f'.isFrame h
  have := completeSpace_frameSobolevJets (V := FormSpace) f.isFrame
  have : CompleteSpace ↥(twistedJets (twistForm q) imaginaryForms f.isFrame) :=
    (isClosed_twistedJets f.isFrame imaginaryForms.closed_of_finiteDimensional).completeSpace_coe
  have := completeSpace_frameSobolevJets (V := FormSpace) f'.isFrame
  have : CompleteSpace ↥(twistedJets (twistForm q) imaginaryForms f'.isFrame) :=
    (isClosed_twistedJets f'.isFrame imaginaryForms.closed_of_finiteDimensional).completeSpace_coe
  have h1 := boundedFlow_neg_of_intertwines (compactResolvent_sliceOperator ht f.isFrame)
    (compactResolvent_sliceOperator ht' f'.isFrame) hi (hKK' U)
    (connectionTerm_add_operator_neg ht ht' h hS hU hβ) hK
    (add_mem_symmOps (connectionTerm_mem_symmOps ht f.isFrame hβ) (operator_mem_symmOps ht hβ))
    hK' (add_mem_symmOps (connectionTerm_mem_symmOps ht' f'.isFrame hβ.neg)
      (operator_mem_symmOps ht' hβ.neg)) hδ hk
  rw [level, level, h1, chernSimons_neg_frame h]
  push_cast
  ring

/-- **The level for the opposite frame.** -/
theorem level_neg {hβ : IsConnection (𝓡 3) q β} (hk : S.HasNoKernel ht hβ)
    (h : f'.toFun = fun i y => -f.toFun i y) (hS : ∀ A a, S'.deriv (-A) (-a) = S.deriv A a)
    (hδ : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms f.isFrame)
      (sliceOperator ht f.isFrame) (δ • ContinuousLinearMap.id ℝ _))) :
    S'.level ht' (-δ • ContinuousLinearMap.id ℝ _) hβ.neg =
      -S.level ht (δ • ContinuousLinearMap.id ℝ _) hβ :=
  level_neg_aux hk h hS (smul_id_mem_symmOps δ) (smul_id_mem_symmOps (-δ))
    (fun U => neg_smul_id_apply U δ) hδ

end SliceTerm

end FurtherProofs.PropertyP
