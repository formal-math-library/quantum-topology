/-
Closed twisted forms and the kernel of the operator on the slices, at a flat connection.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.CovariantCurl
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.LayerOrbit
import Canon.Lemmas.InstantonFloer.Closed.HolonomyFrameBounds.Basic
import Canon.Lemmas.FurtherProofs.PropertyP.Index.RegularTerm
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.MeanOperators

/-!
# The kernel of the operator on the slices

At a flat connection of a closed three-manifold every closed form differs from a harmonic one by the
covariant derivative of a function.  The harmonic twisted forms lie in the kernel of the operator on
the slices of a product.  So the kernel has at least the dimension of the space of closed forms
modulo covariant derivatives.

## Main results

* `FurtherProofs.PropertyP.exists_covDivergence_sub_covDeriv_eq_zero`: harmonic forms.
* `FurtherProofs.PropertyP.le_finrank_ker_sliceOperator`: the dimension of the kernel.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory Module
open FarTopology.InstantonClosed FarTopology.InstantonClosed.Casson
open InstantonFloer.Closed (Form OrientedFrame IsSmoothPair l2Inner)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [T2Space N] [MeasurableSpace N] [BorelSpace N]
  {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o} {B : Form N}

/-- **Forms modulo covariant derivatives at a flat connection**: some covariant derivative has the
divergence of a given form. -/
theorem exists_covAdjoint_sub_covDeriv_eq_zero (hB : InstantonFloer.Closed.IsConnection B)
    (hB0 : ∀ a y, InstantonFloer.Closed.starCurvature f B a y = 0) {v : Form N}
    (hv : InstantonFloer.Closed.IsConnection v) : ∃ u : N → ℍ[ℝ],
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u ∧ (∀ y, (u y).re = 0) ∧
        InstantonFloer.Closed.covAdjoint f B (v - InstantonFloer.Closed.covDeriv f B u) = 0 := by
  have hT := solvableOperator_extendedHessianEnd (e := f) hB
  set T := extendedHessianEnd (e := f) hB with hT_def
  have hK : FiniteDimensional ℝ (LinearMap.ker (T - (0 : ℝ) • LinearMap.id)) :=
    hT.toRegularOperator.finiteDimensional_ker_sub 0
  obtain ⟨k, hk, r, hr, hkr⟩ := (LinearMap.ker
    (T - (0 : ℝ) • LinearMap.id)).exists_add_mem_mem_orthogonal (formField f v hv)
  have hk0 : T k = 0 := by simpa using hk
  obtain ⟨w, hw, -⟩ := hT.exists_apply_sub_eq 0 (f := r) fun z hz => by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).1 hr z (by simpa using hz)
  rw [zero_smul, sub_zero] at hw
  obtain ⟨hu, hu0, hb⟩ := isSmoothPair_toPair w
  set u := (toPair w).1
  set b := (toPair w).2
  have hdu := isConnection_covDeriv_of_smooth (e := f) hB hu hu0
  have hV : InstantonFloer.Closed.IsConnection (v - InstantonFloer.Closed.covDeriv f B u) :=
    fun a => ⟨(hv a).1.sub (hdu a).1, fun x => by simp [(hv a).2 x, (hdu a).2 x]⟩
  have hd : ∀ a y, f.deriv a (0 : N → ℍ[ℝ]) y = 0 := fun a =>
    frameDeriv_fun_const f.toFun a (0 : ℍ[ℝ])
  have h0 : ∀ a y, InstantonFloer.Closed.covDeriv f B 0 a y = 0 := fun a y => by
    simp [InstantonFloer.Closed.covDeriv, hd, Ring.lie_def]
  have h1 : formField f _ hV = k + T (formField f b hb) := by
    have h2 := congrArg toPair hkr
    rw [← hw, toPair_formField, map_add, toPair_extendedHessianEnd] at h2
    have h3 : 0 = (toPair k).1 + InstantonFloer.Closed.covAdjoint f B b := congrArg Prod.fst h2
    have h4 : ∀ a y, v a y = (toPair k).2 a y + (InstantonFloer.Closed.covDeriv f B u a y +
      InstantonFloer.Closed.starCovCurl f B b a y) := fun a y =>
        congrFun (congrFun (congrArg Prod.snd h2) a) y
    refine toPair_injective ?_
    rw [toPair_formField, map_add, toPair_extendedHessianEnd, toPair_formField]
    refine Prod.ext h3 (funext fun a => funext fun y => ?_)
    show v a y - InstantonFloer.Closed.covDeriv f B u a y = (toPair k).2 a y +
      (InstantonFloer.Closed.covDeriv f B 0 a y + InstantonFloer.Closed.starCovCurl f B b a y)
    rw [h0, h4]
    abel
  refine ⟨u, hu, hu0, covAdjoint_eq_zero_of_forall_l2Inner hB hV fun η hη hη0 => ?_⟩
  have hdη := isConnection_covDeriv_of_smooth (e := f) hB hη hη0
  have h2 : ∀ a y, InstantonFloer.Closed.starCovCurl f B
      (InstantonFloer.Closed.covDeriv f B η) a y = 0 := fun a y => by
    rw [starCovCurl_covDeriv_eq_lie hB hη hη0, hB0, Ring.lie_def, zero_mul, mul_zero, sub_zero]
  have hη1 : IsSmoothPair (η, (0 : Form N)) := ⟨hη, hη0, fun a => ⟨contMDiff_const, fun _ => rfl⟩⟩
  have h3 : T (ofPair f _ hη1) = formField f _ hdη := toPair_injective <| by
    rw [toPair_extendedHessianEnd, toPair_ofPair, toPair_formField]
    refine Prod.ext (funext fun y => ?_) (funext fun a => funext fun y => ?_)
    · simp [InstantonFloer.Closed.extendedHessian, InstantonFloer.Closed.covAdjoint, hd,
        Ring.lie_def]
    · simp [InstantonFloer.Closed.extendedHessian, InstantonFloer.Closed.starCovCurl, hd,
        Ring.lie_def]
  have h4 : ⟪T (formField f b hb), formField f _ hdη⟫ = 0 := by
    rw [hT.isSymmetric, inner_formField, toPair_extendedHessianEnd, toPair_formField]
    simp [InstantonFloer.Closed.extendedHessian, h0, h2, l2Inner]
  have h5 : l2Inner f (v - InstantonFloer.Closed.covDeriv f B u)
      (InstantonFloer.Closed.covDeriv f B η) = ⟪formField f _ hV, formField f _ hdη⟫ := by
    rw [inner_formField, toPair_formField]
  rw [h5, h1, inner_add_left, h4, ← h3, ← hT.isSymmetric, hk0, inner_zero_left, add_zero]

variable {G : Type*} [Group G] [MulAction G N] [Fintype G] {q : G → ℍ[ℝ]}
  (ht : IsTwist f.toFun q) (hB : IsConnection (𝓡 3) q B)
  (hB0 : ∀ i k y, curvature f.isFrame B i k y = 0)
include ht hB hB0

/-- **Twisted forms modulo covariant derivatives at a flat connection.** -/
theorem exists_covDivergence_sub_covDeriv_eq_zero {v : Form N} (hv : IsConnection (𝓡 3) q v) :
    ∃ u : N → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u ∧ (∀ y, (u y).re = 0) ∧ IsTwisted q u ∧
      ∀ y, covDivergence f.isFrame B (v - covDeriv f.toFun B u) y = 0 := by
  obtain ⟨u, hu, hu0, h⟩ := exists_covAdjoint_sub_covDeriv_eq_zero hB.closed
    (fun a y => hB0 (a + 1) (a + 2) y) hv.closed
  refine ⟨twistedMean q u, ht.contMDiff_twistedMean hu, re_twistedMean ht.ne_zero hu0,
    ht.isTwisted_twistedMean u, fun y => ?_⟩
  have hdu := isConnection_covDeriv_of_smooth (e := f) hB.closed hu hu0
  have h1 : (fun i => twistedMean q ((v - InstantonFloer.Closed.covDeriv f B u) i)) =
      v - covDeriv f.toFun B (twistedMean q u) := funext fun i => by
    have h2 := twistedMean_add (q := q) ((v - InstantonFloer.Closed.covDeriv f B u) i)
      (InstantonFloer.Closed.covDeriv f B u i)
    simp only [Pi.sub_apply, sub_add_cancel] at h2
    rw [(hv i).2.2.twistedMean_eq ht.ne_zero, ← ht.covDeriv_twistedMean hB hu] at h2
    exact funext fun y => eq_sub_of_add_eq (congrFun h2 y).symm
  have h3 := ht.covAdjoint_twistedMean hB (b := v - InstantonFloer.Closed.covDeriv f B u)
    fun i => (hv i).1.sub (hdu i).1
  rw [h1, h] at h3
  have h4 : -covDivergence f.isFrame B (v - covDeriv f.toFun B (twistedMean q u)) y = 0 :=
    (congrFun h3 y).trans (by simp [twistedMean, translate])
  exact neg_eq_zero.1 h4

omit hB0 in
/-- **Harmonic twisted forms lie in the kernel** of the operator on the slices. -/
theorem exists_smoothJet_mem_ker {h : Form N} (hh : IsConnection (𝓡 3) q h)
    (hd : ∀ y, covDivergence f.isFrame B h y = 0)
    (hc : ∀ i y, covExtDeriv f.isFrame B h (i + 1) (i + 2) y = 0) :
    ∃ w : ↥(smoothTwisted (twistForm q) imaginaryForms f.isFrame), w.1 = toForm (Fin.cons 0 h) ∧
      smoothJet (twistForm q) imaginaryForms f.isFrame w ∈
        (perturbed (twistedValue (twistForm q) imaginaryForms f.isFrame)
          (sliceOperator ht f.isFrame) (connectionTerm ht f.isFrame hB)).ker := by
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, FormSpace) ∞ (toForm (Fin.cons 0 h)) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm.contDiff.comp_contMDiff
      (contMDiff_pi_space.2 fun i => Fin.cases contMDiff_const (fun i => (hh i).1) i)
  have h2 : IsCarried (twistForm q) imaginaryForms (toForm (Fin.cons 0 h)) :=
    ⟨fun y i => Fin.cases rfl (fun i => (hh i).2.1 y) i, fun g y => by
      ext i : 1
      refine Fin.cases ?_ (fun i => (hh i).2.2 g y) i
      simp [toForm]⟩
  set w : ↥(smoothTwisted (twistForm q) imaginaryForms f.isFrame) :=
    ⟨_, mem_smoothTwisted ht (isTwistedSymbol_sliceSymbol ht).source h1 h2⟩
  refine ⟨w, rfl, LinearMap.mem_ker.2 (Subtype.ext (Lp.ext ?_))⟩
  have hw := isSmoothJet_smoothJet w
  set L := smoothJet (twistForm q) imaginaryForms f.isFrame w
  filter_upwards [coeFn_sliceOperator ht f.isFrame hw, hw.coeFn_twistedValue,
    coeFn_twistedField (hB.memLp_top_sliceBracket f.isFrame)
      (hB.isTwistedField_sliceBracket ht.ne_zero) (twistedValue _ _ f.isFrame L),
    Lp.coeFn_add (sliceOperator ht f.isFrame L).1
      (connectionTerm ht f.isFrame hB (twistedValue _ _ f.isFrame L)).1,
    Lp.coeFn_zero FormSpace 2 (frameVolume f.toFun)] with y a1 a2 a3 a4 a5
  refine (a4.trans ?_).trans a5.symm
  have a6 := sliceAt_add_sliceBracket f.isFrame B hw.contMDiff y
  rw [Pi.add_apply, a1]
  refine (congrArg (_ + ·) (a3.trans (by rw [a2]))).trans (a6.trans ?_)
  ext i : 1
  refine Fin.cases (hd y) (fun i => ?_) i
  have a7 : covDeriv f.toFun B (components w.1 0) i y = 0 := by
    have a8 : frameDeriv f.toFun i (components w.1 0) y = 0 :=
      frameDeriv_fun_const f.toFun i (0 : ℍ[ℝ]) y
    simp [covDeriv, a8, w, components, Ring.lie_def]
  exact (congrArg₂ (· - ·) (hc i y) a7).trans (sub_zero 0)

/-- **The kernel of the operator on the slices at a flat connection** has at least the dimension of
the closed twisted forms modulo covariant derivatives. -/
theorem le_finrank_ker_sliceOperator {n : ℕ} (v : Fin n → Form N)
    (hv : ∀ m, IsConnection (𝓡 3) q (v m))
    (hvd : ∀ m i k y, covExtDeriv f.isFrame B (v m) i k y = 0)
    (hv0 : ∀ (c : Fin n → ℝ) (u : N → ℍ[ℝ]), ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u → (∀ y, (u y).re = 0) →
      IsTwisted q u → (∀ i y, ∑ m, c m • v m i y = covDeriv f.toFun B u i y) → c = 0) :
    n ≤ finrank ℝ (perturbed (twistedValue (twistForm q) imaginaryForms f.isFrame)
      (sliceOperator ht f.isFrame) (connectionTerm ht f.isFrame hB)).ker := by
  choose u hu hu0 huq hud using fun m => exists_covDivergence_sub_covDeriv_eq_zero ht hB hB0 (hv m)
  have hdu' := fun m => isConnection_covDeriv_of_smooth (e := f) hB.closed (hu m) (hu0 m)
  have hdu : ∀ m, IsConnection (𝓡 3) q (covDeriv f.toFun B (u m)) := fun m i =>
    ⟨(hdu' m i).1, (hdu' m i).2, ((huq m).frameDeriv ht ((hu m).mdifferentiable (by simp)) i).add
      ((hB i).2.2.lie ht.ne_zero (huq m))⟩
  have hc : ∀ m i y, covExtDeriv f.isFrame B (v m - covDeriv f.toFun B (u m)) (i + 1) (i + 2) y =
      0 := fun m i y => by
    have h1 := starCovCurl_add_smul (e := f) (A := B) (hv m).closed (hdu' m) (-1) i y
    rw [starCovCurl_covDeriv_eq_lie hB.closed (hu m) (hu0 m), neg_one_smul, neg_one_smul,
      ← sub_eq_add_neg] at h1
    refine h1.trans ?_
    rw [show InstantonFloer.Closed.starCovCurl f B (v m) i y = 0 from hvd m _ _ y,
      show InstantonFloer.Closed.starCurvature f B i y = 0 from hB0 _ _ y, Ring.lie_def, zero_mul,
      mul_zero, sub_zero, neg_zero, add_zero]
  choose w hw hwk using fun m => exists_smoothJet_mem_ker ht hB ((hv m).sub (hdu m)) (hud m) (hc m)
  have := completeSpace_frameSobolevJets (V := FormSpace) f.isFrame
  have : CompleteSpace ↥(twistedJets (twistForm q) imaginaryForms f.isFrame) :=
    (isClosed_twistedJets f.isFrame imaginaryForms.closed_of_finiteDimensional).completeSpace_coe
  have hT := compactResolvent_perturbed (compactResolvent_sliceOperator ht f.isFrame)
    (connectionTerm_mem_symmOps ht f.isFrame hB)
  set T := perturbed (twistedValue (twistForm q) imaginaryForms f.isFrame)
    (sliceOperator ht f.isFrame) (connectionTerm ht f.isFrame hB)
  have h1 := hT.finiteDimensional_map_ker
  have h2 : FiniteDimensional ℝ T.ker :=
    (Submodule.equivMapOfInjective _ hT.injective T.ker).symm.finiteDimensional
  have h3 : LinearIndependent ℝ fun m => (⟨_, hwk m⟩ : T.ker) :=
    Fintype.linearIndependent_iff.2 fun c hc => by
      have h4 : smoothJet (twistForm q) imaginaryForms f.isFrame (∑ m, c m • w m) = 0 := by
        simpa using congrArg Subtype.val hc
      have h5 := isSmoothJet_smoothJet (∑ m, c m • w m)
      rw [h4] at h5
      have h6 : ∀ i y, ∑ m, c m • (v m i y - covDeriv f.toFun B (u m) i y) = 0 := fun i y => by
        have h7 := congrArg (fun a : FormSpace => a i.succ)
          (congrFun (h5.eq (.zero (twistForm q) imaginaryForms f.isFrame)) y)
        simpa [hw, toForm] using h7
      have h7 : ∀ m, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => c m • u m y := fun m =>
        (c m • ContinuousLinearMap.id ℝ ℍ[ℝ]).contDiff.comp_contMDiff (hu m)
      refine congrFun (hv0 c (fun y => ∑ m, c m • u m y) (contMDiff_finsetSum fun m _ => h7 m)
        (fun y => ?_) (fun g y => ?_) fun i y => ?_)
      · rw [← realPart_apply, map_sum]
        exact Finset.sum_eq_zero fun m _ => by rw [map_smul, realPart_apply, hu0, smul_zero]
      · simp only [huq _ g y, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
      · have h8 : ∀ m, frameDeriv f.toFun i (fun y => c m • u m y) y =
            c m • frameDeriv f.toFun i (u m) y := fun m =>
          frameDeriv_clm_apply f.toFun i (c m • ContinuousLinearMap.id ℝ ℍ[ℝ])
            ((hu m).mdifferentiableAt (by simp))
        have h9 := h6 i y
        simp only [smul_sub, Finset.sum_sub_distrib, sub_eq_zero] at h9
        rw [h9, covDeriv, frameDeriv_sum _ _ fun m _ => h7 m]
        simp only [h8, covDeriv, Ring.lie_def, Finset.mul_sum, Finset.sum_mul, smul_add, smul_sub,
          mul_smul_comm, smul_mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simpa using h3.fintype_card_le_finrank

end FurtherProofs.PropertyP
