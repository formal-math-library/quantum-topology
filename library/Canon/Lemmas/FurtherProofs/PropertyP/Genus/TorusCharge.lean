/-
The index of solutions on products of a torus and a covering of the plane.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Finite
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.FlatRegular
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.TorusLevels
import Canon.Lemmas.FurtherProofs.PropertyP.Index.OppositeLevel
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.EvenCharge
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.GluingFamily
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfDegree

/-!
# The index of solutions on products of a torus and a covering of the plane

Let the neck of a half of a twisted space consist of tori with half translations.  Then the charges
of the solutions are even.  On the product of a torus and a covering of the plane the index of the
trivial connection is zero, so the index of a solution is twice its charge, and it is divisible by
four.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsCountData.exists_eq_two_mul`: the charges.
* `FurtherProofs.PropertyP.index_torusHalf`: the index of the trivial connection.
* `FurtherProofs.PropertyP.TwistedHalf.degree_eq_neg_level`,
  `FurtherProofs.PropertyP.TwistedHalf.degree_neg_eq_level`: the degree.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame)

/-! ### The trivial connection -/

section Empty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {P : Perturbation (I := I) e q}
  {ι κ Φ : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]
  {A : Fin 4 → M → ℍ[ℝ]}

/-- Regular solutions without insertions have the index zero. -/
theorem IsRegularInsertion.index_eq_zero [IsEmpty ι] {C : Insertions e G ι κ Φ} {x : ι → M}
    (h : IsRegularInsertion he P C A x)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
    {D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
    (hD : IsLinearization he P A D) : D.toLinearMap.index = 0 := by
  obtain ⟨p, hp, hb⟩ := h
  obtain rfl := hp.isLinearization.eq hd hD
  have h1 : Function.Bijective p.1 := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun J hJ => ?_, fun w => ?_⟩
    · have h2 : (J, (0 : ι → ℍ[ℝ])) = 0 :=
        hb.injective (Prod.ext (by simp [hJ]) (Subsingleton.elim _ _))
      exact congrArg Prod.fst h2
    · obtain ⟨y, hy⟩ := hb.bijective.2 (w, 0)
      exact ⟨y.1, congrArg Prod.fst hy⟩
  exact LinearEquiv.index_eq_zero (e := LinearEquiv.ofBijective p.1.toLinearMap h1)

end Empty

section Torus

variable {k : ℕ} [NeZero k] (Z : PuncturedPlane k) (m : Fin 2 → ℤ)

theorem isComplexField_torusHalf : IsComplexField (torusHalf Z m).toPiece.isLocalFrameOn
    (Fin 2 → ℤˣ) (torusHalf Z m).complexField where
  contMDiff := (torusHalf Z m).contMDiff_complexField
  mul_self := (torusHalf Z m).complexField_mul_self
  smul := (torusHalf Z m).complexField_smul
  exists_bound := (torusHalf Z m).exists_bound
  hasCompactSupport := by
    have h : leftCommutator (torusHalf Z m).toPiece.isLocalFrameOn (torusHalf Z m).complexField =
        0 := funext fun x => leftCommutator_torusPiece m Z.isLocalFrameOn_frame
      (φ := RootSpace.proj)
      RootSpace.contMDiff_proj (fun p => ((RootSpace.isLocalDiffeomorph_proj 𝓘(ℝ, ℂ) ∞
        p).mfderivToContinuousLinearEquiv (by simp)).injective) x
    rw [h]
    exact .zero

/-- **The trivial connection has the index zero** on the product of a torus and a covering of the
plane. -/
theorem index_torusHalf [MeasurableSpace (torusHalf Z m).toPiece]
    [BorelSpace (torusHalf Z m).toPiece] {D : TwistedJets (twistForm pairTwist) imaginaryForms
      (torusHalf Z m).toPiece.isLocalFrameOn →L[ℝ] TwistedLp (twistForm pairTwist) imaginaryForms 2
        (frameVolume (torusHalf Z m).toPiece.frame)}
    (hD : IsLinearization (torusHalf Z m).toPiece.isLocalFrameOn 0 0 D) :
    D.toLinearMap.index = 0 := by
  let C : Insertions (torusHalf Z m).toPiece.frame (Fin 2 → ℤˣ) (Fin 0) (Fin 0) ℂ :=
    ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩
  have hC : C.IsAdmissible (0 : Perturbation (I := 𝓡 4) (torusHalf Z m).toPiece.frame pairTwist) :=
    ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩
  have ht := (torusHalf Z m).toPiece.isTwist
  have h := (isRegularInsertion_torusHalf Z m hC (isConnection_zero _) ⟨0, fun i x => by simp⟩
    (fun i j x => curvature_zero _ i j x) isEmptyElim (isComplexField_torusHalf Z m)).1
  exact h.index_eq_zero (denseRange_smoothJet ht ht.isIsometricAction_twistForm.isTwistedProjection
    (torusHalf Z m).isExhaustion) hD

end Torus

/-! ### Solutions -/

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  [MulAction (Fin 2 → ℤˣ) N] {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]} {ν : Type*}
  {p : ν → (Fin 3 → ℝ) → N}

namespace TwistedHalf

section Charge

variable {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
  {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ} {L : TwistedHalf f A c}
  [MeasurableSpace L.toPiece] [BorelSpace L.toPiece] {S : SliceTerm hf pairTwist} {V : Set N}
  {κ : Type*} {x : κ → Fin 3 → N → ℍ[ℝ]} {ϑ : Type} [Fintype ϑ] {l : List (Place L.toPiece)}
  {P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
  {C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) ϑ ℂ}

/-- **The charges of solutions are even** if the neck consists of tori with half translations. -/
theorem IsCountData.exists_eq_two_mul (h : L.IsCountData S V l P C) (hp : IsHalfTorusUnion p f)
    (hS : S.IsQuietSystem x) {k : κ} {b : ℝ}
    {z : (Fin 4 → L.toPiece → ℍ[ℝ]) × (Fin l.length → L.toPiece)}
    (hz : z ∈ insertionsToward L.toPiece.isLocalFrameOn P hf A L.neck C (x k) b) :
    ∃ m : ℤ, b = 2 * m := by
  obtain ⟨o, F, rfl⟩ := exists_orientedFrame hf
  obtain ⟨r, U, n, -, h2⟩ := h.exists_isSlicedBy
  obtain ⟨hA, -, hk, rfl, -⟩ := hz
  have hx := (hS.isCritical k).1
  have hF : ∀ i j y, curvature F.isFrame (x k) i j y = 0 := fun i j y =>
    (hS.isCritical k).curvature_eq_zero (fun i => by rw [hS.toFun_eq_zero]; rfl) i j
  obtain ⟨σ, u, hu, hux⟩ := hp.exists_isTurned_of_curvature_eq_zero F.isFrame hx hF
  obtain ⟨T, hT⟩ := hp.exists_isTrivialisation hu hux
  refine L.exists_charge_eq_two_mul hp.isTwist hA.isConnection hA.integrable
    ⟨r + 1, fun y hy i => ?_⟩ hx (funext fun i => funext fun y => hF (i + 1) (i + 2) y)
    (hT.exists_chernSimons_eq_two_mul hp.isTwist hx)
    (hS.exists_hasExpLimit L.isProductEnd L.toPiece.isTwist hp.isTwist L.continuous_neckTime
      h.isEndTerm hA.isConnection hA.integrable (c := 0)
      (fun y _ i => hA.selfDualCurvature_add i y) hk 0)
  have h1 := hA.selfDualCurvature_add i y
  rwa [P.eq_zero i fun h => (lt_add_one r).not_ge (hy.trans (h2.le_of_mem y h)), add_zero] at h1

end Charge

variable {o o' : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o} {f' : OrientedFrame o'}
  {ht : IsTwist f.toFun pairTwist} {β : Fin 3 → N → ℍ[ℝ]} {δ : ℝ}

/-- **The degree** if the trivial connection has the index zero. -/
theorem degree_eq_neg_level (L : TwistedHalf f.toFun A c) [MeasurableSpace L.toPiece]
    [BorelSpace L.toPiece] (h0 : ∀ D, IsLinearization L.toPiece.isLocalFrameOn
      (0 : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist) 0 D → D.toLinearMap.index = 0)
    (hker : (0 : SliceTerm f.isFrame pairTwist).HasNoKernel ht (isConnection_zero _))
    (hδ : Function.Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) (δ • ContinuousLinearMap.id ℝ _))) :
    (L.degree δ : ℝ) = -(0 : SliceTerm f.isFrame pairTwist).level ht
      (δ • ContinuousLinearMap.id ℝ _) (isConnection_zero _) := by
  have h1 := isLinearization_deformationOperator L.toPiece.isTwist (isConnection_zero _)
    L.memLp_top_deformationPotential_zero
  have hc : ∀ x, chargeDensity L.toPiece.isLocalFrameOn 0 x = 0 := fun x => by
    simp [chargeDensity, curvature_zero]
  have h2 := (L.index_eq_level (hm0 := L.memLp_top_deformationPotential_zero)
    (h0 := isConnection_zero _) (ρ := fun _ => 1) (r := 0) (S := 0) (P := 0) (A := 0) (β := 0)
    ⟨fun _ _ _ _ => rfl, fun i y _ _ => ?_, fun i y _ _ _ => ?_⟩ ⟨0, fun _ _ => rfl⟩
    (fun _ _ _ => rfl) (isConnection_zero _) ⟨0, fun i x => by simp⟩ ?_ ⟨0, fun x _ i => ?_⟩
    ⟨1, one_mem _, 1, one_mem _, fun _ _ => rfl, ?_⟩ (isConnection_zero _) ?_ hker h1 hδ
    (L.hasSliceLimit_neckTerm ht δ) (L.isSmallFarOut_neckTerm δ)).2
  · have h3 : charge L.toPiece.isLocalFrameOn 0 = 0 := by simp [charge, hc]
    rw [h0 _ h1, h3, Int.cast_zero, mul_zero, add_zero] at h2
    exact eq_neg_of_add_eq_zero_left h2.symm
  · exact (Finset.sum_eq_zero fun k _ => smul_zero _).trans (smul_zero _).symm
  · exact (Finset.sum_eq_zero fun k _ => smul_zero _).trans (smul_zero _).symm
  · have h3 : energyDensity L.toPiece.isLocalFrameOn 0 = 0 := funext fun x => by
      simp [energyDensity, curvature_zero]
    rw [h3]
    exact integrable_zero _ _ _
  · simp [selfDualCurvature, selfDual, curvature_zero]
  · exact ⟨1, one_pos, 0, fun x _ i => by simp [gaugeTransform_one]⟩
  · exact funext fun i => funext fun y => curvature_zero _ _ _ y

/-- **The degree of the other half** of a union if its neck consists of tori with half translations
and the trivial connection has the index zero. -/
theorem degree_neg_eq_level (R : TwistedHalf f'.toFun A c) [MeasurableSpace R.toPiece]
    [BorelSpace R.toPiece] (h : f'.toFun = fun i y => -f.toFun i y)
    (hp : IsHalfTorusUnion p f.toFun) (h0 : ∀ D, IsLinearization R.toPiece.isLocalFrameOn
      (0 : Perturbation (I := 𝓡 4) R.toPiece.frame pairTwist) 0 D → D.toLinearMap.index = 0)
    (hδ : Function.Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) (δ • ContinuousLinearMap.id ℝ _)))
    (hβ : IsConnection (𝓡 3) pairTwist β) (hF : ∀ i j y, curvature f.isFrame β i j y = 0) :
    (R.degree (-δ) : ℝ) = (0 : SliceTerm f.isFrame pairTwist).level ht
      (δ • ContinuousLinearMap.id ℝ _) hβ := by
  have ht' : IsTwist f'.toFun pairTwist := h ▸ ht.neg
  have hk := hp.hasNoKernel (ht := ht) (isConnection_zero _) fun i j y => curvature_zero _ i j y
  have h1 := hk.neg (ht' := ht') (S' := 0) h fun _ _ => rfl
  have h2 := SliceTerm.level_neg (ht' := ht') (S' := 0) hk h (fun _ _ => rfl) hδ
  have h3 : ∀ γ (hγ : IsConnection (𝓡 3) pairTwist γ), γ = 0 →
      (0 : SliceTerm f'.isFrame pairTwist).HasNoKernel ht' hγ → (R.degree (-δ) : ℝ) =
        -(0 : SliceTerm f'.isFrame pairTwist).level ht' (-δ • ContinuousLinearMap.id ℝ _) hγ := by
    rintro _ hγ rfl hk'
    exact R.degree_eq_neg_level h0 hk' (injective_sliceOperator_add_neg h hδ)
  have h4 := hp.level_eq (ht := ht) hβ hF (smul_id_mem_symmOps δ)
  have h5 := hp.level_eq (ht := ht) (isConnection_zero _) (fun i j y => curvature_zero _ i j y)
    (smul_id_mem_symmOps δ)
  exact (h3 _ _ neg_zero h1).trans ((congrArg Neg.neg h2).trans ((neg_neg _).trans
    (h5.trans h4.symm)))

end TwistedHalf

end FurtherProofs.PropertyP
