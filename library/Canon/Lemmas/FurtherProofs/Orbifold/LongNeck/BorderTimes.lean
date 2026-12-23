/-
Linearised equations which become invertible near the beginning of the ends.
-/
import Canon.Lemmas.FloerAnalysis.CR.FredholmOperations
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.LpRelation
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.CylindricalData
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.EarlyBorders
import Canon.Lemmas.FurtherProofs.Orbifold.Monopole.Transport.Orientations

/-!
# Further unknowns and equations at given times

The linearised equation at a connection over an orbifold with ends becomes invertible with finitely
many further unknowns and equations.  If the terms of the equation only depend on the slices of
products, among which are the whole ends, then these unknowns and equations can be chosen near the
beginning of the ends.  For the elements of the kernel and of the cokernel are zero if they vanish
there.

## Main result

* `FurtherProofs.Orbifold.Family.IsCylindrical.hasBorder`: **early borders**.
-/

open scoped Manifold ContDiff NNReal RealInnerProductSpace
open Set Manifold Filter MeasureTheory Function
open FurtherProofs.InstantonKnot (ImaginaryForm carried corner corner_carried
  imaginarySymbol isClosed_setOf_ae_eq isDiracSymbol_imaginarySymbol isInvertible_carried toForm)
open FurtherProofs.InstantonKnot.QuaternionBundle (sliceThrough)
open FurtherProofs.PropertyP (FormSpace exists_isInvertible_stabilised
  surjective_of_forall_inner_eq_zero)

noncomputable section

namespace FurtherProofs.Orbifold

/-- A Fredholm operator `D` becomes invertible with further unknowns which have values in the
subspace `A`, and with further equations which only depend on `r`. -/
private theorem exists_border {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {D : X →L[ℝ] Y} (hD : D.IsFredholm)
    {A : Submodule ℝ Y} (hA : ∀ p, (∀ x, ⟪p, D x⟫ = 0) → (∀ y ∈ A, ⟪p, y⟫ = 0) → p = 0)
    {r : X →L[ℝ] Z} (hr : ∀ x, D x = 0 → r x = 0 → x = 0) :
    ∃ (p q : ℕ) (S : X × (Fin p → ℝ) →L[ℝ] Y × (Fin q → ℝ)), corner S = D ∧ S.IsInvertible ∧
      (∀ u, (S (0, u)).1 ∈ A) ∧ ∀ x, r x = 0 → (S (x, 0)).2 = 0 := by
  obtain ⟨p, q, b, c, -, hc, hS⟩ := exists_isInvertible_stabilised hD (D := ⊤) dense_univ
    (D' := (ContinuousLinearMap.precomp ℝ r).range) fun x hx h =>
      hr x hx <| SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun φ => h _ ⟨φ, rfl⟩
  have h1 : Surjective (D.coprod A.subtypeL) :=
    surjective_of_forall_inner_eq_zero hD (fun x => ⟨(x, 0), by simp⟩) fun w hw =>
      hA w (fun x => by simpa using hw (x, 0)) fun y hy => by simpa using hw (0, ⟨y, hy⟩)
  choose a ha using fun k => h1 (b k)
  let f : (Fin p → ℝ) →L[ℝ] X := ∑ k, (ContinuousLinearMap.proj k).smulRight (-(a k).1)
  let e : (X × (Fin p → ℝ)) ≃L[ℝ] X × (Fin p → ℝ) :=
    ((ContinuousLinearEquiv.prodComm ℝ X (Fin p → ℝ)).trans
      (.skewProd (.refl ℝ _) (.refl ℝ X) f)).trans (.prodComm ℝ (Fin p → ℝ) X)
  have he x u : e (x, u) = (x + f u, u) := rfl
  refine ⟨p, q, _, ?_, hS.comp ⟨e, rfl⟩, fun u => ?_, fun x hx => ?_⟩
  · ext x
    simp [he]
  · have h2 : D (f u) + ∑ k, u k • b k = ∑ k, u k • ((a k).2 : Y) := by
      simp [f, ← ha, Finset.sum_add_distrib]
    have h3 : ∑ k, u k • ((a k).2 : Y) ∈ A := A.sum_mem fun k _ => A.smul_mem (u k) (a k).2.2
    simpa [he, h2] using h3
  · refine funext fun j => ?_
    obtain ⟨φ, hφ⟩ := hc j
    simp [he, ← hφ, hx]

/-- Further unknowns and equations are carried along isomorphisms. -/
private theorem exists_carried {X X' Y Y' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] (a : X ≃L[ℝ] X') (b : Y ≃L[ℝ] Y') {D : X →L[ℝ] Y}
    {p q : ℕ} {S : X' × (Fin p → ℝ) →L[ℝ] Y' × (Fin q → ℝ)}
    (hS : corner S = (b : Y →L[ℝ] Y') ∘L D ∘L (a.symm : X' →L[ℝ] X)) (hi : S.IsInvertible) :
    ∃ S' : X × (Fin p → ℝ) →L[ℝ] Y × (Fin q → ℝ), corner S' = D ∧ S'.IsInvertible ∧
      (∀ u, b (S' (0, u)).1 = (S (0, u)).1) ∧ ∀ x, (S' (x, 0)).2 = (S (a x, 0)).2 := by
  refine ⟨carried a.symm b.symm S, ?_, isInvertible_carried hi, fun u => ?_, fun x => ?_⟩
  · rw [corner_carried, hS]
    ext x
    simp
  · simp [carried]
  · simp [carried]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

section Equation

variable {η : Type*} {Ω : Set M} {t : η → M → ℝ} {N : η → Set M} {J : η → Set ℝ}
  (hS : T.IsProductSystem Ω t N J)
include hS

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] in
/-- The points of a slice see each other. -/
private theorem mem_sliceThrough_comm {x y : M} (h : y ∈ sliceThrough Ω t N x) :
    x ∈ sliceThrough Ω t N y := by
  obtain ⟨h0, k, hx, hy, e⟩ := h
  obtain ⟨O, -, hO⟩ := hS.exists_inter_eq k
  exact ⟨fun hx0 => h0 (hO.superset ⟨hy, by
    rw [mem_preimage, e]
    exact (hO.subset ⟨hx, hx0⟩).2⟩).2, k, hy, hx, e.symm⟩

/-- The linearised equation for the metric of the orbifold. -/
private theorem exists_border_sliceDeriv {P : Perturbation F}
    (hP : F.DependsOn (sliceThrough Ω t N) P.toFun) {A : M → FormSpace} (hA : F.IsConnection A)
    (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C) {τ : M → ℝ}
    (hτ : T.IsExhaustion τ) {R : ℝ} (hR : F.imaginaryValues.IsCurvatureBound R)
    (hD : (P.sliceDeriv hA hb hC 0).IsFredholm) {K : Set M} (hK : MeasurableSet K)
    (hU : ∀ C : Set M, IsClopen C → C.Nonempty →
      ∃ k, (C ∩ (Ω ∩ N k)).Nonempty ∧ ∃ O, IsOpen O ∧ (J k ∩ O).Nonempty ∧ N k ∩ t k ⁻¹' O ⊆ K) :
    ∃ (p q : ℕ) (S : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)), corner S = P.sliceDeriv hA hb hC 0 ∧
        S.IsInvertible ∧ (∀ u, ∀ᵐ x ∂T.volume, x ∉ K → (S (0, u)).1 x = 0) ∧
        ∀ L, (∀ᵐ x ∂T.volume, x ∈ K → F.imaginaryForms.jetValue L x = 0) → (S (L, 0)).2 = 0 := by
  have h1 := exists_border hD (A := (LpToLpRestrictCLM M (ImaginaryForm 4) ℝ T.volume 2 Kᶜ).ker)
    (r := LpToLpRestrictCLM M (ImaginaryForm 4) ℝ T.volume 2 K ∘L F.imaginaryForms.jetValue)
    (fun p hp h => ?_) fun L hL h => ?_
  · obtain ⟨p, q, S, h1, h2, h3, h4⟩ := h1
    exact ⟨p, q, S, h1, h2, fun u => (LpToLpRestrictCLM_eq_zero_iff hK.compl _).1 (h3 u),
      fun L hL => h4 L ((LpToLpRestrictCLM_eq_zero_iff hK _).2 hL)⟩
  · obtain ⟨g, hg⟩ := hP.exists_isSolutionAlong hA hC hτ hR hb hp
    exact Lp.eq_zero_iff_ae_eq_zero.2 <| F.hasContinuation_sliceThrough hS hU _ _ hg <|
      L2.ae_eq_zero_of_forall_inner_eq_zero hK fun f hf =>
        h f ((LpToLpRestrictCLM_eq_zero_iff hK.compl f).2 hf)
  · refine (injective_iff_map_eq_zero F.imaginaryForms.jetValue).1
      F.imaginaryForms.injective_jetValue L (Lp.eq_zero_iff_ae_eq_zero.2 ?_)
    exact (hP.isSolutionAlong hA hC hb (fun x y => mem_sliceThrough_comm hS) hL).ae_eq_zero
      QuaternionBundle.isParallelSymbol_imaginarySymbol isDiracSymbol_imaginarySymbol hS hU
        ((LpToLpRestrictCLM_eq_zero_iff hK _).1 h)

end Equation

/-- **The linearised equation with respect to the metric** for the parameter. -/
private theorem exists_rebase_operator {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [FiniteDimensional ℝ Λ] (P : Family F Λ) (l : Λ) {A : M → FormSpace} (hA : F.theory.IsField A) :
    ∃ (a : F.imaginaryForms.jets ≃L[ℝ] (F.stretch (P.metric l)).imaginaryForms.jets)
      (b : Lp (ImaginaryForm 4) 2 T.volume ≃L[ℝ]
        Lp (ImaginaryForm 4) 2 (T.stretch (P.metric l)).volume),
      (∀ p : M → Prop, (∀ᵐ x ∂(T.stretch (P.metric l)).volume, p x) ↔ ∀ᵐ x ∂T.volume, p x) ∧
      (∀ L, ∀ᵐ x ∂T.volume, F.imaginaryForms.jetValue L x = 0 →
        (F.stretch (P.metric l)).imaginaryForms.jetValue (a L) x = 0) ∧
      (∀ v, b v =ᵐ[T.volume] v) ∧
      ∀ L, (P.rebase l).operator l ((P.metric l).components A) (a L) = b (P.operator l A L) := by
  set S := (P.problem fun _ _ => ()).transferRebase P.isCompact_core fun _ => P.metric_eq_one l
  refine ⟨S.jets, S.values l, S.ae_iff, fun L => (S.ae_iff _).1 ?_, fun v => (S.ae_iff _).1 ?_,
    fun L => ?_⟩
  · have h1 : (F.stretch (P.metric l)).imaginaryForms.jetValue (S.jets L)
        =ᵐ[(T.stretch (P.metric l)).volume]
          fun x => S.variation x (F.imaginaryForms.jetValue L x) := by
      refine MetricBundle.jets_induction (P := fun L =>
        (F.stretch (P.metric l)).imaginaryForms.jetValue (S.jets L)
          =ᵐ[(T.stretch (P.metric l)).volume]
            fun x => S.variation x (F.imaginaryForms.jetValue L x))
        (isClosed_setOf_ae_eq F.imaginaryForms.jetValue
          ((F.stretch (P.metric l)).imaginaryForms.jetValue ∘L S.jets.toContinuousLinearMap)
            (r := id) (fun s => (S.ae_iff (· ∈ s)).2)
              fun x => (S.variation x).toContinuousLinearMap) (fun L w _ hL => ?_) L
      filter_upwards [((S.isJet_iff L w).2 hL).fst_ae_eq, (S.ae_iff _).2 hL.fst_ae_eq] with x h1 h2
      exact h1.trans (congrArg _ h2.symm)
    filter_upwards [h1] with x hx h0
    exact hx.trans ((congrArg _ h0).trans (map_zero _))
  · exact (S.coeFn_values l v).mono fun x hx => toForm.injective hx
  · have h1 := S.fieldOperator_pairs (l := l) hA (.of_forall fun _ _ _ => rfl) L
    have h2 : S.isomorphism.pairs (l, A) = (l, (P.metric l).components A) :=
      Prod.ext rfl (Problem.transferRebase_field _ _ _ A)
    rwa [h2] at h1

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {W : F.Ends N ε} {P : Family F Unit}

/-- **Early borders.**  Further unknowns and equations can be chosen near the beginning of the ends,
since solutions of the linearised equation and of its adjoint which vanish there are zero. -/
theorem Family.IsCylindrical.hasBorder [Finite κ]
    (hP : P.IsCylindrical W) (hN : ∀ k, (N k).term.IsRegular) {R : ℝ} (hR : 0 < R)
    (hPR : (P.metric (), P.term ()) ∈ W.cylindricalData R)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y) {ρ : ℝ} (hρ : 0 < ρ)
    (B : ∀ k, {B // (N k).term.IsCritical B}) : P.HasBorder W B ρ := by
  have := Fintype.ofFinite κ
  obtain ⟨A, hA⟩ := W.exists_isConstant B
  have hf := QuaternionBundle.Ends.isField_of_mem_constant (W := W) (B := B) (A := A)
    ⟨hA.isConnection, 1, hA.apply_map⟩
  have hD := QuaternionBundle.Ends.isFredholm_operator (l := ()) hP hN (hP.isStraight ()) hf
    hA.mem_near
  obtain ⟨η, Ω, t, N', J', h1, h2⟩ := hPR
  have h3 := h1.toIsProductSystem
  have hU (C : Set M) (hC : IsClopen C) (hne : C.Nonempty) : ∃ j, (C ∩ (Ω ∩ N' j)).Nonempty ∧
      ∃ O, IsOpen O ∧ (J' j ∩ O).Nonempty ∧ N' j ∩ t j ⁻¹' O ⊆ {x | W.time x ≤ ρ} := by
    obtain ⟨k, V, -, ⟨y, hy⟩, hV⟩ := W.isEndSystem.exists_map_mem hC (hM C hC hne)
    obtain ⟨j, c, hj, ht⟩ := h1.exists_eq k
    obtain ⟨s, hs, hsR⟩ := exists_between (lt_min hR hρ)
    have h4 : ε k * (ε k * s) = s := by rw [← mul_assoc, W.sign_mul_self, one_mul]
    have h5 : 0 < ε k * (ε k * s) := hs.trans_eq h4.symm
    have h6 := ((W.endAt k).mem_source_map (ε k * s, y)).2 h5
    have h7 : W.time ((W.endAt k).map (ε k * s, y)) = s :=
      (W.time_map k (p := (ε k * s, y)) h5).trans h4
    have h8 : (W.endAt k).map (ε k * s, y) ∈ N' j :=
      hj ▸ ⟨(W.endAt k).map.map_source h6, hs.trans_eq h7.symm⟩
    refine ⟨j, ⟨_, hV _ h5 y hy, h1.mem (hs.trans_eq h7.symm)
      (h7.trans_lt (hsR.trans_le (min_le_left _ _))), h8⟩, {u | ε k * (u - c) < ρ},
      isOpen_lt (by fun_prop) continuous_const, ⟨_, (h3.isProduct j).mapsTo h8, ?_⟩, ?_⟩
    · show ε k * (t j ((W.endAt k).map (ε k * s, y)) - c) < ρ
      rw [ht _ h8, add_sub_cancel_right, (W.endAt k).map.left_inv h6, h4]
      exact hsR.trans_le (min_le_right _ _)
    · rintro x ⟨hx, hxt⟩
      have h9 : ε k * (t j x - c) < ρ := hxt
      rw [ht x hx, add_sub_cancel_right] at h9
      exact (QuaternionBundle.Ends.time_eq (hj.subset hx).1).trans_le h9.le
  let W' := W.stretch le_rfl fun x => h1.eq_one
  obtain ⟨C, hC⟩ := W'.isEndSystem.exists_isSobolevPiece_univ
  have hC := (F.stretch (P.metric ())).imaginaryForms.isEmbedded hC
  obtain ⟨R', hR'⟩ := W'.isEndSystem.exists_isCurvatureBound fun k =>
    (W'.toEnd k).isSliceBundle_imaginaryValues
  obtain ⟨Q, -, hQ, -, -⟩ := (P.rebase ()).exists_perturbation ()
  have hf' : (F.stretch (P.metric ())).theory.IsField ((P.metric ()).components A) :=
    (QuaternionBundle.isField_components P.isCompact_core fun _ => P.metric_eq_one ()).2 hf
  obtain ⟨a, b, hab, ha, hb, h4⟩ := exists_rebase_operator P () hf
  obtain ⟨L', hL', h⟩ := (P.rebase ()).exists_operator_eq () hf' hC
  have h5 : (b : _ →L[ℝ] _) ∘L P.operator () A ∘L (a.symm : _ →L[ℝ] _) =
      Q.sliceDeriv hf'.1 hf'.2 hC 0 := ContinuousLinearMap.ext fun L => by
    obtain ⟨L, rfl⟩ := a.surjective L
    rw [← linearization_apply_zero (P.rebase_metric_self ()) hQ hf'.1 hL' hf'.2 hC, ← h, h4]
    simp
  obtain ⟨p, q, S', hS', hi, h6, h7⟩ := exists_border_sliceDeriv (P := Q) h3
    (hQ ▸ (h2.dependsOn h3).stretch) hf'.1 hf'.2 hC W'.isEndSystem.isExhaustion hR'
      (h5 ▸ (FloerAnalysis.isFredholm_equiv_comp hD a.symm b).1)
        (isClosed_le W.isEndSystem.contMDiff.continuous continuous_const).measurableSet hU
  obtain ⟨S, hS, hi, h8, h9⟩ := exists_carried a b (hS'.trans h5.symm) hi
  refine ⟨A, p, q, S, hA, hS, hi, fun u => ?_, fun L hL => (h9 L).trans (h7 (a L) ((hab _).2 ?_))⟩
  · filter_upwards [(hab _).1 (h6 u), hb (S (0, u)).1] with x h10 h11 hx
    rw [h8] at h11
    exact h11.symm.trans (h10 hx)
  · filter_upwards [ha L, hL] with x h10 h11 hx using h10 (h11 (not_not.2 hx)).1

end FurtherProofs.Orbifold
