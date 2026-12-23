/-
Complex signs for a complex structure and for the opposite one.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Index
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PathRatios

/-!
# Opposite complex structures

Operators which are almost complex linear have complex signs.  If their index is zero, then these
signs are the same for the opposite complex structures.  Hence the ratio of coherent signs and
complex ones is the same for both.

## Main results

* `FurtherProofs.InstantonKnot.IsOperatorClass.exists_isInvertible_of_index_eq_zero`: operators of
  index zero are comparable with invertible ones.
* `FurtherProofs.InstantonKnot.IsMoving.index_eq`: the index of operators which move.
* `FurtherProofs.InstantonKnot.IsOperatorClass.isMultiple_complexSigns_neg`: **complex signs for
  the opposite structures.**
* `FurtherProofs.InstantonKnot.IsPathRatio.neg`: the ratio of coherent signs and complex ones.
-/

open Filter MeasureTheory Set Topology
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

section Index

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- An invertible operator with as many further unknowns as equations is comparable with an
invertible one without such. -/
private theorem exists_isInvertible_sub_corner_mem [CompleteSpace E] {p : ℕ}
    {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin p → ℝ)} (hS : S.IsInvertible) :
    ∃ T : E →L[ℝ] F, T.IsInvertible ∧ T - corner S ∈ approximable E F := by
  -- the operator changes a little, so that the equations can be solved for the further unknowns
  let d : Module.End ℝ (Fin p → ℝ) := .snd ℝ F (Fin p → ℝ) ∘ₗ S.toLinearMap ∘ₗ .inr ℝ E (Fin p → ℝ)
  let U (z : ℝ) : E × (Fin p → ℝ) →L[ℝ] F × (Fin p → ℝ) :=
    S - z • (.inr ℝ F (Fin p → ℝ) ∘L .snd ℝ E (Fin p → ℝ))
  have h1 : {z | (U z).IsInvertible} ∈ 𝓝 (0 : ℝ) := by
    have h1 : Continuous U := continuous_const.sub (continuous_id.smul continuous_const)
    have h2 : U 0 = S := by simp [U]
    exact h1.continuousAt.eventually (h2.symm ▸ hS.eventually_nhds)
  obtain ⟨z, ⟨V, hV⟩, hz⟩ := (infinite_of_mem_nhds 0 h1).exists_notMem_finite
    (Module.End.finite_spectrum d)
  obtain ⟨e, he⟩ := spectrum.notMem_iff.1 hz
  let k : (Fin p → ℝ) →L[ℝ] Fin p → ℝ :=
    LinearMap.toContinuousLinearMap (↑e⁻¹ : Module.End ℝ (Fin p → ℝ))
  have he' (a : Fin p → ℝ) : (e : Module.End ℝ (Fin p → ℝ)) a = z • a - (S (0, a)).2 := by
    rw [he]
    rfl
  have hk (a : Fin p → ℝ) : z • k a - (S (0, k a)).2 = a :=
    (he' (k a)).symm.trans (DFunLike.congr_fun e.mul_inv a)
  have hk' (a : Fin p → ℝ) : k (z • a - (S (0, a)).2) = a :=
    (congrArg k (he' a)).symm.trans (DFunLike.congr_fun e.inv_mul a)
  let T : E →L[ℝ] F := corner S + .fst ℝ F (Fin p → ℝ) ∘L S ∘L .inr ℝ E (Fin p → ℝ) ∘L k ∘L
    .snd ℝ F (Fin p → ℝ) ∘L S ∘L .inl ℝ E (Fin p → ℝ)
  have hS' (x : E) (a : Fin p → ℝ) : S (x, a) = S (x, 0) + S (0, a) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hV' (x : E) (a : Fin p → ℝ) : V (x, a) = ((S (x, a)).1, (S (x, a)).2 - z • a) := by
    refine (DFunLike.congr_fun hV (x, a)).trans (Prod.ext ?_ ?_) <;> simp [U]
  have hT (x : E) : T x = (S (x, k (S (x, 0)).2)).1 := by
    rw [hS']
    rfl
  refine ⟨T, ⟨.equivOfInverse T (.fst ℝ E (Fin p → ℝ) ∘L V.symm.toContinuousLinearMap ∘L
    .inl ℝ F (Fin p → ℝ)) (fun x => ?_) fun y => ?_, rfl⟩, ?_⟩
  · have h2 : V.symm (T x, 0) = (x, k (S (x, 0)).2) := by
      rw [V.symm_apply_eq, hV', hT, hS' x (k _), Prod.snd_add]
      exact Prod.ext rfl (sub_eq_zero.2 (add_eq_of_eq_sub (hk _).symm)).symm
    exact congrArg Prod.fst h2
  · obtain ⟨w, hw⟩ : ∃ w, w = V.symm (y, 0) := ⟨_, rfl⟩
    have h2 := (hV' w.1 w.2).symm.trans (V.eq_symm_apply.1 hw)
    have h3 : (S (w.1, 0)).2 = z • w.2 - (S (0, w.2)).2 := by
      have h3 := congrArg Prod.snd h2
      rw [hS', Prod.snd_add] at h3
      exact eq_sub_of_add_eq (sub_eq_zero.1 h3)
    change T (V.symm (y, 0)).1 = y
    rw [← hw, hT, h3, hk']
    exact congrArg Prod.fst h2
  · rw [add_sub_cancel_left]
    exact comp_mem_approximable _ (comp_mem_approximable _ (comp_mem_approximable _
      (mem_approximable_comp (mem_approximable_of_finiteDimensional k (.inl inferInstance)) _)))

variable [CompleteSpace E] [CompleteSpace F] {𝒟 : Set (E →L[ℝ] F)} {T : E →L[ℝ] F}

/-- **Operators of index zero** are comparable with invertible ones. -/
theorem IsOperatorClass.exists_isInvertible_of_index_eq_zero (h : IsOperatorClass (hull 𝒟))
    (hT : T ∈ hull 𝒟) (h0 : T.toLinearMap.index = 0) : ∃ P ∈ hull 𝒟, P.IsInvertible := by
  obtain ⟨p, q, S, hS, i⟩ := h.exists_isInvertible
  obtain rfl : q = p := by
    have h1 := (h.isFredholm_index hS i hT).2
    omega
  obtain ⟨P, hP, h1⟩ := exists_isInvertible_sub_corner_mem i
  obtain ⟨T₀, hT₀, h2⟩ := hS
  exact ⟨P, ⟨T₀, hT₀, sub_add_sub_cancel P (corner S) T₀ ▸ add_mem h1 h2⟩, hP⟩

/-- The index of operators does not change while they move. -/
theorem IsMoving.index_eq {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z]
    {D : Z → E →L[ℝ] F} {𝒟 : Z → Set (E →L[ℝ] F)} (h : IsMoving D 𝒟) {z z' : Z} {T' : E →L[ℝ] F}
    (hT : T ∈ 𝒟 z) (hT' : T' ∈ 𝒟 z') : T.toLinearMap.index = T'.toLinearMap.index := by
  have h1 (w : Z) {S S' : E →L[ℝ] F} (hS : S ∈ 𝒟 w) (hS' : S' ∈ 𝒟 w) :
      S.IsFredholm ∧ S.toLinearMap.index = S'.toLinearMap.index := by
    obtain ⟨p, q, U, hU, i⟩ := (h.isOperatorClass w).exists_isInvertible
    have h1 := (h.isOperatorClass w).isFredholm_index hU i hS
    exact ⟨h1.1, h1.2.trans ((h.isOperatorClass w).isFredholm_index hU i hS').2.symm⟩
  have h2 (w : Z) := h.add_mem hT w
  have h3 (w : Z) : (T + (D w - D z)).IsFredholm := (h1 w (h2 w) (h2 w)).1
  have h4 := (FloerAnalysis.isFredholm_index_eq_of_preconnected (u := fun w => T + (D w - D z))
    (continuous_const.add (h.continuous.sub continuous_const))
      (fun w => ⟨(h3 w).finite_ker, (h3 w).isClosed_range⟩) (h3 z) z').2
  rw [sub_self, add_zero] at h4
  exact h4.symm.trans (h1 z' (h2 z') hT').2

private theorem neg_comp_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {J : E →L[ℝ] E}
    (hJ : J ∘L J = -.id ℝ E) : (-J) ∘L (-J) = -.id ℝ E := by
  rw [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, neg_neg, hJ]

/-- **The complex signs for the opposite complex structures** are the same if the index is zero. -/
theorem IsOperatorClass.isMultiple_complexSigns_neg {J : E →L[ℝ] E} {J' : F →L[ℝ] F}
    (h : IsOperatorClass (hull 𝒟)) (hJ : J ∘L J = -.id ℝ E) (hJ' : J' ∘L J' = -.id ℝ F)
    (hc : ∀ T ∈ hull 𝒟, IsAlmostComplex J J' T) (hT : T ∈ hull 𝒟) (h0 : T.toLinearMap.index = 0) :
    IsMultiple 1 (hull 𝒟) (complexSigns J J') (complexSigns (-J) (-J')) := by
  obtain ⟨T', ⟨T₀, hT₀, h1⟩, i⟩ := h.exists_isInvertible_of_index_eq_zero hT h0
  obtain ⟨P, hP, h2⟩ := (hc T' ⟨T₀, hT₀, h1⟩).exists_isComplexIso hJ hJ' i
  have hPD : P ∈ hull 𝒟 := ⟨T₀, hT₀, by simpa using _root_.sub_mem h1 h2⟩
  have i₀ := isInvertible_withoutBorder hP.isInvertible
  have hn : ∀ T ∈ hull 𝒟, IsAlmostComplex (-J) (-J') T := fun T hT => by
    have h3 : T ∘L (-J) - (-J') ∘L T = -(T ∘L J - J' ∘L T) := by
      rw [ContinuousLinearMap.comp_neg, ContinuousLinearMap.neg_comp, neg_sub_neg, neg_sub]
    rw [IsAlmostComplex, h3]
    exact neg_mem (hc T hT)
  obtain ⟨c, -, h3⟩ := (h.orients_complexSigns hJ hJ' hc).exists_isMultiple
    (h.orients_complexSigns (neg_comp_neg hJ) (neg_comp_neg hJ') hn) h
  have h4 (x : E) : P (J x) = J' (P x) := DFunLike.congr_fun hP.comm x
  have h5 : withoutBorder P ∘L J.prodMap (pairI 0) = J'.prodMap (pairI 0) ∘L withoutBorder P :=
    ContinuousLinearMap.ext fun x => Prod.ext (h4 x.1) (Subsingleton.elim _ _)
  have h6 : withoutBorder P ∘L (-J).prodMap (pairI 0) =
      (-J').prodMap (pairI 0) ∘L withoutBorder P :=
    ContinuousLinearMap.ext fun x => Prod.ext ((map_neg P _).trans (congrArg Neg.neg (h4 x.1)))
      (Subsingleton.elim _ _)
  have h7 := h3 (withoutBorder P) hPD i₀
  rw [complexSigns_eq_one hJ hJ' .zero .zero h5 i₀, complexSigns_eq_one (neg_comp_neg hJ)
    (neg_comp_neg hJ') .zero .zero h6 i₀, mul_one] at h7
  exact h7 ▸ h3

end Index

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {σ : ℝ} {R : PathOperator H}
  {J C : H →L[ℝ] H}

/-- The opposite complex structure. -/
theorem IsComplexFor.neg (h : IsComplexFor R J C) : IsComplexFor R (-J) (-C) where
  comp_self := neg_comp_neg h.comp_self
  comp_comm := by
    rw [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, ContinuousLinearMap.neg_comp,
      ContinuousLinearMap.comp_neg, neg_neg, neg_neg, h.comp_comm]
  comm f := by
    rw [neg_compLpL, neg_compLpL, neg_compLpL, map_neg, map_neg, ← h.comm]
    abel

theorem conjugateTerm_neg (J C β : H →L[ℝ] H) :
    conjugateTerm (-J) (-C) β = conjugateTerm J C β := by
  simp only [conjugateTerm, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, neg_neg]

/-- **The ratio for the opposite complex structure** is the same if the index is zero. -/
theorem IsPathRatio.neg [CompleteSpace H] {p q : unitInterval → H →L[ℝ] H}
    {τ : BorderFunction (SquarePaths H) (SquarePaths H)} {c : ℤ} (h : IsPathRatio σ R J C p q τ c)
    (hJ : IsComplexFor R J C) (hp : conjugateTerm J C (p 1) = p 1)
    (hq : conjugateTerm J C (q 1) = q 1) {S : PathOperator H} (hS : S ∈ greenHull σ R (p 0) (q 0))
    (hi : S.toLinearMap.index = 0) : IsPathRatio σ R (-J) (-C) p q τ c := by
  obtain ⟨D, ς, hς, h0, h1⟩ := h
  have h2 := hς.isOperatorClass 1
  obtain ⟨m, n, U, hU, -⟩ := h2.exists_isInvertible
  have h3 := h2.isMultiple_complexSigns_neg (J := onUnknowns R J C) (J' := J.compLpL 2 volume)
    (ContinuousLinearMap.ext hJ.onUnknowns_onUnknowns) (ContinuousLinearMap.ext hJ.apply_apply)
      (fun T hT => hJ.isAlmostComplex h2 hp hq hT) hU ((hς.index_eq hU hS).trans hi)
  have h4 (L : H →L[ℝ] H) : (-L).compLpL 2 volume = -(L.compLpL 2 volume : PathOperator H) :=
    ContinuousLinearMap.ext (neg_compLpL L)
  have h5 : onUnknowns R (-J) (-C) = -onUnknowns R J C := by
    rw [onUnknowns, onUnknowns, h4, h4, ContinuousLinearMap.neg_comp, neg_add]
  refine ⟨D, ς, hς, h0, fun m n S hS i => ?_⟩
  rw [h4, h5, h3 S hS i, one_mul, h1 S hS i]

end FurtherProofs.InstantonKnot
