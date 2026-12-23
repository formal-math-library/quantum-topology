/-
The double of the product of pants and a surface.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ClosedRest
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SolvedNet
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SumSteps
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.DoubleHalf
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Proofs.QuietSystem
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.WeightedBijective
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.FramedUnion

/-!
# The double

Two copies of the product of pants and a surface are joined by six tubes to the parts in the middle.

## Main results

* `FurtherProofs.PropertyP.exists_isSum_double`: the disjoint union of the parts.
* `FurtherProofs.PropertyP.exists_isUnion_double`: the double.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R] [T2Space R]
  [CompactSpace R] [Nonempty R] {α : Fin 2 → C(R, Circle)} {n : Fin 3 → R → ℝ}
  {u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r}

/-- The parts of the double are one half, and its ends are joined in pairs. -/
theorem exists_isSum_double (hn : IsStableFrame 𝓘(ℝ, ℂ) n u)
    (M : ∀ l : Fin 3, TwistedHalf (doubleFrame α n u (.inr l)) (doubleTurn α n (.inr l))
      (doubleField α n (.inr l))) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) S)
      (_ : IsManifold (𝓡 3) ∞ S) (_ : CompactSpace S) (_ : T2Space S) (_ : MulAction (Fin 2 → ℤˣ) S)
      (F : Fin 3 → (y : S) → TangentSpace (𝓡 3) y) (B : S → Matrix (Fin 4) (Fin 4) ℝ) (b : S → ℍ[ℝ])
      (O : TwistedHalf F B b) (φ : ∀ a, DoubleSlices α a → S)
      (j : ∀ a, (doubleHalf hn M a).toPiece → O.toPiece)
      (χ : ℤˣ × ℤˣ → (endRoots α).Cover → S),
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ F univ ∧ IsTwist F pairTwist ∧
      O.IsSum (doubleHalf hn M) φ j ∧ (∀ s y, χ (s, 1) y = φ (.inl s) y) ∧
      (∀ s l y, χ (s, -1) (endInclusion α l y) = φ (.inr l) (Sheets.mk s y)) ∧
      (∀ k, IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ)
        (fun i y => ((k.2 : ℤ) : ℝ) • (endRoots α).liftFrame (endSlicesFrame n u) i y) F (χ k)) ∧
      (Bijective fun p : (ℤˣ × ℤˣ) × (endRoots α).Cover => χ p.1 p.2) ∧
      (∀ k y, B (χ k y) = ((k.2 : ℤ) : ℝ) • endRotation n ((endRoots α).proj y)) ∧
      ∀ k y, b (χ k y) = normalField n ((endRoots α).proj y).proj.2 := by
  have h1 : ∀ a, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (doubleFrame α n u a) univ
    | .inl _ => RootData.isLocalFrameOn_liftFrame (isLocalFrameOn_endSlicesFrame hn)
    | .inr l => isLocalFrameOn_sheetsFrame (ε := fun _ : ℤˣ => -1)
        (f := (circleProductRoots α l).liftFrame (circleProductFrame n u))
        (RootData.isLocalFrameOn_liftFrame (isLocalFrameOn_circleProductFrame hn))
  have h2 : ∀ a, IsTwist (doubleFrame α n u a) pairTwist
    | .inl _ => RootData.isTwist _ _
    | .inr l => isTwist_sheetsFrame (ε := fun _ : ℤˣ => -1)
        (f := (circleProductRoots α l).liftFrame (circleProductFrame n u)) (RootData.isTwist _ _)
  obtain ⟨S, _, _, _, _, _, _, F, φ, hF, hFt, hφ, hφb⟩ := exists_framed_union (J := 𝓡 3) h1 h2
  let E := Equiv.ofBijective _ hφb
  let B : S → Matrix (Fin 4) (Fin 4) ℝ := fun z => doubleTurn α n (E.symm z).1 (E.symm z).2
  let b : S → ℍ[ℝ] := fun z => doubleField α n (E.symm z).1 (E.symm z).2
  have hB (a y) : B (φ a y) = doubleTurn α n a y :=
    congrArg (fun z : Σ a, DoubleSlices α a => doubleTurn α n z.1 z.2) (E.symm_apply_apply ⟨a, y⟩)
  have hb (a y) : b (φ a y) = doubleField α n a y :=
    congrArg (fun z : Σ a, DoubleSlices α a => doubleField α n z.1 z.2)
      (E.symm_apply_apply ⟨a, y⟩)
  have : Nonempty S := ⟨φ (.inl 1) (Classical.arbitrary (endRoots α).Cover)⟩
  obtain ⟨O, j, hO⟩ := TwistedHalf.exists_isSum (doubleHalf hn M) hφ hφb hB hb
  -- the ends of the parts in the middle
  have h3 (s : ℤˣ) (l : Fin 3) : IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ)
      (fun i y => -(circleProductRoots α l).liftFrame (circleProductFrame n u) i y) F
      fun y => φ (.inr l) (Sheets.mk s y) := by
    have h := (hφ (.inr l)).comp (isFrameEmbedding_sheetsMk (J := 𝓡 3) (G := Fin 2 → ℤˣ)
      (f := (circleProductRoots α l).liftFrame (circleProductFrame n u)) (fun _ : ℤˣ => -1) s)
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul, one_smul] at h
    exact h
  have h4 (s : ℤˣ) : ∃ χ : (endRoots α).Cover → S, IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ)
      (fun i y => -(endRoots α).liftFrame (endSlicesFrame n u) i y) F χ ∧
      ∀ l y, χ (endInclusion α l y) = φ (.inr l) (Sheets.mk s y) :=
    exists_isFrameEmbedding_of_sigma (fun l => (isFrameEmbedding_endInclusion α l).neg)
      bijective_endInclusion (h3 s) fun ⟨l, y⟩ ⟨l', y'⟩ h => by
        obtain ⟨h5, h6⟩ := Sigma.mk.inj_iff.1
          (hφb.1 (a₁ := ⟨.inr l, Sheets.mk s y⟩) (a₂ := ⟨.inr l', Sheets.mk s y'⟩) h)
        cases h5
        exact congrArg _ ((Sheets.isOpenEmbedding_mk s).injective (eq_of_heq h6))
  choose κ hκ hκe using h4
  have h5 (y : (endRoots α).Cover) : ∃ l z, endInclusion α l z = y := by
    obtain ⟨⟨l, z⟩, hz⟩ := bijective_endInclusion.2 y
    exact ⟨l, z, hz⟩
  let χ (p : ℤˣ × ℤˣ) (y : (endRoots α).Cover) : S := if p.2 = 1 then φ (.inl p.1) y else κ p.1 y
  have h6 (s : ℤˣ) : χ (s, 1) = φ (.inl s) := funext fun y => if_pos rfl
  have h7 (s : ℤˣ) : χ (s, -1) = κ s := funext fun y => if_neg (show (-1 : ℤˣ) ≠ 1 by decide)
  have key {P : ℤˣ × ℤˣ → Prop} (hP : ∀ s, P (s, 1)) (hP' : ∀ s, P (s, -1)) : ∀ k, P k := by
    rintro ⟨s, t⟩
    rcases Int.units_eq_one_or t with rfl | rfl
    exacts [hP s, hP' s]
  refine ⟨S, _, _, ‹_›, ‹_›, ‹_›, _, F, B, b, O, φ, j, χ, hF, hFt, hO, fun s y => congrFun (h6 s) y,
    fun s l y => (congrFun (h7 s) _).trans (hκe s l y), key (fun s => ?_) fun s => ?_, ?_,
    key (fun s y => ?_) fun s y => ?_, key (fun s y => ?_) fun s y => ?_⟩
  · simp only [h6, Units.val_one, Int.cast_one, one_smul]
    exact hφ (.inl s)
  · simp only [h7, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul, one_smul]
    exact hκ s
  · have h8 {a a' y y'} (h : φ a y = φ a' y') : (⟨a, y⟩ : Σ a, DoubleSlices α a) = ⟨a', y'⟩ :=
      hφb.1 h
    refine ⟨?_, fun z => ?_⟩
    · rintro ⟨⟨s, t⟩, y⟩ ⟨⟨s', t'⟩, y'⟩ (h : χ (s, t) y = χ (s', t') y')
      rcases Int.units_eq_one_or t with rfl | rfl <;> rcases Int.units_eq_one_or t' with rfl | rfl
      · rw [h6, h6] at h
        cases h8 h
        rfl
      · obtain ⟨l, y', rfl⟩ := h5 y'
        rw [h6, h7, hκe] at h
        cases h8 h
      · obtain ⟨l, y, rfl⟩ := h5 y
        rw [h6, h7, hκe] at h
        cases h8 h
      · obtain ⟨l, y, rfl⟩ := h5 y
        obtain ⟨l', y', rfl⟩ := h5 y'
        rw [h7, h7, hκe, hκe] at h
        obtain ⟨h9, h10⟩ := Sigma.mk.inj_iff.1 (h8 h)
        cases h9
        have h11 := eq_of_heq h10
        have h12 : s = s' := congrArg Sheets.index h11
        have h13 : y = y' := congrArg Sheets.proj h11
        rw [h12, h13]
    · obtain ⟨⟨s | l, y⟩, rfl⟩ := hφb.2 z
      · exact ⟨((s, 1), y), congrFun (h6 s) y⟩
      · obtain ⟨s, y, rfl⟩ : ∃ s z, Sheets.mk s z = y := ⟨_, _, Sheets.mk_index_proj y⟩
        exact ⟨((s, -1), endInclusion α l y), (congrFun (h7 s) _).trans (hκe s l y)⟩
  · rw [h6, Units.val_one, Int.cast_one, one_smul]
    exact hB (.inl s) y
  · obtain ⟨l, y, rfl⟩ := h5 y
    rw [h7, hκe]
    exact hB (.inr l) _
  · rw [h6]
    exact hb (.inl s) y
  · obtain ⟨l, y, rfl⟩ := h5 y
    rw [h7, hκe]
    exact hb (.inr l) _

/-- **The double** of the product of pants and a surface: the ends of the two copies of this product
are joined by tubes to the parts `M l`. -/
theorem exists_isUnion_double {up low : ℂ → R} (h : IsFramedDoubleTorus up low α n u)
    (M : ∀ l : Fin 3, TwistedHalf (doubleFrame α n u (.inr l)) (doubleTurn α n (.inr l))
      (doubleField α n (.inr l)))
    (hM : ∀ l, PreconnectedSpace (M l).toPiece) (hM' : ∃ l, 0 < (M l).card) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) S)
      (_ : IsManifold (𝓡 3) ∞ S) (_ : CompactSpace S) (_ : T2Space S) (_ : MulAction (Fin 2 → ℤˣ) S)
      (F : Fin 3 → (y : S) → TangentSpace (𝓡 3) y) (B : S → Matrix (Fin 4) (Fin 4) ℝ) (b : S → ℍ[ℝ])
      (O : TwistedHalf F B b) (φ : ∀ a, DoubleSlices α a → S)
      (j : ∀ a, (doubleHalf h.isStableFrame M a).toPiece → O.toPiece)
      (W : TwistedHalf (fun i y => -F i y) (fun y => -B y) b)
      (χ : ℤˣ → Sheets ℤˣ (endRoots α).Cover → S) (τ : W.toPiece → ℝ)
      (w : OpenPartialHomeomorph (ℝ × Sheets ℤˣ (endRoots α).Cover) W.toPiece) (X : TwistedSpace)
      (i : OpenPartialHomeomorph O.toPiece X) (k : OpenPartialHomeomorph W.toPiece X),
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ F univ ∧ IsTwist F pairTwist ∧
      O.IsSum (doubleHalf h.isStableFrame M) φ j ∧
      W.IsTube (sheetsFrame (fun _ => 1) ((endRoots α).liftFrame (endSlicesFrame n u)))
        (fun y => endRotation n ((endRoots α).proj (Sheets.proj y)))
        (fun y => normalField n ((endRoots α).proj (Sheets.proj y)).proj.2) χ τ w ∧
      (∀ s y, χ 1 (Sheets.mk s y) = φ (.inl s) y) ∧
      (∀ s l y, χ (-1) (Sheets.mk s (endInclusion α l y)) = φ (.inr l) (Sheets.mk s y)) ∧
      O.IsUnion W X i k 1 ∧ X.IsConnected := by
  have hn := h.isStableFrame
  have hp : ContMDiff (𝓡 3) (𝓡 3) ∞ (endRoots α).proj := RootData.contMDiff_proj
  obtain ⟨S, _, _, _, _, _, _, F, B, b, O, φ, j, χ, hF, hFt, hO, h1, h2, h3, h4, h5, h6⟩ :=
    exists_isSum_double hn M
  obtain ⟨W, τ, w, X, i, k, hW, hX⟩ := TwistedHalf.exists_isUnion_tubes (by simp)
    (RootData.isLocalFrameOn_liftFrame (isLocalFrameOn_endSlicesFrame hn))
    ((endRoots α).isTwist _) (fun i k => (contMDiff_endRotation hn i k).comp hp)
    (fun y => endRotation_mem hn _) (fun _ _ => rfl)
    (hn.contMDiff_normalField.comp (contMDiff_snd.comp (EndSlices.contMDiff_proj.comp hp)))
    (fun y => hn.normalField_mul_self _) (fun _ _ => rfl) O h3 h4 h5 h6
  refine ⟨S, _, _, ‹_›, ‹_›, ‹_›, _, F, B, b, O, φ, j, W, _, τ, w, X, i, k, hF, hFt, hO, hW, h1, h2,
    hX, hX.isConnected_of_isTube hW ?_ fun U hU _ hne hUχ => ?_⟩
  · have h7 (a) (ha : 0 < (doubleHalf hn M a).card) : 0 < O.card := by
      have h8 : 0 < O.time (j a (((doubleHalf hn M a).ends ⟨0, ha⟩).toFun (1, 0))) := by
        rw [hO.time_eq, (doubleHalf hn M a).time_toFun _ _ _ one_pos]
        exact one_pos
      exact (O.exists_toFun_eq _ h8).choose.pos
    exact h7 (.inr hM'.choose) hM'.choose_spec
  · have := h.isDoubleTorus.pathConnectedSpace_circleRoots h.isTorusLabel
    have h7 : ∀ a, PreconnectedSpace (doubleHalf hn M a).toPiece
      | .inl _ => inferInstanceAs (PreconnectedSpace (pantsRoots α).Cover)
      | .inr l => hM l
    have h8 (a) (hne : (j a ⁻¹' U).Nonempty) : j a ⁻¹' U = univ :=
      (hU.preimage (hO.isEmbedding a).contMDiff.continuous).eq_univ hne
    have h9 {a a' y y'} (hy : O.neck (1, φ a y) ∈ U ↔ O.neck (1, φ a' y') ∈ U) :
        (j a ⁻¹' U).Nonempty ↔ (j a' ⁻¹' U).Nonempty := by
      rw [hO.neck_eq _ _ _ one_pos, hO.neck_eq _ _ _ one_pos] at hy
      exact ⟨fun h => ⟨_, hy.1 ((h8 _ h).superset (mem_univ _))⟩,
        fun h => ⟨_, hy.2 ((h8 _ h).superset (mem_univ _))⟩⟩
    have h10 (s l) : (j (.inl s) ⁻¹' U).Nonempty ↔ (j (.inr l) ⁻¹' U).Nonempty := by
      obtain ⟨y, -⟩ := RootData.surjective_proj (b := circleProductRoots α l)
        (Classical.arbitrary (CircleProduct R))
      refine h9 (y := endInclusion α l y) (y' := Sheets.mk s y) ?_
      rw [← h1, ← h2]
      exact hUχ (Sheets.mk s (endInclusion α l y))
    obtain ⟨x, hx⟩ := hne
    obtain ⟨⟨a, z⟩, rfl⟩ := hO.bijective.2 x
    have h11 : (j (.inr 0) ⁻¹' U).Nonempty := by
      rcases a with s | l
      · exact (h10 s 0).1 ⟨z, hx⟩
      · exact (h10 1 0).1 ((h10 1 l).2 ⟨z, hx⟩)
    have h12 : ∀ a, (j a ⁻¹' U).Nonempty
      | .inl s => (h10 s 0).2 h11
      | .inr l => (h10 1 l).1 ((h10 1 0).2 h11)
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨⟨a, z⟩, rfl⟩ := hO.bijective.2 x
    exact (h8 a (h12 a)).superset (mem_univ z)

end FurtherProofs.PropertyP
