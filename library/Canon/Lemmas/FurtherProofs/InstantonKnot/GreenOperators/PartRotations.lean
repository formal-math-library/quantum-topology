/-
The rotation of a part of the values of operators over a line and a copy of this part.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PartTurns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SignedSums
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedClasses

/-!
# Rotations of a part and its copy

Let a part of the values of operators over a line have a copy beside all values.  An isomorphism of
the copy is rotated into the part.  The quarter turn carries an operator on the copy, beside a
static operator, to the same operator on the part.

## Main results

* `FurtherProofs.InstantonKnot.IsGreenPart.exists_turns`: the isomorphisms and the rotations.
* `FurtherProofs.InstantonKnot.IsGreenPart.apply_turnedOperator`: **the quarter turn of an
  operator.**
-/

open ContinuousLinearMap MeasureTheory Topology WithLp
open scoped BoundedContinuousFunction
open FloerAnalysis (fibreMul)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Operators with other names of the further unknowns and equations. -/
private theorem exists_renamed {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p q p' q' : ℕ} (hp : p = p') (hq : q' = q)
    (S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)) :
    ∃ V : E × (Fin p' → ℝ) →L[ℝ] F × (Fin q' → ℝ), (∀ σ : BorderFunction E F, σ V = σ S) ∧
      ∀ x a, V (x, a) = ((S (x, a ∘ Fin.cast hp)).1, (S (x, a ∘ Fin.cast hp)).2 ∘ Fin.cast hq) := by
  subst hp hq
  exact ⟨S, fun _ => rfl, fun _ _ => rfl⟩

/-- An operator on one of two copies of a part is turned to the other one. -/
private theorem exists_turned_part {G E F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : G ≃L[ℝ] E × F) {ρ : G →L[ℝ] G} {i : F →L[ℝ] E} {r : E →L[ℝ] F} (hir : ∀ x, r (i x) = x)
    (hρ : ∀ f, Φ (ρ f) = ((Φ f).1 - i (r (Φ f).1) - i (Φ f).2, r (Φ f).1)) {D : E →L[ℝ] E}
    {D₂ : F →L[ℝ] F} (hD : ∀ x, D (i x) = i (D₂ x)) (hD' : ∀ x, r (D x) = D₂ (r x)) {m n : ℕ}
    {P P' : F × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ)}
    (hP : ∀ x a, P' (x, a) = ((P (x, -a)).1, -(P (x, -a)).2)) :
    ∃ V : G × (Fin (0 + m) → ℝ) →L[ℝ] G × (Fin (0 + n) → ℝ),
      (∀ σ : BorderFunction G G, σ V = σ (carried Φ.symm Φ.symm (together
        (.inl ℝ _ _ ∘L D ∘L .fst ℝ _ _ + i.prodMap (.id ℝ _) ∘L (P - .inl ℝ _ _ ∘L D₂ ∘L .fst ℝ _ _)
          ∘L r.prodMap (.id ℝ _)) (withoutBorder D₂)))) ∧
      ρ.prodMap (.id ℝ _) ∘L carried Φ.symm Φ.symm (together (withoutBorder D) P') =
        V ∘L ρ.prodMap (.id ℝ _) := by
  have hX (x : E) (a : Fin m → ℝ) : (.inl ℝ _ _ ∘L D ∘L .fst ℝ _ _ + i.prodMap (.id ℝ _) ∘L
      (P - .inl ℝ _ _ ∘L D₂ ∘L .fst ℝ _ _) ∘L r.prodMap (.id ℝ _) :
        E × (Fin m → ℝ) →L[ℝ] E × (Fin n → ℝ)) (x, a) =
      (D x + i ((P (r x, a)).1 - D₂ (r x)), (P (r x, a)).2) := by
    refine Prod.ext rfl ?_
    change 0 + ((P (r x, a)).2 - 0) = (P (r x, a)).2
    rw [zero_add, sub_zero]
  generalize (.inl ℝ _ _ ∘L D ∘L .fst ℝ _ _ + i.prodMap (.id ℝ _) ∘L
    (P - .inl ℝ _ _ ∘L D₂ ∘L .fst ℝ _ _) ∘L r.prodMap (.id ℝ _) :
      E × (Fin m → ℝ) →L[ℝ] E × (Fin n → ℝ)) = X at hX ⊢
  obtain ⟨V, hV, hV'⟩ := exists_renamed (zero_add m).symm (zero_add n)
    (carried Φ.symm Φ.symm (together X (withoutBorder D₂)))
  refine ⟨V, hV, ContinuousLinearMap.ext fun ⟨f, y⟩ => ?_⟩
  obtain ⟨⟨e, a⟩, rfl⟩ := (append 0 m).surjective y
  have h1 {p q p' q' : ℕ} (S : E × (Fin p → ℝ) →L[ℝ] E × (Fin q → ℝ))
      (T : F × (Fin p' → ℝ) →L[ℝ] F × (Fin q' → ℝ)) (f : G) (a : Fin p → ℝ) (b : Fin p' → ℝ) :
      carried Φ.symm Φ.symm (together S T) (f, append p p' (a, b)) =
        (Φ.symm ((S ((Φ f).1, a)).1, (T ((Φ f).2, b)).1),
          append q q' ((S ((Φ f).1, a)).2, (T ((Φ f).2, b)).2)) :=
    congrArg (fun y : (E × F) × (Fin (q + q') → ℝ) => (Φ.symm y.1, y.2))
      (together_apply (S₁ := S) (S₂ := T) (Φ f) a b)
  have h2 : append 0 m (e, a) ∘ Fin.cast (zero_add m).symm = append m 0 (a, e) := by
    rw [append_apply, append_apply, Fin.append_left_nil _ _ rfl, Fin.append_right_nil _ _ rfl]
    rfl
  have h3 (b : Fin n → ℝ) : append n 0 (b, e) ∘ Fin.cast (zero_add n) = append 0 n (e, b) := by
    rw [append_apply, append_apply, Fin.append_left_nil _ _ rfl, Fin.append_right_nil _ _ rfl]
    rfl
  have h4 : P (-(Φ f).2, a) = (-(P ((Φ f).2, -a)).1, -(P ((Φ f).2, -a)).2) := by
    rw [← neg_neg a, ← Prod.neg_mk, map_neg, neg_neg]
    rfl
  have h5 : r (Φ (ρ f)).1 = -(Φ f).2 := by
    rw [hρ, map_sub, map_sub, hir, hir, sub_self, zero_sub]
  change (ρ (carried Φ.symm Φ.symm (together (withoutBorder D) P') (f, append 0 m (e, a))).1,
    (carried Φ.symm Φ.symm (together (withoutBorder D) P') (f, append 0 m (e, a))).2) =
      V (ρ f, append 0 m (e, a))
  rw [hV', h2, h1, h1, hX, hP, h5, h4]
  refine Prod.ext (Φ.eq_symm_apply.2 ?_) (h3 _).symm
  rw [hρ, hρ, Φ.apply_symm_apply]
  refine Prod.ext ?_ (hD' _)
  change D (Φ f).1 - i (r (D (Φ f).1)) - i (P ((Φ f).2, -a)).1 =
    D ((Φ f).1 - i (r (Φ f).1) - i (Φ f).2) + i (-(P ((Φ f).2, -a)).1 - D₂ (-(Φ f).2))
  simp only [map_sub, map_neg, hD, hD']
  abel

variable {H H₂ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H₂]
  [InnerProductSpace ℝ H₂] {R : PathOperator H} {R₂ : PathOperator H₂} {ι : H₂ →L[ℝ] H}
  {π : H →L[ℝ] H₂} {u v b b' : H₂ →L[ℝ] H₂} {J β : H →L[ℝ] H} {I : H₂ →L[ℝ] H₂}

namespace IsTurn

/-- The term of the operator to which a turn carries a static one is unique. -/
private theorem term_eq_of_comp_eq {g c p p' : H →L[ℝ] H}
    (h : IsTurn R (.const ℝ g) (.const ℝ c)) (hp : g ∘L β = c + p ∘L g)
    (hp' : g ∘L β = c + p' ∘L g) : p = p' := by
  obtain ⟨g, rfl⟩ := h.isInvertible
  have h1 := add_left_cancel (hp.symm.trans hp')
  exact ContinuousLinearMap.ext fun x =>
    g.apply_symm_apply x ▸ DFunLike.congr_fun h1 (g.symm x)

/-- Operators which are conjugate to `T` by the turn. -/
private theorem turnedOperator_eq_of_comp {g c : H →L[ℝ] H}
    (h : IsTurn R (.const ℝ g) (.const ℝ c)) {p q : ℕ}
    {T S : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)}
    (hS : (g.compLpL 2 volume).prodMap (.id ℝ _) ∘L T =
      S ∘L (turnUnknowns R (.const ℝ g) (.const ℝ c)).prodMap (.id ℝ _)) :
    turnedOperator R g c T = S := by
  have h1 := (h.comp_eq_turnedOperator_comp T).symm.trans hS
  refine ContinuousLinearMap.ext fun x => ?_
  obtain ⟨x, rfl⟩ :=
    (h.isInvertible_turnUnknowns.prodMap (isInvertible_id (Fin p → ℝ))).surjective x
  exact DFunLike.congr_fun h1 x

end IsTurn

/-! ### Rotations -/

private theorem partRotation_zero : partRotation ι π 0 = .id ℝ (WithLp 2 (H × H₂)) := by
  refine ContinuousLinearMap.ext fun x => (WithLp.equiv 2 (H × H₂)).injective (Prod.ext ?_ ?_) <;>
    simp [partRotation]

private theorem continuous_partRotation : Continuous (partRotation ι π) := by
  have h1 : Continuous fun θ : ℝ => (.fst ℝ H H₂ + ι ∘L ((Real.cos θ - 1) • π ∘L .fst ℝ H H₂ -
      Real.sin θ • .snd ℝ H H₂) : H × H₂ →L[ℝ] H) :=
    continuous_const.add (continuous_const.clm_comp (by fun_prop))
  have h2 : Continuous fun θ : ℝ => (Real.sin θ • π ∘L .fst ℝ H H₂ + Real.cos θ • .snd ℝ H H₂ :
      H × H₂ →L[ℝ] H₂) := by fun_prop
  exact continuous_const.clm_comp
    (((ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (h1.prodMk h2)).clm_comp continuous_const)

/-- The rotation commutes with terms which agree on the part and its copy. -/
private theorem partRotation_comp_termSum (hι : β ∘L ι = ι ∘L b) (hπ : π ∘L β = b ∘L π) (θ : ℝ) :
    partRotation ι π θ ∘L termSum β b = termSum β b ∘L partRotation ι π θ := by
  have h1 (x : H₂) : β (ι x) = ι (b x) := DFunLike.congr_fun hι x
  have h2 (x : H) : π (β x) = b (π x) := DFunLike.congr_fun hπ x
  refine ContinuousLinearMap.ext fun x => (WithLp.equiv 2 (H × H₂)).injective (Prod.ext ?_ ?_)
  · change β x.fst + ι ((Real.cos θ - 1) • π (β x.fst) - Real.sin θ • b x.snd) =
      β (x.fst + ι ((Real.cos θ - 1) • π x.fst - Real.sin θ • x.snd))
    simp only [map_add, map_sub, map_smul, h1, h2]
  · change Real.sin θ • π (β x.fst) + Real.cos θ • b x.snd =
      b (Real.sin θ • π x.fst + Real.cos θ • x.snd)
    simp only [map_add, map_smul, h2]

private theorem partRotation_comp_termSum_comp (ι : H₂ →L[ℝ] H) (π : H →L[ℝ] H₂)
    (v : H₂ →L[ℝ] H₂) :
    partRotation ι π (Real.pi / 2) ∘L termSum 0 v ∘L partRotation ι π (-(Real.pi / 2)) =
      termSum (ι ∘L v ∘L π) 0 := by
  refine ContinuousLinearMap.ext fun x => (WithLp.equiv 2 (H × H₂)).injective (Prod.ext ?_ ?_) <;>
    simp [partRotation, termSum]

/-- Rotations carry terms of turned operators along. -/
private theorem rotated_comp_eq {ρ ρ' g c p : H →L[ℝ] H} (hρ : ρ' ∘L ρ = .id ℝ H)
    (hβ : ρ' ∘L β = β ∘L ρ') (h : g ∘L β = c + p ∘L g) :
    (ρ ∘L g ∘L ρ') ∘L β = ρ ∘L c ∘L ρ' + (ρ ∘L p ∘L ρ') ∘L ρ ∘L g ∘L ρ' := by
  refine ContinuousLinearMap.ext fun x => ?_
  have h1 (x : H) : ρ' (ρ x) = x := DFunLike.congr_fun hρ x
  have h2 : ρ' (β x) = β (ρ' x) := DFunLike.congr_fun hβ x
  have h3 (x : H) : g (β x) = c x + p (g x) := DFunLike.congr_fun h x
  change ρ (g (ρ' (β x))) = ρ (c (ρ' x)) + ρ (p (ρ' (ρ (g (ρ' x)))))
  rw [h1, h2, h3, map_add]

/-- The quarter turn of a part and its copy. -/
private theorem lpProd_compLpL_partRotation (f : SquarePaths (WithLp 2 (H × H₂))) :
    lpProd H H₂ volume ((partRotation ι π (Real.pi / 2)).compLpL 2 volume f) =
      ((lpProd H H₂ volume f).1 - ι.compLpL 2 volume (π.compLpL 2 volume (lpProd H H₂ volume f).1) -
        ι.compLpL 2 volume (lpProd H H₂ volume f).2,
          π.compLpL 2 volume (lpProd H H₂ volume f).1) := by
  have h1 : fstL 2 ℝ H H₂ ∘L partRotation ι π (Real.pi / 2) =
      fstL 2 ℝ H H₂ + -(ι ∘L π ∘L fstL 2 ℝ H H₂) + -(ι ∘L sndL 2 ℝ H H₂) := by
    refine ContinuousLinearMap.ext fun x => ?_
    change x.fst + ι ((Real.cos (Real.pi / 2) - 1) • π x.fst - Real.sin (Real.pi / 2) • x.snd) =
      x.fst + -ι (π x.fst) + -ι x.snd
    rw [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_sub, neg_one_smul, one_smul, map_sub,
      map_neg]
    abel
  have h2 : sndL 2 ℝ H H₂ ∘L partRotation ι π (Real.pi / 2) = π ∘L fstL 2 ℝ H H₂ := by
    refine ContinuousLinearMap.ext fun x => ?_
    change Real.sin (Real.pi / 2) • π x.fst + Real.cos (Real.pi / 2) • x.snd = π x.fst
    rw [Real.cos_pi_div_two, Real.sin_pi_div_two, one_smul, zero_smul, add_zero]
  have h3 := compLpL_compLpL (fstL 2 ℝ H H₂) (partRotation ι π (Real.pi / 2)) f
  have h4 := compLpL_compLpL (sndL 2 ℝ H H₂) (partRotation ι π (Real.pi / 2)) f
  rw [h1, add_compLpL_apply, add_compLpL_apply, neg_compLpL, neg_compLpL, ← compLpL_compLpL,
    ← compLpL_compLpL, ← compLpL_compLpL, ← sub_eq_add_neg, ← sub_eq_add_neg] at h3
  rw [h2, ← compLpL_compLpL] at h4
  exact Prod.ext h3 h4

namespace IsGreenPart

variable (hp : IsGreenPart R R₂ ι π)
include hp

/-- The turns which lead from the map `u` of a copy of a part to that of the part, and the rotations
of the part and its copy. -/
theorem exists_turns (hu : IsTurn R₂ (.const ℝ u) (.const ℝ v)) (hIu : I ∘L u = u ∘L I)
    (hι : J ∘L ι ∘L (u - .id ℝ H₂) = ι ∘L I ∘L (u - .id ℝ H₂))
    (hπ : (u - .id ℝ H₂) ∘L π ∘L J = (u - .id ℝ H₂) ∘L I ∘L π) :
    ∃ g c ρ : unitInterval → WithLp 2 (H × H₂) →L[ℝ] WithLp 2 (H × H₂), Continuous g ∧
      Continuous c ∧ Continuous ρ ∧
      (∀ z, IsTurn (greenSum R R₂) (.const ℝ (g z)) (.const ℝ (c z))) ∧
      (∀ z, IsTurn (greenSum R R₂) (.const ℝ (ρ z)) (.const ℝ 0)) ∧
      (g 0 = termSum (.id ℝ H) u ∧ c 0 = termSum 0 v ∧ ρ 0 = .id ℝ _) ∧
      (g 1 = termSum (partMap ι π u) (.id ℝ H₂) ∧ c 1 = termSum (ι ∘L v ∘L π) 0 ∧
        ρ 1 = partRotation ι π (Real.pi / 2)) ∧
      (∀ z, termSum J I ∘L g z = g z ∘L termSum J I) ∧
      ∀ {β : H →L[ℝ] H} {b b' : H₂ →L[ℝ] H₂}, β ∘L ι = ι ∘L b → π ∘L β = b ∘L π →
        u ∘L b = v + b' ∘L u → ∀ z p, g z ∘L termSum β b = c z + p ∘L g z →
          ρ z ∘L termSum β b = termSum β b ∘L ρ z ∧ ρ z ∘L termSum β b' = p ∘L ρ z := by
  let θ (z : unitInterval) : ℝ := z * (Real.pi / 2)
  have hθ : Continuous θ := continuous_subtype_val.mul continuous_const
  have hθ' : Continuous fun z => partRotation ι π (θ z) := continuous_partRotation.comp hθ
  have hθ'' : Continuous fun z => partRotation ι π (-θ z) := continuous_partRotation.comp hθ.neg
  have hθ0 : θ 0 = 0 := zero_mul _
  have hθ1 : θ 1 = Real.pi / 2 := one_mul _
  refine ⟨fun z => rotatedMap ι π u (θ z),
    fun z => partRotation ι π (θ z) ∘L termSum 0 v ∘L partRotation ι π (-θ z),
    fun z => partRotation ι π (θ z), hθ'.clm_comp (continuous_const.clm_comp hθ''),
    hθ'.clm_comp (continuous_const.clm_comp hθ''), hθ', fun z => hp.isTurn_rotatedMap hu _,
    fun z => hp.isTurn_partRotation _, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    fun z => termSum_comp_rotatedMap hp.comp_eq hIu hι hπ _, fun {β b b'} h1 h2 h3 z p h4 => ?_⟩
  · change partRotation ι π (θ 0) ∘L _ ∘L partRotation ι π (-θ 0) = _
    rw [hθ0, neg_zero, partRotation_zero]
    rfl
  · change partRotation ι π (θ 0) ∘L _ ∘L partRotation ι π (-θ 0) = _
    rw [hθ0, neg_zero, partRotation_zero]
    rfl
  · change partRotation ι π (θ 0) = _
    rw [hθ0, partRotation_zero]
  · change rotatedMap ι π u (θ 1) = _
    rw [hθ1, rotatedMap_pi_div_two hp.comp_eq]
  · change partRotation ι π (θ 1) ∘L _ ∘L partRotation ι π (-θ 1) = _
    rw [hθ1, partRotation_comp_termSum_comp]
  · change partRotation ι π (θ 1) = _
    rw [hθ1]
  have h5 := partRotation_neg hp.comp_eq (-θ z)
  rw [neg_neg] at h5
  refine ⟨partRotation_comp_termSum h1 h2 _, ?_⟩
  have h6 := (hp.isTurn_rotatedMap hu (θ z)).term_eq_of_comp_eq h4 (rotated_comp_eq
    (p := termSum β b') h5 (partRotation_comp_termSum h1 h2 _) ?_)
  · rw [h6, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, h5,
      ContinuousLinearMap.comp_id]
  exact ContinuousLinearMap.ext fun f => (WithLp.equiv 2 (H × H₂)).injective
    (Prod.ext (zero_add _).symm (DFunLike.congr_fun h3 f.snd))

/-! ### Static operators -/

theorem compLpL_compLpL (f : SquarePaths H₂) :
    π.compLpL 2 volume (ι.compLpL 2 volume f) = f := by
  rw [InstantonKnot.compLpL_compLpL, hp.comp_eq]
  exact Lp.ext ((ContinuousLinearMap.id ℝ H₂).coeFn_compLpL f)

private theorem greenOperator_inclusion (hι : β ∘L ι = ι ∘L b) (f : SquarePaths H₂) :
    greenOperator R (.const ℝ β) (ι.compLpL 2 volume f) =
      ι.compLpL 2 volume (greenOperator R₂ (.const ℝ b) f) := by
  change ι.compLpL 2 volume f + fibreMul volume 2 (.const ℝ β) (R (ι.compLpL 2 volume f)) =
    ι.compLpL 2 volume (f + fibreMul volume 2 (.const ℝ b) (R₂ f))
  rw [hp.comp_inclusion, fibreMul_const, fibreMul_const, InstantonKnot.compLpL_compLpL, hι,
    ← InstantonKnot.compLpL_compLpL, map_add]

private theorem projection_greenOperator (hπ : π ∘L β = b ∘L π) (f : SquarePaths H) :
    π.compLpL 2 volume (greenOperator R (.const ℝ β) f) =
      greenOperator R₂ (.const ℝ b) (π.compLpL 2 volume f) := by
  change π.compLpL 2 volume (f + fibreMul volume 2 (.const ℝ β) (R f)) =
    π.compLpL 2 volume f + fibreMul volume 2 (.const ℝ b) (R₂ (π.compLpL 2 volume f))
  rw [← hp.comp_projection, fibreMul_const, fibreMul_const, map_add, InstantonKnot.compLpL_compLpL,
    hπ, ← InstantonKnot.compLpL_compLpL]

variable (hι : β ∘L ι = ι ∘L b) (hπ : π ∘L β = b ∘L π)
include hι hπ

/-- An invertible static operator is invertible on the part. -/
theorem isInvertible_greenOperator (h : (greenOperator R (.const ℝ β)).IsInvertible) :
    (greenOperator R₂ (.const ℝ b)).IsInvertible := by
  have h1 := hp.greenOperator_inclusion hι
  have h2 := hp.projection_greenOperator hπ
  obtain ⟨T, hT⟩ := h
  rw [← hT] at h1 h2
  refine ⟨.equivOfInverse (greenOperator R₂ (.const ℝ b)) (π.compLpL 2 volume ∘L
    T.symm.toContinuousLinearMap ∘L ι.compLpL 2 volume) (fun f => ?_) fun f => ?_, rfl⟩
  · change π.compLpL 2 volume (T.symm (ι.compLpL 2 volume _)) = f
    rw [← h1]
    exact (congrArg _ (T.symm_apply_apply _)).trans (hp.compLpL_compLpL f)
  · change greenOperator R₂ (.const ℝ b) (π.compLpL 2 volume (T.symm (ι.compLpL 2 volume f))) = f
    rw [← h2]
    exact (congrArg _ (T.apply_symm_apply _)).trans (hp.compLpL_compLpL f)

/-- **The quarter turn** carries an operator on the copy to the part. -/
theorem apply_turnedOperator {m n : ℕ}
    {P P' : SquarePaths H₂ × (Fin m → ℝ) →L[ℝ] SquarePaths H₂ × (Fin n → ℝ)}
    (hP : ∀ f a, P' (f, a) = ((P (f, -a)).1, -(P (f, -a)).2))
    (σ : BorderFunction (SquarePaths (WithLp 2 (H × H₂))) (SquarePaths (WithLp 2 (H × H₂)))) :
    σ (turnedOperator (greenSum R R₂) (partRotation ι π (Real.pi / 2)) 0
      (greenTogether (withoutBorder (greenOperator R (.const ℝ β))) P')) =
      σ (greenTogether (insertPart ι π (greenOperator R (.const ℝ β))
        (greenOperator R₂ (.const ℝ b)) P) (withoutBorder (greenOperator R₂ (.const ℝ b)))) := by
  obtain ⟨V, hV, hV'⟩ := exists_turned_part (lpProd H H₂ volume)
    (ρ := (partRotation ι π (Real.pi / 2)).compLpL 2 volume) (i := ι.compLpL 2 volume)
    (r := π.compLpL 2 volume) hp.compLpL_compLpL lpProd_compLpL_partRotation
    (hp.greenOperator_inclusion hι) (hp.projection_greenOperator hπ) hP
  have h1 : turnUnknowns (greenSum R R₂) (.const ℝ (partRotation ι π (Real.pi / 2))) (.const ℝ 0) =
      (partRotation ι π (Real.pi / 2)).compLpL 2 volume := by
    refine ContinuousLinearMap.ext fun f => ?_
    have h2 : fibreMul volume 2 (.const ℝ (0 : WithLp 2 (H × H₂) →L[ℝ] WithLp 2 (H × H₂))) = 0 :=
      map_zero (fibreMul volume 2)
    rw [turnUnknowns_apply, fibreMul_const, h2, zero_apply, add_zero]
  have h2 := (hp.isTurn_partRotation (Real.pi / 2)).turnedOperator_eq_of_comp (c := 0) (S := V)
    (T := greenTogether (withoutBorder (greenOperator R (.const ℝ β))) P') (by rw [h1]; exact hV')
  exact (congrArg (σ ·) h2).trans (hV σ)

end IsGreenPart

end FurtherProofs.InstantonKnot
