/-
Signs of operators with parameters in a basis of them.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SeveralEquations
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Turn

/-!
# Parameters in a basis

An orientation gives signs of operators with parameters.  These are the signs of the operators whose
further unknowns are the coordinates of the parameters in a basis, times the orientation of this
basis.

## Main result

* `FurtherProofs.InstantonKnot.Orientation.signOf_eq_frameSign_mul`
-/

open Module

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E F Λ Φ Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ] [Subsingleton Φ]
  [TopologicalSpace Z] {D : Z → E →L[ℝ] F}

/-- The values of the operator in the directions of a basis `b` of the parameters. -/
private def inBasis {m : ℕ} (b : Basis (Fin m) ℝ Λ) (L : Λ × E →L[ℝ] F × Φ) (q : ℕ) :
    E × (Fin m → ℝ) →L[ℝ] F × (Fin q → ℝ) :=
  (.inl ℝ F _ ∘L .fst ℝ F Φ) ∘L L ∘L
    ((b.equivFunL.symm : (Fin m → ℝ) →L[ℝ] Λ).prodMap (.id ℝ E)) ∘L
      (ContinuousLinearEquiv.prodComm ℝ E (Fin m → ℝ) : _ →L[ℝ] _)

omit [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ] [Subsingleton Φ] in
private theorem inBasis_apply {m : ℕ} (b : Basis (Fin m) ℝ Λ) (L : Λ × E →L[ℝ] F × Φ) (q : ℕ)
    (x : E × (Fin m → ℝ)) : inBasis b L q x = ((L (b.equivFun.symm x.2, x.1)).1, 0) := rfl

omit [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ] in
private theorem isInvertible_inBasis {m : ℕ} (b : Basis (Fin m) ℝ Λ) {L : Λ × E →L[ℝ] F × Φ}
    (hL : L.IsInvertible) : (inBasis b L 0).IsInvertible := by
  obtain ⟨e, rfl⟩ := hL
  refine ⟨((ContinuousLinearEquiv.prodComm ℝ E _).trans
    (b.equivFunL.symm.prodCongr (.refl ℝ E))).trans (e.trans
      ((ContinuousLinearEquiv.refl ℝ F).prodCongr
        (ContinuousLinearEquiv.equivOfInverse (0 : Φ →L[ℝ] (Fin 0 → ℝ)) 0
          (fun _ => Subsingleton.elim _ _) fun _ => Subsingleton.elim _ _))), ?_⟩
  ext x <;> rfl

omit [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ] in
/-- The signs in two bases. -/
private theorem sign_inBasis (o : Orientation D) {z : Z} {m k q : ℕ} (hk : k = m) (hq : q = 0)
    (b : Basis (Fin m) ℝ Λ) (c : Basis (Fin k) ℝ Λ) {L : Λ × E →L[ℝ] F × Φ} (hL : L.IsInvertible)
    (h0 : .fst ℝ F Φ ∘L L ∘L .inr ℝ Λ E = D z) [CompleteSpace E] [CompleteSpace F] :
    o.sign z (inBasis c L q) =
      SignType.sign ((c.reindex (finCongr hk)).det b) * o.sign z (inBasis b L 0) := by
  subst hk hq
  have h1 : corner (inBasis c L 0) = D z := by
    rw [← h0]
    ext x
    simp [corner_apply, inBasis_apply]
  have h2 := o.sign_onSecond h1 (isInvertible_inBasis c hL) (b.equivFunL.symm.trans c.equivFunL)
    (.refl ℝ _)
  have h3 : onSecond F (.refl ℝ (Fin 0 → ℝ)) ∘L inBasis c L 0 ∘L
      onSecond E (b.equivFunL.symm.trans c.equivFunL) = inBasis b L 0 := by
    refine ContinuousLinearMap.ext fun x => Prod.ext ?_ (Subsingleton.elim _ _)
    change (L (c.equivFun.symm (c.equivFun (b.equivFun.symm x.2)), x.1)).1 = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  have h4 : LinearMap.det (b.equivFunL.symm.trans c.equivFunL).toLinearMap =
      (c.reindex (finCongr rfl)).det b := by
    rw [← LinearMap.det_toMatrix', Basis.det_apply]
    congr 1
    ext i j
    have h5 : b.equivFunL.symm (Pi.single j 1) = b j := (b.equivFun_symm_apply _).trans (by simp)
    simp [LinearMap.toMatrix'_apply, Basis.toMatrix_apply, h5]
  have h5 : (c.reindex (finCongr rfl)).det b ≠ 0 :=
    ((c.reindex (finCongr rfl)).isUnit_det b).ne_zero
  have h6 : LinearMap.det (ContinuousLinearEquiv.refl ℝ (Fin 0 → ℝ)).toLinearMap = 1 :=
    LinearMap.det_id
  rw [h3, h4, h6, sign_one, SignType.coe_one, mul_one] at h2
  rw [h2]
  rcases h5.lt_or_gt with h | h
  · rw [sign_neg h]
    simp
  · rw [sign_pos h]
    simp

omit [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ] [Subsingleton Φ] in
/-- Further unknowns may be changed by values of the operator. -/
private theorem sign_comp_shear (o : Orientation D) {z : Z} {m q : ℕ}
    {S : E × (Fin m → ℝ) →L[ℝ] F × (Fin q → ℝ)} (hS : corner S = D z) (hi : S.IsInvertible)
    (J : (Fin m → ℝ) →L[ℝ] E) :
    (S ∘L (.id ℝ _ + .inl ℝ E _ ∘L J ∘L .snd ℝ E _)).IsInvertible ∧
      o.sign z (S ∘L (.id ℝ _ + .inl ℝ E _ ∘L J ∘L .snd ℝ E _)) = o.sign z S := by
  let R (t : ℝ) : E × (Fin m → ℝ) →L[ℝ] F × (Fin q → ℝ) :=
    S ∘L (.id ℝ _ + t • .inl ℝ E _ ∘L J ∘L .snd ℝ E _)
  have h1 (t : ℝ) : (R t).IsInvertible :=
    hi.comp ⟨.equivOfInverse (.id ℝ _ + t • .inl ℝ E _ ∘L J ∘L .snd ℝ E _)
      (.id ℝ _ - t • .inl ℝ E _ ∘L J ∘L .snd ℝ E _) (fun x => by ext <;> simp)
        fun x => by ext <;> simp, rfl⟩
  have h2 : Continuous R := by unfold R; fun_prop
  have h3 (t : ℝ) : corner (R t) = D z := by
    rw [← hS]
    ext x
    simp [corner_apply, R, Prod.mk_zero_zero]
  have h4 : R 0 = S := by simp [R]
  have h5 : R 1 = S ∘L (.id ℝ _ + .inl ℝ E _ ∘L J ∘L .snd ℝ E _) := by simp [R]
  exact ⟨h5 ▸ h1 1, by
    rw [← h5, o.sign_eq_of_continuous (f := fun _ : ℝ => z) continuous_const h2 h3 h1 1 0, h4]⟩

/-- **The sign of an operator with parameters** in a basis of them.  The further unknowns may be
changed by values of the operator. -/
theorem Orientation.signOf_eq_frameSign_mul [CompleteSpace E] [CompleteSpace F] (o : Orientation D)
    {z : Z} {m : ℕ} (b : Basis (Fin m) ℝ Λ) {L : Λ × E →L[ℝ] F × Φ} (hL : L.IsInvertible)
    {S : E × (Fin m → ℝ) →L[ℝ] F × (Fin 0 → ℝ)} (hS : corner S = D z)
    (h0 : ∀ x, (L (0, x)).1 = D z x)
    (h : ∀ j, ∃ J, (L (b j, 0)).1 = (S (0, Pi.single j 1)).1 + D z J) :
    S.IsInvertible ∧ o.signOf z L = frameSign b * o.sign z S := by
  choose J hJ using h
  have h1 : .fst ℝ F Φ ∘L L ∘L .inr ℝ Λ E = D z := ContinuousLinearMap.ext h0
  have h2 : bordered L = inBasis (finBasis ℝ Λ) L (finrank ℝ Φ) :=
    ContinuousLinearMap.ext fun x => Prod.ext rfl ((congrArg (finBasis ℝ Φ).equivFunL
      (Subsingleton.elim (L ((finBasis ℝ Λ).equivFunL.symm x.2, x.1)).2 0)).trans (map_zero _))
  have h3 := sign_inBasis o ((finrank_eq_card_basis b).trans (Fintype.card_fin m))
    (finrank_zero_of_subsingleton (R := ℝ) (M := Φ)) b (finBasis ℝ Λ) hL h1
  have hc : corner (inBasis b L 0) = D z := by
    rw [← h1]
    ext x
    simp [corner_apply, inBasis_apply]
  let J' : (Fin m → ℝ) →L[ℝ] E := -∑ j, (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin m => ℝ) j).smulRight (J j)
  obtain ⟨h4, h5⟩ := sign_comp_shear o hc (isInvertible_inBasis b hL) J'
  have h6 : inBasis b L 0 ∘L (.id ℝ _ + .inl ℝ E _ ∘L J' ∘L .snd ℝ E _) = S := by
    have h7 : (.fst ℝ F Φ ∘L L ∘L .inl ℝ Λ E) ∘L (b.equivFunL.symm : (Fin m → ℝ) →L[ℝ] Λ) +
        D z ∘L J' = .fst ℝ F _ ∘L S ∘L .inr ℝ E _ := by
      refine ContinuousLinearMap.coe_injective ((Pi.basisFun ℝ (Fin m)).ext fun j => ?_)
      have h8 : b.equivFunL.symm (Pi.single j 1) = b j := (b.equivFun_symm_apply _).trans (by simp)
      have h9 : J' (Pi.single j 1) = -J j := by simp [J', Pi.single_apply]
      simp [h8, h9, hJ]
    refine ContinuousLinearMap.ext fun ⟨x, s⟩ => Prod.ext ?_ (Subsingleton.elim _ _)
    have h8 : (L (b.equivFunL.symm s, 0)).1 + D z (J' s) = (S (0, s)).1 := DFunLike.congr_fun h7 s
    have h9 : (S (x, s)).1 = D z x + (S (0, s)).1 := by
      rw [← hS, corner_apply, ← Prod.fst_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
    have h10 : (L (b.equivFunL.symm s, x + J' s)).1 =
        (L (b.equivFunL.symm s, 0)).1 + D z (x + J' s) := by
      rw [← h0, ← Prod.fst_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
    change (L (b.equivFunL.symm (s + 0), x + J' s)).1 = _
    rw [add_zero, h10, h9, ← h8, map_add, add_left_comm]
  rw [h6] at h4 h5
  exact ⟨h4, (congrArg (o.sign z) h2).trans (h3.trans (congrArg _ h5.symm))⟩

end FurtherProofs.InstantonKnot
