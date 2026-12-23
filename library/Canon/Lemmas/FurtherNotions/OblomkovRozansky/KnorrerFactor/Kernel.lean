import Canon.Lemmas.FurtherNotions.OblomkovRozansky.KnorrerFactor.Coordinates
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.KnorrerFactor.Product
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.KnorrerFactor.RowOperations
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.KnorrerFactor.TensorOperators

/-!
# The kernel of a convolution of values of the Knörrer functor

The convolution of two values of the Knörrer functor is the push-forward of a factorization on `𝒳_3`
with two Koszul factors.  Row operations along the first column of the second one clear its second
column, and those along the second column of the first one turn the other column into
`Y₁ - Ad_{g₁⁻¹ g₃} Y₃`.  What remains is a product of the two given factorizations, at points that
depend neither on `Y₁` nor on `Y₂`.

## Main definitions

* `FurtherNotions.OblomkovRozansky.firstFactor`, `FurtherNotions.OblomkovRozansky.secondFactor`: these
  points.

## Main results

* `FurtherNotions.OblomkovRozansky.rowEquivalent_factorDiff`: the row operations.
* `FurtherNotions.OblomkovRozansky.exists_rowOperations`: the same on products of vectors.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky FurtherTheory
open scoped TensorProduct

namespace FurtherNotions.OblomkovRozansky

variable {n : ℕ} {E E' : MixedFactorization (reducedSpace n) fun z => -reducedPotential n z}
  {P P' : MixedFactorization (configurationSpace n 2) (potential n)}

/-- The differential of the kernel of a convolution, without corrections, is the sum of the
differentials of both factors, where the second one comes with the parity of the first factor. -/
theorem diff_convolutionKernel (z : ConfigPoint n 3) : (convolutionKernel P P').diff ∅ z =
    (P.diff ∅ ((proj12 n).toFun z)).rTensor P'.carrier +
      TensorProduct.map P.sign (P'.diff ∅ ((proj23 n).toFun z)) := by
  have h (φ : Morphism (configurationSpace n 3) (configurationSpace n 2))
      (Q : MixedFactorization (configurationSpace n 2) (potential n)) :
      φ.comap Q.diff ∅ z = Q.diff ∅ (φ.toFun z) :=
    congrFun (Forms.comap_apply_map (e := Root.mapCopy φ.copies) φ.toFun Q.diff ∅) z
  exact congrArg₂ (fun f g => LinearMap.rTensor P'.carrier f + TensorProduct.map P.sign g)
    (h (proj12 n) P) (h (proj23 n) P')

/-- On the torus the character of the line of an equation is the weight of its entry over the last
scaling parameter. -/
theorem normalWeight_strongIncl (a : Root n 1) (s : StrongGroup (GL (Fin n) ℂ) n 2) :
    normalWeight a (strongIncl _ n 2 s) = entryWeight a s * s.2.2.2⁻¹ :=
  Units.ext (by
    simp [normalWeight, entryCharacter_apply, entryWeight, strongIncl, borelDiag])

variable {gens : ExteriorAlgebra ℂ (Root n 1 → ℂ) ⊗[ℂ] E.carrier ≃ₗ[ℂ] P.carrier}
  {gens' : ExteriorAlgebra ℂ (Root n 1 → ℂ) ⊗[ℂ] E'.carrier ≃ₗ[ℂ] P'.carrier}

/-! ### The rows of both factors -/

variable (P) in
/-- The rows of the second factor.  Their first column is `Y₂ - Ad_{g₂⁻¹ g₃} Y₃`. -/
def rightRows (h' : IsKoszulProduct gens') : Rows (convolutionKernel P P') (Root n 1) where
  coord a z := dualEntry a ((proj23 n).toFun z)
  move := moveMiddle
  weight a s := s.2.2.2 ^ 2 * (entryWeight a (restrictStrong _ n (proj23 n).copies s))⁻¹
  isWeightedTranslation := isWeightedTranslation_moveMiddle
  coord_move a b h z t := (congrArg (dualEntry a) (proj23_moveMiddle b z t)).trans
    (dualEntry_moveDual_of_ne h.symm _ t)
  pair := TensorProduct.mapBilinear (.id ℂ) _ _ _ _ P.sign ∘ₗ pairOf gens'
  pair_pair u v := LinearMap.congr_fun (map_mul_self (LinearMap.ext P.sign_sign)
    (pairOf_mul_pairOf gens' u)) v
  sign_pair u v := LinearMap.congr_fun (map_mul_map_neg (h'.sign_mul_pairOf u)) v
  rep_pair s u v := by
    let r (φ : Morphism (configurationSpace n 3) (configurationSpace n 2)) :=
      restrictHom _ n φ.copies (strongIncl _ n 3 s)
    have hc (a : Root n 1) : (normalWeight a (r (proj23 n)))⁻¹ = s.2.2.2 ^ 2 *
        (entryWeight a (restrictStrong _ n (proj23 n).copies s))⁻¹ * s.2.2.2⁻¹ := by
      refine (congrArg (·⁻¹) (normalWeight_strongIncl a (restrictStrong _ n _ s))).trans ?_
      show (_ * s.2.2.2⁻¹)⁻¹ = _
      rw [_root_.mul_inv, inv_inv, mul_right_comm, sq, mul_inv_cancel_right, mul_comm]
    exact LinearMap.congr_fun (map_mul_map (σ := P.sign) (ρ := P.rep (r (proj12 n)))
      (h'.rep_mul_pairOf hc u) (LinearMap.ext fun v => (P.sign_rep _ v).symm)) v

/-- The rows of the first factor, with the columns interchanged: their first column is `Ad_{g₁}⁻¹ X`
below the diagonal. -/
def leftRows (P') (h : IsKoszulProduct gens) : Rows (convolutionKernel P P') (Root n 1) where
  coord a z := slicedEntry a ((proj12 n).toFun z)
  move := moveFirst
  weight a s := entryWeight a (restrictStrong _ n (proj12 n).copies s)
  isWeightedTranslation := isWeightedTranslation_moveFirst
  coord_move a b h z t := slicedEntry_moveEntry_of_ne h.symm _ t
  pair := LinearMap.rTensorHom P'.carrier ∘ₗ pairOf gens ∘ₗ
    (LinearEquiv.prodComm ℂ (Root n 1 → ℂ) (Root n 1 → ℂ)).toLinearMap
  pair_pair u v := by
    refine (LinearMap.congr_fun (rTensor_mul_self (pairOf_mul_pairOf gens u.swap)) v).trans ?_
    exact congrArg (fun c : ℂ => c • v) (Finset.sum_congr rfl fun a _ => mul_comm _ _)
  sign_pair u v := LinearMap.congr_fun (map_mul_rTensor_neg (h.sign_mul_pairOf u.swap)) v
  rep_pair s u v := by
    let r (φ : Morphism (configurationSpace n 3) (configurationSpace n 2)) :=
      restrictHom _ n φ.copies (strongIncl _ n 3 s)
    have hc (a : Root n 1) : (normalWeight a (r (proj12 n)))⁻¹ =
        (entryWeight a (restrictStrong _ n (proj12 n).copies s) * s.2.2.2⁻¹)⁻¹ :=
      congrArg _ (normalWeight_strongIncl a (restrictStrong _ n (proj12 n).copies s))
    have e := LinearMap.congr_fun (map_mul_rTensor (h.rep_mul_pairOf hc u.swap)
      (P'.rep (r (proj23 n)))) v
    simp only [inv_inv] at e
    exact e

/-! ### The row operations -/

/-- The parity of a factorization anticommutes with the differential, without corrections. -/
theorem sign_mul_diff (Q : MixedFactorization (configurationSpace n 2) (potential n))
    (z : ConfigPoint n 2) : Q.sign * Q.diff ∅ z = -(Q.diff ∅ z * Q.sign) :=
  LinearMap.ext fun v => sign_diff_empty Q z v

/-- For the rows of the second factor the projection to the common zeros replaces `Y₂` by the part
of `Ad_{g₂⁻¹ g₃} Y₃` above the diagonal. -/
theorem clear_rightRows (h' : IsKoszulProduct gens') (z : ConfigPoint n 3) :
    (rightRows P h').clear z = clearMiddle z :=
  (clearMiddle_eq_self fun a => (rightRows P h').coord_clear a z).symm.trans
    ((rightRows P h').apply_clear (φ := clearMiddle) (fun _ _ =>
      ConfigPoint.ext rfl rfl (funext fun k => by fin_cases k <;> rfl)) z)

/-- Row operations along the entries of `Y₂ - Ad_{g₂⁻¹ g₃} Y₃` clear the second column of the second
factor and put these entries to zero in the differential of the first one. -/
theorem rowEquivalent_right (h' : IsKoszulProduct gens') :
    RowEquivalent (convolutionKernel P P') ((convolutionKernel P P').diff ∅) fun z =>
      TensorProduct.map P.sign (pairOf gens' (fun a => dualEntry a ((proj23 n).toFun z), 0)) +
        ((P.diff ∅ ((proj12 n).toFun (clearMiddle z))).rTensor P'.carrier +
          TensorProduct.map P.sign (baseOf gens' (reducedPart ((proj23 n).toFun z)))) := by
  let D := rightRows P h'
  let B (z : ConfigPoint n 3) := (P.diff ∅ ((proj12 n).toFun z)).rTensor P'.carrier +
    TensorProduct.map P.sign (baseOf gens' (reducedPart ((proj23 n).toFun z)))
  let y (z : ConfigPoint n 3) (a : Root n 1) := slicedEntry a ((proj23 n).toFun z)
  have hy : D.IsColumn y :=
    ⟨fun a => (proj23 n).regular _ (slicedMatrix_mem a.col a.row), fun _ _ _ => rfl⟩
  have h := D.rowEquivalent (B := B) (η := 0) IsPointwise.diff diff_mul_diff_empty (fun z => ?_)
    (fun z u => ?_) hy (fun a s z => ?_) ⟨fun a => zero_mem _, fun _ _ _ => rfl⟩ fun a z t => ?_
  · rw [show D.clear = clearMiddle from funext (clear_rightRows h')] at h
    exact h
  · exact (diff_convolutionKernel z).trans (add_map_eq _ (h'.diff_eq _))
  · exact map_anticomm (sign_mul_diff P _) (baseOf_mul_pairOf gens' _ u)
  · have hw : s.2.2.2 ^ 2 * (D.weight a s)⁻¹ =
        entryWeight a (restrictStrong _ n (proj23 n).copies s) := by
      show s.2.2.2 ^ 2 * (s.2.2.2 ^ 2 * _⁻¹)⁻¹ = _
      rw [_root_.mul_inv, inv_inv, mul_inv_cancel_left]
    rw [hw]
    exact (congrArg (slicedEntry a) ((proj23 n).map_smul _ z)).trans
      ((isWeightedTranslation_slicedEntry a).coordinate_smul (restrictStrong _ n _ s) _)
  · have e : (proj13 n).toMorphism.toFun (moveMiddle a z t) = (proj13 n).toMorphism.toFun z :=
      ConfigPoint.ext rfl rfl (funext fun k => by fin_cases k <;> rfl)
    refine (congrArg (potential n) e).trans ?_
    rw [Pi.zero_apply, Pi.zero_apply, mul_zero, add_zero]

/-- For the rows of the first factor the projection to the common zeros removes the entries of
`Ad_{g₁}⁻¹ X` below the diagonal. -/
theorem clear_leftRows (h : IsKoszulProduct gens) (z : ConfigPoint n 3) :
    (leftRows P' h).clear z = clearFirst z :=
  (clearFirst_eq_self fun a => (leftRows P' h).coord_clear a z).symm.trans
    ((leftRows P' h).apply_clear (φ := clearFirst) (fun a z =>
      congrArg (fun r : ReducedPoint n => { z with
        X := (ConfigPoint.g z 0).val * r.X * ((ConfigPoint.g z 0)⁻¹).val })
          (reducedPart_dropEntry a ((proj12 n).toFun z))) z)

/-- Row operations along the entries of `Ad_{g₁}⁻¹ X` below the diagonal turn the columns of the
first factor into those of `π₁₃` and put these entries to zero in the differentials of `E` and `E'`.
-/
theorem rowEquivalent_left (h : IsKoszulProduct gens) (h' : IsKoszulProduct gens') :
    RowEquivalent (convolutionKernel P P') (fun z =>
      TensorProduct.map P.sign (pairOf gens' (fun a => dualEntry a ((proj23 n).toFun z), 0)) +
        ((P.diff ∅ ((proj12 n).toFun (clearMiddle z))).rTensor P'.carrier +
          TensorProduct.map P.sign (baseOf gens' (reducedPart ((proj23 n).toFun z))))) fun z =>
      (pairOf gens (knorrerColumns ((proj13 n).toMorphism.toFun z))).rTensor P'.carrier +
        ((baseOf gens (reducedPart ((proj12 n).toFun (clearMiddle (clearFirst z))))).rTensor
          P'.carrier + TensorProduct.map P.sign
            (pairOf gens' (fun a => dualEntry a ((proj23 n).toFun z), 0) +
              baseOf gens' (reducedPart ((proj23 n).toFun (clearFirst z))))) := by
  let D := leftRows P' h
  let B (z : ConfigPoint n 3) :=
    (baseOf gens (reducedPart ((proj12 n).toFun (clearMiddle z)))).rTensor P'.carrier +
      TensorProduct.map P.sign (pairOf gens' (fun a => dualEntry a ((proj23 n).toFun z), 0) +
        baseOf gens' (reducedPart ((proj23 n).toFun z)))
  let y (z : ConfigPoint n 3) (a : Root n 1) := dualEntry a ((proj12 n).toFun (clearMiddle z))
  let η (z : ConfigPoint n 3) (a : Root n 1) := dualEntry a ((proj13 n).toMorphism.toFun z)
  have h₁ := rowEquivalent_right (P := P) h'
  have hη : D.IsColumn η :=
    ⟨fun a => (proj13 n).toMorphism.regular _ (dualMatrix_mem a.row a.col), fun _ _ _ => rfl⟩
  have e := D.rowEquivalent (B := B) (y := y) (h₁.isPointwise IsPointwise.diff)
    (h₁.mul_self diff_mul_diff_empty) (fun z => ?_) (fun z u => ?_)
      ⟨fun a => ?_, fun _ _ _ => rfl⟩ (fun a s z => ?_) hη fun a z t => ?_
  · rw [show D.clear = clearFirst from funext (clear_leftRows h)] at e
    exact e
  · exact map_add_eq _ _ (h.diff_eq _)
  · exact rTensor_anticomm (h.sign_mul_pairOf u.swap) (baseOf_mul_pairOf gens _ u.swap)
  · have e := (rightRows P h').comp_clear_mem ((proj12 n).regular _ (dualMatrix_mem a.row a.col))
    rwa [show (rightRows P h').clear = clearMiddle from funext (clear_rightRows h')] at e
  · have e := (rightRows P h').clear_smul s z
    rw [show (rightRows P h').clear = clearMiddle from funext (clear_rightRows h')] at e
    refine (congrArg (fun z => dualEntry a ((proj12 n).toFun z)) e).trans ?_
    exact (congrArg (dualEntry a) ((proj12 n).map_smul _ _)).trans
      ((isWeightedTranslation_dualEntry a).coordinate_smul (restrictStrong _ n _ s) _)
  · exact potential_moveColumn (Sum.inr a) ((proj13 n).toMorphism.toFun z) t

/-! ### The product -/

/-- The point `(X̃, g₁⁻¹ g₂, Y)`, where `X̃` is `Ad_{g₁}⁻¹ X` without the entries below the diagonal
and `Y` the part of `Ad_{g₂⁻¹ g₃} Y₃` above it. -/
def firstFactor (z : ConfigPoint n 3) : ReducedPoint n :=
  ReducedPoint.mk (reducedPart ((proj12 n).toFun z)).X ((z.g 0)⁻¹ * z.g 1) ((clearMiddle z).Y 1)
    (reducedPart ((proj12 n).toFun z)).upper ((clearMiddle z).Y_strict 1)

/-- The point `(X̃', g₂⁻¹ g₃, Y₃)`, where `X̃'` is `Ad_{g₁⁻¹ g₂}⁻¹ X̃` without the entries below the
diagonal, for the same matrix `X̃`. -/
def secondFactor (z : ConfigPoint n 3) : ReducedPoint n :=
  ReducedPoint.mk (Matrix.of fun i j => if j < i then 0 else
      ((((z.g 0)⁻¹ * z.g 1)⁻¹).val * (firstFactor z).X * ((z.g 0)⁻¹ * z.g 1).val) i j)
    ((z.g 1)⁻¹ * z.g 2) (z.Y 2) (fun _ _ h => if_pos h) (z.Y_strict 2)

/-- After both families of entries are put to zero, the map `π̄` of the first two copies has the
value `firstFactor`. -/
theorem reducedPart_firstFactor (z : ConfigPoint n 3) :
    reducedPart ((proj12 n).toFun (clearMiddle (clearFirst z))) = firstFactor z := by
  refine ReducedPoint.ext (Matrix.ext fun i j => ?_) rfl rfl
  have e : slicedMatrix ((proj12 n).toFun (clearMiddle (clearFirst z))) = (firstFactor z).X := by
    show ((z.g 0)⁻¹).val * ((z.g 0).val * _ * ((z.g 0)⁻¹).val) * (z.g 0).val = _
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one, ← Matrix.mul_assoc,
      Units.inv_mul, Matrix.one_mul]
    rfl
  show (if j < i then 0 else slicedMatrix ((proj12 n).toFun (clearMiddle (clearFirst z))) i j) = _
  rw [e]
  split_ifs with h
  · exact ((firstFactor z).upper h).symm
  · rfl

/-- After the entries of `Ad_{g₁}⁻¹ X` below the diagonal are put to zero, the map `π̄` of the last
two copies has the value `secondFactor`. -/
theorem reducedPart_secondFactor (z : ConfigPoint n 3) :
    reducedPart ((proj23 n).toFun (clearFirst z)) = secondFactor z := by
  have e : slicedMatrix ((proj23 n).toFun (clearFirst z)) =
      (((z.g 0)⁻¹ * z.g 1)⁻¹).val * (firstFactor z).X * ((z.g 0)⁻¹ * z.g 1).val := by
    show ((z.g 1)⁻¹).val * ((z.g 0).val * _ * ((z.g 0)⁻¹).val) * (z.g 1).val = _
    simp only [_root_.mul_inv_rev, inv_inv, Units.val_mul, Matrix.mul_assoc]
    rfl
  refine ReducedPoint.ext (Matrix.ext fun i j => ?_) rfl rfl
  show (if j < i then 0 else slicedMatrix ((proj23 n).toFun (clearFirst z)) i j) = _
  rw [e]
  rfl

variable (gens gens') in
/-- The differential of the product of `E`, `E'` and the Koszul factorizations with the columns of
`π₁₃` and `[Y₂ - Ad_{g₂⁻¹ g₃} Y₃, 0]`. -/
def factorDiff (z : ConfigPoint n 3) : Module.End ℂ (P.carrier ⊗[ℂ] P'.carrier) :=
  (pairOf gens (knorrerColumns ((proj13 n).toMorphism.toFun z))).rTensor P'.carrier +
    ((baseOf gens (firstFactor z)).rTensor P'.carrier + TensorProduct.map P.sign
      (pairOf gens' (fun a => dualEntry a ((proj23 n).toFun z), 0) + baseOf gens' (secondFactor z)))

/-- Row operations turn the differential of the kernel of the convolution of two such products into
that of a product of `E`, `E'` and two Koszul factorizations. -/
theorem rowEquivalent_factorDiff (h : IsKoszulProduct gens) (h' : IsKoszulProduct gens') :
    RowEquivalent (convolutionKernel P P') ((convolutionKernel P P').diff ∅)
      (factorDiff gens gens') := by
  refine Eq.mp (congrArg (RowEquivalent _ _) (funext fun z => ?_))
    ((rowEquivalent_right h').trans (rowEquivalent_left h h'))
  exact congrArg₂ (fun r r' => LinearMap.rTensor P'.carrier _ + (LinearMap.rTensor P'.carrier
    (baseOf gens r) + TensorProduct.map P.sign (_ + baseOf gens' r')))
      (reducedPart_firstFactor z) (reducedPart_secondFactor z)

/-- On a product of vectors this differential is the sum of those of the four factors, each with the
parities of the factors before it. -/
theorem factorDiff_tmul (h : IsKoszulProduct gens) (z : ConfigPoint n 3)
    (ω : ExteriorAlgebra ℂ (Root n 1 → ℂ)) (w : E.carrier) (ω' : ExteriorAlgebra ℂ (Root n 1 → ℂ))
    (w' : E'.carrier) : factorDiff gens gens' z (gens (ω ⊗ₜ w) ⊗ₜ gens' (ω' ⊗ₜ w')) =
      gens (exteriorPair (knorrerColumns ((proj13 n).toMorphism.toFun z)) ω ⊗ₜ w +
        CliffordAlgebra.involute ω ⊗ₜ E.diff ∅ (firstFactor z) w) ⊗ₜ gens' (ω' ⊗ₜ w') +
      gens (CliffordAlgebra.involute ω ⊗ₜ E.sign w) ⊗ₜ
        gens' ((ExteriorAlgebra.ι ℂ (fun a => dualEntry a ((proj23 n).toFun z)) * ω') ⊗ₜ w' +
          CliffordAlgebra.involute ω' ⊗ₜ E'.diff ∅ (secondFactor z) w') := by
  have e (b : Root n 1 → ℂ) : exteriorPair (b, 0) ω' = ExteriorAlgebra.ι ℂ b * ω' := by
    simp [exteriorPair_apply]
  have e₁ := baseOf_gens (gens := gens) (firstFactor z) ω w
  have e₂ := baseOf_gens (gens := gens') (secondFactor z) ω' w'
  simp only [factorDiff, LinearMap.add_apply, LinearMap.rTensor_tmul, TensorProduct.map_tmul,
    pairOf_gens, e₁, e₂, h.sign_gens, e, map_add, TensorProduct.add_tmul]
  abel

variable (P P') in
/-- The same on products of vectors. -/
theorem exists_rowOperations (h : IsKoszulProduct gens) (h' : IsKoszulProduct gens') :
    ∃ U V : ConfigPoint n 3 → Module.End ℂ (P.carrier ⊗[ℂ] P'.carrier),
      IsPointwise (convolutionKernel P P') 0 U ∧ IsPointwise (convolutionKernel P P') 0 V ∧
      ∀ z, U z * V z = 1 ∧ V z * U z = 1 ∧ ∀ ω w ω' w',
        U z ((convolutionKernel P P').diff ∅ z (V z (gens (ω ⊗ₜ w) ⊗ₜ gens' (ω' ⊗ₜ w')))) =
          gens (exteriorPair (knorrerColumns ((proj13 n).toMorphism.toFun z)) ω ⊗ₜ w +
            CliffordAlgebra.involute ω ⊗ₜ E.diff ∅ (firstFactor z) w) ⊗ₜ gens' (ω' ⊗ₜ w') +
          gens (CliffordAlgebra.involute ω ⊗ₜ E.sign w) ⊗ₜ
            gens' ((ExteriorAlgebra.ι ℂ (fun a => dualEntry a ((proj23 n).toFun z)) * ω') ⊗ₜ w' +
              CliffordAlgebra.involute ω' ⊗ₜ E'.diff ∅ (secondFactor z) w') := by
  obtain ⟨U, V, hU, hV, e⟩ := rowEquivalent_factorDiff h h'
  refine ⟨U, V, hU, hV, fun z => ⟨(e z).1, (e z).2.1, fun ω w ω' w' => ?_⟩⟩
  have e₁ := LinearMap.congr_fun (e z).2.2 (V z (gens (ω ⊗ₜ w) ⊗ₜ gens' (ω' ⊗ₜ w')))
  have e₂ : U z (V z (gens (ω ⊗ₜ w) ⊗ₜ gens' (ω' ⊗ₜ w'))) = gens (ω ⊗ₜ w) ⊗ₜ gens' (ω' ⊗ₜ w') :=
    LinearMap.congr_fun (e z).1 _
  exact e₁.trans ((congrArg (factorDiff gens gens' z) e₂).trans (factorDiff_tmul h z ω w ω' w'))

end FurtherNotions.OblomkovRozansky
