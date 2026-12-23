import Canon.Lemmas.Links3.Nichols.Ideal

/-!
# Scaling the generators of a Nichols algebra

The ideal of the Nichols algebra of a braiding matrix is stable under the endomorphisms of the free
algebra that multiply every generator by a scalar, which may be zero.

## Main results

* `Published3.Nichols.rightDerivation_scale`: the right skew derivation of a scaled element.
* `Published3.scale_mem_nicholsIdeal`: the ideal is stable.
-/

namespace Published3

open FreeAlgebra Nichols

variable {k I : Type*} [Field k] {q : I → I → kˣ} {a : FreeAlgebra k I}

/-- A change of scale by units commutes with the multiplication of the generators by scalars. -/
theorem Nichols.rescale_scale (d : I → kˣ) (c : I → k) (a : FreeAlgebra k I) :
    rescale d (lift k (fun j => c j • ι k j) a) = lift k (fun j => c j • ι k j) (rescale d a) := by
  have h : (rescale d).comp (lift k fun j => c j • ι k j) =
      (lift k fun j => c j • ι k j).comp (rescale d) := by
    ext j
    simp [smul_smul, mul_comm]
  exact DFunLike.congr_fun h a

variable [DecidableEq I]

/-- The right skew derivation of a scaled element. -/
theorem Nichols.rightDerivation_scale (q : I → I → kˣ) (i : I) (c : I → k) (a : FreeAlgebra k I) :
    rightDerivation q i (lift k (fun j => c j • ι k j) a) =
      c i • lift k (fun j => c j • ι k j) (rightDerivation q i a) := by
  induction a with
  | grade0 r => simp
  | grade1 j => by_cases h : i = j <;> simp [h]
  | mul a b ha hb =>
    simp only [map_mul, rightDerivation_mul, ha, hb, map_add, smul_add, mul_smul_comm,
      smul_mul_assoc, rescale_scale]
  | add a b ha hb => simp [ha, hb]

/-- The ideal is stable under the multiplication of the generators by scalars. -/
theorem scale_mem_nicholsIdeal (c : I → k) (ha : a ∈ nicholsIdeal q) :
    lift k (fun j => c j • ι k j) a ∈ nicholsIdeal q := by
  have h0 : ∀ b : FreeAlgebra k I,
      algebraMapInv (lift k (fun j => c j • ι k j) b) = algebraMapInv b := fun b => by
    have h : (algebraMapInv (R := k)).comp (lift k fun j => c j • ι k j) = algebraMapInv := by
      ext j
      simp [algebraMapInv]
    exact DFunLike.congr_fun h b
  have h1 : ∀ w, wordDerivation q w (lift k (fun j => c j • ι k j) a) =
      (w.map c).prod • lift k (fun j => c j • ι k j) (wordDerivation q w a) := fun w => by
    induction w with
    | nil => simp
    | cons i w ih => simp [wordDerivation_cons, ih, rightDerivation_scale, smul_smul, mul_comm]
  intro w
  rw [h1, map_smul, h0, ha, smul_zero]

end Published3
