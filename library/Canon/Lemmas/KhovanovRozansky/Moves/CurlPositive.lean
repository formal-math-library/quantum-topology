import Canon.Lemmas.KhovanovRozansky.Moves.CurlAlgebra

/-!
# The algebra of a positive crossing with a curl

For a positive crossing the division takes place at `t = v`.  This file proves that the maps
`posIncl`, `posHtpyArc`, `TopCoeff.proj`, `TopCoeff.sect` and `TopCoeff.htpy` of
`Canon.Lemmas.KhovanovRozansky.Moves.CurlAlgebra` are additive and semilinear over the scalars,
and the seven identities between them and the differentials which say that the factorization of
the oriented resolution is, up to homotopy, the sum of the shifted factorization of the arc and
of the factorization of the resolution with a wide edge.

## Main results

* `LoopData.TopCoeff.lam_u₂_mul`, `LoopData.TopCoeff.pr_u₂_mul`: the functional and the
  projection at a multiple of `u₂`, in terms of the division by `t - v`.
* `LoopData.TopCoeff.proj_dZero`, `LoopData.dZero_posIncl`, `LoopData.TopCoeff.sect_dOne`: the
  projection, the inclusion and the section commute with the differentials.
* `LoopData.TopCoeff.proj_posIncl`, `LoopData.TopCoeff.posIncl_proj_add`: the splitting.
* `LoopData.chiZero_posIncl`, `LoopData.TopCoeff.sub_chiZero_sect`: the two homotopies.
-/

namespace KhovanovRozansky

namespace Curl

namespace LoopData

variable {R S : Type*} [CommRing R] [CommRing S] (C : LoopData R S)

/-- The inclusion `posIncl` of the shifted factorization of the arc is additive. -/
theorem posIncl_add (z z' : Fin 2 → S) : C.posIncl (z + z') = C.posIncl z + C.posIncl z' := by
  refine vec_ext ?_ ?_ ?_ ?_ <;> simp [posIncl, mul_add, add_comm]

/-- The inclusion `posIncl` of the shifted factorization of the arc is semilinear over the scalars:
it takes `s • z` to `incl s • posIncl z`. -/
theorem posIncl_smul (s : S) (z : Fin 2 → S) : C.posIncl (s • z) = C.incl s • C.posIncl z := by
  refine vec_ext ?_ ?_ ?_ ?_ <;> simp [posIncl] <;> ring

/-- The homotopy `posHtpyArc` is additive. -/
theorem posHtpyArc_add (z z' : Fin 2 → S) :
    C.posHtpyArc (z + z') = C.posHtpyArc z + C.posHtpyArc z' := by
  refine vec_ext ?_ ?_ ?_ ?_ <;> simp [posHtpyArc, add_comm]

/-- The homotopy `posHtpyArc` is semilinear: it takes `s • z` to `incl s • posHtpyArc z`. -/
theorem posHtpyArc_smul (s : S) (z : Fin 2 → S) :
    C.posHtpyArc (s • z) = C.incl s • C.posHtpyArc z := by
  refine vec_ext ?_ ?_ ?_ ?_ <;> simp [posHtpyArc]

/-- The inclusion of the shifted factorization of the arc commutes with the differentials. -/
theorem dZero_posIncl (z : Fin 2 → S) : C.dZero (C.posIncl z) = C.posIncl (C.dArc z) := by
  refine vec_ext ?_ ?_ ?_ ?_ <;> simp [dZero, posIncl, dArc] <;> ring

/-- The composite of the inclusion of the shifted factorization of the arc and `χ₀` is
homotopic to zero. -/
theorem chiZero_posIncl (z : Fin 2 → S) :
    C.chiZero (C.posIncl z) = C.dOne (C.posHtpyArc z) + C.posHtpyArc (C.dArc z) := by
  refine vec_ext ?_ ?_ ?_ ?_ <;> simp [chiZero, posIncl, dOne, posHtpyArc, dArc, C.u₁_eq]
  ring

/-- The polynomial `π(t, t)` in the form adapted to the division by `t - v`. -/
theorem g_eq_pos : C.g = C.incl C.π + (C.incl C.v - C.t) * C.u₂ +
    (C.cq - C.u₂) * (C.incl C.v - C.incl C.u) := by
  linear_combination C.g_eq

/-- A multiple of `u₂` in terms of the division by `t - v`. -/
theorem u₂_mul_eq (hc : C.c = C.v) (f : R) :
    C.u₂ * f = C.incl C.π * C.quot f + (C.incl C.v - C.incl C.u) * (C.quot f * (C.cq - C.u₂)) -
      C.g * C.quot f + C.incl (C.eval f) * C.u₂ := by
  have h := C.spec f
  rw [hc] at h
  linear_combination (-C.u₂) * h + C.quot f * C.g_eq_pos

/-- The coordinates of the differential of the resolution with a wide edge, in the form in
which the section and the homotopy use them. -/
theorem dOne_apply (y : Fin 2 ⊕ Fin 2 → R) :
    C.dOne y (Sum.inl 0) = C.incl (C.v - C.u) * (y (Sum.inr 0) + C.t * y (Sum.inr 1)) ∧
      C.dOne y (Sum.inl 1) =
        C.u₂ * (y (Sum.inr 0) + C.t * y (Sum.inr 1)) - C.incl C.π * y (Sum.inr 1) ∧
      C.dOne y (Sum.inr 1) = C.u₂ * y (Sum.inl 0) - C.incl (C.v - C.u) * y (Sum.inl 1) ∧
      C.dOne y (Sum.inr 0) + C.t * C.dOne y (Sum.inr 1) = C.incl C.π * y (Sum.inl 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [dOne, vec_inl_zero, map_sub]
    ring
  · simp only [dOne, vec_inl_one, C.u₁_eq]
    ring
  · simp only [dOne, vec_inr_one, map_sub]
  · simp only [dOne, vec_inr_zero, vec_inr_one, C.u₁_eq]
    ring

namespace TopCoeff

variable {C} (L : C.TopCoeff)

/-- The functional `lam` takes the product of the difference `incl a - incl b` of two scalars with
`p` to `(a - b) * lam p`. -/
theorem lam_sub_incl_mul (a b : S) (p : R) :
    L.lam ((C.incl a - C.incl b) * p) = (a - b) * L.lam p := by
  rw [← map_sub, L.lam_incl_mul]

/-- The projection `pr` along `u₂` is additive. -/
theorem pr_add (p q : R) : L.pr (p + q) = L.pr p + L.pr q := by
  simp only [pr, map_add]
  ring

/-- The projection `pr` along `u₂` commutes with subtraction. -/
theorem pr_sub (p q : R) : L.pr (p - q) = L.pr p - L.pr q := by
  simp only [pr, map_sub]
  ring

/-- The projection `pr` along `u₂` commutes with the multiplication by a scalar. -/
theorem pr_incl_mul (s : S) (p : R) : L.pr (C.incl s * p) = C.incl s * L.pr p := by
  simp only [pr, L.lam_incl_mul, map_mul]
  ring

/-- The functional at a multiple of `u₂`. -/
theorem lam_u₂_mul (hc : C.c = C.v) (f : R) :
    L.lam (C.u₂ * f) = C.eval f + C.π * L.lam (C.quot f) +
      (C.v - C.u) * L.lam (C.quot f * (C.cq - C.u₂)) := by
  rw [C.u₂_mul_eq hc f]
  simp only [map_add, map_sub, L.lam_incl_mul, L.lam_g_mul, L.lam_sub_incl_mul, L.lam_u₂]
  ring

/-- The projection along `u₂` at a multiple of `u₂`. -/
theorem pr_u₂_mul (hc : C.c = C.v) (f : R) :
    L.pr (C.u₂ * f) = C.incl C.π * L.pr (C.quot f) +
      (C.incl C.v - C.incl C.u) * L.pr (C.quot f * (C.cq - C.u₂)) - C.g * C.quot f := by
  simp only [pr, L.lam_u₂_mul hc, map_add, map_mul, map_sub]
  linear_combination C.u₂_mul_eq hc f

/-- The projection `proj` onto the shifted factorization of the arc is additive. -/
theorem proj_add (x x' : Fin 2 ⊕ Fin 2 → R) : L.proj (x + x') = L.proj x + L.proj x' := by
  refine pair_ext ?_ ?_ <;> simp [proj, add_comm]

/-- The projection `proj` onto the shifted factorization of the arc is linear over the scalars: it
takes `incl s • x` to `s • proj x`. -/
theorem proj_smul (s : S) (x : Fin 2 ⊕ Fin 2 → R) : L.proj (C.incl s • x) = s • L.proj x := by
  refine pair_ext ?_ ?_ <;> simp [proj, L.lam_incl_mul]

/-- The section `sect` of `χ₀` up to homotopy is additive. -/
theorem sect_add (y y' : Fin 2 ⊕ Fin 2 → R) : L.sect (y + y') = L.sect y + L.sect y' := by
  refine vec_ext ?_ ?_ ?_ ?_ <;>
  simp only [sect, vec_inl_zero, vec_inl_one, vec_inr_zero, vec_inr_one, Pi.add_apply, map_add,
    mul_add, add_mul, L.pr_add] <;> ring

/-- The section `sect` of `χ₀` up to homotopy commutes with the multiplication by a scalar. -/
theorem sect_smul (s : S) (y : Fin 2 ⊕ Fin 2 → R) :
    L.sect (C.incl s • y) = C.incl s • L.sect y := by
  have h : C.incl s * y (Sum.inr 0) + C.t * (C.incl s * y (Sum.inr 1)) =
      C.incl s * (y (Sum.inr 0) + C.t * y (Sum.inr 1)) := by ring
  refine vec_ext ?_ ?_ ?_ ?_ <;>
  simp only [sect, vec_inl_zero, vec_inl_one, vec_inr_zero, vec_inr_one, Pi.smul_apply,
    smul_eq_mul, h, C.quot_incl_mul, mul_assoc, L.pr_incl_mul] <;> ring

/-- The homotopy `htpy` from `χ₀` after its section to the identity is additive. -/
theorem htpy_add (y y' : Fin 2 ⊕ Fin 2 → R) : L.htpy (y + y') = L.htpy y + L.htpy y' := by
  refine vec_ext ?_ ?_ ?_ ?_ <;>
  simp only [htpy, vec_inl_zero, vec_inl_one, vec_inr_zero, vec_inr_one, Pi.add_apply, map_add,
    map_sub, mul_add, add_mul, add_zero] <;> ring

/-- The homotopy `htpy` from `χ₀` after its section to the identity commutes with the multiplication
by a scalar. -/
theorem htpy_smul (s : S) (y : Fin 2 ⊕ Fin 2 → R) :
    L.htpy (C.incl s • y) = C.incl s • L.htpy y := by
  have h : C.incl s * y (Sum.inr 0) + C.t * (C.incl s * y (Sum.inr 1)) =
      C.incl s * (y (Sum.inr 0) + C.t * y (Sum.inr 1)) := by ring
  refine vec_ext ?_ ?_ ?_ ?_ <;>
  simp only [htpy, vec_inl_zero, vec_inl_one, vec_inr_zero, vec_inr_one, Pi.smul_apply,
    smul_eq_mul, h, C.quot_incl_mul, mul_assoc, L.lam_incl_mul, map_sub, map_mul, mul_zero] <;>
    ring

/-- The projection onto the shifted factorization of the arc commutes with the
differentials. -/
theorem proj_dZero (x : Fin 2 ⊕ Fin 2 → R) : L.proj (C.dZero x) = C.dArc (L.proj x) := by
  refine pair_ext ?_ ?_ <;>
  simp only [proj, dZero, dArc, vec_inl_one, vec_inr_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, map_add, map_sub, L.lam_incl_mul, L.lam_g_mul, L.lam_sub_incl_mul] <;>
    ring

/-- The section of `χ₀` commutes with the differentials. -/
theorem sect_dOne (hc : C.c = C.v) (y : Fin 2 ⊕ Fin 2 → R) :
    L.sect (C.dOne y) = C.dZero (L.sect y) := by
  have hδ : C.incl C.v - C.incl C.u = C.incl (C.v - C.u) := (map_sub _ _ _).symm
  obtain ⟨h0, h1, h3, h23⟩ := C.dOne_apply y
  refine vec_ext ?_ ?_ ?_ ?_
  · show C.quot (C.dOne y (Sum.inl 0)) =
      (C.incl C.v - C.incl C.u) * C.quot (y (Sum.inr 0) + C.t * y (Sum.inr 1))
    rw [h0, C.quot_incl_mul, hδ]
  · show L.pr (C.dOne y (Sum.inl 1)) - L.pr (C.quot (C.dOne y (Sum.inl 0)) * (C.cq - C.u₂)) =
      C.incl C.π * (-L.pr (y (Sum.inr 1)) + L.pr (C.quot (y (Sum.inr 0) + C.t * y (Sum.inr 1)))) -
        C.g * C.quot (y (Sum.inr 0) + C.t * y (Sum.inr 1))
    rw [h1, h0, C.quot_incl_mul, mul_assoc, L.pr_incl_mul, L.pr_sub, L.pr_incl_mul,
      L.pr_u₂_mul hc, hδ]
    ring
  · show -L.pr (C.dOne y (Sum.inr 1)) +
        L.pr (C.quot (C.dOne y (Sum.inr 0) + C.t * C.dOne y (Sum.inr 1))) =
      C.g * C.quot (y (Sum.inl 0)) + (C.incl C.v - C.incl C.u) *
        (L.pr (y (Sum.inl 1)) - L.pr (C.quot (y (Sum.inl 0)) * (C.cq - C.u₂)))
    rw [h23, h3, C.quot_incl_mul, L.pr_incl_mul, L.pr_sub, L.pr_incl_mul, L.pr_u₂_mul hc, hδ]
    ring
  · show C.quot (C.dOne y (Sum.inr 0) + C.t * C.dOne y (Sum.inr 1)) =
      C.incl C.π * C.quot (y (Sum.inl 0))
    rw [h23, C.quot_incl_mul]

/-- The projection is a retraction of the inclusion of the shifted factorization of the arc. -/
theorem proj_posIncl (z : Fin 2 → S) : L.proj (C.posIncl z) = z := by
  have h : ∀ s : S, L.lam (C.u₂ * C.incl s) = s := fun s => by
    rw [mul_comm, L.lam_incl_mul, L.lam_u₂, mul_one]
  refine pair_ext ?_ ?_ <;>
  simp only [proj, posIncl, vec_inl_one, vec_inr_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, map_neg, h, neg_neg]

/-- The factorization of the oriented resolution is the sum of the shifted factorization of the
arc and of the image of the section of `χ₀`. -/
theorem posIncl_proj_add (hc : C.c = C.v) (x : Fin 2 ⊕ Fin 2 → R) :
    C.posIncl (L.proj x) + L.sect (C.chiZero x) = x := by
  have h0 : C.quot (C.chiZero x (Sum.inl 0)) = x (Sum.inl 0) := by
    simp only [chiZero, vec_inl_zero, ← hc, C.quot_lin_mul]
  have h1 : C.chiZero x (Sum.inl 1) = x (Sum.inl 0) * (C.cq - C.u₂) + x (Sum.inl 1) := by
    simp only [chiZero, vec_inl_one]
    ring
  have h23 : C.quot (C.chiZero x (Sum.inr 0) + C.t * C.chiZero x (Sum.inr 1)) = x (Sum.inr 1) := by
    have h : C.chiZero x (Sum.inr 0) + C.t * C.chiZero x (Sum.inr 1) =
        (C.t - C.incl C.c) * x (Sum.inr 1) := by
      simp only [chiZero, vec_inr_zero, vec_inr_one, hc]
      ring
    rw [h, C.quot_lin_mul]
  refine vec_ext ?_ ?_ ?_ ?_
  · show 0 + C.quot (C.chiZero x (Sum.inl 0)) = x (Sum.inl 0)
    rw [h0, zero_add]
  · show -(C.u₂ * C.incl (-L.lam (x (Sum.inl 1)))) + (L.pr (C.chiZero x (Sum.inl 1)) -
      L.pr (C.quot (C.chiZero x (Sum.inl 0)) * (C.cq - C.u₂))) = x (Sum.inl 1)
    rw [h0, h1, L.pr_add, map_neg]
    simp only [pr]
    ring
  · show C.u₂ * C.incl (L.lam (x (Sum.inr 0))) + (-L.pr (x (Sum.inr 1) - x (Sum.inr 0)) +
      L.pr (C.quot (C.chiZero x (Sum.inr 0) + C.t * C.chiZero x (Sum.inr 1)))) = x (Sum.inr 0)
    rw [h23, L.pr_sub]
    simp only [pr]
    ring
  · show 0 + C.quot (C.chiZero x (Sum.inr 0) + C.t * C.chiZero x (Sum.inr 1)) = x (Sum.inr 1)
    rw [h23, zero_add]

/-- The composite of the section and `χ₀` is homotopic to the identity. -/
theorem sub_chiZero_sect (hc : C.c = C.v) (y : Fin 2 ⊕ Fin 2 → R) :
    y - C.chiZero (L.sect y) = C.dOne (L.htpy y) + L.htpy (C.dOne y) := by
  obtain ⟨h0, h1, h3, h23⟩ := C.dOne_apply y
  have e0 := C.spec (y (Sum.inl 0))
  have e1 := C.spec (y (Sum.inr 0) + C.t * y (Sum.inr 1))
  rw [hc] at e0 e1
  refine vec_ext ?_ ?_ ?_ ?_
  · show y (Sum.inl 0) - (C.t - C.incl C.v) * C.quot (y (Sum.inl 0)) =
      (C.incl C.v - C.incl C.u) *
          C.incl (L.lam (y (Sum.inl 1)) - L.lam (C.quot (y (Sum.inl 0)) * (C.cq - C.u₂))) +
        C.t * (C.incl C.v - C.incl C.u) * 0 +
      C.incl (L.lam (C.dOne y (Sum.inr 1)) -
        L.lam (C.quot (C.dOne y (Sum.inr 0) + C.t * C.dOne y (Sum.inr 1))))
    rw [h23, h3, C.quot_incl_mul]
    simp only [C.incl.map_sub, C.incl.map_add, C.incl.map_mul, L.lam.map_sub, L.lam_incl_mul,
      L.lam_sub_incl_mul, L.lam_u₂_mul hc]
    linear_combination (-1 : R) * e0
  · show y (Sum.inl 1) - ((C.cq - C.u₂) * C.quot (y (Sum.inl 0)) +
        (L.pr (y (Sum.inl 1)) - L.pr (C.quot (y (Sum.inl 0)) * (C.cq - C.u₂)))) =
      C.u₂ * C.incl (L.lam (y (Sum.inl 1)) - L.lam (C.quot (y (Sum.inl 0)) * (C.cq - C.u₂))) -
        C.u₁ * 0 + 0
    simp only [pr, C.incl.map_sub]
    ring
  · show y (Sum.inr 0) - (C.t * (-L.pr (y (Sum.inr 1)) +
          L.pr (C.quot (y (Sum.inr 0) + C.t * y (Sum.inr 1)))) -
        C.incl C.v * C.quot (y (Sum.inr 0) + C.t * y (Sum.inr 1))) =
      C.u₁ * C.incl (L.lam (y (Sum.inr 1)) -
          L.lam (C.quot (y (Sum.inr 0) + C.t * y (Sum.inr 1)))) +
        C.t * (C.incl C.v - C.incl C.u) * 0 +
      C.incl (L.lam (C.dOne y (Sum.inl 1)) -
        L.lam (C.quot (C.dOne y (Sum.inl 0)) * (C.cq - C.u₂)))
    rw [h1, h0, C.quot_incl_mul, mul_assoc (C.incl (C.v - C.u))]
    simp only [pr, C.incl.map_sub, C.incl.map_add, C.incl.map_mul, L.lam.map_sub,
      L.lam_incl_mul, L.lam_sub_incl_mul, L.lam_u₂_mul hc, C.u₁_eq]
    linear_combination (-1 : R) * e1
  · show y (Sum.inr 1) - (C.quot (y (Sum.inr 0) + C.t * y (Sum.inr 1)) -
        (-L.pr (y (Sum.inr 1)) + L.pr (C.quot (y (Sum.inr 0) + C.t * y (Sum.inr 1))))) =
      C.u₂ * C.incl (L.lam (y (Sum.inr 1)) -
          L.lam (C.quot (y (Sum.inr 0) + C.t * y (Sum.inr 1)))) -
        (C.incl C.v - C.incl C.u) * 0 + 0
    simp only [pr, C.incl.map_sub]
    ring

end TopCoeff

end LoopData

end Curl

end KhovanovRozansky
