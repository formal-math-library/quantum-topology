import Canon.Lemmas.Links.Proofs.YangLee.StringNets
import Canon.Published.StringNet.GroundSpace

/-!
# The ground states of the golden string nets

`YangLeeNet.groundStates` consists of the string nets on a honeycomb torus of `a × b` cells that the
loop `τ` around every face multiplies by `d`. It is defined over any commutative ring with a root
`s` of `s⁴ = s² + 1`, where `d = s²`, if neither `a` nor `b` is `1`.
`Published.StringNet.groundSpace` consists of the states on a torus of `L × L` cells that every
plaquette operator fixes, for a complex number `s`. A plaquette operator is `(1 + d B) / (1 + d²)`
for the loop `B`, so the two spaces are the same where both are defined. On every torus and over
every ring `YangLeeNet.groundStates` is given by the formula of the model: the F-symbols of the
model are polynomials in `s` with integral coefficients, and their values at the root in the ring
take their place.

## Main results

* `Published.Links.GroundStates.map_groundStates`: the isomorphism of the spaces of string nets
  carries the one space of ground states onto the other.
* `Published.Links.GroundStates.aeval_symbol_eq_fSymbol`,
  `Published.Links.GroundStates.mem_groundStates_iff`: the ground states on every torus and over
  every ring through the F-symbols of the model.
-/

namespace Published.Links.GroundStates

open YangLee YangLeeNet Published.StringNet Polynomial

variable {L : ℕ} [NeZero L]

/-- A string net is in `YangLeeNet.groundStates` exactly when its restriction to the admissible
labellings is in `Published.StringNet.groundSpace`. -/
theorem restrict_mem_groundSpace_iff (p : Param ℂ) (hL : L ≠ 1) (φ : stringNets L L ℂ) :
    StringNets.restrict L φ ∈ groundSpace L p.s ↔ φ.1 ∈ groundStates p hL hL := by
  have hd : p.d ≠ 0 := p.isUnit_d.ne_zero
  have h1 : (1 + p.s ^ 4 : ℂ) ≠ 0 := by
    have := one_add_d_sq_ne_zero p
    rwa [Param.d, ← pow_mul] at this
  rw [groundSpace, groundStates, Submodule.mem_iInf, Submodule.mem_inf, Submodule.mem_iInf,
    and_iff_right φ.2]
  refine forall_congr' fun f => ?_
  have hf : StringNet.plaquetteOperator p.s f (StringNets.restrict L φ) =
      (1 + p.s ^ 4)⁻¹ • (StringNets.restrict L φ + p.d • StringNets.restrict L
        ⟨(face hL hL f).loop p φ, loop_mem_stringNets p hL hL f φ.2⟩) := by
    have hid : StringNet.loopOperator p.s false f = 1 := by
      rw [loopOperator_eq p hL]
      exact map_one _
    rw [StringNet.plaquetteOperator, Fintype.sum_bool, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, hid, ← StringNets.restrict_loop p hL, Module.End.one_apply, smul_add,
      smul_smul, add_comm]
    simp [StringNet.labelDim, Param.d, div_eq_inv_mul]
  have hs : p.d * p.d = p.s ^ 4 := by
    rw [Param.d]
    ring
  rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.sub_apply, hf,
    Module.End.one_apply, sub_eq_zero, sub_eq_zero, eq_inv_smul_iff₀ h1, add_smul, one_smul,
    add_right_inj, ← hs, mul_smul, smul_right_inj hd, ← map_smul, EmbeddingLike.apply_eq_iff_eq,
    eq_comm, Subtype.ext_iff]
  rfl

/-- **The ground states agree.** On the torus of `L × L` cells, `L ≠ 1`, and for every complex root
`s` of `s⁴ = s² + 1`, the isomorphism `Published.Links.StringNets.restrict` of the spaces of string
nets carries `YangLeeNet.groundStates` onto `Published.StringNet.groundSpace`. -/
theorem map_groundStates (p : Param ℂ) (hL : L ≠ 1) :
    ((groundStates p hL hL).comap (stringNets L L ℂ).subtype).map
      (StringNets.restrict L).toLinearMap = groundSpace L p.s := by
  ext ψ
  obtain ⟨φ, rfl⟩ := (StringNets.restrict L).surjective ψ
  rw [restrict_mem_groundSpace_iff p hL, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
  rfl

/-- The F-symbol `(F^{abc}_e)_m^n` as a polynomial in `s`. -/
noncomputable def symbol (a b c e m n : Bool) : ℤ[X] :=
  if StringNet.vertexAllowed a b m && StringNet.vertexAllowed m c e &&
      StringNet.vertexAllowed b c n && StringNet.vertexAllowed a n e then
    if a && b && c && e then
      if m then (if n then 1 - X ^ 2 else X ^ 3 - X) else (if n then X ^ 3 - X else X ^ 2 - 1)
    else 1
  else 0

/-- The values of the polynomials are the weights of a corner. -/
theorem aeval_symbol {K : Type*} [CommRing K] (p : Param K) (c l x y x' y' : Bool) :
    aeval p.s (symbol x' c y l x y') = labelledCorner p c l x y x' y' := by
  cases c <;> cases l <;> cases x <;> cases y <;> cases x' <;> cases y' <;>
    simp [symbol, StringNet.vertexAllowed, labelledCorner, corner, admissible, block, Param.d,
      Param.sInv]

/-- **The F-symbols of the model** at a complex root of `s⁴ = s² + 1` are the values of the
polynomials. -/
theorem aeval_symbol_eq_fSymbol {s : ℂ} (hs : s ^ 4 = s ^ 2 + 1) (a b c e m n : Bool) :
    aeval s (symbol a b c e m n) = StringNet.fSymbol s a b c e m n :=
  (aeval_symbol ⟨s, hs⟩ b e m c a n).trans (fSymbol_eq ⟨s, hs⟩ b e m c a n).symm

/-- **The ground states on any torus and over any ring.** A function of the labellings of a torus of
`a × b` cells is in `YangLeeNet.groundStates` exactly when it vanishes off the admissible labellings
and the loop `τ` around every face, formed as `YangLee.StringNet.loopOperator` with the F-symbols of
the ring, multiplies it by `d`. -/
theorem mem_groundStates_iff {a b : ℕ} {K : Type*} [CommRing K] (p : Param K) (ha : a ≠ 1)
    (hb : b ≠ 1) (φ : (TorusEdge a b → Bool) → K) : φ ∈ groundStates p ha hb ↔
      (∀ c, ¬YangLeeNet.IsAdmissible c → φ c = 0) ∧ ∀ f c,
        ∑ x : Fin 6 → Bool, (∏ k, aeval p.s (symbol (c (faceSide f k)) true (x (k + 1))
          (c (faceLeg f k)) (x k) (c (faceSide f (k + 1))))) *
            φ (Function.extend (faceSide f) x c) = p.s ^ 2 * φ c := by
  rw [groundStates, Submodule.mem_inf, Submodule.mem_iInf]
  refine and_congr Iff.rfl (forall_congr' fun f => ?_)
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, funext_iff]
  refine forall_congr' fun c => ?_
  simp only [aeval_symbol, Hexagon.loop_apply, Hexagon.weightAt, weight_comm p _ _ (c ∘ _)]
  rfl

end Published.Links.GroundStates
