import Canon.Lemmas.SmallIndexSubfactors.CornerIndex
import Canon.Lemmas.VonNeumann.NormalHom.Range
import Canon.Published2.ReducedSubfactor

/-!
# Reduced subfactors

For a projection `p` of the relative commutant of a subfactor `N ⊆ M` the proofs work in the corner
`p M p`, with a conditional expectation onto `N p`.  This is the official reduced subfactor, which
acts on the range of `p`.

## Main definitions

* `Published2.Links.Subfactor.cornerEquiv`: the corner `p M p` as the reduced algebra of `M`.

## Main results

* `Published2.Links.Subfactor.cornerDatum_E_eq_self_iff`: the fixed points of the expectation of the
  corner are the reduced algebra of `N`.
-/

open SmallIndexSubfactors Subfactor VonNeumannAlgebra Published2.ReducedSubfactor

namespace Published2.Links.Subfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {W : Submodule ℂ H}
  [CompleteSpace W]

variable (W) in
/-- The compression of an operator to `W`. -/
private noncomputable def compress (x : H →L[ℂ] H) : W →L[ℂ] W :=
  W.orthogonalProjectionOnto ∘L x ∘L W.subtypeL

private theorem coe_compress_apply (x : H →L[ℂ] H) (v : W) :
    (compress W x v : H) = W.starProjection (x v) := rfl

variable (W) in
/-- The extension by zero of an operator on `W`. -/
private noncomputable def extend (y : W →L[ℂ] W) : H →L[ℂ] H :=
  W.subtypeL ∘L y ∘L W.orthogonalProjectionOnto

private theorem extend_apply (y : W →L[ℂ] W) (v : H) :
    extend W y v = y (W.orthogonalProjectionOnto v) := rfl

private theorem compress_extend (y : W →L[ℂ] W) : compress W (extend W y) = y := by
  ext v
  simp [compress, extend]

private theorem extend_compress (x : H →L[ℂ] H) :
    extend W (compress W x) = W.starProjection * x * W.starProjection := by
  ext v
  simp [compress, extend]

private theorem compress_smul (a : ℂ) (x : H →L[ℂ] H) : compress W (a • x) = a • compress W x := by
  ext v
  simp [compress]

private theorem compress_add (x y : H →L[ℂ] H) :
    compress W (x + y) = compress W x + compress W y := by
  ext v
  simp [compress]

private theorem compress_mul {x y : H →L[ℂ] H} (hx : x * W.starProjection = x) :
    compress W (x * y) = compress W x * compress W y := by
  ext v
  conv_lhs => rw [← hx]
  rfl

variable [CompleteSpace H]

private theorem star_compress (x : H →L[ℂ] H) : star (compress W x) = compress W (star x) := by
  rw [compress, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, Submodule.adjoint_subtypeL,
    Submodule.adjoint_orthogonalProjectionOnto]
  rfl

variable {N M : VonNeumannAlgebra H}

/-- If the projection commutes with `N`, the reduced algebra consists of the restrictions of the
elements of `N`. -/
private theorem mem_reducedAlgebra_iff (hW : W.starProjection ∈ N.commutant) {y : W →L[ℂ] W} :
    y ∈ reducedAlgebra N W ↔ ∃ x ∈ N, ∀ v : W, (y v : H) = x v := by
  have key (x : H →L[ℂ] H) (hx : x ∈ N) (v : W) : (compress W x v : H) = x v := by
    rw [coe_compress_apply, ← mul_apply_eq_comp, ← mem_commutant_iff.1 hW x hx, mul_apply_eq_comp,
      Submodule.starProjection_eq_self_iff.2 v.2]
  refine ⟨fun hy => ?_, fun ⟨x, hx, h⟩ => subset_generated _ ⟨x, hx,
    ContinuousLinearMap.ext fun v => Subtype.ext ((h v).trans (key x hx v).symm)⟩⟩
  have h := generated_le (M := IsNormalMap.range (reduceRep W hW) (isNormalMap_reduceRep W hW))
    (S := {y | ∃ x ∈ N, y = compress W x}) ?_ hy
  · obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 h
    exact ⟨x, x.2, fun v => coe_reduceRep_apply W hW x v⟩
  · rintro - ⟨x, hx, rfl⟩
    exact IsNormalMap.mem_range.2 ⟨⟨x, hx⟩, ContinuousLinearMap.ext fun v => Subtype.ext
      ((coe_reduceRep_apply W hW _ v).trans (key x hx v).symm)⟩

/-- If the projection is in `M`, the extensions by zero of the elements of the reduced algebra are
in `M`. -/
private theorem extend_mem (hW : W.starProjection ∈ M) {y : W →L[ℂ] W}
    (hy : y ∈ reducedAlgebra M W) : extend W y ∈ M := by
  suffices h : extend W y ∈ M.commutant.commutant by rwa [commutant_commutant] at h
  refine mem_commutant_iff.2 fun b hb => ContinuousLinearMap.ext fun v => ?_
  -- an element of the commutant restricts to an operator that commutes with the compressions
  have hbW (v : H) : b (W.starProjection v) = W.starProjection (b v) :=
    (congrArg (fun T : H →L[ℂ] H => T v) (mem_commutant_iff.1 hb _ hW)).symm
  have hcoe (v : W) : (compress W b v : H) = b v := by
    rw [coe_compress_apply, ← hbW, Submodule.starProjection_eq_self_iff.2 v.2]
  have hcomm (x : H →L[ℂ] H) (hx : x ∈ M) : compress W x * compress W b =
      compress W b * compress W x := by
    refine ContinuousLinearMap.ext fun v => Subtype.ext ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hcoe, coe_compress_apply, hcoe, coe_compress_apply,
      hbW, ← mul_apply_eq_comp x, mem_commutant_iff.1 hb x hx, mul_apply_eq_comp]
  have hc : compress W b * y = y * compress W b := by
    refine ((StarSubalgebra.mem_centralizer_iff ℂ).1 hy (compress W b)
      ((StarSubalgebra.mem_centralizer_iff ℂ).2 ?_)).1
    rintro - ⟨x, hx, rfl⟩
    refine ⟨hcomm x hx, ?_⟩
    rw [show star (_ ∘L x ∘L _) = compress W (star x) from star_compress x]
    exact hcomm _ (star_mem hx)
  have h1 := congrArg (fun T : W →L[ℂ] W => (T (W.orthogonalProjectionOnto v) : H)) hc
  have h2 : compress W b (W.orthogonalProjectionOnto v) = W.orthogonalProjectionOnto (b v) :=
    Subtype.ext ((hcoe _).trans (hbW v))
  rw [mul_apply_eq_comp, mul_apply_eq_comp, extend_apply, extend_apply, ← h2, ← hcoe]
  exact h1

/-- **The corner is the reduced algebra.** For a projection `p` in `M` the corner `p M p` of the
proofs is the official reduced algebra of `M`: an operator in the corner goes to its restriction to
the range of `p`. -/
noncomputable def cornerEquiv (hW : W.starProjection ∈ M) :
    StarCorner (isStarProjection_coe hW isStarProjection_starProjection) ≃⋆ₐ[ℂ]
      (reducedAlgebra M W).toStarSubalgebra where
  toFun x := ⟨compress W (StarCorner.val x).1, subset_generated _ ⟨_, (StarCorner.val x).2, rfl⟩⟩
  invFun y := cornerMk hW isStarProjection_starProjection (extend W y.1) (extend_mem hW y.2) (by
    have h := extend_compress (W := W) (extend W y.1)
    rw [compress_extend] at h
    have h2 := (Submodule.isIdempotentElem_starProjection W).eq
    constructor
    · rw [h, ← mul_assoc, ← mul_assoc, h2]
    · rw [h, mul_assoc, h2])
  left_inv x := corner_ext hW isStarProjection_starProjection (by
    have h := StarCorner.mul_val_mul x
    refine (extend_compress (W := W) _).trans ?_
    rw [show W.starProjection * (StarCorner.val x).1 = _ from congrArg Subtype.val h.1]
    exact congrArg Subtype.val h.2)
  right_inv y := Subtype.ext (compress_extend y.1)
  map_mul' x y := Subtype.ext (compress_mul (congrArg Subtype.val (StarCorner.mul_val_mul x).2))
  map_add' x y := Subtype.ext (compress_add _ _)
  map_star' x := Subtype.ext (star_compress _).symm
  map_smul' a x := Subtype.ext (compress_smul a _)

/-- The restriction of an operator in the corner. -/
theorem coe_cornerEquiv_apply (hW : W.starProjection ∈ M)
    (x : StarCorner (isStarProjection_coe hW isStarProjection_starProjection)) (v : W) :
    ((cornerEquiv hW x : W →L[ℂ] W) v : H) =
      ((StarCorner.val x : M.toStarSubalgebra) : H →L[ℂ] H) v := by
  have h := congrArg Subtype.val (StarCorner.mul_val_mul x).1
  exact DFunLike.congr_fun h (v : H)

variable {τ : (H →L[ℂ] H) → ℂ} {E : (H →L[ℂ] H) → (H →L[ℂ] H)} {ι : Type*} [Fintype ι]
  {b : ι → H →L[ℂ] H} {t s : ℝ}

/-- **Reduced subfactors.** The conditional expectation that the proofs put on the corner `p M p`
is one onto the reduced algebra of `N`: under the identification of the corner with the reduced
algebra of `M` its fixed points are the elements of the reduced algebra of `N`. -/
theorem cornerDatum_E_eq_self_iff (hτ : M.IsTrace τ) (hE : IsExpectation N M E)
    (hτE : ∀ x ∈ M, τ (E x) = τ x) (hb : IsQuasiBasis M E b) (hW : W.starProjection ∈ M)
    (hN : ∀ a ∈ N, a * W.starProjection = W.starProjection * a) (ht : 0 < t) (hs : 0 < s)
    (htp : E W.starProjection = (t : ℂ) • (1 : H →L[ℂ] H))
    (hsp : ∑ i, b i * W.starProjection * star (b i) = (s : ℂ) • (1 : H →L[ℂ] H))
    (x : StarCorner (isStarProjection_coe hW isStarProjection_starProjection)) :
    (cornerDatum hτ hE hτE hb hW isStarProjection_starProjection hN ht hs htp hsp).E x = x ↔
      (cornerEquiv hW x : W →L[ℂ] W) ∈ reducedAlgebra N W := by
  rw [mem_reducedAlgebra_iff (mem_commutant_iff.2 hN)]
  set x' : H →L[ℂ] H := ((StarCorner.val x : M.toStarSubalgebra) : H →L[ℂ] H) with hx'
  have hxp : x' * W.starProjection = x' := congrArg Subtype.val (StarCorner.mul_val_mul x).2
  have key : (cornerDatum hτ hE hτE hb hW isStarProjection_starProjection hN ht hs htp hsp).E x =
      x ↔ (t⁻¹ : ℂ) • (E x' * W.starProjection) = x' :=
    ⟨fun h => congrArg (fun z => ((StarCorner.val z : M.toStarSubalgebra) : H →L[ℂ] H)) h,
      fun h => corner_ext hW isStarProjection_starProjection h⟩
  rw [key]
  constructor
  · intro h
    refine ⟨(t⁻¹ : ℂ) • E x', N.smul_mem _ (hE.map_mem (StarCorner.val x).2), fun v => ?_⟩
    conv_lhs => rw [coe_cornerEquiv_apply, ← hx', ← h]
    rw [smul_apply, smul_apply, mul_apply_eq_comp, Submodule.starProjection_eq_self_iff.2 v.2]
  · rintro ⟨a, ha, h⟩
    have h1 : x' = a * W.starProjection := by
      rw [← hxp]
      refine ContinuousLinearMap.ext fun v => ?_
      exact (coe_cornerEquiv_apply hW x _).symm.trans (h (W.orthogonalProjectionOnto v))
    have h2 : E x' = (t : ℂ) • a := by
      rw [h1, hE.map_mul_left ha hW, htp, mul_smul_comm, mul_one]
    rw [h2, smul_mul_assoc, smul_smul, inv_mul_cancel₀ (by exact_mod_cast ht.ne'), one_smul, ← h1]

end Published2.Links.Subfactor
