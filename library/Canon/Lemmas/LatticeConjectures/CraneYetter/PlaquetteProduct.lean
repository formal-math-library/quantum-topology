/-
The entries of a product of operators of different plaquettes as a sum of nets.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.GroundRange
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetNone

/-!
# A product of different plaquettes as a sum of nets

Between admissible configurations the product of the operators of different plaquettes is the
weighted sum, over the labels of their curves, of the nets of these curves.

## Main results

* `LatticeConjectures.plaquetteMatrix_eq_sum_netOperator`
-/

namespace LatticeConjectures

open FusionTheory Modular

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {T : FusionTheory M}
  {b : {dir : E → D // Γ.IsBranching dir}} {P : Type*} [Fintype P] [DecidableEq P]
  (L : PlaquetteCurves Γ P) (B : T.Braiding)

/-- The labellings of the plaquettes that label those outside a list by the unit. -/
def curveLabels (T : FusionTheory M) (l : List P) : Finset (P → M) :=
  Fintype.piFinset fun p => if p ∈ l then Finset.univ else {T.one}

/-- A product of plaquette operators as a sum over the labels of its curves. -/
theorem prod_plaquetteOp_apply_eq_sum (w : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) :
    ∀ {l : List P}, l.Nodup → (l.map (L.plaquetteOp T B b)).prod w =
      ((∑ s : M, T.qdim s * T.qdim s : ℝ) : ℂ)⁻¹ ^ l.length • ∑ lab ∈ curveLabels T l,
        (l.map fun p => (T.qdim (lab p) : ℂ)).prod •
          (l.map fun p => L.loopOp T B b p (lab p)).prod w
  | [], _ => by
    have h : curveLabels T ([] : List P) = {fun _ => T.one} := by
      ext lab
      simp [curveLabels, funext_iff]
    simp [h]
  | p :: l, hl => by
    obtain ⟨hp, hl'⟩ := List.nodup_cons.1 hl
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, prod_plaquetteOp_apply_eq_sum w hl',
      map_smul, map_sum, List.length_cons, pow_succ, mul_smul]
    congr 1
    simp only [PlaquetteCurves.plaquetteOp, smul_apply, sum_apply, map_smul, Finset.smul_sum,
      smul_smul]
    rw [← Finset.sum_product_right']
    refine Finset.sum_bij' (fun x _ => Function.update x.2 p x.1)
      (fun lab _ => (lab p, Function.update lab p T.one)) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_product, curveLabels, Fintype.mem_piFinset] at hx ⊢
      intro q
      by_cases hq : q = p
      · simp [hq]
      · simpa [hq] using hx.2 q
    · intro lab hlab
      simp only [Finset.mem_product, curveLabels, Fintype.mem_piFinset] at hlab ⊢
      refine ⟨Finset.mem_univ _, fun q => ?_⟩
      by_cases hq : q = p
      · simp [hq, hp]
      · simpa [hq] using hlab q
    · intro x hx
      simp only [Finset.mem_product, curveLabels, Fintype.mem_piFinset] at hx
      have := hx.2 p
      simp only [hp, if_false, Finset.mem_singleton] at this
      simp [← this]
    · intro lab _
      simp
    · intro x _
      have h : ∀ q ∈ l, Function.update x.2 p x.1 q = x.2 q := fun q hq =>
        Function.update_of_ne (ne_of_mem_of_not_mem hq hp) _ _
      simp only [List.map_cons, List.prod_cons, Function.update_self, mul_apply_eq_comp,
        List.map_congr_left (fun q hq => congrArg (fun s : M => ((T.qdim s : ℝ) : ℂ)) (h q hq)),
        List.map_congr_left (fun q hq => congrArg (L.loopOp T B b q) (h q hq))]
      congr 1
      ring

/-- **Different plaquettes as nets.** The entries of the product of their operators between
admissible configurations are those of the nets of their curves, weighted and rescaled. -/
theorem plaquetteMatrix_eq_sum_netOperator {ι : Type*}
    (φ : ι ≃ {c : (x : E ⊕ V) → T.SiteBasis Γ x // ∀ v, T.IsAdmissibleAt Γ b.1 c v})
    (g : ι → ℂ) {l : List P} (hl : l.Nodup) (γ β : ι) :
    plaquetteMatrix L B φ g l γ β = g γ / g β *
      ((∑ s : M, T.qdim s * T.qdim s : ℝ) : ℂ)⁻¹ ^ l.length *
      ((fusionWeight T b (φ β).1 / fusionWeight T b (φ γ).1 : ℝ) : ℂ) *
      ∑ lab ∈ curveLabels T l, (l.map fun p => (T.qdim (lab p) : ℂ)).prod *
        netOperator L (fun q => decide (q ∈ l)) lab B b (EuclideanSpace.single (φ β).1 1)
          (φ γ).1 := by
  have hΓ := L.trivalent
  have hA : admissibleProjection T b (EuclideanSpace.single (φ β).1 1) =
      EuclideanSpace.single (φ β).1 1 := by
    simp only [admissibleProjection, ContinuousLinearMap.coe_coe]
    ext c
    by_cases hc : c = (φ β).1 <;> simp [Matrix.mulVec_diagonal, hc, (φ β).2]
  have hloop : ∀ lab : P → M,
      (l.map fun p => L.loopOp T B b p (lab p)).prod (EuclideanSpace.single (φ β).1 1) (φ γ).1 =
        ((fusionWeight T b (φ β).1 / fusionWeight T b (φ γ).1 : ℝ) : ℂ) *
          netOperator L (fun q => decide (q ∈ l)) lab B b (EuclideanSpace.single (φ β).1 1)
            (φ γ).1 := by
    intro lab
    have h := LinearMap.congr_fun (prod_loopOp_mul_admissibleProjection
      (fun p s => by convert loopOp_mul_admissibleProjection_eq hΓ p s)
      (fun lab _ _ hd => netOperator_mul_netOperator L lab B hΓ b hd)
      (fun lab => netOperator_none L (lab := lab) (B := B) hΓ b) lab hl)
      (EuclideanSpace.single (φ β).1 1)
    rw [Module.End.mul_apply, hA] at h
    have hcoe : ∀ l : List P, (l.map fun p => (L.loopOp T B b p (lab p)).toLinearMap).prod =
        (l.map fun p => L.loopOp T B b p (lab p)).prod.toLinearMap := by
      intro l
      induction l with
      | nil => rfl
      | cons p l ih => simp [ih]
    rw [hcoe] at h
    rw [show (l.map fun p => L.loopOp T B b p (lab p)).prod (EuclideanSpace.single (φ β).1 1) = _
      from h]
    obtain ⟨A, hA'⟩ : ∃ A, netOperator L (fun q => decide (q ∈ l)) lab B b =
        Matrix.toEuclideanCLM (𝕜 := ℂ) A := ⟨_, (StarAlgEquiv.apply_symm_apply _ _).symm⟩
    rw [congrArg ContinuousLinearMap.toLinearMap hA', conjAlgEquiv_fusionScale_toEuclideanCLM]
    simp [hA', Matrix.mulVec_single]
  rw [plaquetteMatrix, Matrix.of_apply, prod_plaquetteOp_apply_eq_sum L B _ hl]
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hloop,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun lab _ => ?_
  ring

end LatticeConjectures
