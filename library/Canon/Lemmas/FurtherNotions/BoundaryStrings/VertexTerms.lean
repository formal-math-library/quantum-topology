/-
Operators that violate vertex terms.
-/
import Canon.Lemmas.LatticeConjectures.WalkerWang.Doubling.Operators
import Canon.Lemmas.LatticeConjectures.WalkerWang.VertexCommute

/-!
# Operators that violate vertex terms

An operator that violates a vertex term in a ground state commutes neither with this term nor with
the operators of the two-cells that pass the vertex: these are zero on the configurations that are
not admissible there.

## Main results

* `FurtherNotions.BoundaryStrings.vertexProj_apply_eq_of_commute`
* `FurtherNotions.BoundaryStrings.vertexProj_apply_eq_of_plaquetteOp`
* `FurtherNotions.BoundaryStrings.not_commute_plaquetteOp`
-/

open CombinatorialMapB LatticeConjectures

namespace FurtherNotions.BoundaryStrings

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {B : T.Braiding}
  {V E F P : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E] {Γ : CombinatorialMapB D V E F} {L : PlaquetteCurves Γ P}
  {b : {dir : E → D // Γ.IsBranching dir}} {p : P} {v : V}

omit [DecidableEq D] [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
/-- Two configurations are equal if they agree off an edge and on it. -/
theorem eq_of_dartLabel_eq {c c' : (x : E ⊕ V) → T.SiteBasis Γ x} {d : D}
    (h : ∀ x, x ≠ Sum.inl (Γ.edge d) → c x = c' x) (hd : T.dartLabel Γ c d = T.dartLabel Γ c' d) :
    c = c' := by
  refine funext fun x => ?_
  by_cases hx : x = Sum.inl (Γ.edge d)
  · subst hx
    refine Subtype.ext (funext fun ⟨d', hd'⟩ => ?_)
    rcases (Γ.edge_eq_iff _ _).1 hd'.symm with rfl | rfl
    · exact hd
    · exact ((c (Sum.inl _)).2 ⟨d, rfl⟩).trans
        ((congrArg T.dual hd).trans ((c' (Sum.inl _)).2 ⟨d, rfl⟩).symm)
  · exact h x hx

/-- A vertex term fixes the states all of whose configurations are admissible at the vertex. -/
theorem vertexProj_eq_self_of_forall {Ω : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)}
    (h : ∀ c, Ω c ≠ 0 → T.IsAdmissibleAt Γ b.1 c v) : T.vertexProj Γ b v Ω = Ω := by
  refine PiLp.ext fun c => ?_
  rw [FusionTheory.vertexProj, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]
  by_cases hc : Ω c = 0
  · rw [hc, mul_zero]
  · rw [if_pos (h c hc), one_mul]

/-- The vertex terms fix the ground states. -/
theorem vertexProj_of_mem_groundSpace {Ω : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)}
    (hΩ : Ω ∈ L.groundSpace T B b) (v : V) : T.vertexProj Γ b v Ω = Ω := by
  simp only [PlaquetteCurves.groundSpace, Submodule.mem_inf, Submodule.mem_iInf,
    LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero,
    ContinuousLinearMap.coe_coe] at hΩ
  exact hΩ.1 v

/-- An operator that commutes with a vertex term does not violate it in a ground state. -/
theorem vertexProj_apply_eq_of_commute
    {W : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)} (h : Commute W (T.vertexProj Γ b v))
    {Ω : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)} (hΩ : Ω ∈ L.groundSpace T B b) :
    T.vertexProj Γ b v (W Ω) = W Ω := by
  have h := DFunLike.congr_fun h.eq Ω
  rw [mul_apply_eq_comp, mul_apply_eq_comp, vertexProj_of_mem_groundSpace hΩ] at h
  exact h.symm

/-- The operator of a two-cell contains the terms of the vertices that it passes. -/
theorem plaquetteOp_mul_vertexProj (hv : v ∈ L.plaquetteVertices p) :
    L.plaquetteOp T B b p * T.vertexProj Γ b v = L.plaquetteOp T B b p := by
  refine EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (Matrix.ext fun c' c => ?_)
  rw [map_mul, FusionTheory.vertexProj, StarAlgEquiv.symm_apply_apply, Matrix.mul_diagonal]
  exact mul_right_eq_self₀.2 (or_iff_not_imp_right.2 fun h =>
    if_pos ((Doubling.conditions_of_plaquetteOp_ne_zero L B b h).2.2 v hv))

/-- A state that the operator of a two-cell fixes does not violate the vertices that it passes. -/
theorem vertexProj_apply_eq_of_plaquetteOp (hv : v ∈ L.plaquetteVertices p)
    {x : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)} (hx : L.plaquetteOp T B b p x = x) :
    T.vertexProj Γ b v x = x := by
  have h := DFunLike.congr_fun (L.commute_vertexProj_plaquetteOp T B b v p).eq x
  rwa [plaquetteOp_mul_vertexProj hv, mul_apply_eq_comp, hx] at h

/-- An operator that violates the term of a vertex in some ground state does not commute with the
operators of the two-cells that pass this vertex. -/
theorem not_commute_plaquetteOp (hv : v ∈ L.plaquetteVertices p)
    {W : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)}
    {Ω : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)} (hΩ : L.plaquetteOp T B b p Ω = Ω)
    (h : T.vertexProj Γ b v (W Ω) ≠ W Ω) : ¬ Commute W (L.plaquetteOp T B b p) := fun hc => by
  have h₁ := DFunLike.congr_fun hc.eq Ω
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hΩ] at h₁
  exact h (vertexProj_apply_eq_of_plaquetteOp hv h₁.symm)

end FurtherNotions.BoundaryStrings
