/-
Cycles of decorated simplices as values on relative cycles of a hyperbolic manifold.
-/
import Canon.Lemmas.ExtendedBloch.CuspDegree
import Canon.Lemmas.ExtendedBloch.Decorated.Scale
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.Value
import Canon.Lemmas.FurtherNotions.IdealDegree.ContinuousRepresentative

/-!
# Cycles of decorated simplices

The group of an oriented hyperbolic manifold of finite volume acts on decorated simplices. Points of
hyperbolic space and parabolic fixed points can be attached to the vectors of the plane compatibly
with the group, so all decorated simplices are realised in hyperbolic space completed by the
parabolic fixed points. Hence for a function of shapes and pairs of integers that kills the lifted
five-term relations there is one linear map of the chains of the manifold such that the sum over
every chain of decorated tetrahedra with boundary zero in the coinvariants is its value at a cycle
relative to the ends.

## Main results

* `DecoratedSimplex.SignedVec.nullVector`: the null Hermitian matrix of a vector.
* `Hyperbolic.CompleteStructure.exists_vectorMap`: equivariant vectors of corners.
* `Hyperbolic.CompleteStructure.IsCuspCoordinates.exists_chain_value`
-/

noncomputable section

open Set Finsupp CuspChains SingularSubdivision DecoratedSimplex Complex ComplexConjugate
  Hyperbolic Hyperbolic.SiteCells FurtherNotions.IdealDegree
  Hyperbolic.CompleteStructure
open scoped MatrixGroups OnePoint

namespace DecoratedSimplex.SignedVec

/-- The null Hermitian matrix of a vector up to sign. -/
def nullVector (u : SignedVec) : Space :=
  (normSq u.rep.1, normSq u.rep.2, u.rep.1 * conj u.rep.2)

/-- The null matrix of the class of a vector. -/
theorem nullVector_mk (v : ℂ × ℂ) (hv : v ≠ 0) :
    nullVector (mk v hv) = (normSq v.1, normSq v.2, v.1 * conj v.2) := by
  obtain ⟨r, hr, e⟩ := rep_mk v hv
  rw [nullVector, e]
  rcases hr with rfl | rfl <;> simp

/-- Matrices act on null matrices by congruence. -/
theorem nullVector_smul (A : SL(2, ℂ)) (u : SignedVec) :
    nullVector (A • u) = congruence A (nullVector u) := by
  rw [← u.mk_rep, smul_mk, nullVector_mk, nullVector_mk]
  refine (Function.LeftInverse.injective ofMatrix_toMatrix) ?_
  rw [toMatrix_congruence]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toMatrix, act, Matrix.mul_apply, Fin.sum_univ_two, ← mul_conj] <;> ring

/-- The null matrix is a multiple of that of the point. -/
theorem exists_nullVector_eq (u : SignedVec) :
    ∃ c : ℝ, 0 < c ∧ nullVector u = c • infinityVector u.point := by
  obtain ⟨r, hr, e⟩ := exists_smul_coord u.rep_ne_zero
  refine ⟨normSq r, normSq_pos.2 hr, ?_⟩
  rw [nullVector, e]
  simp [infinityVector, point, normSq_eq_conj_mul_self]
  ring

/-- Two vectors over one point differ by a scale. -/
theorem exists_scale_eq {u u' : SignedVec} (h : u.point = u'.point) : ∃ s, u.scale s = u' := by
  obtain ⟨r, hr, e⟩ := exists_smul_coord u.rep_ne_zero
  obtain ⟨r', hr', e'⟩ := exists_smul_coord u'.rep_ne_zero
  refine ⟨log (r' / r), ?_⟩
  conv_rhs => rw [← u'.mk_rep]
  rw [scale, mk_eq_mk]
  left
  rw [exp_log (div_ne_zero hr' hr), e, e', smul_smul, div_mul_cancel₀ _ hr]
  exact congrArg (r' • PreBloch.coord ·) h

end DecoratedSimplex.SignedVec

/-- The points of the vertices of a decorated simplex are different. -/
theorem DecoratedSimplex.Simplex.injective_point {n : ℕ} (σ : Simplex n) :
    Function.Injective fun i => (σ.vertex i).point :=
  fun _ _ e => by_contra fun h => pointOf_ne (σ.area_ne_zero h) e

namespace FurtherNotions.IdealDegree

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- The group permutes the parabolic fixed points. -/
theorem isParabolicFixedPoint_point_smul (hΓ : S.IsOriented) (γ : S.Γ) (u : SignedVec) :
    IsParabolicFixedPoint S.Γ ((lift hΓ).toFun γ • u).point ↔
      IsParabolicFixedPoint S.Γ u.point := by
  let _ := infinityAction hΓ
  have h (γ : S.Γ) (w : OnePoint ℂ) (hw : IsParabolicFixedPoint S.Γ w) :
      IsParabolicFixedPoint S.Γ (γ • w) :=
    CuspidalHalfSpace.isParabolicFixedPoint_moebiusAtInfinity (moebius_lift_mem hΓ γ) hw
  rw [← moebiusAtInfinity_point]
  exact ⟨fun hw => inv_smul_smul γ u.point ▸ h γ⁻¹ _ hw, h γ _⟩

/-- **Equivariant vectors of corners.** The vectors of the plane over parabolic fixed points are
mapped to null matrices and the others to the open cone, compatibly with the group. -/
theorem exists_vectorMap (hΓ : S.IsOriented) :
    ∃ ψ : SignedVec → Space,
      (∀ (γ : S.Γ) u, ψ ((lift hΓ).toFun γ • u) = S.linearAction hΓ γ (ψ u)) ∧
      (∀ u, IsCornerVector S.Γ u.point (ψ u)) ∧
      ∀ u, IsParabolicFixedPoint S.Γ u.point → ψ u = u.nullVector := by
  classical
  obtain ⟨ψ, hψ, hψ'⟩ := exists_cornerVectors hΓ
  refine ⟨fun u => if IsParabolicFixedPoint S.Γ u.point then u.nullVector else ψ u.nullVector,
    fun γ u => ?_, fun u => ?_, fun u hu => if_pos hu⟩
  · simp only [isParabolicFixedPoint_point_smul, SignedVec.nullVector_smul,
      ← linearAction_eq_congruence, hψ]
    split_ifs <;> rfl
  · obtain ⟨c, hc, e⟩ := u.exists_nullVector_eq
    dsimp only
    split_ifs with hu
    · exact .inr ⟨hu, c, hc, e⟩
    · exact e ▸ hψ' _ _ hc

/-- **Equivariant scales** that bring the vectors over parabolic fixed points to given ones. -/
theorem exists_scales (hΓ : S.IsOriented) {v : S.Cusp → SignedVec}
    (hv : letI := cuspAction hΓ; ∀ (γ : S.Γ) p, v (γ • p) = (lift hΓ).toFun γ • v p)
    (hvp : ∀ p, (v p).point = p.1) :
    ∃ s : SignedVec → ℂ, (∀ (γ : S.Γ) u, s ((lift hΓ).toFun γ • u) = s u) ∧
      ∀ (u : SignedVec) (p : S.Cusp), u.point = p.1 → u.scale (s u) = v p := by
  let _ := cuspAction hΓ
  let _ := infinityAction hΓ
  let _ : MulAction S.Γ SignedVec := (lift hΓ).compAction neg_one_smul_signedVec
  let _ : MulAction S.Γ ℂ :=
    { smul := fun _ z => z, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  refine EquivariantChain.exists_equivariant_section (G := S.Γ)
    (fun (u : SignedVec) (z : ℂ) => ∀ p : S.Cusp, u.point = p.1 → u.scale z = v p)
    (fun γ u z h p hp => ?_) fun u => ?_
  · have hq : u.point = (γ⁻¹ • p).1 :=
      (eq_inv_smul_iff (G := S.Γ)).2 ((moebiusAtInfinity_point _ u).trans hp)
    show SignedVec.scale z ((lift hΓ).toFun γ • u) = v p
    rw [← SignedVec.smul_scale, h _ hq, ← hv, smul_inv_smul]
  · by_cases hu : IsParabolicFixedPoint S.Γ u.point
    · obtain ⟨z, hz⟩ := SignedVec.exists_scale_eq (hvp ⟨u.point, hu⟩).symm
      exact ⟨z, fun p hp => hz.trans (congrArg v (Subtype.ext hp)), fun _ _ => rfl⟩
    · exact ⟨0, fun p hp => (hu (hp ▸ p.2)).elim, fun _ _ => rfl⟩

end FurtherNotions.IdealDegree

namespace Hyperbolic.CompleteStructure.IsCuspCoordinates

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
  {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ} {ψ : SignedVec → SiteCells.Space}

/-- The points of the completed space move with the vectors of corners. -/
theorem hat_cuspidalPoint (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) (γ : S.Γ)
    {w : OnePoint ℂ} {u : SiteCells.Space} (hu : IsCornerVector S.Γ w u) :
    letI := cuspAction hΓ
    (h.hatHomeomorph hΓ).symm (cuspidalPoint S.Γ (S.linearAction hΓ γ u)) =
      γ • (h.hatHomeomorph hΓ).symm (cuspidalPoint S.Γ u) := by
  let _ := cuspAction hΓ
  let _ := infinityAction hΓ
  rcases hu with hu | ⟨hw, c, hc, rfl⟩
  · have hu' : S.linearAction hΓ γ u ∈ future := congruence_mem_future _ hu
    rw [cuspidalPoint_of_mem_future hu, cuspidalPoint_of_mem_future hu',
      conePoint_linearAction hΓ γ hu]
    rfl
  · obtain ⟨κ, hκ, e⟩ := exists_smul_infinityVector hΓ γ w
    rw [map_smul, e, smul_smul, cuspidalPoint_smul_infinityVector hc ⟨w, hw⟩]
    exact congrArg (h.hatHomeomorph hΓ).symm
      (cuspidalPoint_smul_infinityVector (mul_pos hc hκ) (γ • (⟨w, hw⟩ : S.Cusp)))

/-- A decorated simplex in the completed space. -/
def vectorSimplex (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (hψ : ∀ u, IsCornerVector S.Γ u.point (ψ u)) {n : ℕ} (σ : Simplex (n + 1)) :
    letI := cuspAction hΓ
    C(Splx n, (h.ballSystem hΓ).Hat) :=
  letI := cuspAction hΓ
  ⟨fun x => (h.hatHomeomorph hΓ).symm (cuspidalPoint S.Γ (cornerSum (ψ ∘ σ.vertex) x)),
    (h.hatHomeomorph hΓ).symm.continuous.comp (continuous_cuspidalPoint σ.injective_point
      fun _ => hψ _)⟩

/-- The combinations of the vectors of corners of a decorated simplex are vectors of corners. -/
theorem exists_isCornerVector (hψ : ∀ u, IsCornerVector S.Γ u.point (ψ u)) {n : ℕ}
    (σ : Simplex (n + 1)) (x : Splx n) :
    ∃ w, IsCornerVector S.Γ w (cornerSum (ψ ∘ σ.vertex) x) := by
  by_cases hx : ∀ i, x ≠ stdSimplex.vertex i
  · exact ⟨∞, .inl (cornerSum_mem_future σ.injective_point (fun _ => hψ _) hx)⟩
  · push Not at hx
    obtain ⟨i, rfl⟩ := hx
    exact ⟨_, by rw [cornerSum_vertex]; exact hψ _⟩

/-- Translates of decorated simplices in the completed space. -/
theorem vectorSimplex_smul (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (hψ : ∀ u, IsCornerVector S.Γ u.point (ψ u))
    (hψΓ : ∀ (γ : S.Γ) u, ψ ((lift hΓ).toFun γ • u) = S.linearAction hΓ γ (ψ u)) {n : ℕ}
    (γ : S.Γ) (σ : Simplex (n + 1)) :
    letI := cuspAction hΓ
    h.vectorSimplex hΓ hψ ((lift hΓ).toFun γ • σ) = γ • h.vectorSimplex hΓ hψ σ := by
  let _ := cuspAction hΓ
  refine ContinuousMap.ext fun x => ?_
  obtain ⟨w, hw⟩ := exists_isCornerVector hψ σ x
  refine Eq.trans (congrArg (fun y => (h.hatHomeomorph hΓ).symm (cuspidalPoint S.Γ y)) ?_)
    (h.hat_cuspidalPoint hΓ γ hw)
  simp [cornerSum, hψΓ]

/-- Faces of decorated simplices in the completed space. -/
theorem vectorSimplex_face (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (hψ : ∀ u, IsCornerVector S.Γ u.point (ψ u)) {n : ℕ} (σ : Simplex (n + 2)) (i : Fin (n + 2)) :
    letI := cuspAction hΓ
    h.vectorSimplex hΓ hψ (σ.face i) =
      (h.vectorSimplex hΓ hψ σ).comp (SingularSubdivision.face n i) := by
  let _ := cuspAction hΓ
  refine ContinuousMap.ext fun x =>
    congrArg (fun y => (h.hatHomeomorph hΓ).symm (cuspidalPoint S.Γ y)) ?_
  show ∑ j, x j • ψ (σ.vertex (i.succAbove j)) =
    ∑ j, stdSimplex.map i.succAbove x j • ψ (σ.vertex j)
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_smul]
  refine (Finset.sum_fiberwise _ i.succAbove _).symm.trans
    (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c hc => ?_)
  rw [(Finset.mem_filter.1 hc).2]

/-- An element that fixes a decorated simplex fixes its points in the completed space. -/
theorem eq_one_of_smul_simplex (hΓ : S.IsOriented)
    (hψΓ : ∀ (γ : S.Γ) u, ψ ((lift hΓ).toFun γ • u) = S.linearAction hΓ γ (ψ u)) {n : ℕ}
    {γ : S.Γ} {σ : Simplex (n + 1)} (hγ : (lift hΓ).toFun γ • σ = σ) {x : Splx n}
    (hx : cornerSum (ψ ∘ σ.vertex) x ∈ future) : γ = 1 := by
  refine Subtype.ext (S.free γ.1 γ.2 (conePoint (cornerSum (ψ ∘ σ.vertex) x)) ?_)
  refine (conePoint_linearAction hΓ γ hx).symm.trans (congrArg conePoint ?_)
  conv_rhs => rw [← hγ]
  simp [cornerSum, hψΓ]

/-- The model of all decorated simplices. -/
def vectorModel (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (hψ : ∀ u, IsCornerVector S.Γ u.point (ψ u))
    (hψΓ : ∀ (γ : S.Γ) u, ψ ((lift hΓ).toFun γ • u) = S.linearAction hΓ γ (ψ u)) :
    letI := cuspAction hΓ
    letI : ∀ n, MulAction S.Γ (Simplex (n + 1)) :=
      fun _ => (lift hΓ).compAction Simplex.neg_one_smul_simplex
    (h.ballSystem hΓ).Model fun n => Simplex (n + 1) :=
  letI := cuspAction hΓ
  letI : ∀ n, MulAction S.Γ (Simplex (n + 1)) :=
    fun _ => (lift hΓ).compAction Simplex.neg_one_smul_simplex
  { face := fun _ σ i => σ.face i
    face_face := fun n σ => by
      classical
      exact ⟨fun f => if hf : Function.Injective f then σ.comap ⟨f, hf⟩ else (σ.face 0).face 0,
        fun i j => by
          beta_reduce
          rw [dif_pos (Fin.succAbove_right_injective.comp Fin.succAbove_right_injective)]
          rfl⟩
    face_smul := fun _ _ _ _ => rfl
    free := fun n γ σ hγ => by
      have hb (i : Fin (n + 2)) : (stdSimplex.barycenter : Splx (n + 1)) i ≠ 0 := by
        show ((Fintype.card (Fin (n + 2)) : ℝ))⁻¹ ≠ 0
        simp only [Fintype.card_fin]
        positivity
      exact eq_one_of_smul_simplex hΓ hψΓ hγ (cornerSum_mem_future σ.injective_point
        (fun _ => hψ _) (stdSimplex.ne_vertex_of_ne_zero zero_ne_one (hb 0) (hb 1)))
    realise := fun _ σ => h.vectorSimplex hΓ hψ σ
    realise_smul := fun _ γ σ => h.vectorSimplex_smul hΓ hψ hψΓ γ σ
    realise_face := fun _ σ i => h.vectorSimplex_face hΓ hψ σ i }

/-- **Every cycle of decorated simplices is a value on a relative cycle.** For a function that kills
the lifted five-term relations one linear map, killing the chains in the ends and the boundaries,
gives at relative cycles the sums over the chains of decorated tetrahedra with boundary zero in the
coinvariants. -/
theorem exists_chain_value (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    {A : Type*} [AddCommGroup A] (Φ : ℂ → ℤ → ℤ → A)
    (hΦ : ∀ x p q, IsFiveTerm x p q → ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • Φ (x i) (p i) (q i) = 0) :
    letI := cuspAction hΓ
    letI : MulAction S.Γ (Simplex 3) := (lift hΓ).compAction Simplex.neg_one_smul_simplex
    ∃ W : SChain X 3 →ₗ[ℤ] A,
      (∀ e : SChain X 3, (∀ τ ∈ e.support, range τ ⊆ (h.ballSystem hΓ).ends (projMap S)) →
        W e = 0) ∧
      (∀ c : SChain X 4, W (sbdry X 3 c) = 0) ∧
      ∀ c : Chain 4, mapDomain (Quotient.mk'' :
          Simplex 3 → MulAction.orbitRel.Quotient S.Γ (Simplex 3)) (boundary 3 c) = 0 →
        ∃ z : SChain X 3, (∀ τ ∈ (sbdry X 2 z).support,
          range τ ⊆ (h.ballSystem hΓ).ends (projMap S)) ∧ W z = evalChain Φ c := by
  let _ := cuspAction hΓ
  let _ : ∀ n, MulAction S.Γ (Simplex (n + 1)) :=
    fun _ => (lift hΓ).compAction Simplex.neg_one_smul_simplex
  have hfib (x y) : projMap S x = projMap S y ↔ ∃ γ : S.Γ, γ • x = y :=
    S.proj_eq_iff_exists_mem.trans ⟨fun ⟨γ, hγ, e⟩ => ⟨⟨γ, hγ⟩, e⟩, fun ⟨γ, e⟩ => ⟨γ.1, γ.2, e⟩⟩
  obtain ⟨v, hv, hvp⟩ := h.exists_vectors hΓ
  obtain ⟨s, hs, hsv⟩ := exists_scales hΓ hv hvp
  obtain ⟨ψ, hψΓ, hψ, hψ'⟩ := exists_vectorMap hΓ
  obtain ⟨W, hWe, hWb, hW⟩ := (h.ballSystem hΓ).exists_decorated_value (projMap S)
    (fun γ x hx => Subtype.ext (S.free γ.1 γ.2 x hx)) S.proj_isCoveringMap S.proj_surj hfib
    (lift hΓ) v hv Φ hΦ
  let Mo := h.vectorModel hΓ hψ hψΓ
  let D : Mo.Decoration (lift hΓ) v :=
    { deco := fun _ σ => σ.scale (s ∘ σ.vertex)
      deco_smul := fun _ γ σ => by
        rw [Simplex.smul_scale]
        exact congrArg (((lift hΓ).toFun γ • σ).scale ·) (funext fun i => hs γ _)
      deco_face := fun _ σ i => (σ.scale_face (s ∘ σ.vertex) i).symm
      deco_ideal := fun σ => by
        by_cases hu : IsParabolicFixedPoint S.Γ (σ.vertex 0).point
        · refine .inr ⟨⟨_, hu⟩, fun t => ?_, hsv _ ⟨_, hu⟩ rfl⟩
          obtain ⟨c, hc, e⟩ := (σ.vertex 0).exists_nullVector_eq
          refine congrArg (h.hatHomeomorph hΓ).symm
            (.trans (congrArg (cuspidalPoint S.Γ) ?_)
              (cuspidalPoint_smul_infinityVector hc ⟨_, hu⟩))
          simp [cornerSum, hψ' _ hu, e]
        · refine .inl fun γ hγ => eq_one_of_smul_simplex hΓ hψΓ hγ (x := stdSimplex.vertex 0) ?_
          rw [cornerSum_vertex]
          exact (hψ _).resolve_right fun h => hu h.1 }
  have hb (c : Chain 4) : linearCombination ℤ (Mo.boundary 2) c = boundary 3 c := by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | single σ a => rw [linearCombination_single, boundary_single]; rfl
  have he (c : Chain 4) : evalChain Φ (mapDomain (D.deco 3) c) = evalChain Φ c := by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [mapDomain_add, map_add, ha, hb]
    | single σ a =>
      rw [mapDomain_single, evalChain_single, evalChain_single]
      simp only [D, Simplex.shape_scale, Simplex.flatP_scale, Simplex.flatQ_scale]
  refine ⟨W, hWe, hWb, fun c hc => ?_⟩
  rw [← hb] at hc
  exact ⟨_, (h.ballSystem hΓ).support_sbdry_project_toRelative (projMap S) hfib _
    (Mo.mapDomain_sbdry_realise c hc), (hW _ Mo D c hc).symm.trans (he c)⟩

end Hyperbolic.CompleteStructure.IsCuspCoordinates

end
