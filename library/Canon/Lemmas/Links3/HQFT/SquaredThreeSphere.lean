/-
A triangulation of the 3-sphere that is not of class `C¹`.
-/
import Canon.Lemmas.Bordism.FundamentalCycleBoundary
import Canon.Lemmas.DefectTQFT.Orbifold.SquaredTriangulation
import Canon.Lemmas.Links3.HQFT.LoopedThreeSphere

/-!
# A triangulation of the 3-sphere that is not of class `C¹`

With squared tail sums a triangulation is deformed to one that is not of class `C¹`.  The
deformation respects the simplices, so the signs of the simplices of a closed oriented manifold
remain those of a fundamental cycle.

* `Published3.LoopedSphere.isFundamentalCycle_squared`: the signs are kept.
* `Published3.LoopedSphere.squaredThreeSphere x`: the deformed 3-sphere, as a cobordism.
* `Published3.LoopedSphere.not_isOfClass_squaredThreeSphere`: it is not of class `C¹`.
-/

open AlgebraicTopology AbstractSimplicialComplex DefectTQFT
open scoped Manifold

namespace Published3.LoopedSphere

variable {M : Type} [TopologicalSpace M] (T : TriangulationB M)

/-- The tail sums are deformed to their squares. -/
noncomputable def squareHomotopy : C(unitInterval × M, M) where
  toFun p := T.toHomeomorph ⟨reweight (fun r => (1 - p.1) * r + p.1 * r ^ 2)
    (T.toHomeomorph.symm p.2).1, reweight_mem_union T (by simp) (by simp) (fun a ha b hb hab =>
      add_le_add (mul_le_mul_of_nonneg_left hab (sub_nonneg.2 p.1.2.2))
        (mul_le_mul_of_nonneg_left (monotoneOn_sq ha hb hab) p.1.2.1)) (T.toHomeomorph.symm p.2).2⟩
  continuous_toFun := by
    refine T.toHomeomorph.continuous.comp (Continuous.subtype_mk (continuous_pi fun i => ?_) _)
    unfold reweight tailSum
    have h := continuous_subtype_val.comp (T.toHomeomorph.symm.continuous.comp
      (continuous_snd (X := unitInterval) (Y := M)))
    have h' (i) := (continuous_apply i).comp h
    simp only [Function.comp_def] at h'
    fun_prop

theorem squareHomotopy_zero : homotopySlice (squareHomotopy T) 0 = ContinuousMap.id M := by
  ext m
  obtain ⟨y, rfl⟩ := T.toHomeomorph.surjective m
  refine congrArg T.toHomeomorph (Subtype.ext (funext fun i => ?_))
  simp [reweight, tailSum_eq_add]

theorem squareHomotopy_one (y) :
    homotopySlice (squareHomotopy T) 1 (T.toHomeomorph y) = (squared T).toHomeomorph y := by
  refine congrArg T.toHomeomorph (Subtype.ext ?_)
  simp [squareMap]

/-- The deformation carries the simplices to those of the deformed triangulation. -/
theorem push_signedChain {n : ℕ} (ε : T.Simplex n → ℤˣ) :
    singularChainPush n (homotopySlice (squareHomotopy T) 1) (T.signedChain ε) =
      (squared T).signedChain (d := n) ε := by
  refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun s _ => ?_)
  rw [singularChainPush_single, singularSimplexMap_eq_ofMap]
  exact congrArg (fun σ => Finsupp.single (SingularSimplex.ofMap σ) _)
    (ContinuousMap.ext fun t => squareHomotopy_one T _)

/-- On a closed oriented manifold the signs of a triangulation remain those of a fundamental cycle.
-/
theorem isFundamentalCycle_squared {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    [IsManifold I 1 M] (hI : I.boundary M = ∅) {o : Manifold.Orientation I M} {n : ℕ}
    {ε : T.Simplex n → ℤˣ} (h : Manifold.IsFundamentalCycle o (T.signedChain ε)) :
    Manifold.IsFundamentalCycle o ((squared T).signedChain (d := n) ε) := by
  obtain ⟨r, hr, -, hr'⟩ :=
    exists_singularChainBoundary_prismOperator (squareHomotopy T) n (T.signedChain ε)
  have h0 := hr' ∅ ∅ (by simp) (hI ▸ h.2.1)
  rw [eq_zero_of_mem_singularChainsIn_of_disjoint disjoint_bot_left h0 h0, sub_zero,
    push_signedChain, squareHomotopy_zero] at hr
  have h1 := h.add_singularChainBoundary _ hr.symm
  rwa [show singularChainPush n (ContinuousMap.id M) (T.signedChain ε) = T.signedChain ε from
    Finsupp.mapDomain_id, add_sub_cancel] at h1

/-- The deformed 3-sphere, between the empty triangulations. -/
noncomputable def squaredThreeSphere {X : Type*} [TopologicalSpace X] (x : X) :
    CobordismTriangulation (SphereCobordism.xCobordism x) SphereCobordism.emptyTriangulation
      SphereCobordism.emptyTriangulation where
  T := squared SphereCobordism.triangulation
  sign := SphereCobordism.sign
  isFundamentalCycle := isFundamentalCycle_squared _
    (ModelWithCorners.Boundaryless.boundary_eq_empty (I := 𝓡∂ 3) (M := SphereCobordism.Sphere))
    (SphereCobordism.isFundamentalCycle x)
  ι₀ := Fin.elim0
  ι₁ := Fin.elim0
  isSubtriangulation₀ := ⟨fun a => a.elim0, fun a => a.elim0,
    fun s hs => absurd hs (Set.notMem_empty s),
    fun y => isEmptyElim (SphereCobordism.emptyTriangulation.toHomeomorph y)⟩
  isSubtriangulation₁ := ⟨fun a => a.elim0, fun a => a.elim0,
    fun s hs => absurd hs (Set.notMem_empty s),
    fun y => isEmptyElim (SphereCobordism.emptyTriangulation.toHomeomorph y)⟩

/-- It is not of class `C¹`. -/
theorem not_isOfClass_squaredThreeSphere {X : Type*} [TopologicalSpace X] (x : X) :
    ¬ (squaredThreeSphere x).T.IsOfClass (𝓡∂ 3) 1 :=
  not_isOfClass_squared SphereCobordism.isOfClass_triangulation
    ⟨{(0 : Fin 5), (1 : Fin 5)}, ⟨Finset.insert_nonempty _ _, fun e => absurd
      ((Finset.card_fin 5).symm.trans_le (e ▸ Finset.card_le_two)) (by decide)⟩, rfl⟩

end Published3.LoopedSphere
