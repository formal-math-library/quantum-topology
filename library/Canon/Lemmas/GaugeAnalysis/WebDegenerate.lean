/-
A flat connection at the vertex of a web which is irreducible and degenerate.
-/
import Canon.InstantonFloer.Webs.FloerComplex
import Canon.Lemmas.GaugeAnalysis.WebFloer.HessianValues
import Canon.Lemmas.InstantonFloer.Webs.VertexModel
import Canon.Lemmas.GaugeAnalysis.BifoldSigns
import Canon.Lemmas.Supplements.InstantonWeb.GoodOver

/-!
# A degenerate flat connection at a vertex of a web

Let a bundle on the vertex model be given in whose frames the Klein four-group acts on the fibre by
its three half turns.  For its product connection no section but zero is parallel, so it is
irreducible.  The constant
1-form `J dx₀`, with `J` the generator of the rotations about the first axis, is invariant under
the group and is killed by the extended Hessian.  So the connection is a degenerate critical point
of the unperturbed functional, and the empty perturbation is good up to no index.

## Main definitions

* `GaugeAnalysis.vertexMetric`: the Euclidean metric of the vertex model.
* `GaugeAnalysis.vertexMarked`: its product connection, marked by the empty data.
* `GaugeAnalysis.vertexKernel`: the pair `(0, J dx₀)`.

## Main results

* `GaugeAnalysis.not_isGoodUpTo_of_degenerate`: a degenerate critical point forbids goodness.
* `GaugeAnalysis.eq_zero_of_extendedHessian_section`: at the product connection of the vertex the
  extended Hessian is injective on sections.
* `GaugeAnalysis.not_isNondegenerate_vertex`: the product connection of the vertex is degenerate.
* `GaugeAnalysis.not_isGoodUpTo_vertex`: the empty perturbation of the vertex is good up to no index.
-/

open scoped Manifold ContDiff Matrix Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.VertexModel

noncomputable section

namespace GaugeAnalysis

/-- A perturbation with a degenerate critical point is good up to no index. -/
theorem not_isGoodUpTo_of_degenerate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas 3 I M S} {g : BifoldMetric A}
    {π : Perturbation A U w} (c : MarkedConnection A U w)
    (hc : c.form ∈ criticalForms g π c.spin) (h : ¬ IsNondegenerate g π c.spin c.form) (k : ℤ) :
    ¬ IsGoodUpTo g π k :=
  fun hk => h (Supplements.isGoodOver hk c hc).1

/-- The free points of the vertex model are dense: near any point some coordinates are all non
zero. -/
theorem dense_isFree_vertex :
    Dense {r : Coord 3 | IsFree (Finset.univ : Finset (Fin 3)) r} := by
  refine dense_iff_inter_open.2 fun V hV ⟨v, hv⟩ => ?_
  have hc : Continuous fun t : ℝ => v + t • pt 1 1 1 :=
    continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hV.preimage hc) 0 (by simpa using hv)
  obtain ⟨t, ht, hn⟩ := (Set.Ioo_infinite hε).exists_notMem_finset
    (Finset.univ.image fun k : Fin 3 => -v k)
  refine ⟨v + t • pt 1 1 1, hball ?_, (isFree_iff _).2 ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht.1]
    exact ht.2
  · have h : ∀ k, v k + t ≠ 0 := fun k e =>
      hn (Finset.mem_image.2 ⟨k, Finset.mem_univ k, by linarith⟩)
    simp [h 0, h 1, h 2]

/-- A change of charts of the vertex model is near each free point one of the sign changes, with
a diagonal matrix of signs as Jacobian. -/
theorem exists_jacobian_vertex_lift {U : Set (Coord 3)} {ψ : Coord 3 → Coord 3}
    (hl : vertexAtlas.IsLift () () U ψ) {r : Coord 3} (hr : r ∈ U)
    (hf : IsFree (Finset.univ : Finset (Fin 3)) r) :
    ∃ s ∈ signGroup (Finset.univ : Finset (Fin 3)),
      ψ r = signAct s r ∧ jacobian ψ r = Matrix.diagonal (fun k => ((s k : ℤ) : ℝ)) := by
  have hψ : ContinuousAt ψ r := hl.2.2.2.1.continuousOn.continuousAt (hl.1.mem_nhds hr)
  have hlin : ∀ t : Fin 3 → ℤˣ, Continuous (signAct t) := fun t =>
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun k => continuous_const.mul (PiLp.continuous_apply 2 _ k))
  obtain ⟨s, hs, e⟩ := (invariants_eq_iff r (ψ r)).1 (hl.2.2.2.2 r hr).symm
  have hne : ∀ t, ∀ᶠ q in 𝓝 r,
      t ∈ signGroup (Finset.univ : Finset (Fin 3)) → ψ q = signAct t q → t = s := fun t => by
    by_cases ht : t ∈ signGroup (Finset.univ : Finset (Fin 3)) ∧ ψ r ≠ signAct t r
    · filter_upwards [(hψ.sub (hlin t).continuousAt).eventually_ne (sub_ne_zero.2 ht.2)]
        with q hq _ h
      exact absurd (sub_eq_zero.2 h) hq
    · exact Eventually.of_forall fun q htm _ =>
        eq_of_signAct_eq hs htm hf ((not_not.1 fun h => ht ⟨htm, h⟩).symm.trans e)
  have heq : ψ =ᶠ[𝓝 r] signAct s := by
    filter_upwards [eventually_all.2 hne, hl.1.mem_nhds hr] with q hq hqU
    obtain ⟨t, ht, et⟩ := (invariants_eq_iff q (ψ q)).1 (hl.2.2.2.2 q hqU).symm
    rwa [← hq t ht et]
  refine ⟨s, hs, e, ?_⟩
  ext a b
  have hd : HasFDerivAt (signAct s) (fderiv ℝ (signAct s) r) r :=
    (differentiableAt_euclidean.2 fun k =>
      ((EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt).const_mul _).hasFDerivAt
  have h := DFunLike.congr_fun (((EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.comp r hd).unique
    ((EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.const_mul ((s a : ℤ) : ℝ)))
    (EuclideanSpace.single b 1)
  simp at h
  rw [jacobian, Matrix.of_apply, heq.fderiv_eq, h, Matrix.diagonal_apply]

/-- The Euclidean metric of the vertex model: sign changes are isometries. -/
def vertexMetric : BifoldMetric vertexAtlas where
  gram _ _ := 1
  contDiffOn_gram _ _ _ := contDiffOn_const
  posDef_gram _ _ _ := Matrix.PosDef.one
  gram_lift i j U ψ hl r hr := by
    obtain ⟨hU, -, -, hψ, -⟩ := id hl
    have hj : ∀ a b, ContinuousOn (fun q => jacobian ψ q a b) U := fun a b =>
      (PiLp.continuous_apply 2 _ a).comp_continuousOn
        ((hψ.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const)
    have hsum : ∀ q ∈ U ∩ {r : Coord 3 | IsFree (Finset.univ : Finset (Fin 3)) r},
        (jacobian ψ q)ᵀ * 1 * jacobian ψ q = 1 := by
      rintro q ⟨hq, hqf⟩
      obtain ⟨s, -, -, e⟩ := exists_jacobian_vertex_lift hl hq hqf
      rw [e, Matrix.diagonal_transpose, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
        ← Matrix.diagonal_one]
      congr 1
      funext k
      rcases Int.units_eq_one_or (s k) with h | h <;> simp [h]
    change (jacobian ψ r)ᵀ * 1 * jacobian ψ r = 1
    ext a b
    have hcont : ContinuousOn
        (fun q => ((jacobian ψ q)ᵀ * (1 : Matrix (Fin 3) (Fin 3) ℝ) * jacobian ψ q) a b) U := by
      simp only [Matrix.mul_one, Matrix.mul_apply, Matrix.transpose_apply]
      exact continuousOn_finsetSum _ fun c _ => (hj c a).mul (hj c b)
    exact Set.EqOn.of_subset_closure (fun q hq => by rw [hsum q hq]) hcont continuousOn_const
      inter_subset_left (hU.inter_closure.trans' (by rw [dense_isFree_vertex.closure_eq]; simp)) hr

/-- The lift over the empty set of a bundle at the vertex. -/
def vertexLift (P : BifoldBundle vertexAtlas) :
    SpinLift P ((∅ : Set (Coord 3)) \ (tripod ∪ ∅)) where
  pieces := ∅
  isOpen_piece p hp := absurd hp (notMem_empty p)
  exists_piece m hm := absurd hm.1 (notMem_empty m)
  lift _ _ _ _ := 1
  liftsRotation p hp := absurd hp (notMem_empty p)
  lift_comp p hp := absurd hp (notMem_empty p)
  continuousOn_lift p hp := absurd hp (notMem_empty p)

/-- The product connection of a bundle at the vertex, marked by the empty data. -/
def vertexMarked (P : BifoldBundle vertexAtlas) (hP : P.IsConnection fun _ _ _ => 0) :
    MarkedConnection vertexAtlas (∅ : Set (Coord 3)) ∅ where
  bundle := P
  form _ _ _ := 0
  isConnection := hP
  spin := vertexLift P
  isMarking := ⟨rfl, fun m hm => absurd hm.1.1 (notMem_empty m)⟩

variable {P : BifoldBundle vertexAtlas} (hP : P.IsConnection fun _ _ _ => 0)
  (hT : ∀ r, IsFree (Finset.univ : Finset (Fin 3)) r →
    ∀ s ∈ signGroup (Finset.univ : Finset (Fin 3)), P.transition () () r (signAct s r) =
      ofMatrix (Matrix.diagonal fun k => ((s k : ℤ) : ℝ)))

include hP in
/-- Without perturbation the product connection at the vertex is critical, as it is flat. -/
theorem vertexMarked_mem_criticalSet :
    (vertexMarked P hP).form ∈
      criticalForms vertexMetric ([] : Perturbation vertexAtlas ∅ ∅) (vertexMarked P hP).spin := by
  refine ⟨hP, fun i x _ => funext fun μ => ?_⟩
  show (starTwo vertexMetric (curvature (vertexMarked P hP).form) + Perturbation.gradient _
    vertexMetric (vertexMarked P hP).spin (vertexMarked P hP).form) i x μ = 0
  rw [gradient_nil_eq, add_zero]
  simp [starTwo, curvature, pderiv, vertexMarked]

include hT in
/-- A section parallel for the product connection at the vertex vanishes: a skew endomorphism
that commutes with the three half turns is zero.  The connection is irreducible. -/
theorem eq_zero_of_parallel_vertex {γ : FrameZeroForm vertexAtlas}
    (hγ : P.IsZeroForm γ)
    (hpar : ∀ i x μ, covDeriv (A := vertexAtlas) (fun _ _ _ => 0) γ i x μ = 0) : γ = 0 := by
  obtain ⟨hd, -, hskew, hcov⟩ := hγ
  have hdiff : Differentiable ℝ (γ ()) := fun x =>
    ((hd ()).differentiableOn (by simp)).differentiableAt (isOpen_univ.mem_nhds (mem_univ x))
  have hder : ∀ x, fderiv ℝ (γ ()) x = 0 := fun x => by
    refine ContinuousLinearMap.coe_injective
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun μ => ?_)
    have h := hpar () x μ
    simp [covDeriv, pderiv] at h
    simpa using h
  funext i x
  have hconst : γ () x = γ () (pt 1 1 1) := is_const_of_fderiv_eq_zero hdiff hder x (pt 1 1 1)
  show γ () x = 0
  rw [hconst]
  set c := γ () (pt 1 1 1) with hc
  have hfree : IsFree (Finset.univ : Finset (Fin 3)) (pt 1 1 1) := (isFree_iff _).2 (by simp)
  have hcomm : ∀ k, c * ofMatrix (Matrix.diagonal fun l => ((halfTurnAt k l : ℤ) : ℝ)) =
      ofMatrix (Matrix.diagonal fun l => ((halfTurnAt k l : ℤ) : ℝ)) * c := fun k => by
    have hl : vertexAtlas.IsLift () () univ (signAct (halfTurnAt k)) :=
      ⟨isOpen_univ, subset_rfl, fun _ _ => mem_univ _,
        contDiffOn_euclidean.2 fun l => contDiffOn_const.mul (contDiff_coord l).contDiffOn,
        fun r _ => ((invariants_eq_iff r _).2 ⟨_, halfTurnAt_mem k, rfl⟩).symm⟩
    have h := hcov () () univ _ hl (pt 1 1 1) (mem_univ _) hfree
    rw [hT _ hfree _ (halfTurnAt_mem k), is_const_of_fderiv_eq_zero hdiff hder _ (pt 1 1 1)] at h
    exact h
  have hentry : ∀ a b : Fin 3, c (EuclideanSpace.single b 1) a = 0 := fun a b => by
    by_cases hab : a = b
    · subst hab
      have h1 : star c = -c := hskew () (pt 1 1 1)
      have h2 := ContinuousLinearMap.adjoint_inner_left c (EuclideanSpace.single a (1 : ℝ))
        (EuclideanSpace.single a (1 : ℝ))
      rw [← ContinuousLinearMap.star_eq_adjoint, h1] at h2
      simp [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] at h2
      linarith
    · have h := congrArg (fun T : End3 => T (EuclideanSpace.single b 1) a) (hcomm a)
      have hD : ofMatrix (Matrix.diagonal fun l => ((halfTurnAt a l : ℤ) : ℝ))
          (EuclideanSpace.single b (1 : ℝ)) =
          -EuclideanSpace.single b (1 : ℝ) := by
        refine coord_ext fun l => ?_
        by_cases hl : l = b
        · subst hl
          simp [ofMatrix_apply, Matrix.diagonal_apply, halfTurnAt, Ne.symm hab]
        · simp [ofMatrix_apply, Matrix.diagonal_apply, hl]
      simp only [mul_apply_eq_comp, hD, map_neg] at h
      simp [ofMatrix_apply, Matrix.diagonal_apply, halfTurnAt] at h
      linarith
  refine ContinuousLinearMap.coe_injective
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun b => coord_ext fun a => ?_)
  simpa using hentry a b

include hT in
/-- On sections alone the extended Hessian at the product connection of the vertex is injective. -/
theorem eq_zero_of_extendedHessian_section {γ : FrameZeroForm vertexAtlas}
    (hγ : P.IsZeroForm γ)
    (h : ∀ i x, (extendedHessian vertexMetric ([] : Perturbation vertexAtlas ∅ ∅) (vertexLift P)
      (fun _ _ _ => 0) (γ, 0)).2 i x = 0) : γ = 0 := by
  refine eq_zero_of_parallel_vertex hT hγ fun i x μ => ?_
  have h1 := congrFun (h i x) μ
  have hd : ∀ j y ν, Perturbation.gradientDeriv ([] : Perturbation vertexAtlas ∅ ∅) vertexMetric
      (vertexLift P) (fun _ _ _ => 0) (fun _ _ _ => 0) j y ν = 0 := fun j y ν => by
    simp [Perturbation.gradientDeriv, gradient_nil_eq]
  have h2 : starTwo vertexMetric
        (covCurl (A := vertexAtlas) (fun _ _ _ => 0) (fun _ _ _ => 0)) i x μ = 0 := by
    simp [starTwo, covCurl, pderiv]
  change _ + Perturbation.gradientDeriv _ vertexMetric (vertexLift P) _ (fun _ _ _ => 0) i x μ -
    covDeriv (A := vertexAtlas) (fun _ _ _ => 0) γ i x μ = 0 at h1
  rw [hd] at h1
  change starTwo vertexMetric (covCurl (A := vertexAtlas) (fun _ _ _ => 0) (fun _ _ _ => 0)) i x μ
    + 0 - _ = 0 at h1
  rwa [h2, zero_add, zero_sub, neg_eq_zero] at h1

/-- The pair of the zero section and the constant 1-form `J dx₀`. -/
def vertexKernel : FramePair vertexAtlas :=
  (0, fun _ _ μ => if μ = 0 then generator else 0)

/-- The half turns carry `J` to its multiples by their sign on the first axis. -/
theorem smul_generator_mul_diagonal {s : Fin 3 → ℤˣ}
    (hs : s ∈ signGroup (Finset.univ : Finset (Fin 3))) :
    (((s 0 : ℤ) : ℝ) • generator) * ofMatrix (Matrix.diagonal fun k => ((s k : ℤ) : ℝ)) =
      ofMatrix (Matrix.diagonal fun k => ((s k : ℤ) : ℝ)) * generator := by
  refine ContinuousLinearMap.ext fun v => coord_ext fun a => ?_
  rcases mem_signGroup_cases hs with rfl | ⟨k, rfl⟩
  · simp [ofMatrix]
  · fin_cases k <;> fin_cases a <;>
      simp [mul_apply_eq_comp, generator, ofMatrix_apply, Fin.sum_univ_three,
        Matrix.diagonal_apply, halfTurnAt]

include hT in
/-- The form `J dx₀` is a 1-form of the bundle at the vertex. -/
theorem isOneForm_vertexKernel : P.IsOneForm vertexKernel.2 := by
  refine ⟨fun _ _ => contDiffOn_const, fun _ x hx => absurd (mem_univ x) hx, fun _ _ μ => ?_, ?_⟩
  · by_cases h : μ = 0
    · simp [vertexKernel, h, star_generator]
    · simp [vertexKernel, h, star_zero_end]
  · intro i j U ψ hl r hr hf μ
    obtain ⟨s, hs, he, hJ⟩ := exists_jacobian_vertex_lift hl hr hf
    change (∑ ν, jacobian ψ r ν μ • vertexKernel.2 () (ψ r) ν) * P.transition () () r (ψ r) =
      P.transition () () r (ψ r) * vertexKernel.2 () r μ
    rw [hJ, he, hT r hf s hs]
    by_cases h : μ = 0
    · subst h
      simpa [vertexKernel, Fin.sum_univ_three, Matrix.diagonal_apply, zero_smul_end,
        smul_zero_end] using smul_generator_mul_diagonal hs
    · simp [vertexKernel, h, Ne.symm h, Matrix.diagonal_apply, smul_zero_end, zero_smul_end]

/-- The generator of the rotations is not zero. -/
theorem generator_ne_zero : generator ≠ 0 := fun h => by
  have := congrArg (fun a : End3 => a (EuclideanSpace.single 1 1) 2) h
  simp [generator, ofMatrix_apply] at this

/-- The pair `(0, J dx₀)` is not zero. -/
theorem vertexKernel_ne_zero : vertexKernel ≠ 0 := fun h => by
  have e : vertexKernel.2 () (0 : Coord 3) 0 = (0 : End3) := by rw [h]; rfl
  exact generator_ne_zero (by simpa [vertexKernel] using e)

/-- The pair `(0, J dx₀)` lies in the kernel of the extended Hessian at the product connection. -/
theorem extendedHessian_vertexKernel (i : vertexAtlas.Index) (x : Coord 3) :
    (extendedHessian vertexMetric ([] : Perturbation vertexAtlas ∅ ∅) (vertexLift P)
      (fun _ _ _ => 0) vertexKernel).1 i x = 0 ∧
    (extendedHessian vertexMetric ([] : Perturbation vertexAtlas ∅ ∅) (vertexLift P)
      (fun _ _ _ => 0) vertexKernel).2 i x = 0 := by
  have hg : ∀ y, vertexMetric.gram i y = 1 := fun _ => rfl
  refine ⟨?_, funext fun μ => ?_⟩
  · rw [extendedHessian_fst_of_const (vertexLift P) hg (b := 0) (fun _ => rfl) (fun _ => rfl) x]
    simp
  · rw [extendedHessian_snd_of_const (vertexLift P) hg (b := 0) (c := 0) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) x μ]
    simp

include hP hT in
/-- The product connection at the vertex is degenerate: it has `J dx₀` in the kernel of its
extended Hessian, although no section lies there. -/
theorem not_isNondegenerate_vertex :
    ¬ IsNondegenerate vertexMetric ([] : Perturbation vertexAtlas ∅ ∅) (vertexMarked P hP).spin
      (vertexMarked P hP).form := fun h =>
  vertexKernel_ne_zero <| h vertexKernel
    ⟨fun _ => contDiffOn_const, fun _ _ _ => rfl, fun _ _ => star_zero_end.trans neg_zero.symm,
      fun _ _ _ _ _ _ _ _ => by simp [vertexKernel]⟩
    (isOneForm_vertexKernel hT) fun i x _ => extendedHessian_vertexKernel i x

include hP hT in
/-- At the vertex the empty perturbation is good up to no index. -/
theorem not_isGoodUpTo_vertex (k : ℤ) :
    ¬ IsGoodUpTo vertexMetric ([] : Perturbation vertexAtlas ∅ ∅) k :=
  not_isGoodUpTo_of_degenerate (vertexMarked P hP) (vertexMarked_mem_criticalSet hP)
    (not_isNondegenerate_vertex hP hT) k

end GaugeAnalysis
