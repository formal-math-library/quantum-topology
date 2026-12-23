/-
The integral over the fibre of a collapse when the propagator changes by a smooth form.
-/
import Canon.Lemmas.StatementNotions.BVBFV.LabelledJoinings
import Canon.Lemmas.StatementNotions.BVBFV.SmoothEdges

/-!
# Smooth changes of the propagator in the integral of a collapse

When the points of a graph collapse at an interior point, a smooth form tends to its value there.
Its square is zero, save in dimension one, so a smooth form added to the propagator adds to the
integral over the fibre the integrals with one edge struck out.  The coefficients of the interaction
may be forms of any degree.

## Main results

* `FurtherTheorems.BVBFVGluing.hiddenFaceIntegral_eq_markedFace`: the integral by the limit forms.
* `FurtherTheorems.BVBFVGluing.exists_markedFace_add_smooth`: **the change of the integral.**
-/

open Set Filter Function MeasureTheory Module
open scoped Manifold ContDiff Topology
open BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.Union StatementNotions.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

section Algebra

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ}

/-- A factor moved to the front. -/
theorem wedgeValue_front (δ : HomForm V) (post : List (HomForm V)) :
    ∀ (pre : List (HomForm V)) {N : ℕ} (w : Fin N → V),
      wedgeValue (pre ++ δ :: post) w =
        (-1) ^ (δ.1 * degreeSum pre) * wedgeValue (δ :: (pre ++ post)) w
  | [], _, _ => by simp [degreeSum]
  | a :: pre, N, w => by
    refine (wedgeValue_cons_congr (c := (-1) ^ (δ.1 * degreeSum pre)) a ?_
      (fun M y => wedgeValue_front δ post pre y) w).trans ?_
    · simp only [degreeSum_append, degreeSum]
      omega
    rw [wedgeValue_swap, ← mul_assoc, ← pow_add]
    congr 2
    simp only [degreeSum]
    ring

/-- A product with two equal factors whose product is zero vanishes. -/
theorem wedgeValue_front_front_eq_zero {δ : HomForm V}
    (hδ : ∀ (N : ℕ) (w : Fin N → V), wedgeValue [δ, δ] w = 0) (l : List (HomForm V))
    {N : ℕ} (w : Fin N → V) : wedgeValue (δ :: δ :: l) w = 0 := by
  have h' : ∀ (L : List (HomForm V)) {N : ℕ} (w : Fin N → V), wedgeValue (L ++ [δ, δ]) w = 0 := by
    intro L
    induction L with
    | nil => exact fun w => hδ _ w
    | cons a L ih =>
      intro N w
      exact (wedgeValue_cons_congr (c := 0) (l' := L ++ [δ, δ]) a rfl
        (fun M y => (ih y).trans (zero_mul _).symm) w).trans (zero_mul _)
  have h1 := wedgeValue_front δ [δ] l w
  have h2 := wedgeValue_cons_congr (c := (-1) ^ (δ.1 * degreeSum l)) δ (l := l ++ [δ])
    (l' := δ :: l) (by simp only [degreeSum_append, degreeSum]; omega)
    (fun M y => by
      have := wedgeValue_front δ [] l y
      rwa [List.append_nil] at this) w
  rw [h' l w, h2, ← mul_assoc, ← pow_add] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_left (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))

/-- The square of a form of odd degree is zero. -/
theorem wedgeValue_self_of_odd (hm : Odd m) (δ : V [⋀^Fin m]→L[ℝ] ℝ) {N : ℕ} (w : Fin N → V) :
    wedgeValue [⟨m, δ⟩, ⟨m, δ⟩] w = 0 := by
  have h := wedgeValue_swap (⟨m, δ⟩ : HomForm V) ⟨m, δ⟩ [] w
  rw [show (-1 : ℝ) ^ (m * m) = -1 from (hm.mul hm).neg_one_pow] at h
  linarith

/-- **A form of square zero added to each factor** adds the products with one factor struck out
and the form in front. -/
theorem wedgeValue_map_add {J : Type*} (F : J → V [⋀^Fin m]→L[ℝ] ℝ)
    {δ : V [⋀^Fin m]→L[ℝ] ℝ}
    (hδ : ∀ (N : ℕ) (w : Fin N → V), wedgeValue [⟨m, δ⟩, ⟨m, δ⟩] w = 0) {N : ℕ} {w : Fin N → V} :
    ∀ (es : List J) (pre : List (HomForm V)),
      wedgeValue (pre ++ es.map fun e => ⟨m, F e + δ⟩) w =
        wedgeValue (pre ++ es.map fun e => ⟨m, F e⟩) w +
          ∑ k : Fin es.length, (-1) ^ (m * (degreeSum pre + k)) *
            wedgeValue (⟨m, δ⟩ :: (pre ++ (es.eraseIdx k).map fun e => ⟨m, F e⟩)) w
  | [], pre => by simp
  | e :: es, pre => by
    have h1 := wedgeValue_map_add F hδ (w := w) es (pre ++ [⟨m, F e⟩])
    have h2 := wedgeValue_map_add F hδ (w := w) es (⟨m, δ⟩ :: pre)
    simp only [List.append_assoc, List.cons_append, List.nil_append,
      wedgeValue_front_front_eq_zero hδ, mul_zero, Finset.sum_const_zero, add_zero] at h1 h2
    rw [List.map_cons, wedgeValue_add, h1, wedgeValue_front ⟨m, δ⟩, h2]
    refine Eq.trans ?_ (congrArg (_ + ·) (Fin.sum_univ_succ _).symm)
    simp only [Fin.val_zero, List.eraseIdx_cons_zero, Fin.val_succ, List.eraseIdx_cons_succ,
      List.map_cons, degreeSum_append, degreeSum, add_zero]
    rw [add_assoc, add_comm (∑ _, _)]
    refine congrArg (_ + ·) (congrArg (_ + ·) (Finset.sum_congr rfl fun k _ => ?_))
    congr 1
    rw [show m * (degreeSum pre + m + ↑k) = m * (degreeSum pre + (↑k + 1)) + m * (m - 1) by
      rcases m with _ | m
      · simp
      · simp only [Nat.add_sub_cancel]; ring, pow_add, (Nat.even_mul_pred_self m).neg_one_pow,
      mul_one]

end Algebra

variable {n j q : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N} {x : P.M}
  {α : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ}

/-- The limit product of coefficients and edges is integrable, on all base vectors. -/
theorem integrableOn_markedValue_of_limit (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta) (hα : IsClusterEdgeLimit G.eta x α)
    (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) (τ : Fin (j + 2) → V.Monomial)
    {es : List (Fin (j + 2) × Fin (j + 2))} (hes : ∀ e ∈ es, e.1 ≠ e.2) (ε : ℝ)
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    IntegrableOn (markedValue α α (coeffList V τ x) (es.map (Prod.mk false)) v ε)
      (interiorDomain ε) := by
  obtain ⟨d, a, ha⟩ := exists_baseCoefficient j [] v
  have h : markedValue α α (coeffList V τ x) (es.map (Prod.mk false)) v ε = fun u =>
      ∑ i, a i * markedValue α α (coeffList V τ x) (es.map (Prod.mk false))
        (fun b => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (i b)) ε u :=
    funext fun u => ha _
  rw [h]
  refine integrable_finsetSum _ fun i _ => Integrable.const_mul ?_ _
  refine integrableOn_markedValue hincl heta heta hα hα hx (fun e he => ?_) ε i
  obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
  exact hes e' he'

/-- **A smooth form added to the propagator** adds to the integral over the fibre of a collapse
those with one edge struck out. -/
theorem exists_markedFace_add_smooth (hn : n ≠ 0) (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta) (hα : IsClusterEdgeLimit G.eta x α)
    (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) {μ : P.PairForm n}
    (hμ : Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) μ)
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    ∃ (α' : EuclideanSpace ℝ (Fin (n + 1)) →
        (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ)
      (d : ℕ) (a : (Fin d → Fin (n + 1)) → ℝ), IsClusterEdgeLimit (G.eta + μ) x α' ∧
      ∀ (τ : Fin (j + 2) → V.Monomial) (es : List (Fin (j + 2) × Fin (j + 2))),
        (∀ e ∈ es, e.1 ≠ e.2) →
        markedFace α' α' (coeffList V τ x) (es.map (Prod.mk false)) v =
          markedFace α α (coeffList V τ x) (es.map (Prod.mk false)) v +
            ∑ i, a i * ∑ k : Fin es.length, (-1) ^ (n * (degreeSum (coeffList V τ x) + k)) *
              markedFace α α (coeffList V τ x) ((es.eraseIdx k).map (Prod.mk false))
                (fun b => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (i b)) := by
  obtain ⟨δ, hδ⟩ := exists_isClusterEdgeLimit_of_smooth hμ hx
  obtain ⟨d, a, ha⟩ := exists_baseCoefficient j [⟨n, δ⟩] v
  refine ⟨_, d, a, isClusterEdgeLimit_add hα hδ, fun τ es hes => ?_⟩
  set β : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ :=
      fun _ => δ.compContinuousLinearMap (ContinuousLinearMap.fst ℝ _ _)
  have hsq : ∀ (N : ℕ) (w : Fin N → InteriorSpace n j),
      wedgeValue [⟨n, baseForm δ⟩, ⟨n, baseForm δ⟩] w = 0 := fun N w => by
    rcases Nat.even_or_odd n with h | h
    · refine wedgeValue_baseForm_baseForm ?_ δ w
      obtain ⟨k, hk⟩ := h
      omega
    · exact wedgeValue_self_of_odd h _ w
  set A := coeffList V τ x
  have hdeg : degreeSum (A.map (·.comp
      (ContinuousLinearMap.fst ℝ _ (ConfigurationVector n j 1)))) = degreeSum A := by
    induction A with
    | nil => rfl
    | cons f A ih => simp only [List.map_cons, degreeSum, ih]; rfl
  have hval : ∀ (ε : ℝ) (u : ConfigurationVector n j 1),
      markedValue (α + β) (α + β) A (es.map (Prod.mk false)) v ε u =
        markedValue α α A (es.map (Prod.mk false)) v ε u +
          ∑ i, a i * ∑ k : Fin es.length, (-1) ^ (n * (degreeSum A + k)) *
            markedValue α α A ((es.eraseIdx k).map (Prod.mk false))
              (fun b => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (i b)) ε u := by
    intro ε u
    simp only [markedValue, List.map_map]
    refine (wedgeValue_map_add (edgeTerm α ε u) hsq es _).trans (congrArg (_ + ·) ?_)
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hdeg]
    refine (congrArg (_ * ·) (ha _)).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  have hint : ∀ ε : ℝ, ∫ u in interiorDomain ε,
      markedValue (α + β) (α + β) A (es.map (Prod.mk false)) v ε u =
        (∫ u in interiorDomain ε, markedValue α α A (es.map (Prod.mk false)) v ε u) +
          ∑ i, a i * ∑ k : Fin es.length, (-1) ^ (n * (degreeSum A + k)) *
            ∫ u in interiorDomain ε, markedValue α α A ((es.eraseIdx k).map (Prod.mk false))
              (fun b => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (i b)) ε u := fun ε => by
    have hk : ∀ (k : Fin es.length) (i : Fin d → Fin (n + 1)), IntegrableOn
        (markedValue α α A ((es.eraseIdx k).map (Prod.mk false))
          (fun b => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (i b)) ε)
          (interiorDomain ε) :=
      fun k i => integrableOn_markedValue_of_limit hincl heta hα hx τ
        (fun e he => hes e (List.mem_of_mem_eraseIdx he)) ε _
    simp only [hval]
    rw [integral_add (integrableOn_markedValue_of_limit hincl heta hα hx τ hes ε v)
        (integrable_finsetSum _ fun i _ =>
          (integrable_finsetSum _ fun k _ => (hk k i).const_mul _).const_mul _),
      integral_finsetSum _ fun i _ =>
        (integrable_finsetSum _ fun k _ => (hk k i).const_mul _).const_mul _]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [integral_const_mul, integral_finsetSum _ fun k _ => (hk k i).const_mul _]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => integral_const_mul _ _)
  simp only [markedFace, hint, Finset.sum_sub_distrib, mul_sub]
  ring

/-- **The integral over the fibre of a collapse** is that of the coefficients and limit forms. -/
theorem hiddenFaceIntegral_eq_markedFace {τ : Fin (j + 2) → V.Monomial}
    (hα : IsClusterEdgeLimit G.eta x α)
    (hx : (𝓡∂ (n + 1)).IsInteriorPoint x)
    {Q : BulkInsertion V G τ → Option (BulkInsertion V G τ)} (hQ : IsJoining V G τ [] Q)
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    hiddenFaceIntegral V G τ Q x v =
      markedFace α α (coeffList V τ x) ((joinEdges τ Q).map (Prod.mk false)) v := by
  have hmeas : ∀ ε : ℝ, MeasurableSet (interiorDomain (n := n) (j := j) ε) := fun ε =>
    (isOpen_interiorSliceDomain ε).measurableSet
  have hlimit : ∀ ε : ℝ,
      EqOn (fun u => limUnder (𝓝[>] 0) fun t => hiddenFaceIntegrand V G τ Q x ε v t u)
        (fun u => markedValue α α (coeffList V τ x) ((joinEdges τ Q).map (Prod.mk false)) v ε u)
        (interiorDomain ε) := fun ε u hu => by
    refine Tendsto.limUnder_eq ?_
    have h := tendsto_wedgeValue_map (l := 𝓝[>] (0 : ℝ))
      (clusterItems ((joinEdges τ Q).map (Prod.mk false)))
      (f := fun t a => ((clusterItemFactor G.eta τ a).hom G (interiorPoints x ε t (0, u))
        fun b => b.elim0).comp (interiorPointsDeriv x ε t u))
      (H := clusterItemForm α α τ x ε u) (fun a ha => tendstoFactor_clusterItem hα hα hx hu a
        fun e he => by
          subst he
          obtain ⟨e', he', rfl⟩ : ∃ e', e' ∈ joinEdges τ Q ∧ (false, e') = e := by
            simpa [clusterItems] using ha
          exact joinEdges_loopless hQ e' he')
      (Fin.append (fun i => ((v i, 0) : InteriorSpace n j)) fun i => (0, interiorFrame n j i))
    rw [map_clusterItemForm] at h
    refine h.congr fun t => ?_
    unfold hiddenFaceIntegrand
    refine congrArg₂ (fun l (w : Fin (q + (j * (n + 1) + 1 * n)) → InteriorSpace n j) =>
      wedgeValue l w) ?_ rfl
    rw [internalFactors, List.map_append, clusterItems, List.map_append]
    congr 1
    · rw [vertexFactors, List.map_append, List.map_map, List.map_map]
      refine Eq.trans (List.map_congr_left fun w _ => ?_) (List.append_nil _).symm
      rfl
    · rw [joinEdges, List.map_map, List.map_map, List.map_filterMap, List.map_filterMap]
      refine List.filterMap_congr fun h _ => ?_
      rcases Q h with _ | g
      · rfl
      · rcases h with h | h
        swap
        · exact (h.1 : Fin 0).elim0
        rcases g with g | g
        swap
        · exact (g.1 : Fin 0).elim0
        rcases (HalfEdge.field (G := G) (Sum.inl h)) with i | i <;> rfl
  rw [hiddenFaceIntegral, setIntegral_congr_fun (hmeas 1) (hlimit 1),
    setIntegral_congr_fun (hmeas (-1)) (hlimit (-1)), markedFace]

end FurtherTheorems.BVBFVGluing

end
