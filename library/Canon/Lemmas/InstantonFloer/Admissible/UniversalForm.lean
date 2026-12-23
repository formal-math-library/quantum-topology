/-
The curvature of the universal connection over the space of irreducible connections modulo gauge.
-/
import Canon.Lemmas.InstantonFloer.Admissible.FrameValue
import Canon.Lemmas.InstantonFloer.Admissible.UniversalCurvature
import Canon.Lemmas.InstantonFloer.Admissible.VerticalForm
import Canon.Lemmas.Manifold.ChernWeil.FrameFormsCongr

/-!
# The universal connection

Over a manifold `N` with a smooth map to the space of irreducible connections modulo gauge the
universal bundle has a connection whose form on `N` is given by the vertical parts of the
velocities.  Its curvature is that of the connections on two vectors of `M`, the horizontal part of
the velocity on a vector of each factor, and the vertical curvature of the horizontal parts on two
vectors of `N`.

## Main results

* `InstantonFloer.Admissible.ConnectionFamily.exists_universalForms`: the connection and its
  curvature.
* `InstantonFloer.Admissible.ConnectionFamily.exists_universalConnection`: its first Pontryagin
  form.
-/

open scoped Manifold ContDiff Topology
open Set MvPolynomial InstantonWeb GaugeAnalysis GaugeAnalysis.ConvexCharts GaugeAnalysis.Marking ChernWeil
open FurtherProofs.InstantonKnot.Official

set_option maxSynthPendingDepth 3

noncomputable section

namespace InstantonFloer.Admissible

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {A : BifoldAtlas 3 I M (∅ : Set M)} {P : BifoldBundle A}

omit [I.Boundaryless] in
/-- The vector fields of the coordinates of a chart are its derivatives. -/
theorem coordField_chart (hA : ∀ i, Convex ℝ (A.domain i)) {i : A.Index} {x : Coord 3}
    (hx : x ∈ A.domain i) (μ : Fin 3) : coordField A i μ (A.chart i x) =
      mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x (EuclideanSpace.single μ 1) := by
  obtain ⟨L, hL, h⟩ := exists_equiv_coordinates (I := I) (hA i) ⟨x, hx, rfl⟩
  have hi := inv_chart (injOn_chart (hA i) fun x hx => isFree_of_mem_domain hx) hx
  have h1 := h (EuclideanSpace.single μ 1)
  rw [hi] at h1
  refine Eq.trans ?_ h1
  rw [coordField, ← hL]
  exact congrArg (fun T : Coord 3 →L[ℝ] TangentSpace I (A.chart i x) => T _)
    (ContinuousLinearMap.inverse_equiv L)

variable [CompactSpace M] [T2Space M] (g : BifoldMetric A)

section Unique

variable {g} {B b c c' : FrameOneForm A} {γ γ' : FrameZeroForm A}

include g in
/-- **The horizontal part** at an irreducible connection **is unique**. -/
theorem IsHorizontalPart.unique (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))
    (hB : P.IsIrreducible B) (h : IsHorizontalPart g P B b c) (h' : IsHorizontalPart g P B b c') :
    c = c' := by
  have hi := (isIrreducible_toForm_iff (I := I) g ho hA hB.1 hB.1).2 hB
  rw [← ofForm_toForm (I := I) g ho hA hB.1 h.1, ← ofForm_toForm (I := I) g ho hA hB.1 h'.1,
    toForm_of_isHorizontalPart g ho hA hB.1 hB.1 hi h,
    toForm_of_isHorizontalPart g ho hA hB.1 hB.1 hi h']

include g in
/-- **The vertical curvature** at an irreducible connection **is unique**. -/
theorem IsVerticalCurvature.unique (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))
    (hB : P.IsIrreducible B) (hb : P.IsOneForm b) (hc : P.IsOneForm c)
    (h : IsVerticalCurvature g P B b c γ) (h' : IsVerticalCurvature g P B b c γ') : γ = γ' := by
  have hi := (isIrreducible_toForm_iff (I := I) g ho hA hB.1 hB.1).2 hB
  rw [← ofSection_toSection (I := I) g ho hA h.1, ← ofSection_toSection (I := I) g ho hA h'.1,
    toSection_of_isVerticalCurvature g ho hA hB.1 hB.1 hi hb hc h,
    toSection_of_isVerticalCurvature g ho hA hB.1 hB.1 hi hb hc h']

end Unique

/-- **The form of the universal connection.** -/
theorem ConnectionFamily.exists_completion (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))
    (F : ConnectionFamily J N P) : ∃ Θ : F.Completion,
      (∀ a, ∀ t ∈ F.baseSet a, ∀ v, P.IsOneForm (F.velocity a t v) ∧
        IsVerticalPart g P (F.connection a t) (F.velocity a t v) (Θ.form a t v)) ∧
      ∀ a, ∀ t ∈ F.baseSet a, ∀ v w b c,
        IsHorizontalPart g P (F.connection a t) (F.velocity a t (chartField J t v t)) b →
          IsHorizontalPart g P (F.connection a t) (F.velocity a t (chartField J t w t)) c →
          IsVerticalCurvature g P (F.connection a t) b c fun i x =>
            mvfderiv J (fun s => Θ.form a s (chartField J t w s) i x) t (chartField J t v t) -
              mvfderiv J (fun s => Θ.form a s (chartField J t v s) i x) t (chartField J t w t) +
              (Θ.form a t (chartField J t v t) i x * Θ.form a t (chartField J t w t) i x -
                Θ.form a t (chartField J t w t) i x * Θ.form a t (chartField J t v t) i x) := by
  obtain ⟨Θ, h1, h2, h3, h4⟩ := F.exists_verticalForm g ho hA
  refine ⟨⟨fun a t => ⟨⟨fun v i x => Θ a t i x v, fun v w => ?_⟩, fun r v => ?_⟩,
    fun a t ht v => (h1 a t ht v).2.1, fun a t ht i x hx v => ?_, h3⟩, h1, fun a t ht => ?_⟩
  · exact funext fun i => funext fun x => map_add (Θ a t i x) v w
  · exact funext fun i => funext fun x => map_smul (Θ a t i x) r v
  · exact ((h2 a t i).contMDiffAt ((((F.isOpen_baseSet a).inter
      (isOpen_extChartAt_source t)).prod (A.isOpen_domain i)).mem_nhds
        ⟨⟨ht, mem_extChartAt_source t⟩, hx⟩)).clm_apply contMDiffAt_const
  · exact h4 a t t ⟨ht, mem_extChartAt_source t⟩

variable {g} in
/-- **The universal connection**: in the frame of a lift and of a chart its curvature is the
vertical curvature of the horizontal parts of the velocities on two vectors of `N`, the horizontal
part of the velocity on a vector of each factor, and the curvature of the connection on two vectors
of `M`. -/
theorem ConnectionFamily.exists_universalForms (ho : A.IsOriented)
    (hA : ∀ i, Convex ℝ (A.domain i)) (F : ConnectionFamily J N P)
    {Z : VectorBundleCore ℝ (N × M) (EuclideanSpace ℝ (Fin 3)) (F.Index × A.Index)}
    [Z.IsContMDiff (J.prod I) ∞] (hZ : ∀ k, Z.baseSet k = (F.universalBundle hA).baseSet k)
    (hZ' : ∀ k l, ∀ q ∈ (F.universalBundle hA).baseSet k ∩ (F.universalBundle hA).baseSet l,
      Z.coordChange k l q = (F.universalBundle hA).coordChange k l q) :
    ∃ Φ : FrameForms (J.prod I) Z,
      ∀ K : (q : N × M) → TangentSpace (J.prod I) q [⋀^Fin 2]→L[ℝ] (Z.Fiber q →L[ℝ] Z.Fiber q),
        IsCurvature Φ.connection K → ∀ a, ∀ t ∈ F.baseSet a, ∀ i, ∀ x ∈ A.domain i,
        ∀ L, L = Z.coordChange (Z.indexAt (t, A.chart i x)) (a, i) (t, A.chart i x) →
          (∀ v w b c γ, IsHorizontalPart g P (F.connection a t) (F.velocity a t v) b →
            IsHorizontalPart g P (F.connection a t) (F.velocity a t w) c →
            IsVerticalCurvature g P (F.connection a t) b c γ → ∀ z,
              L (K (t, A.chart i x) ![(v, 0), (w, 0)] z) = γ i x (L z)) ∧
          (∀ v b, IsHorizontalPart g P (F.connection a t) (F.velocity a t v) b → ∀ μ z,
            L (K (t, A.chart i x) ![(v, 0), (0, mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x
              (EuclideanSpace.single μ 1))] z) = b i x μ (L z)) ∧
          ∀ μ ν z, L (K (t, A.chart i x) ![(0, mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x
              (EuclideanSpace.single μ 1)), (0, mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x
              (EuclideanSpace.single ν 1))] z) = curvature (F.connection a t) i x μ ν (L z) := by
  obtain ⟨Θ, h1, h2⟩ := F.exists_completion g ho hA
  refine ⟨(Θ.frameForms hA).congr hZ hZ', fun K hK a t ht i x hx L hL => ?_⟩
  subst hL
  have hp : A.chart i x ∈ A.chart i '' A.domain i := ⟨x, hx, rfl⟩
  have hi := inv_chart (injOn_chart (hA i) fun x hx => isFree_of_mem_domain hx) hx
  have hO := (isOpen_extChartAt_source (I := J) t).prod
    (A.isOpen_image i _ (A.isOpen_domain i) Subset.rfl)
  have hq : (t, A.chart i x) ∈ (extChartAt J t).source ×ˢ (A.chart i '' A.domain i) :=
    ⟨mem_extChartAt_source t, hp⟩
  have hX (v : E') : CMDiff[(extChartAt J t).source ×ˢ (A.chart i '' A.domain i)] ∞
      (T% (prodField (I := I) (M := M) (chartField J t v) 0)) := fun r hr =>
    (contMDiffAt_prodField ((contMDiffOn_chartField t v).contMDiffAt
      ((isOpen_extChartAt_source t).mem_nhds hr.1)) (contMDiffAt_zeroField r.2)).contMDiffWithinAt
  have hY (μ : Fin 3) : CMDiff[(extChartAt J t).source ×ˢ (A.chart i '' A.domain i)] ∞
      (T% (prodField (J := J) (N := N) 0 (coordField A i μ))) := fun r hr =>
    (contMDiffAt_prodField (contMDiffAt_zeroField r.1)
      (contMDiffAt_coordField hA hr.2 μ)).contMDiffWithinAt
  have hv (v : E') : prodField (I := I) (chartField J t v) 0 (t, A.chart i x) =
      ((v, 0) : E' × EuclideanSpace ℝ (Fin 3)) :=
    Prod.ext (tangentCoordChange_self (I := J) (v := v) (mem_extChartAt_source t)) rfl
  have hμ (μ : Fin 3) : prodField (J := J) (N := N) 0 (coordField A i μ) (t, A.chart i x) =
      ((0, mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x (EuclideanSpace.single μ 1)) :
        E' × EuclideanSpace ℝ (Fin 3)) :=
    Prod.ext rfl (coordField_chart hA hx μ)
  have hk : (t, A.chart i x) ∈ Z.baseSet (a, i) := hZ (a, i) ▸ ⟨ht, hp⟩
  have hc (v : E') : chartField J t v t = v :=
    tangentCoordChange_self (I := J) (v := v) (mem_extChartAt_source t)
  have hB := F.isIrreducible a t ht
  -- the curvature on the values of two fields
  have key {X Y : (q : N × M) → TangentSpace (J.prod I) q} {u w : TangentSpace (J.prod I)
      (t, A.chart i x)} {T : End3} (hX : CMDiff[(extChartAt J t).source ×ˢ
        (A.chart i '' A.domain i)] ∞ (T% X)) (hY : CMDiff[(extChartAt J t).source ×ˢ
        (A.chart i '' A.domain i)] ∞ (T% Y)) (hu : X (t, A.chart i x) = u)
      (hw : Y (t, A.chart i x) = w)
      (h : (Θ.frameForms hA).frameCurvature (a, i) X Y (t, A.chart i x) = T)
      (z : Z.Fiber (t, A.chart i x)) :
      Z.coordChange (Z.indexAt (t, A.chart i x)) (a, i) (t, A.chart i x)
        (K (t, A.chart i x) ![u, w] z) =
          T (Z.coordChange (Z.indexAt (t, A.chart i x)) (a, i) (t, A.chart i x) z) := by
    subst hu hw h
    exact ((Θ.frameForms hA).congr hZ hZ').coordinate_of_isCurvature hK hO hq hk hX hY z
  refine ⟨fun v w b c γ hb hc' hγ => key (hX v) (hX w) (hv v) (hv w) ?_,
    fun v b hb μ => key (hX v) (hY μ) (hv v) (hμ μ) ?_,
    fun μ ν => key (hY μ) (hY ν) (hμ μ) (hμ ν) ?_⟩
  · have h3 := h2 a t ht v w b c ((hc v).symm ▸ hb) ((hc w).symm ▸ hc')
    have h4 := Θ.frameCurvature_chartField hA ht hp v w
    rw [hi, ← congrFun (congrFun (hγ.unique ho hA hB hb.1 hc'.1 h3) i) x] at h4
    exact h4
  · have h3 := (h1 a t ht v).2.isHorizontalPart hB.1 (h1 a t ht v).1
    have h4 := Θ.frameCurvature_mixed hA ht hp v μ
    rw [hi] at h4
    refine h4.trans ((congrArg (fun u : TangentSpace J t => F.velocity a t u i x μ -
      covDeriv (F.connection a t) (Θ.form a t u) i x μ) (hc v)).trans ?_)
    refine Eq.trans ?_ (congrFun (congrFun (congrFun (hb.unique ho hA hB h3) i) x) μ).symm
    exact congrArg (F.velocity a t v i x μ - ·) (congrFun (indicator_of_mem hx _) μ).symm
  · exact (Θ.frameCurvature_coordField hA ht hp μ ν).trans (by rw [hi])

variable {g} in
/-- **The first Pontryagin form of the universal connection**: `-1/4` times it is the function
`slantFunction` on four vectors of `N`, and the two-form `slantTwoForm` on two of them and two
vectors of `M`. -/
theorem ConnectionFamily.exists_universalConnection [T2Space N] (ho : A.IsOriented)
    (hA : ∀ i, Convex ℝ (A.domain i)) (F : ConnectionFamily J N P)
    {Z : VectorBundleCore ℝ (N × M) (EuclideanSpace ℝ (Fin 3)) (F.Index × A.Index)}
    [Z.IsContMDiff (J.prod I) ∞] (hZ : ∀ k, Z.baseSet k = (F.universalBundle hA).baseSet k)
    (hZ' : ∀ k l, ∀ q ∈ (F.universalBundle hA).baseSet k ∩ (F.universalBundle hA).baseSet l,
      Z.coordChange k l q = (F.universalBundle hA).coordChange k l q) :
    ∃ (D : CovariantDerivative (J.prod I) (EuclideanSpace ℝ (Fin 3)) Z.Fiber)
      (η : (q : ℕ) → (x : N × M) → TangentSpace (J.prod I) x [⋀^Fin q]→L[ℝ] ℝ),
      D.IsRealChernWeilForm (C (-(1 / (8 * Real.pi ^ 2))) * ∑ i, ∑ j, X (i, j) * X (j, i) :
        MvPolynomial (Fin 3 × Fin 3) ℝ) η ∧
      (∀ a, ∀ t ∈ F.baseSet a, ∀ (v : Fin 4 → TangentSpace J t) (b : Fin 4 → FrameOneForm A)
        (γ : Fin 4 → Fin 4 → FrameZeroForm A),
        (∀ l, IsHorizontalPart g P (F.connection a t) (F.velocity a t (v l)) (b l)) →
        (∀ l m, IsVerticalCurvature g P (F.connection a t) (b l) (b m) (γ l m)) →
        ∀ i, ∀ x ∈ A.domain i,
          -(1 / 4) * η 4 (t, A.chart i x) (fun l => (v l, 0)) = slantFunction γ i x) ∧
      ∀ a, ∀ t ∈ F.baseSet a, ∀ (v : Fin 2 → TangentSpace J t) (b : Fin 2 → FrameOneForm A)
        (γ : FrameZeroForm A),
        (∀ l, IsHorizontalPart g P (F.connection a t) (F.velocity a t (v l)) (b l)) →
        IsVerticalCurvature g P (F.connection a t) (b 0) (b 1) γ →
        ∀ i, ∀ x ∈ A.domain i, ∀ μ ν, -(1 / 4) * η 4 (t, A.chart i x) ![(v 0, 0), (v 1, 0),
          (0, mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x (EuclideanSpace.single μ 1)),
          (0, mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x (EuclideanSpace.single ν 1))] =
            slantTwoForm (F.connection a t) (b 0) (b 1) γ i x μ ν := by
  obtain ⟨Φ, h⟩ := F.exists_universalForms (g := g) ho hA hZ hZ'
  have hc := Φ.contMDiff_connection
  obtain ⟨K, hK⟩ := exists_isCurvature (CovariantDerivative.hasLeibniz Φ.connection) hc
  obtain ⟨-, η, hη, -⟩ := CovariantDerivative.exists_isRealChernWeilClass hc
    (CovariantDerivative.isInvariantPolynomial_traceSquare (-(1 / (8 * Real.pi ^ 2))))
    fun q => (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  refine ⟨Φ.connection, fun q => (η q).1.1, hη, fun a t ht v b γ hb hγ i x hx => ?_,
    fun a t ht v b γ hb hγ i x hx μ ν => ?_⟩
  · obtain ⟨h1, -, -⟩ := h K hK a t ht i x hx _ rfl
    exact chernWeilForm_eq_slantFunction hη hK (hZ (a, i) ▸ ⟨ht, x, hx, rfl⟩)
      (fun l m => (hγ l m).1) fun l m _ => h1 _ _ _ _ _ (hb l) (hb m) (hγ l m)
  · obtain ⟨h1, h2, h3⟩ := h K hK a t ht i x hx _ rfl
    exact chernWeilForm_eq_slantTwoForm hη hK (hZ (a, i) ▸ ⟨ht, x, hx, rfl⟩) hγ.1 (hb 0).1
      (h1 _ _ _ _ _ (hb 0) (hb 1) hγ) (h2 _ _ (hb 0) μ) (h2 _ _ (hb 0) ν) (h2 _ _ (hb 1) μ)
      (h2 _ _ (hb 1) ν) (h3 μ ν)

end InstantonFloer.Admissible
