/-
The fields of a triangle from spinors.
-/
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.FlowSurface
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.LiftTurns
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.UpperTurns

/-!
# The fields of a triangle from spinors

Spinors of the gradient-like fields of two Heegaard splittings with a common handlebody, over closed
sets off the flow lines of a triangle, give fields of the tuples of the first edge of the triangle.

## Main results

* `FloerAnalysis.TriangleSpinClass.IsPlacement.exists_isTupleField_of_spinors`: the fields.
-/

open scoped Manifold ContDiff Real Topology
open HeegaardFloer HeegaardFloer.CurveFamily Manifold Set Filter Function PoleDegree
open HeegaardFloer.IsGeneratorSpinClass FloerAnalysis.IND FloerAnalysis.TransverseField
open FloerAnalysis.SpinClass FloerAnalysis.SpinPairing

noncomputable section

namespace FloerAnalysis.TriangleSpinClass

/-- A pushed loop is homotopic to the loop. -/
theorem homotopic_of_isPush {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {V : S → ℂ} {Φ : ℝ → S → S} (hΦ : IsPush Φ V) (r : ℝ) {X : Type*} [TopologicalSpace X]
    {l l₀ : C(X, S)} (h : ∀ s, l s = Φ r (l₀ s)) : l.Homotopic l₀ :=
  ⟨{  toFun := fun x => Φ ((1 - x.1) * r) (l₀ x.2)
      continuous_toFun := hΦ.continuous.comp (f := fun x : unitInterval × X =>
        ((1 - (x.1 : ℝ)) * r, l₀ x.2)) (by fun_prop)
      map_zero_left := fun s => by simp [h]
      map_one_left := fun s => by simp [hΦ.apply_zero] }⟩

variable {M N X : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
  [T2Space N] [CompactSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {G G' d : ℕ}
  {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N} {U V₂ : Set M}
  {U' V' : Set N} {ι : S → M} {ι' : S → N} {c : M × unitInterval → X} {j : N → X}
  {a b g : Fin d → Circle → S} {z : S} {x y v : SymmetricProductSpace S d}

/-- **The fields from spinors.**  Near the circles `b k` and `g k` of a pointed triple there are
loops `l k` and `l' k`, and in the three handlebodies closed sets `A`, `B` and `C` off the flow
lines of a triangle, such that spinors of the normals `w` and `w'` over the sets give fields of the
tuples of the triangle.  The turns along the circles against these fields are those of the normal
coordinate along the loops on `A`, and those on `B` and `C` are `-1`. -/
theorem IsPlacement.exists_isTupleField_of_spinors (H : IsPlacement oM oN U U' ι ι' c j)
    (h : IsSurfaceComplexStructure oM G U V₂ ι) (h' : IsSurfaceComplexStructure oN G' U' V' ι')
    (hT : IsPointedTriple a b g z) {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ}
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2)
    (hLi : ∀ q, Injective (L q)) {w : ∀ q : M, TangentSpace (𝓡 3) q}
    (hw : IsCompatibleField U V₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) w)
    (hsign : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target, 0 < surfaceTriple ι L w (chartAt ℂ p₀) u)
    {L' : ∀ q : N, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ}
    (hLc' : Continuous fun v : TangentBundle (𝓡 3) N => L' v.1 v.2)
    (hLi' : ∀ q, Injective (L' q)) {w' : ∀ q : N, TangentSpace (𝓡 3) q}
    (hw' : IsCompatibleField U' V' (fun i => ι' ∘ a i) (fun i => ι' ∘ g i) w')
    (hsign' : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target, 0 < surfaceTriple ι' L' w' (chartAt ℂ p₀) u)
    {V : S → ℂ} (hV : IsContinuousField V) (hPa : PointsTo a (fun _ => 1) V)
    (hPb : PointsTo b (fun _ => 1) V) (hPc : PointsTo g (fun _ => 1) V) {Φ : ℝ → S → S}
    (hΦ : IsPush Φ V) {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ g)) x y v u)
    {va : Fin d → ℝ → ℝ} (hva : IsBoundaryLift a u (-(π / 2)) (π / 2) va)
    {b₀ g₀ : Fin d → C(Circle, S)} (hb₀ : ∀ k, ⇑(b₀ k) = b k) (hg₀ : ∀ k, ⇑(g₀ k) = g k) :
    ∃ (l l' : Fin d → C(Circle, S)) (A : Set (M × unitInterval)) (B : Set M) (C : Set N),
      (∀ k, (l k).Homotopic (b₀ k)) ∧ (∀ k, (l' k).Homotopic (g₀ k)) ∧
      (IsClosed A ∧ ∀ a ∈ A, a.1 ∈ U) ∧ (IsClosed B ∧ B ⊆ V₂) ∧ (IsClosed C ∧ C ⊆ V') ∧
      (∀ k s, (ι (l k s), 0) ∈ A ∧ ι (l k s) ∈ B) ∧ (∀ k s, (ι (l' k s), 1) ∈ A ∧ ι' (l' k s) ∈ C) ∧
      flowSurface c j U ι ι' z w w' u ⊆ (c '' A ∪ (fun q => c (q, 0)) '' B ∪ j '' C)ᶜ ∧
      ∀ (sA : M × unitInterval → ℂ × ℂ) (sB : M → ℂ × ℂ) (sC : N → ℂ × ℂ),
        ContinuousOn sA A → (∀ a ∈ A, IsSpinor (L a.1 (w a.1)) (sA a) ∧ sA a ≠ 0) →
        ContinuousOn sB B → (∀ q ∈ B, IsSpinor (L q (w q)) (sB q) ∧ sB q ≠ 0) →
        ContinuousOn sC C → (∀ q ∈ C, IsSpinor (L' q (w' q)) (sC q) ∧ sC q ≠ 0) →
        ∃ (Y : ℝ → S → ℂ) (β γ : Fin d → ℤ),
          IsTupleField V Φ a z (fun t k => a k (Circle.exp (va k (π * t - π / 2)))) Y ∧
          (∀ k, IsPushedTurn V Φ (Y 0) (b k) (β k)) ∧ (∀ k, IsPushedTurn V Φ (Y 1) (g k) (γ k)) ∧
          (∀ k, Winds (fun θ => normal (sA (ι (l k (Circle.exp θ)), 0))
            (surfaceVel ι L (l k (Circle.exp θ)) (V (l k (Circle.exp θ))))) (β k)) ∧
          (∀ k, Winds (fun θ => normal (sB (ι (l k (Circle.exp θ))))
            (surfaceVel ι L (l k (Circle.exp θ)) (V (l k (Circle.exp θ))))) (-1)) ∧
          (∀ k, Winds (fun θ => normal (sA (ι (l' k (Circle.exp θ)), 1))
            (surfaceVel ι L (l' k (Circle.exp θ)) (V (l' k (Circle.exp θ))))) (γ k)) ∧
          ∀ k, Winds (fun θ => normal (sC (ι' (l' k (Circle.exp θ))))
            (surfaceVel ι' L' (l' k (Circle.exp θ)) (V (l' k (Circle.exp θ))))) (-1) := by
  -- the circles
  have ha : IsCurveFamily a := Diag.isCurveFamily_of_isSmoothEmbedding hT.2.1.1 hT.2.1.2.1
  have hb : IsCurveFamily b := Diag.isCurveFamily_of_isSmoothEmbedding hT.2.2.1.1 hT.2.2.1.2.1
  have hg : IsCurveFamily (g) :=
    Diag.isCurveFamily_of_isSmoothEmbedding hT.2.2.2.1.1 hT.2.2.2.1.2.1
  have hza : ∀ i, z ∉ range (a i) := fun i hi =>
    hT.2.1.2.2.2 (mem_iUnion.2 ⟨i, hi⟩)
  have hzb : ∀ i, z ∉ range (b i) := fun i hi =>
    hT.2.2.1.2.2.2 (mem_iUnion.2 ⟨i, hi⟩)
  have hzg : ∀ i, z ∉ range (g i) := fun i hi =>
    hT.2.2.2.1.2.2.2 (mem_iUnion.2 ⟨i, hi⟩)
  obtain ⟨F, hFb, hFl, hFc⟩ := SpinClass.exists_lowerFlow hw h.isHeegaardSplitting.union_eq_univ
  -- a small push
  obtain ⟨r, ⟨B, hB, hBc, hBr, hBz, hBs⟩, ⟨C, hC, hCc, hCr, hCz, hCs⟩, hrb, hrg, hr⟩ :=
    ((eventually_winds_upper h hLc hLi hsign hw hb (fun i => (hT.2.2.1.1 i).contMDiff) hV hPb hΦ
        hzb).and
      ((eventually_winds_upper h' hLc' hLi' hsign' hw' hg (fun i => (hT.2.2.2.1.1 i).contMDiff) hV
        hPc hΦ hzg).and
      ((eventually_forall_push hb hV hPb hΦ hzb).and ((eventually_forall_push hg hV hPc hΦ hzg).and
        self_mem_nhdsWithin)))).exists
  replace hr : 0 < r := hr
  have hbc : ∀ k, Continuous fun s => Φ r (b k s) := fun k =>
    hΦ.continuous.comp (continuous_const.prodMk (hb.continuous k))
  have hgc : ∀ k, Continuous fun s => Φ r (g k s) := fun k =>
    hΦ.continuous.comp (continuous_const.prodMk (hg.continuous k))
  have hoff0 : ∀ r' ∈ Ioc 0 r, ∀ k s, Φ r' (b k s) ∉ edgePoints z u 0 :=
    fun r' hr' k s hm => by
      have hr'' := hrb r' ((abs_of_pos hr'.1).trans_le hr'.2) k s
      rcases edgePoints_zero_subset hu _ hm with hm | hm
      · exact hr''.1 hm
      · obtain ⟨j, s', hs'⟩ := mem_iUnion.1 hm
        exact hr''.2.2 hr'.1.ne' j s' hs'.symm
  have hoff1 : ∀ r' ∈ Ioc 0 r, ∀ k s,
      Φ r' (g k s) ∉ edgePoints z u 1 := fun r' hr' k s hm => by
    have hr'' := hrg r' ((abs_of_pos hr'.1).trans_le hr'.2) k s
    rcases edgePoints_one_subset hu _ hm with hm | hm
    · exact hr''.1 hm
    · obtain ⟨j, s', hs'⟩ := mem_iUnion.1 hm
      exact hr''.2.2 hr'.1.ne' j s' hs'.symm
  -- the fields of the tuple
  have hedge : ∀ t : unitInterval, edgePoints z u t = insert z
      (range fun k => a k (Circle.exp (va k (π * t - π / 2)))) := fun t =>
    edgePoints_eq hva z t.2
  obtain ⟨A, hA, hEA, hAb, hAt, hAf⟩ := exists_isTupleField_of_lift F h.contMDiff h.isEmbedding
    h.injective_mfderiv (h.range_eq.trans hFl.symm) hLc hLi hsign ha
    (fun i => (hT.2.1.1 i).contMDiff) (fun i => (hFc i).symm) hV hPa hΦ hza
    (v := fun k t => va k (π * t - π / 2)) (fun k => (hva.1 k).comp (by fun_prop) fun t ht => by
      constructor <;> nlinarith [ht.1, ht.2, Real.pi_pos])
    (E := (⋃ k, range fun s => (Φ r (b k s), 0)) ∪
      ⋃ k, range fun s => (Φ r (g k s), 1))
    ((isClosed_iUnion_of_finite fun k =>
      (isCompact_range ((hbc k).prodMk continuous_const)).isClosed).union
      (isClosed_iUnion_of_finite fun k =>
        (isCompact_range ((hgc k).prodMk continuous_const)).isClosed)) (by
      rintro x (hx | hx)
      · obtain ⟨k, s, rfl⟩ := mem_iUnion.1 hx
        rw [← hedge]
        simpa using hoff0 r (right_mem_Ioc.2 hr) k s
      · obtain ⟨k, s, rfl⟩ := mem_iUnion.1 hx
        rw [← hedge]
        simpa using hoff1 r (right_mem_Ioc.2 hr) k s)
  have hEb : ∀ k s, (ι (Φ r (b k s)), 0) ∈ A := fun k s =>
    hEA _ (.inl (mem_iUnion.2 ⟨k, s, rfl⟩))
  have hEg : ∀ k s, (ι (Φ r (g k s)), 1) ∈ A := fun k s =>
    hEA _ (.inr (mem_iUnion.2 ⟨k, s, rfl⟩))
  refine ⟨fun k => ⟨fun s => Φ r (b k s), hbc k⟩,
    fun k => ⟨fun s => Φ r (g k s), hgc k⟩, A, B, C,
    fun k => homotopic_of_isPush hΦ r fun s => congrArg (Φ r) (congrFun (hb₀ k) s).symm,
    fun k => homotopic_of_isPush hΦ r fun s => congrArg (Φ r) (congrFun (hg₀ k) s).symm,
    ⟨hA, fun x hx => hFb ▸ (hAb x hx).1⟩, ⟨hBc, hB⟩, ⟨hCc, hC⟩, fun k s => ⟨hEb k s, hBr k s⟩,
    fun k s => ⟨hEg k s, hCr k s⟩,
    H.flowSurface_subset h h' hw hw' (fun x hx => ⟨hFb ▸ (hAb x hx).1, (hAb x hx).2⟩)
      (fun x hx p hp => hAt x hx p (hedge x.2 ▸ hp))
      (fun q hq p hp hqp => disjoint_left.1 (hBz p (edgePoints_zero_subset hu _ hp)) hq hqp) hC
      fun q hq p hp hqp => disjoint_left.1 (hCz p (edgePoints_one_subset hu _ hp)) hq hqp,
    fun sA sB sC hsA hspA hsB hspB hsC hspC => ?_⟩
  -- the turns
  obtain ⟨Y, hY, hY1⟩ := hAf sA hsA hspA
  have hs0 : ∀ k, Continuous fun s => sA (ι (Φ r (b k s)), 0) := fun k =>
    hsA.comp_continuous ((h.contMDiff.continuous.comp (hbc k)).prodMk continuous_const) (hEb k)
  have hs1 : ∀ k, Continuous fun s => sA (ι (Φ r (g k s)), 1) := fun k =>
    hsA.comp_continuous ((h.contMDiff.continuous.comp (hgc k)).prodMk continuous_const) (hEg k)
  have hn0 : ∀ k s, normal (sA (ι (Φ r (b k s)), 0))
      (surfaceVel ι L _ (Y 0 (Φ r (b k s)))) = 1 := fun k s =>
    hY1 (_, 0) (.inl (mem_iUnion.2 ⟨k, s, rfl⟩))
  have hn1 : ∀ k s, normal (sA (ι (Φ r (g k s)), 1))
      (surfaceVel ι L _ (Y 1 (Φ r (g k s)))) = 1 := fun k s =>
    hY1 (_, 1) (.inr (mem_iUnion.2 ⟨k, s, rfl⟩))
  choose β hβW hβ using fun k => hY.exists_isPushedTurn h.contMDiff h.injective_mfderiv hLc hLi
    hsign hV hΦ ⟨le_rfl, zero_le_one⟩ (hb.continuous k) hr
    (fun r' hr' s => ⟨fun hm => hoff0 r' hr' k s ((hedge 0).ge hm),
      (hrb r' ((abs_of_pos hr'.1).trans_le hr'.2) k s).2.1⟩) (s := fun q => sA (q, 0)) (hs0 k)
    (fun s => hspA (_, 0) (hEb k s)) (hn0 k)
  choose γ hγW hγ using fun k => hY.exists_isPushedTurn h.contMDiff h.injective_mfderiv hLc hLi
    hsign hV hΦ ⟨zero_le_one, le_rfl⟩ (hg.continuous k) hr
    (fun r' hr' s => ⟨fun hm => hoff1 r' hr' k s ((hedge 1).ge hm),
      (hrg r' ((abs_of_pos hr'.1).trans_le hr'.2) k s).2.1⟩) (s := fun q => sA (q, 1)) (hs1 k)
    (fun s => hspA (_, 1) (hEg k s)) (hn1 k)
  exact ⟨Y, β, γ, hY, hβ, hγ, hβW, hBs sB hsB hspB, hγW, hCs sC hsC hspC⟩

end FloerAnalysis.TriangleSpinClass

end
