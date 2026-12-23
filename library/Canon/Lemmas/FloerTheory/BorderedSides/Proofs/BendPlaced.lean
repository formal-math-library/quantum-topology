/-
The stabilised diagram of a bend is placed at it.
-/
import Canon.Bridge.Proofs.Sutured.EndFlow.InteriorModel
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.BendDiagram
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.BendPushes

/-!
# Placed diagrams at a bend

A bend away from the curves and the puncture of a placed diagram leaves their discs and the
homotopy of the arcs, once these are pushed off the core of the bend, and the two ovals bound
their discs in the chart.  So the stabilised diagram on the surface of the bend is placed at it.

## Main results

* `FloerTheory.BorderedSides.exists_ovalDisc`: the disc of an oval in the chart of a bend.
* `FloerTheory.BorderedSides.IsPlaced.stabilised`: the placement of the stabilised diagram.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Metric Filter Function Canon Canon.BirthModel Bridge.Stable BorderedFloer
  Sutured.EndFlow FloerAnalysis

noncomputable section

namespace FloerTheory.BorderedSides

/-- An oval of the model bounds its disc in a chart of a bend, on the side of its sign. -/
theorem exists_ovalDisc {X : Type*} [TopologicalSpace X] {ψ : OpenPartialHomeomorph X Space}
    (hball : closedBall 0 128 ⊆ ψ.target) {δ : ℝ} {i : Fin 3}
    (hi : i = 1 ∧ δ = 1 ∨ i = 2 ∧ δ = -1) :
    ∃ F : C(closedBall (0 : ℂ) 1, X),
      (∀ ζ, F ζ ∈ ψ.source ∧ δ * height 1 (-1) 0 (ψ (F ζ)) ≤ 0) ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u →
        F ζ = ψ.symm (BendLevel.ovalLoop δ i u) := by
  have hδ : δ ^ 2 = 1 := by rcases hi with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  have ht : MapsTo (fun ζ : closedBall (0 : ℂ) 1 => ovalDisc δ i (ζ : ℂ)) univ
      ψ.target := fun ζ _ => hball
    (mem_closedBall_zero_iff.2 ((norm_ovalDisc_le hδ i _).trans (by norm_num)))
  refine ⟨⟨_, continuousOn_univ.1 (ψ.continuousOn_symm.comp
      ((contDiff_ovalDisc δ i).continuous.comp continuous_subtype_val).continuousOn ht)⟩,
    fun ζ => ⟨ψ.map_target (ht (mem_univ ζ)), ?_⟩, fun ζ u hu => ?_⟩
  · have hle := (BendLevel.mul_height_ovalDisc_nonpos hi (mem_closedBall_zero_iff.1 ζ.2)).1
    simpa only [ContinuousMap.coe_mk, comp_apply, ψ.right_inv (ht (mem_univ ζ))] using hle
  · show ψ.symm (ovalDisc δ i ζ) = _
    rw [hu]
    rfl

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanHalfSpace 3) Y]
  [IsManifold (𝓡∂ 3) ∞ Y] {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : Z.Surface → Y}
  {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
  [IsManifold (𝓡 3) ∞ P] {ι : P → Y} {U V : Set P} {e : H.Surface → P}
  {ψ : OpenPartialHomeomorph P Space} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] [CompactSpace S] {f : OpenPartialHomeomorph H.Surface S} {q : H.Surface}
  {a b : Circle → S} {e' : S → P}

/-- **The stabilised diagram is placed at the bend.** -/
theorem IsPlaced.stabilised (hι : IsInteriorModel (n := 3) ι)
    (hφ : range φ ⊆ (𝓡∂ 3).boundary Y) (h : IsPlaced H o φ ι U e)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ P) (hball : closedBall 0 128 ⊆ ψ.target)
    (hin : ∀ y ∈ ψ.source, (y ∈ U ↔ flat 1 (-1) (ψ y) < 0) ∧
      (y ∈ V ↔ height 1 (-1) 0 (ψ y) < 0))
    (hout : ∀ y ∉ ψ.source, (y ∈ V ↔ y ∈ U))
    (hW : ∀ x, e x ∈ ψ.source → x ∈ H.baseRegion ∧ x ∉ H.endChart.source)
    (hf : IsCrossMap H f q a b) (hemb : Topology.IsEmbedding e')
    (hsm : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ e')
    (himm : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) e' x)) (hr : range e' = frontier V)
    (hco : hf.stabilised.IsCooriented o (ι ∘ e') (ι '' Vᶜ))
    (ha : ∀ u, e' (a u) = ψ.symm (BendLevel.ovalLoop 1 1 u))
    (hb : ∀ u, e' (b u) = ψ.symm (BendLevel.ovalLoop (-1) 2 u))
    (hfix : ∀ x, e x ∉ ψ.source → e' (f x) = e x) :
    IsPlaced hf.stabilised o φ ι V e' := by
  have hι' := hι.isOpenEmbedding
  have hcurve : ∀ x ∈ H.alphaSet ∪ H.betaSet, e x ∉ ψ.source := fun x hx hs =>
    BaseStabilisation.notMem_baseRegion H hx (hW x hs).1
  have hlow : ∀ y, ι y ∈ lowerBody ι V ↔ y ∈ closure V := fun y => by
    rw [lowerBody, mem_compl_iff, hι'.injective.mem_set_image, mem_compl_iff, not_not]
  obtain ⟨rP, hrPc, hrPm, hrP⟩ := exists_upperPush hball hin hout
  obtain ⟨r, hrc, hrm, hrfix⟩ := exists_lowerPush (ι := ι) hι' hψ hball hin hout
  have hrι : ∀ x, e x ∉ ψ.source → r (ι (e x)) = ι (e x) := fun x hx =>
    hrfix _ fun ⟨y, hy, hyx⟩ => hx (hι'.injective hyx ▸ hy)
  refine ⟨hemb, hsm, himm, hr, hco, fun j => ?_, fun i => ?_, ?_⟩
  · induction j using Fin.cases with
    | zero =>
      obtain ⟨F, hF, hFb⟩ := exists_ovalDisc hball (δ := -1) (i := 2) (.inr ⟨rfl, rfl⟩)
      refine ⟨F, range_subset_iff.2 fun ζ => ?_, fun ζ u hu => (hFb ζ u hu).trans (hb u).symm⟩
      rw [mem_compl_iff, (hin _ (hF ζ).1).2, not_lt]
      linarith [(hF ζ).2]
    | succ j =>
      obtain ⟨F, hF, hFb⟩ := h.beta_null j
      refine ⟨⟨rP ∘ F, hrPc.comp_continuous F.continuous fun ζ => hF (mem_range_self ζ)⟩,
        range_subset_iff.2 fun ζ => hrPm (hF (mem_range_self ζ)), fun ζ u hu => ?_⟩
      have hx := hcurve _ (Or.inr (mem_iUnion.2 ⟨j, mem_range_self u⟩))
      show rP (F ζ) = e' (f (H.beta j u))
      rw [hFb ζ u hu, hrP _ hx, hfix _ hx]
  · induction i using Fin.cases with
    | zero =>
      obtain ⟨F, hF, hFb⟩ := exists_ovalDisc hball (δ := 1) (i := 1) (.inl ⟨rfl, rfl⟩)
      refine ⟨(⟨ι, hι'.continuous⟩ : C(P, Y)).comp F, range_subset_iff.2 fun ζ => (hlow _).2 ?_,
        fun ζ u hu => congrArg ι ((hFb ζ u hu).trans (ha u).symm)⟩
      rw [mem_closure_iff_nonpos hψ (contDiff_height 1 (-1) 0)
        (fun p hp => fderiv_height_ne_zero hp) (fun z hz => (hin z hz).2) (hF ζ).1]
      simpa using (hF ζ).2
    | succ i =>
      obtain ⟨F, hF, hFb⟩ := h.alpha_null i
      refine ⟨⟨r ∘ F, hrc.comp_continuous F.continuous fun ζ => hF (mem_range_self ζ)⟩,
        range_subset_iff.2 fun ζ => hrm (hF (mem_range_self ζ)), fun ζ u hu => ?_⟩
      have hx := hcurve _ (Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨i, mem_range_self u⟩))))
      show r (F ζ) = ι (e' (f (H.alpha i u)))
      rw [hFb ζ u hu, hrι _ hx, hfix _ hx]
  obtain ⟨τ, hτ0, hτ1, hτr, harc⟩ := h.arcs
  have hp : e H.puncture ∉ ψ.source := fun hs => (hW _ hs).2 H.endChart_spec.1
  have hrφ : ∀ z, r (φ z) = φ z := fun z => hrfix _ fun ⟨y, _, hy⟩ =>
    ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint (ι y)).1 (hι.mem_interior y)
      (hy ▸ hφ (mem_range_self z))
  refine ⟨⟨r ∘ τ, hrc.comp_continuous τ.continuous fun t => hτr (mem_range_self t)⟩, ?_, ?_,
    range_subset_iff.2 fun t => hrm (hτr (mem_range_self t)), fun p s hs => ?_⟩
  · show r (τ 0) = ι (e' (f H.puncture))
    rw [hτ0, hrι _ hp, hfix _ hp]
  · exact (congrArg r hτ1).trans (hrφ _)
  -- an end of a carried arc is that of the arc
  have hs' : LeavesBy H p s := by
    refine ⟨hs.1, hs.2.mono ?_⟩
    rintro u ⟨ρ, hρ, hρu⟩
    have hz : (ρ : ℂ) * Complex.exp ((H.angle p : ℂ) * Complex.I) ∈ H.endChart.target := by
      rw [H.endChart_spec.2.2.1, mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I,
        mul_one, Complex.norm_real, Real.norm_of_nonneg hρ.1.le]
      exact hρ.2
    exact ⟨ρ, hρ, f.injOn (hf.arc_mem _ _) (hf.source_endChart (H.endChart.map_target hz)) hρu⟩
  obtain ⟨F, hF, hFa, hFc, hFs⟩ := harc p s hs'
  refine ⟨⟨r ∘ F, hrc.comp_continuous F.continuous fun t => hF (mem_range_self t)⟩,
    range_subset_iff.2 fun t => hrm (hF (mem_range_self t)), fun t => ?_,
    fun t => (congrArg r (hFc t)).trans (hrφ _),
    fun t => ⟨congrArg r (hFs t).1, congrArg r (hFs t).2⟩⟩
  have hx : e (arcTurn H p s t) ∉ ψ.source :=
    hcurve _ (Or.inl (Or.inr (mem_iUnion.2 ⟨Z.matching p, mem_range_self _⟩)))
  show r (F (t, 0)) = ι (e' (f (arcTurn H p s t)))
  rw [hFa t, hrι _ hx, hfix _ hx]

end FloerTheory.BorderedSides

end
