/-
Turns of maps to the circle along discs of a diagram and of its model.
-/
import Canon.Lemmas.FloerAnalysis.CPT.StripPath
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Bubble.EdgeTurns
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Degeneration.ChainIndex
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Stab.ModelGradings

/-!
# Turns on the model of a stabilisation

A map to the circle that is one on the coordinate disc continues to the model by one on the torus.
Along a disc of the model the product of the continued map turns as that of the map along a disc
in the class of the diagram with the same domain, since both edges jump alike across the old
circles.  So, given dual maps, a disc of the model and a chain of discs of the diagram with equal
turns have indices and multiplicities with `μ - 2 k = ∑ ν - 2 ∑ N`.  No grading is used.

## Main results

* `FloerAnalysis.Stab.exists_circleMap_eq_one_on_disc`: maps that are one on a disc.
* `FloerAnalysis.Stab.exists_model_circleMap`: the continuation.
* `FloerAnalysis.Stab.turn_eq_turn_of_model`: the turns.
* `FloerAnalysis.Stab.index_sub_eq_of_turns`: the index of a chain.
-/

open Set Metric Filter Topology SymmetricProductSpace HeegaardFloer HeegaardFloer.CurveFamily
open scoped Real

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab
open FurtherProofs.RationalSurgery

/-- A map to the circle is changed inside a coordinate disc to one that is one on a smaller closed
disc. -/
theorem exists_circleMap_eq_one_on_disc {X : Type*} [TopologicalSpace X] [T2Space X]
    (e : OpenPartialHomeomorph X ℂ) (he : e.target = ball 0 4) (W : C(X, Circle)) :
    ∃ W' : C(X, Circle), (∀ x ∈ e.symm '' closedBall 0 2, W' x = 1) ∧
      ∀ x ∉ e.source, W' x = W x := by
  classical
  have hsub : closedBall (0 : ℂ) 3 ⊆ e.target := he ▸ closedBall_subset_ball (by norm_num)
  have hK : IsClosed (e.symm '' closedBall (0 : ℂ) 3) :=
    ((isCompact_closedBall (0 : ℂ) 3).image_of_continuousOn
      (e.continuousOn_symm.mono hsub)).isClosed
  -- a lift of the map on the disc
  have hf : ContinuousOn (fun z => W (e.symm z)) (ball (0 : ℂ) 4) :=
    W.continuous.comp_continuousOn (he ▸ e.continuousOn_symm)
  have : ContractibleSpace (ball (0 : ℂ) 4) :=
    (convex_ball (0 : ℂ) 4).contractibleSpace ⟨0, mem_ball_self (by norm_num)⟩
  have : SimplyConnectedSpace (ball (0 : ℂ) 4) := SimplyConnectedSpace.ofContractible _
  have : LocallyPathConnectedSpace (ball (0 : ℂ) 4) :=
    (convex_ball (0 : ℂ) 4).locallyPathConnectedSpace
  let o : ball (0 : ℂ) 4 := ⟨0, mem_ball_self (by norm_num)⟩
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun z : ball (0 : ℂ) 4 => W (e.symm z), continuousOn_iff_continuous_domRestrict.1 hf⟩ :
      C(ball (0 : ℂ) 4, Circle)) o (Complex.arg (W (e.symm o))) (Circle.exp_arg _)
  let g : ℂ → ℝ := fun z =>
    if h : z ∈ ball (0 : ℂ) 4 then max 0 (min 1 (3 - ‖z‖)) * L ⟨z, h⟩ else 0
  have hg : ContinuousOn g (ball (0 : ℂ) 4) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr (f := fun z : ball (0 : ℂ) 4 =>
      max 0 (min 1 (3 - ‖(z : ℂ)‖)) * L z) (by fun_prop) fun z => ?_
    simp only [Set.domRestrict_apply, g, dif_pos z.2]
  have hg0 : ∀ z, 3 ≤ ‖z‖ → g z = 0 := fun z hz => by
    simp only [g]
    split_ifs
    · rw [max_eq_left ((min_le_right _ _).trans (by linarith)), zero_mul]
    · rfl
  let a : X → ℝ := fun x => if x ∈ e.source then g (e x) else 0
  have ha : Continuous a := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : x ∈ e.source
    · refine ((hg.comp e.continuousOn fun y hy => he ▸ e.map_source hy).congr
        fun y hy => ?_).continuousAt (e.open_source.mem_nhds hx)
      simp [a, hy]
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hK.isOpen_compl.mem_nhds (x := x) (by
        rintro ⟨w, hw, rfl⟩; exact hx (e.map_target (hsub hw)))] with y hy
      simp only [a]
      split_ifs with h
      · refine (hg0 _ (le_of_lt (lt_of_not_ge fun hle => hy ⟨e y, ?_, e.left_inv h⟩))).symm
        exact mem_closedBall_zero_iff.2 hle
      · rfl
  refine ⟨⟨fun x => W x / Circle.exp (a x),
    W.continuous.div' (Circle.exp.continuous.comp ha)⟩, ?_, fun x hx => ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    have hwt : w ∈ ball (0 : ℂ) 4 := closedBall_subset_ball (by norm_num) hw
    have h1 : Circle.exp (a (e.symm w)) = W (e.symm w) := by
      rw [mem_closedBall_zero_iff] at hw
      simp only [a, if_pos (e.map_target (he.symm ▸ hwt)), g, e.right_inv (he.symm ▸ hwt),
        dif_pos hwt]
      rw [min_eq_left (by linarith), max_eq_right zero_le_one, one_mul]
      exact congrFun hL ⟨w, hwt⟩
    exact div_eq_one.2 h1.symm
  · simp [a, hx]

/-- The points beside an angle of the first family off the second are off both families. -/
theorem eventually_sidePoint_mem_offCurves {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {d : ℕ} {a b : Fin d → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) {k : Fin d} {θ : ℝ} (hθ : ∀ j, a k (Circle.exp θ) ∉ range (b j)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, sidePoint (a k) θ ε ∈ offCurves (range ∘ a) (range ∘ b) ∧
      sidePoint (a k) θ (-ε) ∈ offCurves (range ∘ a) (range ∘ b) := by
  classical
  set x := a k (Circle.exp θ)
  set O : Set S := (⋃ j, range (b j)) ∪ ⋃ i : {i : Fin d // i ≠ k}, range (a i)
  have hOc : IsClosed O := (isClosed_iUnion_of_finite hb.isClosed_range).union
    (isClosed_iUnion_of_finite fun i => ha.isClosed_range _)
  have hxO : x ∉ O := by
    rintro (h | h)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h; exact hθ j hj
    · obtain ⟨⟨i, hi⟩, hix⟩ := mem_iUnion.1 h
      exact Set.disjoint_left.1 (ha.disjoint hi) hix ⟨_, rfl⟩
  obtain ⟨L, R, hLR⟩ := exists_sides (f := fun _ : S => (0 : ℤ)) (ha.injective k) (ha.contMDiff k)
    (ha.velocity_ne_zero k) (x₀ := x) (θ := θ) (mem_chart_source ℂ x)
    (Eventually.of_forall fun y _ => Eventually.of_forall fun _ => rfl)
  obtain ⟨hs, hσ⟩ := hLR.self_of_nhds
  have h0 : sidePoint (a k) θ 0 = x := by
    simp only [sidePoint, Complex.ofReal_zero, zero_mul, add_zero]
    exact (chartAt ℂ _).left_inv (mem_chart_source ℂ _)
  have ht := tendsto_sidePoint (a k) θ
  have hev := hσ _ h0 (by rw [ContinuousAt, h0]; exact ht) _
    (hasDerivAt_chartAt_sidePoint (c := a k) hs) (by
      rw [mul_left_comm, ← Complex.normSq_eq_conj_mul_self, Complex.I_mul_im, Complex.ofReal_re]
      exact Complex.normSq_pos.2 (coordVelocity_ne_zero (ha.velocity_ne_zero k _) hs))
  have hO : ∀ᶠ ε : ℝ in 𝓝 0, sidePoint (a k) θ ε ∈ Oᶜ :=
    ht.eventually (hOc.isOpen_compl.mem_nhds hxO)
  have hmem : ∀ y, y ∉ range (a k) → y ∈ Oᶜ → y ∈ offCurves (range ∘ a) (range ∘ b) := by
    intro y hy hyO h
    rcases h with h | h
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      by_cases hik : i = k
      · exact hy (hik ▸ hi)
      · exact hyO (Or.inr (mem_iUnion.2 ⟨⟨i, hik⟩, hi⟩))
    · exact hyO (Or.inl h)
  filter_upwards [hev, nhdsWithin_le_nhds hO,
    nhdsWithin_le_nhds ((continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually hO)]
    with ε hε h1 h2
  exact ⟨hmem _ hε.1 h1, hmem _ hε.2.1 h2⟩

section Model

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}
  (hc : (c.coord 0).target = ball 0 4)
  (hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))

omit hc hdis in
/-- A map that is one on the coordinate disc continues to the model by one on the torus. -/
theorem exists_model_circleMap {W : C(D.Surface, Circle)}
    (hW : ∀ p ∈ (c.coord 0).source, W p = 1) :
    ∃ W' : C(ModelSurface c, Circle), (∀ p ∈ (oldMap c).source, W' (oldMap c p) = W p) ∧
      ∀ t ∈ (newMap c).source, W' (newMap c t) = 1 := by
  classical
  have hnew : ∀ z ∈ (oldMap c).target, z ∈ (newMap c).target → W ((oldMap c).symm z) = 1 :=
    fun z ho hn => hW _ (coord_of_oldMap_eq_newMap c ((oldMap c).map_target ho)
      ((newMap c).map_target hn)
      (((oldMap c).right_inv ho).trans ((newMap c).right_inv hn).symm)).1
  let F : ModelSurface c → Circle := fun z =>
    if z ∈ (oldMap c).target then W ((oldMap c).symm z) else 1
  refine ⟨⟨F, continuous_iff_continuousAt.2 fun z => ?_⟩, fun p hp => ?_, fun t ht => ?_⟩
  · rcases mem_oldMap_target_or c z with h | h
    · refine ((W.continuous.comp_continuousOn (oldMap c).continuousOn_symm).congr
        fun y hy => ?_).continuousAt ((oldMap c).open_target.mem_nhds h)
      simp [F, hy]
    · refine (continuousAt_const (y := (1 : Circle))).congr ?_
      filter_upwards [(newMap c).open_target.mem_nhds h] with y hy
      simp only [F]
      split_ifs with ho
      · exact (hnew y ho hy).symm
      · rfl
  · simp [F, (oldMap c).map_source hp, (oldMap c).left_inv hp]
  · simp only [ContinuousMap.coe_mk, F]
    split_ifs with ho
    · exact hnew _ ho ((newMap c).map_source ht)
    · rfl

omit hc hdis in
/-- A tuple of the circles of a family of the model is a tuple of the old ones with a point of the
new one added. -/
theorem mk_modelCircles (γ : Fin D.d → Circle → D.Surface) (δ : Circle → AngleTorus)
    (σ : Fin (D.d + 1) → Circle) :
    SymmetricProductSpace.mk (fun k => modelCircles D c γ δ k (σ k)) =
      gluePoint (oldPiece c) (SymmetricProductSpace.mk (fun k => γ k (σ k.castSucc)),
        newMap c (δ (σ (Fin.last D.d)))) := by
  rw [gluePoint_mk, eq_comm]
  refine (mk_eq_mk_iff _ _).2 ⟨finRotate (D.d + 1), funext fun i => ?_⟩
  refine i.lastCases ?_ fun j => ?_
  · simp [modelCircles]
  · simp [modelCircles, Fin.coeSucc_eq_succ, coe_oldPiece]

/-- A function on the model that is a function of the diagram with a constant added on the old
piece jumps as it across the old circles. -/
theorem hasJump_old_of_hasJump_model {γ : Circle → D.Surface} {θ : ℝ}
    (hγ : ∀ s, γ s ∈ (oldMap c).source)
    (hoff : ∀ᶠ ε : ℝ in 𝓝[>] 0, sidePoint γ θ ε ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) ∧
      sidePoint γ θ (-ε) ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    {f : D.Surface → ℤ} {g : ModelSurface c → ℤ} {n m : ℤ}
    (hold : ∀ p ∈ (oldMap c).source,
      p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) → g (oldMap c p) = f p + n)
    (h : HasJump g (oldMap c ∘ γ) θ m) : HasJump f γ θ m := by
  have hs := hγ (Circle.exp θ)
  have hch := chartAt_oldMap c hs
  have hvel := velocity_oldMap_comp c hγ (Circle.exp θ)
  have hside : ∀ᶠ ε : ℝ in 𝓝 0, sidePoint γ θ ε ∈ (oldMap c).source ∧
      sidePoint (oldMap c ∘ γ) θ ε = oldMap c (sidePoint γ θ ε) := by
    filter_upwards [(tendsto_sidePoint γ θ).eventually ((oldMap c).open_source.mem_nhds hs)]
      with ε hε
    refine ⟨hε, ?_⟩
    simp only [sidePoint, Function.comp_apply, hvel, hch, OpenPartialHomeomorph.coe_trans,
      OpenPartialHomeomorph.coe_trans_symm, OpenPartialHomeomorph.symm_symm,
      (oldMap c).left_inv hs]
  have hneg : ∀ᶠ ε : ℝ in 𝓝 0, sidePoint γ θ (-ε) ∈ (oldMap c).source ∧
      sidePoint (oldMap c ∘ γ) θ (-ε) = oldMap c (sidePoint γ θ (-ε)) :=
    (continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually hside
  filter_upwards [h, hoff, nhdsWithin_le_nhds hside, nhdsWithin_le_nhds hneg]
    with ε hε ho hp hn
  rw [hp.2, hn.2, hold _ hp.1 ho.1, hold _ hn.1 ho.2] at hε
  linarith

include hc hdis in
/-- **Turns on the model.**  A disc of the model and a disc of the diagram between the same
generators, whose domains differ by a constant on the old piece, turn alike for a map that is one
on the coordinate disc and its continuation. -/
theorem turn_eq_turn_of_model {W : C(D.Surface, Circle)} {W' : C(ModelSurface c, Circle)}
    (hWold : ∀ p ∈ (oldMap c).source, W' (oldMap c p) = W p)
    (hWnew : ∀ t ∈ (newMap c).source, W' (newMap c t) = 1) {x y : D.Generator}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (modelDiagram D c hc hdis).Surface
      (modelDiagram D c hc hdis).d)}
    (hu : IsWhitneyDisk (torus (range ∘ (modelDiagram D c hc hdis).lower))
      (torus (range ∘ (modelDiagram D c hc hdis).upper))
      (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1 u)
    {g : (modelDiagram D c hc hdis).Surface → ℤ}
    (hg : FloerAnalysis.IsDomain (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) (Quot.mk _ ⟨u, hu⟩) g)
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hv : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 v)
    {f : D.Surface → ℤ}
    (hf : FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) (Quot.mk _ ⟨v, hv⟩) f) {n : ℤ}
    (hold : ∀ p ∈ (oldMap c).source,
      p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) → g (oldMap c p) = f p + n)
    {Θ Θ' : C(closedBall (0 : ℂ) 1, ℝ)}
    (hΘ : ∀ z, Circle.exp (Θ z) = ClassExistence.productMap W' (u z))
    (hΘ' : ∀ z, Circle.exp (Θ' z) = ClassExistence.productMap W (v z)) :
    Θ StripPath.topPoint - Θ StripPath.bottomPoint =
      Θ' StripPath.topPoint - Θ' StripPath.bottomPoint := by
  have hπ := ModelDisk.neg_pi_div_two_le_pi_div_two
  obtain ⟨hls, -, -⟩ := mem_oldPiece_source_of_circles (hc := hc) (hdis := hdis)
  have harc : ∀ {S : Type} [TopologicalSpace S] {d : ℕ} {α β : Fin d → Set S}
      {a b : SymmetricProductSpace S d} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)},
      IsWhitneyDisk (torus α) (torus β) a b w →
      (∀ t ∈ Icc (-(π / 2)) (π / 2), diskExtension w (Complex.exp (t * Complex.I)) ∈ torus α) ∧
        diskExtension w (Complex.exp ((-(π / 2) : ℝ) * Complex.I)) = a ∧
        diskExtension w (Complex.exp ((π / 2 : ℝ) * Complex.I)) = b := by
    intro S _ d α β a b w hw
    have hball : ∀ t : ℝ, Complex.exp (t * Complex.I) ∈ closedBall (0 : ℂ) 1 := fun t =>
      mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I t).le
    refine ⟨fun t ht => ?_, ?_, ?_⟩
    · rw [diskExtension, dif_pos (hball t)]
      exact hw.2.2.1 _ (Complex.norm_exp_ofReal_mul_I t)
        (by rw [Complex.exp_ofReal_mul_I_re]; exact Real.cos_nonneg_of_mem_Icc ht)
    · rw [diskExtension, dif_pos (hball _)]
      exact hw.1 _ ModelDisk.exp_neg_pi_div_two_mul_I
    · rw [diskExtension, dif_pos (hball _)]
      exact hw.2.1 _ ModelDisk.exp_pi_div_two_mul_I'
  obtain ⟨hua, hu0, hu1⟩ := harc hu
  obtain ⟨hva, hv0, hv1⟩ := harc hv
  obtain ⟨ua, hua⟩ := exists_isBoundaryLift (modelDiagram D c hc hdis).isCurveFamily_lower hua
  obtain ⟨va, hva⟩ := exists_isBoundaryLift D.isCurveFamily_lower hva
  -- the ends agree up to whole turns
  have hends : ∀ (t : ℝ), t ∈ Icc (-(π / 2)) (π / 2) → ∀ (z : D.Generator),
      diskExtension u (Complex.exp (t * Complex.I)) = (modelGenerator hc hdis z).1 →
      diskExtension v (Complex.exp (t * Complex.I)) = z.1 →
      ∀ k : Fin D.d, ∃ m : ℤ, ua k.castSucc t = va k t + m * (2 * π) := by
    intro t ht z hz hz' k
    have h1 := (hua.2 t ht).trans hz
    have h2 := (hva.2 t ht).trans hz'
    rw [coe_modelGenerator, ← h2, show newMap c (AngleTorus.mk 1 1) =
      newMap c (torusLower 1) from rfl] at h1
    let σ : Fin (D.d + 1) → Circle := Fin.snoc (fun k => Circle.exp (va k t)) 1
    have h3 : SymmetricProductSpace.mk (fun k => (modelDiagram D c hc hdis).lower k (σ k)) =
        gluePoint (oldPiece c) (SymmetricProductSpace.mk (fun k => D.lower k (Circle.exp (va k t))),
          newMap c (torusLower 1)) := by
      refine (mk_modelCircles D.lower torusLower σ).trans ?_
      simp [σ]
    have h4 := congrFun ((isClosedEmbedding_mk_curves
      (modelDiagram D c hc hdis).isCurveFamily_lower).injective
      (h1.trans h3.symm)) k.castSucc
    simp only [σ, Fin.snoc_castSucc] at h4
    exact Circle.exp_eq_exp.1 h4
  choose m₀ hm₀ using hends _ (left_mem_Icc.2 hπ) x hu0 hv0
  choose m₁ hm₁ using hends _ (right_mem_Icc.2 hπ) y hu1 hv1
  -- one angle of each old circle counts the turns
  have hm : ∀ k, m₁ k = m₀ k := by
    intro k
    obtain ⟨θ, hθ⟩ := DomainDetermines.exists_angle_notMem
      (modelDiagram D c hc hdis).isCurveFamily_lower
      (modelDiagram D c hc hdis).isCurveFamily_upper (modelDiagram D c hc hdis).crosses k.castSucc
    have hlow : (modelDiagram D c hc hdis).lower k.castSucc = oldMap c ∘ D.lower k := by
      show modelCircles D c D.lower torusLower k.castSucc = _
      simp [modelCircles]
    have hθ' : ∀ j, D.lower k (Circle.exp θ) ∉ range (D.upper j) := by
      rintro j ⟨s, hs⟩
      refine hθ j.castSucc ⟨s, ?_⟩
      show modelCircles D c D.upper torusUpper j.castSucc s = _
      simp [modelCircles, hlow, hs]
    have h1 := hasJump_lower (modelDiagram D c hc hdis).isCurveFamily_lower
      (modelDiagram D c hc hdis).isCurveFamily_upper hu hua
      (fun w hwa hwb => hasWindingAt_of_isDomain hu hg hwa hwb) k.castSucc θ hθ
    rw [hlow] at h1
    have h2 := hasJump_old_of_hasJump_model
      (fun s => oldPiece_source_subset c (hls k ⟨s, rfl⟩))
      (eventually_sidePoint_mem_offCurves D.isCurveFamily_lower D.isCurveFamily_upper hθ')
      hold h1
    have h3 := (hasJump_lower D.isCurveFamily_lower D.isCurveFamily_upper hv hva
      (fun w hwa hwb => hasWindingAt_of_isDomain hv hf hwa hwb) k θ hθ').unique h2
    rw [hm₀, hm₁] at h3
    have := crossCount_add θ (va k (-(π / 2)) + m₀ k * (2 * π)) (va k (-(π / 2)))
      (va k (π / 2) + m₁ k * (2 * π))
    have := crossCount_add θ (va k (-(π / 2))) (va k (π / 2))
      (va k (π / 2) + m₁ k * (2 * π))
    have := DomainDetermines.crossCount_add_int_mul θ (va k (π / 2)) (m₁ k)
    have := DomainDetermines.crossCount_add_int_mul θ (va k (-(π / 2))) (m₀ k)
    have := crossCount_swap θ (va k (-(π / 2))) (va k (-(π / 2)) + m₀ k * (2 * π))
    omega
  -- the angles
  choose H hH using fun k =>
    Circle.exists_lift (W.comp ⟨D.lower k, D.isCurveFamily_lower.continuous k⟩)
  let H' : Fin (D.d + 1) → C(ℝ, ℝ) := Fin.snoc H 0
  have hH' : ∀ k θ,
      Circle.exp (H' k θ) = W' ((modelDiagram D c hc hdis).lower k (Circle.exp θ)) := by
    intro k θ
    show _ = W' (modelCircles D c D.lower torusLower k (Circle.exp θ))
    refine k.lastCases ?_ fun k => ?_
    · simp [H', modelCircles, hWnew _ (torusCircles_subset_source c hc (Or.inl ⟨_, rfl⟩))]
    · simp [H', modelCircles, hWold _ (oldPiece_source_subset c (hls k ⟨_, rfl⟩)), hH k θ]
  have hb0 : ((StripPath.bottomPoint : closedBall (0 : ℂ) 1) : ℂ) =
      Complex.exp ((-(π / 2) : ℝ) * Complex.I) := ModelDisk.exp_neg_pi_div_two_mul_I.symm
  have hb1 : ((StripPath.topPoint : closedBall (0 : ℂ) 1) : ℂ) =
      Complex.exp ((π / 2 : ℝ) * Complex.I) := ModelDisk.exp_pi_div_two_mul_I'.symm
  rw [Bubble.turn_eq_sum hπ hua hH' hΘ hb0 hb1, Bubble.turn_eq_sum hπ hva hH hΘ' hb0 hb1]
  refine (Fin.sum_univ_castSucc (n := D.d) _).trans ?_
  simp only [H', Fin.snoc_castSucc, Fin.snoc_last, ContinuousMap.zero_apply, sub_self, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hm₀, hm₁, hm k, Circle.lift_add_int_mul (H k).continuous (hH k),
    Circle.lift_add_int_mul (H k).continuous (hH k)]
  ring

include hc hdis in
/-- **The index of a chain from turns.**  Let both families of a diagram with one basepoint have
dual maps that are one on the coordinate disc.  When a disc of the model and a chain of discs of
the diagram between the same generators turn alike for their continuations, `μ - 2 k` of the disc
is the sum of `ν - 2 N` of the chain. -/
theorem index_sub_eq_of_turns (hk : D.k = 1) (i₀ : Fin D.k) {U V : Fin D.d → C(D.Surface, Circle)}
    {U' V' : Fin D.d → C(ModelSurface c, Circle)}
    (hU : ∀ i j, Circle.degree ((U i).comp ⟨D.lower j, D.isCurveFamily_lower.continuous j⟩) =
      if j = i then 1 else 0)
    (hV : ∀ i j, Circle.degree ((V i).comp ⟨D.upper j, D.isCurveFamily_upper.continuous j⟩) =
      if j = i then 1 else 0)
    (hU' : ∀ i, (∀ p ∈ (oldMap c).source, U' i (oldMap c p) = U i p) ∧
      ∀ t ∈ (newMap c).source, U' i (newMap c t) = 1)
    (hV' : ∀ i, (∀ p ∈ (oldMap c).source, V' i (oldMap c p) = V i p) ∧
      ∀ t ∈ (newMap c).source, V' i (newMap c t) = 1)
    {x y : D.Generator}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (modelDiagram D c hc hdis).Surface
      (modelDiagram D c hc hdis).d)}
    (hu : IsWhitneyDisk (torus (range ∘ (modelDiagram D c hc hdis).lower))
      (torus (range ∘ (modelDiagram D c hc hdis).upper))
      (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1 u)
    {μ k : ℤ}
    (hμ : IsMaslovIndex (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) (Quot.mk _ ⟨u, hu⟩) μ)
    (hkw : IsClassMultiplicity (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) ((modelDiagram D c hc hdis).w i₀)
      (Quot.mk _ ⟨u, hu⟩) k)
    {l : ℕ} {p : Fin (l + 1) → D.Generator} (hp0 : p 0 = x) (hp1 : p (Fin.last l) = y)
    {v : Fin l → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hv : ∀ j, IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (p j.castSucc).1 (p j.succ).1 (v j)) {ν N : Fin l → ℤ}
    (hν : ∀ j, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (Quot.mk _ ⟨v j, hv j⟩) (ν j))
    (hN : ∀ j, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀)
      (Quot.mk _ ⟨v j, hv j⟩) (N j))
    (hturn : ∀ (W : C(ModelSurface c, Circle)) (W₀ : C(D.Surface, Circle)),
      (∃ i, (W = U' i ∧ W₀ = U i) ∨ (W = V' i ∧ W₀ = V i)) →
      ∀ (Θ : C(closedBall (0 : ℂ) 1, ℝ)) (Θ' : Fin l → C(closedBall (0 : ℂ) 1, ℝ)),
      (∀ z, Circle.exp (Θ z) = ClassExistence.productMap W (u z)) →
      (∀ j z, Circle.exp (Θ' j z) = ClassExistence.productMap W₀ (v j z)) →
        Θ StripPath.topPoint - Θ StripPath.bottomPoint =
          ∑ j, (Θ' j StripPath.topPoint - Θ' j StripPath.bottomPoint)) :
    μ - 2 * k = ∑ j, ν j - 2 * ∑ j, N j := by
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  subst hp0 hp1
  obtain ⟨g, hg⟩ := exists_isDomain (Quot.mk _ ⟨u, hu⟩ :
    WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
      (torus (range ∘ (modelDiagram D c hc hdis).upper))
      (modelGenerator hc hdis (p 0)).1 (modelGenerator hc hdis (p (Fin.last l))).1)
  obtain ⟨φ, f, n, hf, hold, hnew⟩ := exists_class_of_model hg
  obtain ⟨⟨w, hw⟩, rfl⟩ := Quot.exists_rep φ
  choose h hh using fun j => exists_isDomain (Quot.mk _ ⟨v j, hv j⟩ :
    WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (p j.castSucc).1 (p j.succ).1)
  -- the domains
  obtain ⟨K, hK⟩ := Bubble.exists_eq_sum_add_const_of_turns (p := fun j => (p j).1)
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses hU hV hw hf hv hh
    fun W hW Θ Θ' hΘ hΘ' zb zt hb ht => by
      obtain rfl : zb = StripPath.bottomPoint := Subtype.ext hb
      obtain rfl : zt = StripPath.topPoint := Subtype.ext ht
      obtain ⟨W', hmem, hWo, hWn⟩ : ∃ W' : C(ModelSurface c, Circle),
          (∃ i, (W' = U' i ∧ W = U i) ∨ (W' = V' i ∧ W = V i)) ∧
          (∀ p ∈ (oldMap c).source, W' (oldMap c p) = W p) ∧
            ∀ t ∈ (newMap c).source, W' (newMap c t) = 1 := by
        rcases hW with ⟨i, rfl⟩ | ⟨i, rfl⟩
        exacts [⟨_, ⟨i, Or.inl ⟨rfl, rfl⟩⟩, hU' i⟩, ⟨_, ⟨i, Or.inr ⟨rfl, rfl⟩⟩, hV' i⟩]
      obtain ⟨Θ₀, hΘ₀⟩ := Bubble.exists_angle_closedBall
        ((ClassExistence.productMap (d := D.d + 1) W').comp u)
      rw [← turn_eq_turn_of_model hc hdis hWo hWn hu hg hw hf hold hΘ₀ hΘ]
      exact hturn W' W hmem Θ₀ Θ' hΘ₀ hΘ'
  -- the indices
  obtain ⟨μ₀, hμ₀, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses (Quot.mk _ ⟨w, hw⟩ :
      WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (p 0).1 (p (Fin.last l)).1)
  obtain ⟨ψ', g', hg', hold', hnew'⟩ := exists_class_model (hc := hc) (hdis := hdis) hf
  obtain ⟨μ', hμ', -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex
    (modelDiagram D c hc hdis).isCurveFamily_lower (modelDiagram D c hc hdis).isCurveFamily_upper
    (modelDiagram D c hc hdis).crosses ψ'
  have h₁ : μ' = μ₀ := maslovIndex_model_eq (p 0) (p (Fin.last l)) (Quot.mk _ ⟨w, hw⟩) ψ' f g' μ₀
    μ' hold' hnew' hf hg' hμ₀ hμ'
  have h₂ : μ = μ' + 2 * n * D.k :=
    (modelDiagram D c hc hdis).isMaslovIndex_eq_add (μ := μ') (μ' := μ) hμ' hμ hg' hg
      (eqOn_model_of_translate hold' hnew' hold hnew)
  have h₃ : μ₀ = ∑ j, ν j + 2 * K * D.k := D.index_eq_sum_add_of_chain hμ₀ rfl rfl hν
    fun q hq => ⟨fun j => h j q, fun j => (hh j q hq _).2 rfl, (hf q hq _).2 (hK q hq).symm⟩
  obtain ⟨-, -, hwsrc⟩ := notMem_coord_source D c hdis
  have hwo := oldMap_mem_offCurves_model (hc := hc) (hdis := hdis) (hwsrc i₀) (D.w_notMem i₀)
  have h₄ : k = f (D.w i₀) + n :=
    ((hg _ hwo.2 _).1 hkw).trans (hold _ hwo.1 (D.w_notMem i₀))
  have h₅ : f (D.w i₀) = ∑ j, N j + K := by
    rw [hK _ (D.w_notMem i₀)]
    exact congrArg (· + K) (Finset.sum_congr rfl fun j _ =>
      ((hh j _ (D.w_notMem i₀) _).1 (hN j)).symm)
  rw [hk, Nat.cast_one, mul_one] at h₂ h₃
  rw [h₂, h₁, h₃, h₄, h₅]
  ring

end Model

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab

end
