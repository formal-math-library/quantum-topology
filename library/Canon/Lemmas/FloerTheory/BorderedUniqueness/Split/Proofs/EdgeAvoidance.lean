/-
Holomorphic triangles keep a closed set of the surface away from a neighbourhood of one edge.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Avoided
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.TriangleSquares
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Squares.TriangleCharts
import Canon.Lemmas.FloerAnalysis.CLS.Representative
import Canon.Lemmas.FloerAnalysis.Stab.DiscAvoidance
import Canon.Lemmas.FloerAnalysis.Stab.SplitTriangles

/-!
# Points kept away from an edge

In an admissible triple let `K` be a closed set off the circles of the third family such that near
its points every region of the first or second family with the third holds one of given points.
From two fixed first vertices, the holomorphic triangles of the classes that vanish at the given
points have no point in `K` near the closed edge of the third family: by compactness such points
would be met by the limit on that edge or by a disc broken off at one of its two ends, and these
discs vanish at the given points, so they avoid `K`.

## Main results

* `FloerTheory.BorderedUniqueness.eventually_notMem_of_chain`: chains that keep off a closed set.
* `FloerTheory.BorderedUniqueness.forall_notMem_of_avoiding_disc`: the discs at the ends.
* `FloerTheory.BorderedUniqueness.exists_nhds_edge_avoiding`: the neighbourhood of the edge.
* `FloerTheory.BorderedUniqueness.exists_compact_edge_times`: the times of meeting `K`, in the form
  that the exclusion of left factors uses.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Metric Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FarFloer.Based
open FloerAnalysis hiding MultiDiagram MultiAnalyticData
open FloerAnalysis.CornerBreaking (Chain)
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- Paths of arcs that form a chain whose limits miss a closed set miss it after some time. -/
theorem eventually_notMem_of_chain {X : Type*} [MetricSpace X]
    {Line : (ℝ → C(Icc (0 : ℝ) 1, X)) → Prop} {γ : ℕ → ℝ → C(Icc (0 : ℝ) 1, X)} {a : ℕ → ℝ}
    {g g' : C(Icc (0 : ℝ) 1, X)} (h : Chain Line γ a g g') {Q : Set X} (hQ : IsClosed Q)
    (hg : ∀ s, g s ∉ Q) {C₀ : Set X} (hC₀ : IsClosed C₀) (hγ : ∀ n t s, γ n t s ∈ C₀)
    (hline : ∀ v, Line v → (∀ t s, v t s ∈ C₀) → Continuous v ∧ (∀ t s, v t s ∉ Q) ∧
      ∀ g₁, Tendsto v atTop (𝓝 g₁) → ∀ s, g₁ s ∉ Q) :
    ∃ L, ∀ᶠ n in atTop, ∀ t, a n + L ≤ t → ∀ s, γ n t s ∉ Q := by
  have hU : ∀ V : Set X, IsOpen V → Q ⊆ V → ∀ᶠ _ : ℕ in atTop, Q ⊆ V := fun V _ h =>
    Eventually.of_forall fun _ => h
  have hnear : ∀ g₀ : C(Icc (0 : ℝ) 1, X), (∀ s, g₀ s ∉ Q) →
      ∃ η > 0, ∀ g₂, dist g₂ g₀ ≤ η → ∀ s, g₂ s ∉ Q := fun g₀ h₀ => by
    obtain ⟨η, hη, hev⟩ := eventually_forall_notMem_of_dist_le hQ hU
      (isCompact_range g₀.continuous) (disjoint_left.2 fun _ ⟨s, hs⟩ hq => h₀ s (hs ▸ hq))
    obtain ⟨_, hn⟩ := hev.exists
    exact ⟨η, hη, fun g₂ hg₂ s =>
      hn _ ⟨_, mem_range_self s, (ContinuousMap.dist_apply_le_dist s).trans hg₂⟩⟩
  induction h with
  | @nil a g h =>
    obtain ⟨η, hη, hoff⟩ := hnear g hg
    obtain ⟨L, hL⟩ := h η hη
    exact ⟨L, hL.mono fun n hn t ht => hoff _ (hn t ht)⟩
  | @cons a τ g g₁ g' v hτ hv _ hbot htop hlim h hrest ih =>
    obtain ⟨hvc, hvQ, hend⟩ := hline v hv fun t s => hC₀.mem_of_tendsto
      (((ContinuousEvalConst.continuous_eval_const s).tendsto _).comp (hlim.tendsto t))
      (Eventually.of_forall fun n => hγ n _ s)
    obtain ⟨L₂, hL₂⟩ := ih (hend g₁ htop)
    obtain ⟨η, hη, hoff⟩ := hnear g hg
    obtain ⟨L₁, hL₁⟩ := h η hη
    set R := max |L₁| |L₂|
    obtain ⟨η', hη', hev⟩ := eventually_forall_notMem_of_dist_le hQ hU
      ((isCompact_univ.prod (isCompact_Icc (a := -R) (b := R))).image
        (show Continuous fun q : Icc (0 : ℝ) 1 × ℝ => v q.2 q.1 from
          ContinuousEval.continuous_eval.comp ((hvc.comp continuous_snd).prodMk continuous_fst)))
      (disjoint_left.2 fun _ ⟨q, _, hqy⟩ hy => hvQ q.2 q.1 (by rwa [← hqy] at hy))
    refine ⟨L₁, ?_⟩
    filter_upwards [hL₁, hL₂, hev, hlim R η' hη'] with n hn₁ hn₂ hoff' hn
    intro t ht s
    by_cases h₁ : t ≤ τ n - L₁
    · exact hoff _ (hn₁ t ht h₁) s
    by_cases h₂ : τ n + L₂ ≤ t
    · exact hn₂ t h₂ s
    have hR : t - τ n ∈ Icc (-R) R := ⟨by linarith [le_abs_self L₁, le_max_left |L₁| |L₂|],
      by linarith [le_abs_self L₂, le_max_right |L₁| |L₂|]⟩
    refine hoff' _ ⟨_, mem_image_of_mem _ (mk_mem_prod (mem_univ s) hR), ?_⟩
    have := hn _ hR
    rw [add_sub_cancel] at this
    exact (ContinuousMap.dist_apply_le_dist s).trans this

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}

/-- A holomorphic disc between two families none of whose points is in `O` has no point in a set
off the second family near whose points every region of the two families holds a point of `O`. -/
theorem forall_notMem_of_avoiding_disc {a b : Fin N} {O K : Set D.Surface}
    (hKb : Disjoint K (circleSet (D.curve b)))
    (hKp : ∀ p ∈ K, ∀ᶠ q in 𝓝 p,
      q ∉ circleSet (D.curve a) ∪ circleSet (D.curve b) →
        ∃ q₀ ∈ O, q₀ ∈ connectedComponentIn
          (circleSet (D.curve a) ∪ circleSet (D.curve b))ᶜ q)
    {g g' : D.Generator a b} {φ : D.DiscClass g g'}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ)
      (complexStructurePath (SymmetricProductSpace D.Surface D.d)) (torus (range ∘ D.curve a))
      (torus (range ∘ D.curve b)) g.1 g'.1 φ)
    (hav : ∀ z, ∀ p ∈ points (u z), p ∉ O) (z : closedBall (0 : ℂ) 1) :
    ∀ p ∈ points (u z), p ∉ K := by
  intro p hp hpK
  have hset : (⋃ k, (range ∘ D.curve a) k ∪ (range ∘ D.curve b) k) =
      circleSet (D.curve a) ∪ circleSet (D.curve b) := by
    simp only [Function.comp_apply, circleSet, iUnion_union_distrib]
  have hcl : ∀ c k, IsClosed ((range ∘ D.curve c) k) := fun c k =>
    (isCompact_range ((D.isCurveFamily_curve c).continuous k)).isClosed
  have hdense : Dense (⋃ k, (range ∘ D.curve a) k ∪ (range ∘ D.curve b) k)ᶜ := by
    rw [hset, compl_union]
    exact (dense_compl_iUnion_range (D.isCurveFamily_curve a)).inter_of_isOpen_left
      (dense_compl_iUnion_range (D.isCurveFamily_curve b))
      (isClosed_iUnion_of_finite (hcl a)).isOpen_compl
  obtain ⟨V, hVsub, hV, hpV⟩ := _root_.mem_nhds_iff.1 (hKp p hpK)
  refine notMem_points_of_standard hdense hu hV (fun _ _ _ _ _ => rfl)
    (fun q hq hqa hqb => ?_) hpV ?_ z hp
  · obtain ⟨q₀, hq₀, hcomp⟩ := hVsub hq fun h => h.elim
      (fun h => (mem_iUnion.1 h).elim hqa) fun h => (mem_iUnion.1 h).elim hqb
    rw [← hset] at hcomp
    have hq₀off := connectedComponentIn_subset _ _ hcomp
    refine CLS.hasClassMultiplicity_of_mem_connectedComponentIn (hcl a) (hcl b) hq₀off ?_ ?_
    · rw [← connectedComponentIn_eq hcomp]
      exact mem_connectedComponentIn (by
        simp only [mem_compl_iff, mem_iUnion, mem_union, not_exists, not_or]
        exact fun k => ⟨hqa k, hqb k⟩)
    · rw [← hu.2.choose_spec.1]
      exact Stab.hasClassMultiplicity_zero_of_notMem_points _ fun z hz => hav z _ hz hq₀
  · exact Stab.notMem_points_of_mem_torus
      (fun k hk => disjoint_left.1 hKb hpK (mem_iUnion.2 ⟨k, hk⟩)) g'.2.2

include Δ in
/-- **Points kept away from an edge.**  From two first vertices, the holomorphic triangles of the
classes that vanish at `D₀` have no point in `K` near the closed edge of the third family. -/
theorem exists_nhds_edge_avoiding (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hadm : D.IsAdmissible) {D₀ : Set D.Surface} (hw : range D.w ⊆ D₀)
    (hoff : ∀ q ∈ D₀, q ∉ circleSet (D.curve i) ∪
      circleSet (D.curve j) ∪ circleSet (D.curve l))
    {K : Set D.Surface} (hK : IsClosed K)
    (hKl : Disjoint K (circleSet (D.curve l)))
    (hKp : ∀ a, a = i ∨ a = j → ∀ p ∈ K, ∀ᶠ q in 𝓝 p,
      q ∉ circleSet (D.curve a) ∪ circleSet (D.curve l) →
        ∃ q₀ ∈ D₀, q₀ ∈ connectedComponentIn
          (circleSet (D.curve a) ∪ circleSet (D.curve l))ᶜ q)
    (x : D.Generator i j) (y : D.Generator j l) :
    ∃ W : Set ℂ, IsOpen W ∧ {z : ℂ | ‖z‖ = 1 ∧ z.re ≤ 0 ∧ 0 ≤ z.im} ⊆ W ∧
      ∀ (v : D.Generator i l) (c : D.TriClass x y v),
        (∀ q ∈ D₀, IsTriangleMultiplicity q c 0) →
        ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ)
          (fun _ => complexStructure (SymmetricProductSpace D.Surface D.d)) c,
          ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∈ W → ∀ p ∈ points (u z), p ∉ K := by
  set E : Set ℂ := {z : ℂ | ‖z‖ = 1 ∧ z.re ≤ 0 ∧ 0 ≤ z.im}
  have hE : IsClosed E := (isClosed_eq continuous_norm continuous_const).inter
    ((isClosed_le Complex.continuous_re continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_im))
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  suffices hv : ∀ v : D.Generator i l, ∃ W : Set ℂ, IsOpen W ∧ E ⊆ W ∧
      ∀ c : D.TriClass x y v, (∀ q ∈ D₀, IsTriangleMultiplicity q c 0) →
        ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ)
          (fun _ => complexStructure (SymmetricProductSpace D.Surface D.d)) c,
          ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∈ W → ∀ p ∈ points (u z), p ∉ K by
    choose W hWo hEW hW using hv
    exact ⟨⋂ v, W v, isOpen_iInter_of_finite hWo, subset_iInter hEW,
      fun v c hc u hu z hz => hW v c hc u hu z (mem_iInter.1 hz v)⟩
  intro v
  by_contra hbad
  push Not at hbad
  have hseq : ∀ n : ℕ, ∃ c : D.TriClass x y v, (∀ q ∈ D₀, IsTriangleMultiplicity q c 0) ∧
      ∃ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ)
        (fun _ => complexStructure (SymmetricProductSpace D.Surface D.d)) c,
        ∃ z : closedBall (0 : ℂ) 1, (z : ℂ) ∈ thickening (1 / (n + 1 : ℝ)) E ∧
          ∃ p ∈ points (u z), p ∈ K := fun n =>
    hbad _ isOpen_thickening (self_subset_thickening (by positivity) E)
  choose c₁ hc₁ u₁ hu₁ z₁ hz₁ p₁ hp₁ hpK₁ using hseq
  obtain ⟨zl, -, σ, hσ, hzl⟩ := isCompact_univ.tendsto_subseq fun n => mem_univ (z₁ n)
  have hzE : (zl : ℂ) ∈ E := by
    have hne : E.Nonempty := by
      obtain ⟨w, hw', -⟩ := mem_thickening_iff.1 (hz₁ 0)
      exact ⟨w, hw'⟩
    have h1 : Tendsto (fun n => infDist (z₁ (σ n) : ℂ) E) atTop (𝓝 0) :=
      squeeze_zero (fun _ => infDist_nonneg) (fun n => by
        obtain ⟨w, hw', hd⟩ := mem_thickening_iff.1 (hz₁ (σ n))
        exact (infDist_le_dist_of_mem hw').trans hd.le)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ.tendsto_atTop)
    refine (hE.mem_iff_infDist_zero hne).2 (tendsto_nhds_unique ?_ h1)
    exact (continuous_infDist_pt E).continuousAt.tendsto.comp
      ((continuous_subtype_val.tendsto zl).comp hzl)
  set ψ := fun n => c₁ (σ n)
  set u := fun n => u₁ (σ n)
  have hu : ∀ n, u n ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ)
      (fun _ => complexStructure (SymmetricProductSpace D.Surface D.d)) (ψ n) :=
    fun n => hu₁ (σ n)
  have hfree : ∀ n, IsWFreeTriangle D.w (ψ n) := fun n =>
    D.isWFreeTriangle_of_zero fun m => hc₁ (σ n) _ (hw ⟨m, rfl⟩)
  -- compactness
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  set J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) :=
    complexStructurePath (SymmetricProductSpace D.Surface D.d)
  have hJ₀ := Δ.isNearlySymmetricPathFor_complexStructurePath
  have hfam := Δ.isTriangleFamily_complexStructure i j l
  obtain ⟨A, hA⟩ := Δ.exists_energy_bound_varying G hij hjl hil (J := fun _ _ => J₀)
    (J' := fun _ => J₀) (fun _ _ => hJ₀) (fun _ => hfam) hfam tendsto_const_nhds
    (Δ.exists_bound_of_isAdmissible hadm hij hjl hil (subset_refl (range D.w)) x y v)
  obtain ⟨Nw, e, he⟩ := Δ.exists_isStripTarget
  obtain ⟨T', A', b₁, b₂, b₃⟩ := Δ.exists_isBoundedChart_triangles hij hjl hil (fun _ => hfam)
    hfam tendsto_const_nhds G (fun _ => hJ₀) (fun _ => hJ₀) (fun _ => hJ₀) hJ₀ hJ₀ hJ₀ hu hfree he
    fun n => hA n _ (by rintro q ⟨o, rfl⟩; exact (hfree n o 0).2 rfl) _ (hu n)
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  have huW : ∀ n, ∃ h : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1 (u n), Quot.mk _ ⟨u n, h⟩ = ψ n := fun n =>
    ⟨(hu n).choose, (hu n).choose_spec.1⟩
  choose hW hψ using huW
  obtain ⟨φ, V, x', y', v', b, C₁, C₂, C₃, hφ, -, -, hy', hv', hVW, -, -, hloc, -, hch₂, hch₃⟩ :=
    exists_subseq_holomorphic_triangle b₁ b₂ b₃ (fun z hz =>
      (hfam.2.1 z (mem_puncturedTriangle_of_mem_ball hz)).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩) hW
  -- the values stay in a closed set of tuples without points in the regions of the given points
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have hcl : ∀ a k, IsClosed ((range ∘ D.curve a) k) := fun a k =>
    (isCompact_range ((D.isCurveFamily_curve a).continuous k)).isClosed
  set C : Set D.Surface :=
    ⋃ k, (range ∘ D.curve i) k ∪ (range ∘ D.curve j) k ∪ (range ∘ D.curve l) k
  set O : Set D.Surface := ⋃ d ∈ D₀, connectedComponentIn Cᶜ d
  have hO : IsOpen O := isOpen_biUnion fun _ _ =>
    ((isClosed_iUnion_of_finite fun k =>
      ((hcl i k).union (hcl j k)).union (hcl l k)).isOpen_compl).connectedComponentIn
  set C₀ := {t : SymmetricProductSpace D.Surface D.d | ∀ p ∈ points t, p ∉ O}
  have hC₀ : IsClosed C₀ := isClosed_setOf_points_notMem hO
  have hD₀O : D₀ ⊆ O := fun q hq => mem_biUnion hq (mem_connectedComponentIn (fun h => by
    refine hoff q hq ?_
    simpa only [C, Function.comp_apply, circleSet, iUnion_union_distrib] using h))
  have huC₀ : ∀ n z, u n z ∈ C₀ := fun n z p hp hpO => by
    obtain ⟨d, hd, hpd⟩ := mem_iUnion₂.1 hpO
    obtain ⟨hW', hq, hsm, hhol⟩ := hu n
    exact Stab.notMem_points_of_triangle hpd
      ⟨univ, isOpen_univ, fun _ _ => mem_univ _, fun _ _ _ _ _ => rfl⟩ hW' hsm hhol
      (hq.symm ▸ hc₁ (σ n) d hd) z hp
  set Q := {t : SymmetricProductSpace D.Surface D.d | ∃ p ∈ points t, p ∈ K}
  have hQ : IsClosed Q := by
    rw [← SymmetricProductSpace.isQuotientMap_mk.isClosed_preimage]
    have : SymmetricProductSpace.mk ⁻¹' Q = ⋃ k, {q : Fin D.d → D.Surface | q k ∈ K} := by
      ext q
      simp [Q, SymmetricProductSpace.mem_points_mk]
    rw [this]
    exact isClosed_iUnion_of_finite fun k => hK.preimage (continuous_apply k)
  have hl : ∀ {t}, t ∈ torus (range ∘ D.curve l) → t ∉ Q := fun ht ⟨p, hp, hpK⟩ =>
    Stab.notMem_points_of_mem_torus
      (fun k hk => disjoint_left.1 hKl hpK (mem_iUnion.2 ⟨k, hk⟩)) ht hp
  -- the discs at the two ends of the edge avoid `K`
  have hline : ∀ {a : Fin N}, a ≠ l → (a = i ∨ a = j) → ∀ {Cb : ℕ → ℝ} {τ : ℝ},
      τ = 1 ∨ τ = -1 → ∀ γ, IsEndLine (torus (range ∘ D.curve l)) (torus (range ∘ D.curve a))
        e J₀ A' Cb τ γ → (∀ t s, γ t s ∈ C₀) →
      Continuous γ ∧ (∀ t s, γ t s ∉ Q) ∧ ∀ g, Tendsto γ atTop (𝓝 g) → ∀ s, g s ∉ Q := by
    intro a hal ha Cb τ hτ γ hγ hγC
    obtain ⟨Dd, p, p', hD, rfl⟩ := hγ.exists_disc (he a l hal)
    obtain ⟨hp, hp'⟩ := D.mem_of_isWhitneyDisk hD
    have hm := hγ.mem_moduliSpace hτ hJ₀.1 hD
    have hend : ∀ {t}, t ∈ torus (range ∘ D.curve a) → t ∈ torus (range ∘ D.curve l) → t ∈ C₀ := by
      intro t hta htl r hr hrO
      obtain ⟨d, hd, hrd⟩ := mem_iUnion₂.1 hrO
      have := connectedComponentIn_subset _ _ hrd
      simp only [C, mem_compl_iff, mem_iUnion, mem_union, not_exists, not_or] at this
      exact Stab.notMem_points_of_mem_torus (fun k => (this k).2) htl hr
    have hav : ∀ z, Dd z ∈ C₀ := fun z => by
      by_cases h : (z : ℂ) = -Complex.I
      · rw [hD.1 z h]; exact hend hp.1 hp.2
      by_cases h' : (z : ℂ) = Complex.I
      · rw [hD.2.1 z h']; exact hend hp'.1 hp'.2
      have hn : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
      have hττ : τ * (τ * (stripInv (z : ℂ)).im) = (stripInv (z : ℂ)).im := by
        rcases hτ with rfl | rfl <;> ring
      have := hγC (τ * (stripInv (z : ℂ)).im) ⟨_, re_stripInv_mem hn h h'⟩
      rwa [endSlice_one_apply, hττ, stripForm, Complex.re_add_im, stripMap_stripInv_of_ne hn h h',
        diskExtension, dif_pos z.2] at this
    have hdisc : ∀ z, Dd z ∉ Q := fun z ⟨q, hq, hqK⟩ =>
      forall_notMem_of_avoiding_disc hKl
        (fun r hr => (hKp a ha r hr).mono fun _ h h' =>
          (h h').imp fun _ h => ⟨hD₀O h.1, h.2⟩)
        (g := ⟨p, hp⟩) (g' := ⟨p', hp'⟩) hm hav z q hq hqK
    refine ⟨continuous_endSlice 1 τ Dd, fun t s => hdisc _, fun g hg s => ?_⟩
    rw [tendsto_nhds_unique hg (tendsto_endSlice 1 hτ Dd), ContinuousMap.const_apply]
    exact hdisc _
  -- no point in `K` near the limit time
  have hz : Tendsto (fun n => z₁ (σ (φ n))) atTop (𝓝 zl) := hzl.comp hφ.tendsto_atTop
  have hmem : ∀ n, u (φ n) (z₁ (σ (φ n))) ∈ Q := fun n => ⟨_, hp₁ _, hpK₁ _⟩
  have hend : ∀ (r : Circle) (τ : ℝ) (hτ : τ = 1 ∨ τ = -1) (L : ℝ), zl = endVertex r τ hτ →
      (∀ n, u (φ n) zl ∉ Q) →
      (∀ᶠ n in atTop, ∀ t, L ≤ t → ∀ s, endSlice r τ (u (φ n)) t s ∉ Q) → False := by
    rintro r τ hτ L rfl hvQ hL
    obtain ⟨O', hO', hOe⟩ := exists_nhds_endPoint r hτ L
    obtain ⟨n, hn, hnO⟩ := (hL.and (hz.eventually hO')).exists
    rcases hOe _ hnO with h | ⟨s, t, ht, h⟩
    · exact hvQ n (h ▸ hmem n)
    · exact hn t ht s (show u (φ n) (endPoint r τ (s, t)) ∈ Q from h ▸ hmem n)
  by_cases h₂ : (zl : ℂ) = -1
  · obtain ⟨L, hL⟩ := eventually_notMem_of_chain hch₂ hQ (fun _ => hl hy'.2) hC₀
      (fun n _ _ => huC₀ (φ n) _) (fun γ hγ hC => hline hjl (Or.inr rfl) (Or.inr rfl) γ hγ hC)
    refine hend circleNegI (-1) (Or.inr rfl) (b + L)
      (Subtype.ext (by simp [h₂, endVertex, circleNegI, Complex.I_mul_I])) (fun n => ?_) hL
    rw [(hW (φ n)).2.1 zl h₂]
    exact hl y.2.2
  by_cases h₃ : (zl : ℂ) = Complex.I
  · obtain ⟨L, hL⟩ := eventually_notMem_of_chain hch₃ hQ (fun _ => hl hv'.2) hC₀
      (fun n _ _ => huC₀ (φ n) _) (fun γ hγ hC => hline hil (Or.inl rfl) (Or.inl rfl) γ hγ hC)
    refine hend 1 1 (Or.inl rfl) (b + L)
      (Subtype.ext (by simp [h₃, endVertex])) (fun n => ?_) hL
    rw [(hW (φ n)).2.2.1 zl h₃]
    exact hl v.2.2
  have h₁ : (zl : ℂ) ≠ -Complex.I := fun h => by
    have := hzE.2.2
    rw [h] at this
    norm_num at this
  have hfin : (triangleVertices : Set ℂ).Finite := by simp [triangleVertices]
  obtain ⟨r, hr, hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((hfin.isClosed.isOpen_compl.preimage continuous_subtype_val).mem_nhds (x := zl)
      (by simp [triangleVertices, h₁, h₂, h₃]))
  have hlim : Tendsto (fun n => u (φ n) (z₁ (σ (φ n)))) atTop (𝓝 (V zl)) :=
    (hloc _ isClosed_closedBall.isCompact (disjoint_left.2 fun z hz hzv => hrs hz hzv)).tendsto_comp
      V.continuous.continuousWithinAt
      (tendsto_nhdsWithin_iff.2 ⟨hz, hz.eventually (closedBall_mem_nhds zl hr)⟩)
  exact hl (hVW.2.2.2.2.2 zl hzE.1 hzE.2.1 hzE.2.2)
    (hQ.mem_of_tendsto hlim (Eventually.of_forall hmem))

include Δ in
/-- **The times of meeting.**  A compact part of the disc off the closed edge of the third family
holds every time at which a holomorphic triangle from the two first vertices that avoids `D₀` has
a point in `K`. -/
theorem exists_compact_edge_times (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hadm : D.IsAdmissible) {D₀ : Set D.Surface} (hw : range D.w ⊆ D₀)
    (hoff : ∀ q ∈ D₀, q ∉ circleSet (D.curve i) ∪ circleSet (D.curve j) ∪ circleSet (D.curve l))
    {K : Set D.Surface} (hK : IsClosed K) (hKl : Disjoint K (circleSet (D.curve l)))
    (hKp : ∀ a, a = i ∨ a = j → ∀ p ∈ K, ∀ᶠ q in 𝓝 p,
      q ∉ circleSet (D.curve a) ∪ circleSet (D.curve l) →
        ∃ q₀ ∈ D₀, q₀ ∈ connectedComponentIn (circleSet (D.curve a) ∪ circleSet (D.curve l))ᶜ q)
    (x : D.Generator i j) (y : D.Generator j l) :
    ∃ Ω : Set ℂ, IsCompact Ω ∧ Ω ⊆ closedBall 0 1 ∧
      Disjoint Ω {z : ℂ | ‖z‖ = 1 ∧ z.re ≤ 0 ∧ 0 ≤ z.im} ∧
      ∀ (f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
        (v : SymmetricProductSpace D.Surface D.d),
        IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
          (torus (range ∘ D.curve l)) x.1 y.1 v f →
        IsHolomorphicDisk 𝓘(ℝ, Fin D.d → ℂ) StandardDisk.smulI f →
        (∀ z, ∀ r ∈ points (f z), r ∉ D₀) →
        ∀ z : closedBall (0 : ℂ) 1, (∃ p ∈ points (f z), p ∈ K) → (z : ℂ) ∈ Ω := by
  obtain ⟨W, hW, hEW, havoid⟩ :=
    exists_nhds_edge_avoiding Δ hij hjl hil hadm hw hoff hK hKl hKp x y
  refine ⟨closedBall 0 1 \ W, (isCompact_closedBall _ _).diff hW, sdiff_subset,
    disjoint_left.2 fun z hz hzE => hz.2 (hEW hzE), fun f v hf hhol hfD z ⟨p, hp, hpK⟩ =>
      ⟨z.2, fun hzW => ?_⟩⟩
  have hv : v ∈ torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve l) := by
    rw [← hf.2.2.1 ⟨Complex.I, by simp⟩ rfl]
    exact ⟨hf.2.2.2.1 _ (by simp) (by simp), hf.2.2.2.2.2 _ (by simp) (by simp) (by simp)⟩
  exact havoid ⟨v, hv⟩ (Quot.mk _ ⟨f, hf⟩)
    (fun q hq => Stab.isTriangleMultiplicity_zero_of_notMem hf fun z' h => hfD z' q h hq)
    f ⟨hf, rfl, hhol.1, hhol.2⟩ z hzW p hp hpK

end FloerTheory.BorderedUniqueness

end
