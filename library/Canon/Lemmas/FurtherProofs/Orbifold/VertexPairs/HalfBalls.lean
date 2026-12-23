/-
Balls round the vertices of a three-orbifold which is cut open and glued crosswise.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.Strata
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.VertexChart

/-!
# Pairs of balls in a crossing

The vertices of a three-orbifold lie in disjoint balls, in pairs.  Cut the orbifold along the
boundaries of smaller balls and glue it again crosswise.  Then each pair of balls becomes a
component, and the other components have no vertices.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.AreVertexCollars`: collars in the balls.
* `FurtherProofs.Orbifold.QuaternionBundle.ballPair`: pairs of smaller balls.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.AreVertexCollars.isClopen_image`,
  `FurtherProofs.Orbifold.QuaternionBundle.AreVertexCollars.isPreconnected_image`: the pairs of
  balls.
* `FurtherProofs.Orbifold.QuaternionBundle.AreVertexCollars.isLocallyDouble_or_exists_target_eq`:
  **the components of the crossing**.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 3} {F : QuaternionBundle T}

namespace IsVertexChart

variable {φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I (EuclideanSpace ℝ (Fin 3))
  (Cover I X) ∞} {R : ℝ} (h : F.IsVertexChart φ R)
include h

/-- Points of a ball over the same point have the same distance from the vertex. -/
theorem norm_eq {v w : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ ball 0 R) (hw : w ∈ ball 0 R)
    (e : proj (φ v) = (proj (φ w) : X)) : ‖v‖ = ‖w‖ := by
  obtain ⟨σ, -, hσ⟩ := (h.proj_eq_iff hv hw).1 e
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  rw [hσ, norm_mul]
  obtain h1 | h1 := Int.units_eq_one_or (σ k) <;> simp [h1]

/-- The projection of a ball is open. -/
theorem isOpen_image {V : Set (EuclideanSpace ℝ (Fin 3))} (hV : IsOpen V) (hR : V ⊆ ball 0 R) :
    IsOpen ((fun z => (proj (φ z) : X)) '' V) := by
  rw [← image_image (g := (proj : Cover I X → X)) (f := φ)]
  exact isOpenMap_proj _ (φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hV
    (hR.trans h.source_eq.ge))

/-- The projection of a ball is continuous. -/
theorem continuousOn : ContinuousOn (fun z => (proj (φ z) : X)) (ball 0 R) :=
  continuous_proj.comp_continuousOn (h.source_eq ▸ φ.toOpenPartialHomeomorph.continuousOn)

end IsVertexChart

variable {ι Z : Type*} [TopologicalSpace Z]

/-- The disjoint balls `φ k` of radius `R k` round vertices come in pairs.  The collars `u` run
along the spheres in these balls: the first ones from the vertices outwards and the second ones
inwards. -/
structure AreVertexCollars (F : QuaternionBundle T)
    (φ : Bool × ι → PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I
      (EuclideanSpace ℝ (Fin 3)) (Cover I X) ∞) (R : Bool × ι → ℝ)
    (u : Bool → OpenPartialHomeomorph (ℝ × Σ _ : ι, Z) X) (r : ℝ → ℝ) : Prop where
  isVertexChart (k : Bool × ι) : F.IsVertexChart (φ k) (R k)
  disjoint : Pairwise (Function.onFun Disjoint fun k =>
    (fun z => (proj (φ k z) : X)) '' ball 0 (R k))
  strictMono : StrictMono r
  apply_zero : r 0 = 1 / 2
  mem_Ioo (t : ℝ) : r t ∈ Ioo 0 1
  range_eq (b : Bool) (i : ι) (t : ℝ) : range (fun s => u b (t, ⟨i, s⟩)) =
    (fun z => (proj (φ (b, i) z) : X)) '' sphere 0 (R (b, i) * r (cond b (-t) t))

/-- A pair of smaller balls, the first one with its boundary. -/
def ballPair (φ : Bool × ι → EuclideanSpace ℝ (Fin 3) → Cover I X) (R : Bool × ι → ℝ) (i : ι) :
    Set X :=
  (fun z => proj (φ (false, i) z)) '' closedBall 0 (R (false, i) / 2) ∪
    (fun z => proj (φ (true, i) z)) '' ball 0 (R (true, i) / 2)

namespace AreVertexCollars

variable {φ : Bool × ι → PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I
    (EuclideanSpace ℝ (Fin 3)) (Cover I X) ∞} {R : Bool × ι → ℝ}
  {u : Bool → OpenPartialHomeomorph (ℝ × Σ _ : ι, Z) X} {r : ℝ → ℝ}
  (h : F.AreVertexCollars φ R u r)
include h

/-- The points of the collars in the smaller balls. -/
theorem mem_image_iff (b c : Bool) (i : ι) (t : ℝ) (s : Σ _ : ι, Z) :
    u b (t, s) ∈ (fun z => (proj (φ (c, i) z) : X)) '' ball 0 (R (c, i) / 2) ↔
      c = b ∧ cond b (-t) t < 0 ∧ s.1 = i := by
  obtain ⟨j, s⟩ := s
  have h1 (k) := (h.isVertexChart k).pos
  obtain ⟨z, hz, e⟩ := (h.range_eq b j t).subset ⟨s, rfl⟩
  have hz : ‖z‖ = R (b, j) * r (cond b (-t) t) := mem_sphere_zero_iff_norm.1 hz
  have hz' : z ∈ ball 0 (R (b, j)) := by
    rw [mem_ball_zero_iff, hz]
    exact mul_lt_of_lt_one_right (h1 _) (h.mem_Ioo _).2
  have h2 : ‖z‖ < R (b, j) / 2 ↔ cond b (-t) t < 0 := by
    rw [hz, div_eq_mul_one_div, ← h.apply_zero, mul_lt_mul_iff_right₀ (h1 _),
      h.strictMono.lt_iff_lt]
  dsimp only at e
  rw [← h2, ← e]
  constructor
  · rintro ⟨w, hw, e'⟩
    have hw' : w ∈ ball 0 (R (c, i)) := ball_subset_ball (half_le_self (h1 _).le) hw
    obtain ⟨rfl, rfl⟩ : c = b ∧ i = j := by
      have h3 := h.disjoint.eq (a := (c, i)) (b := (b, j))
        (not_disjoint_iff.2 ⟨_, ⟨w, hw', e'⟩, z, hz', rfl⟩)
      exact ⟨congrArg Prod.fst h3, congrArg Prod.snd h3⟩
    rw [← (h.isVertexChart _).norm_eq hw' hz' e']
    exact ⟨rfl, mem_ball_zero_iff.1 hw, rfl⟩
  · rintro ⟨rfl, h3, rfl⟩
    exact ⟨z, mem_ball_zero_iff.2 h3, rfl⟩

private theorem mem_iUnion_iff (b : Bool) (i : ι) (t : ℝ) (s : Σ _ : ι, Z) :
    u b (t, s) ∈ ⋃ c, (fun z => (proj (φ (c, i) z) : X)) '' ball 0 (R (c, i) / 2) ↔
      cond b (-t) t < 0 ∧ s.1 = i := by
  rw [mem_iUnion]
  simp only [h.mem_image_iff, exists_eq_left]

/-- The smaller balls end at the middles of the collars. -/
private theorem closure_subset [T2Space X] (i : ι) :
    closure (⋃ c, (fun z => (proj (φ (c, i) z) : X)) '' ball 0 (R (c, i) / 2)) ⊆
      (⋃ c, (fun z => (proj (φ (c, i) z) : X)) '' ball 0 (R (c, i) / 2)) ∪
        ⋃ b, range fun s => u b (0, s) := by
  have h1 (k) := (h.isVertexChart k).pos
  have h2 : IsClosed (⋃ c, (fun z => (proj (φ (c, i) z) : X)) '' closedBall 0 (R (c, i) / 2)) :=
    isClosed_iUnion_of_finite fun c => ((isCompact_closedBall _ _).image_of_continuousOn
      ((h.isVertexChart _).continuousOn.mono
        (closedBall_subset_ball (half_lt_self (h1 _))))).isClosed
  refine (closure_minimal (iUnion_mono fun c => image_mono ball_subset_closedBall) h2).trans ?_
  rintro x hx
  obtain ⟨c, z, hz, rfl⟩ := mem_iUnion.1 hx
  obtain hz | hz := (mem_closedBall_zero_iff.1 hz).lt_or_eq
  · exact .inl (mem_iUnion.2 ⟨c, z, mem_ball_zero_iff.2 hz, rfl⟩)
  · refine .inr (mem_iUnion.2 ⟨c, ?_⟩)
    obtain ⟨s, hs⟩ := (h.range_eq c i 0).superset ⟨z, mem_sphere_zero_iff_norm.2 (by
      rw [hz]; cases c <;> simp [h.apply_zero, div_eq_mul_inv]), rfl⟩
    exact ⟨_, hs⟩

/-- The smaller balls with the middle of one collar. -/
theorem union_eq_ballPair (i : ι) :
    (⋃ c, (fun z => (proj (φ (c, i) z) : X)) '' ball 0 (R (c, i) / 2)) ∪
      (fun s => u false (0, s)) '' range (Sigma.mk i) = ballPair (fun k => φ k) R i := by
  have h1 := h.range_eq false i 0
  rw [cond_false, h.apply_zero, mul_one_div] at h1
  rw [← range_comp, ballPair, ← ball_union_sphere, image_union, ← h1, union_right_comm]
  exact congrArg (· ∪ _) ((iSup_bool_eq ..).trans (union_comm _ _))

variable {Y' : Type*} [TopologicalSpace Y'] [OrbifoldSpace I Y'] [T2Space X] {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [OrbifoldSpace I' (Σ _ : ι, Z)]
  {S : MetricFrame I' (Σ _ : ι, Z) 2} {T' : MetricFrame I Y' 3}
  {v : Bool → OpenPartialHomeomorph (ℝ × Σ _ : ι, Z) Y'} {Ψ : X ≃ Y'}
  (hΨ : Join.IsFrameCrossing S T T' u v Ψ)
include hΨ

/-- **Pairs of balls** are open and closed in the crossing. -/
theorem isClopen_image (i : ι) : IsClopen (Ψ '' ballPair (fun k => φ k) R i) := by
  have h1 {s : Σ _ : ι, Z} : s ∈ range (Sigma.mk i) ↔ s.1 = i := by
    rw [range_sigmaMk]
    exact Iff.rfl
  rw [← h.union_eq_ballPair]
  refine hΨ.isClopen_image (isOpen_iUnion fun c => (h.isVertexChart _).isOpen_image isOpen_ball
    (ball_subset_ball (half_le_self (h.isVertexChart _).pos.le))) isClopen_range_sigmaMk
      (h.closure_subset i) (fun x s => ?_) fun x s => ?_
  · rw [h.mem_iUnion_iff, h1, cond_false]
  · rw [h.mem_iUnion_iff, h1, Bool.not_false, cond_true, neg_lt_zero]

omit [T2Space X] in
/-- **Pairs of balls** become connected. -/
theorem isPreconnected_image [PreconnectedSpace Z] (i : ι) :
    IsPreconnected (Ψ '' ballPair (fun k => φ k) R i) := by
  set B : Bool → Set X := fun c => (fun z => (proj (φ (c, i) z) : X)) '' ball 0 (R (c, i) / 2)
  have hs (x : ℝ) (s : Z) : v false (x, ⟨i, s⟩) = Ψ (u (decide (0 < x)) (x, ⟨i, s⟩)) := by
    by_cases hx : 0 < x
    · rw [decide_eq_true hx, hΨ.apply_of_pos true x _ hx, Bool.not_true]
    · rw [decide_eq_false hx, hΨ.apply_of_nonpos false x _ (not_lt.1 hx)]
  set V : Set Y' := v false '' (univ ×ˢ range (Sigma.mk i))
  have hV : IsPreconnected V := by
    refine (isPreconnected_univ.prod (isPreconnected_range continuous_sigmaMk)).image _ ?_
    exact (v false).continuousOn.mono fun p _ => hΨ.isPair'.mem_source _ _
  have hBc (c : Bool) : IsPreconnected (Ψ '' B c) := by
    have h1 := (h.isVertexChart (c, i)).pos
    refine ((convex_ball _ _).isPreconnected.image _ ((h.isVertexChart _).continuousOn.mono
      (ball_subset_ball (half_le_self h1.le)))).image _ fun y hy => ?_
    obtain ⟨j, hj, h2, -⟩ := hΨ.exists_isPositive y fun b s e => by
      have h3 := (h.mem_image_iff b c i 0 s).1 (e ▸ hy)
      cases b <;> simp at h3
    exact ((j.continuousAt hj).congr h2).continuousWithinAt
  obtain ⟨s₀⟩ : Nonempty Z := by
    obtain ⟨z, hz⟩ := NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin 3))).2
      (mul_pos (h.isVertexChart (false, i)).pos (h.mem_Ioo 0).1).le
    obtain ⟨s, -⟩ := (h.range_eq false i 0).superset ⟨z, hz, rfl⟩
    exact ⟨s⟩
  have hVB (c : Bool) : (V ∩ Ψ '' B c).Nonempty := by
    refine ⟨v false (cond c 1 (-1), ⟨i, s₀⟩), ⟨_, ⟨mem_univ _, s₀, rfl⟩, rfl⟩, ?_⟩
    rw [hs, Ψ.injective.mem_set_image, h.mem_image_iff]
    cases c <;> norm_num
  have h1 : Ψ '' ((⋃ c, B c) ∪ (fun s => u false (0, s)) '' range (Sigma.mk i)) =
      Ψ '' B false ∪ V ∪ Ψ '' B true := by
    refine subset_antisymm ?_ (union_subset (union_subset ?_ ?_) ?_)
    · rintro _ ⟨y, hy | ⟨_, ⟨s, rfl⟩, rfl⟩, rfl⟩
      · obtain ⟨c, hy⟩ := mem_iUnion.1 hy
        cases c
        exacts [.inl (.inl ⟨y, hy, rfl⟩), .inr ⟨y, hy, rfl⟩]
      · refine .inl (.inr ⟨(0, ⟨i, s⟩), ⟨mem_univ _, s, rfl⟩, ?_⟩)
        rw [hs, decide_eq_false (lt_irrefl _)]
    · exact image_mono (subset_union_of_subset_left (subset_iUnion B false) _)
    · rintro _ ⟨⟨x, _⟩, ⟨-, s, rfl⟩, rfl⟩
      rw [hs]
      refine mem_image_of_mem Ψ ?_
      obtain hx | rfl | hx := lt_trichotomy x 0
      · refine .inl ((h.mem_iUnion_iff _ _ _ _).2 ⟨?_, rfl⟩)
        rwa [decide_eq_false hx.not_gt]
      · exact .inr ⟨_, ⟨s, rfl⟩, by rw [decide_eq_false (lt_irrefl _)]⟩
      · refine .inl ((h.mem_iUnion_iff _ _ _ _).2 ⟨?_, rfl⟩)
        rwa [decide_eq_true hx, cond_true, neg_lt_zero]
    · exact image_mono (subset_union_of_subset_left (subset_iUnion B true) _)
  rw [← h.union_eq_ballPair, h1]
  exact .union' ((hVB true).mono (inter_subset_inter_left _ subset_union_right))
    (.union' ((hVB false).mono (inter_comm _ _).subset) (hBc false) hV) (hBc true)

/-- **The components of the crossing** are pairs of balls, or they have no vertices. -/
theorem isLocallyDouble_or_exists_target_eq [I.Boundaryless] [Finite ι] [PreconnectedSpace Z]
    (hv : ∀ x, ¬IsDoubleAt I (lift x : Cover I X) → ∃ k, proj (φ k 0) = x) {X' : Type*}
    [TopologicalSpace X'] [OrbifoldSpace I X'] [ConnectedSpace X'] {TX : MetricFrame I X' 3}
    {p : OpenPartialHomeomorph X' Y'} (hp : p.source = univ) (hp' : IsClosed p.target)
    (hpT : TX.IsPositive T' p) :
    IsLocallyDouble I X' ∨ ∃ i, p.target = Ψ '' ballPair (fun k => φ k) R i := by
  have ht : IsPreconnected p.target := by
    rw [← p.image_source_eq_target, hp]
    exact isPreconnected_univ.image _ (hp ▸ p.continuousOn)
  by_cases hi : ∃ i, (p.target ∩ Ψ '' ballPair (fun k => φ k) R i).Nonempty
  · obtain ⟨i, hi⟩ := hi
    refine .inr ⟨i, subset_antisymm (ht.subset_isClopen (h.isClopen_image hΨ i) hi) ?_⟩
    exact (h.isPreconnected_image hΨ i).subset_isClopen ⟨hp', p.open_target⟩
      (hi.mono (inter_comm _ _).subset)
  · push Not at hi
    obtain ⟨x⟩ : Nonempty X' := inferInstance
    refine .inl (hΨ.isLocallyDouble_part (A := ⋃ i, ballPair (fun k => φ k) R i) ?_
      (fun y hy => ?_) hp hpT (x := x) ?_)
    · rw [image_iUnion]
      exact isClopen_iUnion_of_finite (h.isClopen_image hΨ)
    · by_contra hy'
      obtain ⟨⟨c, i⟩, rfl⟩ := hv y hy'
      have h1 := half_pos (h.isVertexChart (c, i)).pos
      refine hy (mem_iUnion.2 ⟨i, ?_⟩)
      cases c
      exacts [.inl ⟨0, mem_closedBall_self h1.le, rfl⟩, .inr ⟨0, mem_ball_self h1, rfl⟩]
    · rw [image_iUnion, mem_iUnion]
      exact fun ⟨i, hx⟩ => (hi i).subset ⟨p.map_source (hp ▸ mem_univ x), hx⟩

end AreVertexCollars

end FurtherProofs.Orbifold.QuaternionBundle
