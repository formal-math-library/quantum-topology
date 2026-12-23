/-
The components of a crossing which are pairs of balls round vertices.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.AgreeAt
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.Cone
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.HalfBalls
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.OneClass

/-!
# Small components of a crossing

A three-orbifold is cut along the boundaries of balls round its vertices, which come in pairs, and
glued again crosswise.  Each pair of balls becomes a component.  Flat connections are rigid over
these components, if the bundle is twisted at the singular points.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.AreVertexCollars.isRigidOver_univ`
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric
open FurtherProofs.WebHomology (Turnover)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.AreVertexCollars

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X Y X' : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] [TopologicalSpace Y] [OrbifoldSpace I Y]
  [TopologicalSpace X'] [OrbifoldSpace I X'] {T : MetricFrame I X 3} {F : QuaternionBundle T}
  {T' : MetricFrame I Y 3} {TX : MetricFrame I X' 3} {F' : QuaternionBundle TX} {ι : Type*}
  {φ : Bool × ι → PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I
    (EuclideanSpace ℝ (Fin 3)) (Cover I X) ∞} {R : Bool × ι → ℝ}
  {u : Bool → OpenPartialHomeomorph (ℝ × Σ _ : ι, Turnover) X} {r : ℝ → ℝ}
  [OrbifoldSpace (𝓡 2) (Σ _ : ι, Turnover)] {S : MetricFrame (𝓡 2) (Σ _ : ι, Turnover) 2}
  {v : Bool → OpenPartialHomeomorph (ℝ × Σ _ : ι, Turnover) Y} {Ψ : X ≃ Y}

/-- **Flat connections are rigid** over the components of a crossing which are pairs of balls. -/
theorem isRigidOver_univ (h : F.AreVertexCollars φ R u r)
    (hΨ : Join.IsFrameCrossing S T T' u v Ψ) (hX : IsSharp I X) (hX' : IsSharp I X') {i : ι}
    {TS : MetricFrame (𝓡 2) Turnover 2} {q : OpenPartialHomeomorph Turnover (Σ _ : ι, Turnover)}
    (hq : q.source = univ) (hq' : ∀ s, q s = ⟨i, s⟩) (hqT : TS.IsPositive S q)
    {p : OpenPartialHomeomorph X' Y} (hp : p.source = univ) (hpT : TX.IsPositive T' p)
    (hpi : p.target = Ψ '' ballPair (fun k => φ k) R i)
    (hF : ∀ x ∈ singularSet I X', F'.IsTwistedAt x) : F'.IsRigidOver univ := by
  set B : Bool → Set X := fun c => (fun z => (proj (φ (c, i) z) : X)) '' ball 0 (R (c, i) / 2)
  have h0 (c : Bool) := half_pos (h.isVertexChart (c, i)).pos
  have hB (c : Bool) : B c ⊆ ballPair (fun k => φ k) R i := by
    cases c
    exacts [subset_union_of_subset_left (image_mono ball_subset_closedBall) _, subset_union_right]
  have hv (x : ℝ) (s : Turnover) : v false (x, q s) = Ψ (u (decide (0 < x)) (x, ⟨i, s⟩)) := by
    rw [hq']
    by_cases hx : 0 < x
    · rw [decide_eq_true hx, hΨ.apply_of_pos true x _ hx, Bool.not_true]
    · rw [decide_eq_false hx, hΨ.apply_of_nonpos false x _ (not_lt.1 hx)]
  have hmem (c : Bool) (x : ℝ) (s : Turnover) :
      v false (x, q s) ∈ Ψ '' B c ↔ 0 < cond c 1 (-1) * x := by
    rw [hv, Ψ.injective.mem_set_image, h.mem_image_iff]
    rcases lt_or_ge 0 x with hx | hx
    · rw [decide_eq_true hx]
      cases c <;> simp [hx, hx.le]
    · rw [decide_eq_false hx.not_gt]
      cases c <;> simp [hx]
  -- the middle sphere
  have hm (z : X) : z ∈ (fun z => (proj (φ (false, i) z) : X)) '' sphere 0 (R (false, i) / 2) ↔
      ∃ s, v false (0, q s) = Ψ z := by
    have h1 := h.range_eq false i 0
    rw [cond_false, h.apply_zero, mul_one_div] at h1
    rw [← h1]
    refine exists_congr fun s => ?_
    rw [hv, decide_eq_false (lt_irrefl _), Ψ.injective.eq_iff]
  have hvp (x : ℝ) (s : Turnover) : v false (x, q s) ∈ p.target := by
    rw [hpi]
    obtain hx | rfl | hx := lt_trichotomy x 0
    · exact image_mono (hB false) ((hmem _ _ _).2 (by simpa using hx))
    · obtain ⟨z, hz⟩ := Ψ.surjective (v false (0, q s))
      exact ⟨z, .inl (image_mono sphere_subset_closedBall ((hm z).2 ⟨s, hz.symm⟩)), hz⟩
    · exact image_mono (hB true) ((hmem _ _ _).2 (by simpa using hx))
  have hpx (x : X') : x ∈ p.source := hp.ge (mem_univ x)
  -- the collar
  let w := (((OpenPartialHomeomorph.refl ℝ).prod q).trans (v false)).trans p.symm
  have hw : w.source = univ := eq_univ_of_forall fun z =>
    ⟨⟨⟨mem_univ _, hq ▸ mem_univ _⟩, hΨ.isPair'.mem_source _ _⟩, hvp _ _⟩
  have hpw (z : ℝ × Turnover) : p (w z) = v false (z.1, q z.2) := p.right_inv (hvp z.1 z.2)
  have hwT : TS.cylinder.IsPositive TX w := ((hqT.prod (τ := .refl ℝ) contDiff_id.contDiffOn
    contDiff_id.contDiffOn fun t _ => by
      show 0 < deriv id t
      simp).trans (hΨ.isPositive' false)).trans hpT.symm
  -- the balls
  have : Nonempty X := ⟨proj (φ (false, i) 0)⟩
  have hj (c : Bool) : ∃ j : OpenPartialHomeomorph X X', T.IsPositive TX j ∧ j.source = B c ∧
      ∀ x ∈ B c, p (j x) = Ψ x := by
    have h1 (x) (hx : x ∈ B c) := hΨ.exists_isPositive x fun b s hs => by
      have h2 := ((h.mem_image_iff b c i 0 s).1 (hs ▸ hx)).2.1
      cases b <;> simp at h2
    obtain ⟨j, hj, hjΨ⟩ := MetricBundle.exists_openPartialHomeomorph
      ((h.isVertexChart (c, i)).isOpen_image isOpen_ball
        (ball_subset_ball (half_le_self (h.isVertexChart _).pos.le))) Ψ.injective.injOn
      fun x hx => (h1 x hx).imp fun _ h2 => ⟨h2.1, h2.2.1⟩
    have h2 (x) (hx : x ∈ B c) : j x ∈ p.target := by
      rw [hjΨ, hpi]
      exact mem_image_of_mem Ψ (hB c hx)
    refine ⟨j.trans p.symm, (MetricFrame.IsPositive.of_forall fun x hx => ?_).trans hpT.symm,
      (inter_eq_left.2 fun x hx => h2 x (hj.le hx)).trans hj,
      fun x hx => (p.right_inv (h2 x hx)).trans (hjΨ x)⟩
    obtain ⟨j', h3, h4, h5⟩ := h1 x (hj.le hx)
    exact ⟨j', h3, h4.trans (.of_forall fun y => (hjΨ y).symm), h5⟩
  choose j hjT hj hpj using hj
  have hjB (c : Bool) (x : X') : x ∈ j c '' B c ↔ p x ∈ Ψ '' B c := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, (hpj c y hy).symm⟩
    · rintro ⟨y, hy, hyx⟩
      exact ⟨y, hy, p.injOn (hpx _) (hpx _) ((hpj c y hy).trans hyx)⟩
  refine WebHomology.Turnover.isRigidOver_univ hw hwT (fun z hz => hF _ fun W hW hW' =>
    hz ((hwT.lift_mem_regular_iff (hw.ge (mem_univ z))).1 (hX' _ ⟨W, hW, hW'⟩)).2)
    (D := fun c => j c '' B c) (fun c => ?_) (fun c z => ?_) (disjoint_left.2 fun x hx hx' => ?_)
    fun x hx => ?_
  · refine (h.isVertexChart (c, i)).isRigidOver_map hX (h0 c)
      (half_le_self (h.isVertexChart _).pos.le) (hjT c) (hj c).ge fun x hx hxs _ => hF _ ?_
    obtain ⟨e, he, -⟩ := hjT c x ((hj c).ge hx)
    exact he.mem_singularSet_iff.2 hxs
  · rw [hjB, hpw, hmem]
  · obtain ⟨y, hy, hyx⟩ := (hjB _ _).1 hx
    obtain ⟨y', hy', hyx'⟩ := (hjB _ _).1 hx'
    obtain rfl := Ψ.injective (hyx.trans hyx'.symm)
    have h1 (c : Bool) := half_le_self (h.isVertexChart (c, i)).pos.le
    exact disjoint_left.1 (h.disjoint (i := (false, i)) (j := (true, i)) (by simp))
      (image_mono (ball_subset_ball (h1 _)) hy) (image_mono (ball_subset_ball (h1 _)) hy')
  · obtain ⟨y, ⟨z, hz, hzy⟩ | hy, hyx⟩ := hpi.le (p.map_source (hpx x))
    · rw [← ball_union_sphere] at hz
      rcases hz with hz | hz
      · exact ⟨false, (hjB _ _).2 ⟨y, ⟨z, hz, hzy⟩, hyx⟩⟩
      · obtain ⟨s, hs⟩ := (hm y).1 ⟨z, hz, hzy⟩
        refine absurd (w.map_source (hw.ge (mem_univ (0, s)))) ?_
        rwa [p.injOn (hpx _) (hpx x) ((hpw (0, s)).trans (hs.trans hyx))]
    · exact ⟨true, (hjB _ _).2 ⟨y, hy, hyx⟩⟩

end FurtherProofs.Orbifold.QuaternionBundle.AreVertexCollars
