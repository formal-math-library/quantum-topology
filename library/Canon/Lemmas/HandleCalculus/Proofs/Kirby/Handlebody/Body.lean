/-
The hollowed trace inside the thickening.
-/
import Canon.Bridge.Proofs.Kirby.DotTorus
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Handlebody.Thickening
import Canon.Lemmas.Kirby.DottedBasic

/-!
# The handlebody with corners

For tubes of undotted components that avoid the closed neighbourhoods of the flat discs, the hollow
ball and the bidiscs of a thickening form a compact set, the copy of the hollowed trace.  Near the
tori where faces meet this set is given in the coordinates of a handle or of a dot by the two
radii.

## Main definitions

* `Handlebody.IsHollowData T f S ε`: the undotted tubes avoid the closed dot neighbourhoods.
* `Handlebody.IsHollowRadius T f S ε δ`: how close to the tori the coordinates are good.
* `Handlebody.Thickening.body`, `Handlebody.Thickening.traceMap`: the set and the map of the trace.
* `Handlebody.dotCoords a ε`: coordinates at the torus of a dot.

## Main results

* `Handlebody.Thickening.exists_closedEmbedding`: the copy of the hollowed trace.
* `Handlebody.Thickening.handle_mem_body_iff`, `Handlebody.Thickening.ball_dotCoords_mem_body_iff`,
  `Handlebody.Thickening.eventually_ball_mem_body_iff`: the body near its faces.
-/

noncomputable section

open Set Metric Filter Function
open scoped Manifold ContDiff Topology

open Kirby

namespace HandleCalculus.Handlebody

variable {n m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {T : Knot.Tube L} {f : Fin m ↪ Fin n} {S : Set ℂ} {ε δ : ℝ}

/-- The centres and the radius form a configuration of discs, and the whole tube of each listed
component is farther than the radius from every centre in the second coordinate. -/
structure IsHollowData (T : Knot.Tube L) (f : Fin m ↪ Fin n) (S : Set ℂ) (ε : ℝ) : Prop where
  isDotConfiguration : IsDotConfiguration S ε
  lt_dist : ∀ j, ∀ p : ℝ × ℂ, ∀ a ∈ S,
    ε < ‖secondCoord (T (f j) p : EuclideanSpace ℝ (Fin 4)) - a‖

/-- Within the distance `δ` of the tori the collars of the handles and the neighbourhoods of the
discs stay apart. -/
structure IsHollowRadius (T : Knot.Tube L) (f : Fin m ↪ Fin n) (S : Set ℂ) (ε δ : ℝ) : Prop where
  pos : 0 < δ
  le : δ ≤ 1 / 8
  collar : ∀ j, ∀ q : ℂ × ℂ, |‖q.1‖ - 1| < δ → ‖q.2‖ ≤ 9 / 8 → ∀ a ∈ S,
    ε + δ < ‖secondCoord (collarMap T (f j) q) - a‖
  inside : ∀ a ∈ S, ‖a‖ + ε + δ < 1
  separated : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 2 * (ε + δ) < ‖a - b‖

/-- The coordinates at the torus of a dot: `(u, v)` goes to the point over `a + ε v` with first
disc coordinate `u`. -/
def dotCoords (a : ℂ) (ε : ℝ) (q : ℂ × ℂ) : EuclideanSpace ℝ (Fin 4) :=
  overDisc (q.1, a + ε * q.2)

/-- The second coordinate of a point in the coordinates of a dot. -/
theorem secondCoord_dotCoords (a : ℂ) (ε : ℝ) (q : ℂ × ℂ) :
    secondCoord (dotCoords a ε q) = a + ε * q.2 := rfl

/-- A small radius is good. -/
theorem IsHollowData.exists_isHollowRadius (h : IsHollowData T f S ε) :
    ∃ δ, IsHollowRadius T f S ε δ := by
  obtain ⟨hS, -, hin, hsep⟩ := h.isDotConfiguration
  have hQ : IsCompact (sphere (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) (9 / 8)) :=
    (isCompact_sphere _ _).prod (isCompact_closedBall _ _)
  have hC : ∀ j : Fin m, ∀ a ∈ S, ∀ᶠ x : ℝ × ℝ in 𝓝 (0, 1),
      ∀ q ∈ sphere (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) (9 / 8),
        ε + x.1 < ‖secondCoord (collarMap T (f j) (x.2 • q.1, q.2)) - a‖ := fun j a ha => by
    refine hQ.eventually_forall_of_forall_eventually fun q hq => ?_
    have hq1 : ‖q.1‖ = 1 := mem_sphere_zero_iff_norm.1 hq.1
    have h0 : q.1 ≠ 0 := norm_ne_zero_iff.1 (hq1.trans_ne one_ne_zero)
    have hc : ContinuousAt (fun z : (ℝ × ℝ) × ℂ × ℂ =>
        ‖secondCoord (collarMap T (f j) (z.1.2 • z.2.1, z.2.2)) - a‖ - (ε + z.1.1))
        ((0, 1), q) := by
      have h1 : ContinuousAt (collarMap T (f j))
          ((fun z : (ℝ × ℝ) × ℂ × ℂ => (z.1.2 • z.2.1, z.2.2)) ((0, 1), q)) := by
        simp only [one_smul]
        exact (contDiffAt_collarMap T (f j) h0).continuousAt
      exact ((continuous_secondCoord.continuousAt.comp (h1.comp (f := fun z : (ℝ × ℝ) × ℂ × ℂ =>
        (z.1.2 • z.2.1, z.2.2)) (Continuous.continuousAt (by fun_prop)))).sub
          continuousAt_const).norm.sub (Continuous.continuousAt (by fun_prop))
    have hpos : 0 < ‖secondCoord (collarMap T (f j) ((1 : ℝ) • q.1, q.2)) - a‖ - (ε + 0) := by
      rw [one_smul, add_zero, sub_pos, collarMap, hq1, show (2 : ℝ) - 1 = 1 by norm_num, one_smul]
      exact h.lt_dist j _ a ha
    filter_upwards [hc.eventually (eventually_gt_nhds hpos)] with z hz
    linarith
  have hC' : ∀ᶠ x : ℝ × ℝ in 𝓝 (0, 1), ∀ j : Fin m, ∀ a ∈ S,
      ∀ q ∈ sphere (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) (9 / 8),
        ε + x.1 < ‖secondCoord (collarMap T (f j) (x.2 • q.1, q.2)) - a‖ :=
    eventually_all.2 fun j => hS.eventually_all.2 (hC j)
  obtain ⟨η, hη, hηs⟩ := Metric.eventually_nhds_iff.1 hC'
  have hev : ∀ᶠ δ : ℝ in 𝓝 0, δ < η ∧ δ < 1 / 8 ∧ (∀ a ∈ S, ‖a‖ + ε + δ < 1) ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 2 * (ε + δ) < ‖a - b‖ := by
    refine (eventually_lt_nhds hη).and ((eventually_lt_nhds (by norm_num)).and
      ((hS.eventually_all.2 fun a ha => ?_).and (hS.eventually_all.2 fun a ha =>
        hS.eventually_all.2 fun b hb => ?_)))
    · exact (Continuous.tendsto' (by fun_prop) 0 _ (add_zero (‖a‖ + ε))).eventually_lt_const
        (hin a ha)
    · by_cases hab : a = b
      · exact Eventually.of_forall fun _ h => absurd hab h
      · have h2 : Continuous fun δ : ℝ => 2 * (ε + δ) := by fun_prop
        refine ((h2.tendsto' 0 _ (show 2 * (ε + 0) = 2 * ε by ring)).eventually_lt_const
          (hsep a ha b hb hab)).mono ?_
        exact fun _ h _ => h
  obtain ⟨δ, ⟨hδη, hδ8, hδi, hδs⟩, hδ0⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  refine ⟨δ, hδ0, hδ8.le, fun j q hq hb a ha => ?_, hδi, hδs⟩
  have hn : ‖q.1‖ ≠ 0 := by have := abs_lt.1 hq; linarith [this.1]
  have hx : dist (δ, ‖q.1‖) ((0, 1) : ℝ × ℝ) < η := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hδ0]
    exact ⟨hδη, hq.trans hδη⟩
  have h1 := hηs hx j a ha (‖q.1‖⁻¹ • q.1, q.2)
    ⟨mem_sphere_zero_iff_norm.2 (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]),
      mem_closedBall_zero_iff.2 hb⟩
  rwa [smul_inv_smul₀ hn, Prod.mk.eta] at h1

namespace Thickening

variable (Θ : Thickening T f)

/-- The hollow ball and the bidiscs in the thickening. -/
def body (S : Set ℂ) (ε : ℝ) : Set Θ.space.carrier :=
  Θ.ball '' hollowBall S ε ∪ ⋃ j, Θ.handle j '' (closedBall 0 1 ×ˢ closedBall 0 1)

/-- A point of the closed bidisc lies in the open bidisc of radii `5/4`. -/
theorem _root_.HandleCalculus.Handlebody.mem_handleBox_of_mem_bidisc {q : ℂ × ℂ}
    (hq : q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) : q ∈ handleBox :=
  ⟨closedBall_subset_ball (by norm_num) hq.1, closedBall_subset_ball (by norm_num) hq.2⟩

/-- A point of the closed unit ball lies in the open ball of radius `5/4`. -/
theorem _root_.HandleCalculus.Handlebody.mem_ball_of_norm_le_one {p : EuclideanSpace ℝ (Fin 4)}
    (hp : ‖p‖ ≤ 1) :
    p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) (5 / 4) :=
  mem_ball_zero_iff.2 (by linarith)

/-- A point of the closed ball equal to a point of a closed bidisc lies on the attaching part,
where the two agree. -/
theorem eq_of_ball_eq_handle {p : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ ≤ 1) {j : Fin m}
    {q : ℂ × ℂ} (hq : q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1)
    (h : Θ.ball p = Θ.handle j q) : ‖q.1‖ = 1 ∧ collarMap T (f j) q = p := by
  obtain ⟨hs, e⟩ := (Θ.ball_eq_handle_iff j p (mem_ball_of_norm_le_one hp) q
    (mem_handleBox_of_mem_bidisc hq)).1 h
  refine ⟨le_antisymm (mem_closedBall_zero_iff.1 hq.1) ?_, e⟩
  rw [← e, norm_collarMap T (f j) (by linarith [hs.2])] at hp
  linarith

/-- The map of the trace. -/
def traceMap : Trace (fun j => attachingMap T (f j)) → Θ.space.carrier :=
  Quot.lift (Sum.elim (fun p => Θ.ball p) fun x => Θ.handle x.1 ((x.2.1 : ℂ), (x.2.2 : ℂ))) (by
    rintro _ _ ⟨j, a, b, rfl, rfl⟩
    refine (Θ.ball_eq_handle_iff j _ (mem_ball_of_norm_le_one
      (mem_sphere_zero_iff_norm.1 (attachingMap T (f j) (a, b)).2).le) _
      (mem_handleBox_of_mem_bidisc (q := ((a : ℂ), (b : ℂ)))
        ⟨mem_closedBall_zero_iff.2 a.norm_coe.le, b.2⟩)).2
      ⟨mem_shell_of_norm_eq_one a.norm_coe, collarMap_of_norm_eq_one T (f j) a b⟩)

/-- The map of the trace is continuous. -/
theorem continuous_traceMap : Continuous Θ.traceMap := by
  refine continuous_quot_lift _ (continuous_sum_dom.2 ⟨?_, ?_⟩)
  · exact continuous_iff_continuousAt.2 fun p =>
      ((Θ.isLocalDiffeomorphAt_ball p (mem_ball_of_norm_le_one
        (mem_closedBall_zero_iff.1 p.2))).contMDiffAt.continuousAt).comp
          continuous_subtype_val.continuousAt
  · refine continuous_prod_of_discrete_left.2 fun j => continuous_iff_continuousAt.2 fun q => ?_
    exact ((Θ.isLocalDiffeomorphAt_handle j _ (mem_handleBox_of_mem_bidisc
      (q := ((q.1 : ℂ), (q.2 : ℂ))) ⟨q.1.2, q.2.2⟩)).contMDiffAt.continuousAt).comp
        (f := fun q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 => ((q.1 : ℂ), (q.2 : ℂ)))
        (Continuous.continuousAt (by fun_prop))

/-- The map of the trace is injective. -/
theorem injective_traceMap : Injective Θ.traceMap := by
  have key : ∀ p j q, Θ.traceMap (Trace.ball _ p) = Θ.traceMap (Trace.handle _ j q) →
      Trace.ball (fun j => attachingMap T (f j)) p = Trace.handle _ j q := fun p j q e => by
    obtain ⟨h1, h2⟩ := Θ.eq_of_ball_eq_handle (mem_closedBall_zero_iff.1 p.2)
      (q := ((q.1 : ℂ), (q.2 : ℂ))) ⟨q.1.2, q.2.2⟩ e
    refine (Trace.ball_eq_handle_iff _).2 ⟨h1, Subtype.ext ?_⟩
    rw [Trace.attach_of_norm_eq_one _ (q := (j, q)) h1, ← h2]
    exact collarMap_of_norm_eq_one T (f j) ⟨_, mem_sphere_zero_iff_norm.2 h1⟩ q.2
  intro x y e
  rcases Trace.exists_ball_or_handle _ x with ⟨p, rfl⟩ | ⟨i, q, rfl⟩ <;>
    rcases Trace.exists_ball_or_handle _ y with ⟨p', rfl⟩ | ⟨j, q', rfl⟩
  · exact congrArg _ (Subtype.ext (Θ.injOn_ball (mem_ball_of_norm_le_one
      (mem_closedBall_zero_iff.1 p.2)) (mem_ball_of_norm_le_one
        (mem_closedBall_zero_iff.1 p'.2)) e))
  · exact key p j q' e
  · exact (key p' i q e.symm).symm
  · obtain ⟨rfl, h2⟩ := Θ.handle_eq i j _ (mem_handleBox_of_mem_bidisc
      (q := ((q.1 : ℂ), (q.2 : ℂ))) ⟨q.1.2, q.2.2⟩) _ (mem_handleBox_of_mem_bidisc
      (q := ((q'.1 : ℂ), (q'.2 : ℂ))) ⟨q'.1.2, q'.2.2⟩) e
    exact congrArg _ (Prod.ext (Subtype.ext (congrArg Prod.fst h2))
      (Subtype.ext (congrArg Prod.snd h2)))

variable {Θ}

/-- The attaching maps take their values in the hollow ball. -/
theorem _root_.HandleCalculus.Handlebody.IsHollowData.attachingMap_mem (h : IsHollowData T f S ε)
    (j : Fin m)
    (p : Circle × closedBall (0 : ℂ) 1) :
    (attachingMap T (f j) p : EuclideanSpace ℝ (Fin 4)) ∈ hollowBall S ε :=
  ⟨(mem_sphere_zero_iff_norm.1 (attachingMap T (f j) p).2).le,
    fun a ha => (h.lt_dist j _ a ha).le⟩

variable (Θ)

/-- The image of the hollowed trace is the body. -/
theorem image_hollow (h : IsHollowData T f S ε) :
    Θ.traceMap '' Trace.hollow (fun j => attachingMap T (f j)) S ε = Θ.body S ε := by
  rw [Trace.hollow_eq_image _ S ε h.attachingMap_mem, image_union, image_union, body]
  congr 1
  · ext y
    simp only [mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
      exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, ⟨_, ⟨⟨p, mem_closedBall_zero_iff.2 hp.1⟩, hp, rfl⟩, rfl⟩, rfl⟩
  · ext y
    simp only [mem_image, mem_range, mem_iUnion]
    constructor
    · rintro ⟨_, ⟨_, ⟨⟨j, q⟩, rfl⟩, rfl⟩, rfl⟩
      exact ⟨j, ((q.1 : ℂ), (q.2 : ℂ)), ⟨q.1.2, q.2.2⟩, rfl⟩
    · rintro ⟨j, q, hq, rfl⟩
      exact ⟨_, ⟨_, ⟨(j, ⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩), rfl⟩, rfl⟩, rfl⟩

/-- The map of the trace is a closed embedding of the hollowed trace with image the body, which is
compact. -/
theorem exists_closedEmbedding (h : IsHollowData T f S ε) :
    Topology.IsClosedEmbedding (fun x : Trace.hollow (fun j => attachingMap T (f j)) S ε =>
        Θ.traceMap x) ∧
      range (fun x : Trace.hollow (fun j => attachingMap T (f j)) S ε => Θ.traceMap x) =
        Θ.body S ε ∧ IsCompact (Θ.body S ε) := by
  have hc : CompactSpace (Trace.hollow (fun j => attachingMap T (f j)) S ε) :=
    isCompact_iff_compactSpace.1 (Trace.isCompact_hollow _ S ε h.attachingMap_mem)
  have hcont : Continuous fun x : Trace.hollow (fun j => attachingMap T (f j)) S ε =>
      Θ.traceMap x := Θ.continuous_traceMap.comp continuous_subtype_val
  have he : range (fun x : Trace.hollow (fun j => attachingMap T (f j)) S ε => Θ.traceMap x) =
      Θ.body S ε := by
    rw [← Θ.image_hollow h, image_eq_range]
  exact ⟨hcont.isClosedEmbedding fun x y e => Subtype.ext (Θ.injective_traceMap e), he,
    he ▸ isCompact_range hcont⟩

/-- The points of the body on its faces. -/
theorem mem_image_hollowBoundary_iff (h : IsHollowData T f S ε) {y : Θ.space.carrier} :
    y ∈ Θ.traceMap '' Trace.hollowBoundary (fun j => attachingMap T (f j)) S ε ↔
      (∃ j, ∃ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1,
        ‖q.2‖ = 1 ∧ Θ.handle j q = y) ∨
      ∃ p ∈ hollowSphere S ε, Θ.ball p = y ∧ ∀ j, ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ
        closedBall (0 : ℂ) 1, ‖q.2‖ < 1 → Θ.handle j q ≠ y := by
  constructor
  · rintro ⟨x, ⟨hx, (⟨p, hp, rfl⟩ | hx') | ⟨p, ⟨a, ha, hpa⟩, rfl⟩⟩, rfl⟩
    · refine Or.inr ⟨(p : EuclideanSpace ℝ (Fin 4)),
        ⟨hx ⟨p, sphere_subset_closedBall p.2⟩ rfl, Or.inl (mem_sphere_zero_iff_norm.1 p.2)⟩, rfl,
        fun j q hq hq2 e => ?_⟩
      have e' : Θ.ball (p : EuclideanSpace ℝ (Fin 4)) = Θ.handle j q := e.symm
      obtain ⟨h1, h2⟩ := Θ.eq_of_ball_eq_handle (mem_sphere_zero_iff_norm.1 p.2).le hq e'
      refine hp j ⟨q.1, mem_sphere_zero_iff_norm.2 h1⟩ ⟨q.2, hq.2⟩ hq2 (Subtype.ext ?_)
      rw [collarMap, h1, show (2 : ℝ) - 1 = 1 by norm_num, one_smul] at h2
      exact h2
    · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hx'
      exact Or.inl ⟨j, ((q.1 : ℂ), (q.2 : ℂ)), ⟨q.1.2, q.2.2⟩, hq, rfl⟩
    · refine Or.inr ⟨(p : EuclideanSpace ℝ (Fin 4)), ⟨hx p rfl, Or.inr ⟨a, ha, hpa⟩⟩, rfl,
        fun j q hq _ e => ?_⟩
      obtain ⟨h1, h2⟩ := Θ.eq_of_ball_eq_handle (mem_closedBall_zero_iff.1 p.2) hq e.symm
      refine (h.lt_dist j (Complex.arg q.1, q.2) a ha).ne' ?_
      rw [← h2, collarMap, h1, show (2 : ℝ) - 1 = 1 by norm_num, one_smul] at hpa
      exact hpa
  · rintro (⟨j, q, hq, hq2, rfl⟩ | ⟨p, ⟨hp, hp'⟩, rfl, hno⟩)
    · refine ⟨Trace.handle _ j (⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩), ⟨?_, Or.inl (Or.inr
        (mem_iUnion.2 ⟨j, _, hq2, rfl⟩))⟩, rfl⟩
      rw [Trace.hollow_eq_image _ S ε h.attachingMap_mem]
      exact ⟨Sum.inr (j, ⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩), Or.inr ⟨_, rfl⟩, rfl⟩
    · refine ⟨Trace.ball _ ⟨p, mem_closedBall_zero_iff.2 hp.1⟩, ⟨fun p' e => ?_, ?_⟩, rfl⟩
      · rw [Trace.ball_injective _ e]
        exact hp
      rcases hp' with hp1 | ⟨a, ha, hpa⟩
      · refine Or.inl (Or.inl ⟨⟨p, mem_sphere_zero_iff_norm.2 hp1⟩, fun j a b hb e => ?_, rfl⟩)
        refine hno j ((a : ℂ), (b : ℂ)) ⟨mem_closedBall_zero_iff.2 a.norm_coe.le, b.2⟩ hb ?_
        have e' : (attachingMap T (f j) (a, b) : EuclideanSpace ℝ (Fin 4)) = p :=
          congrArg Subtype.val e
        rw [← e']
        exact congrArg Θ.traceMap (Trace.ball_tube (fun j => attachingMap T (f j)) j a b).symm
      · exact Or.inr ⟨_, ⟨a, ha, hpa⟩, rfl⟩

variable (hr : IsHollowRadius T f S ε δ)

include hr in
/-- Near the attaching part and over the inside of the first disc, a point of a handle lies in
the body exactly where `1 ≤ ‖a‖` or `‖b‖ ≤ 1`. -/
theorem handle_mem_body_iff {j : Fin m} {q : ℂ × ℂ} (hq : q ∈ handleBox)
    (hz : ‖q.1‖ < 1 ∨ |‖q.1‖ - 1| < δ ∧ ‖q.2‖ ≤ 9 / 8) :
    Θ.handle j q ∈ Θ.body S ε ↔ 1 ≤ ‖q.1‖ ∨ ‖q.2‖ ≤ 1 := by
  constructor
  · rintro (⟨p, hp, e⟩ | h)
    · obtain ⟨hs, e'⟩ := (Θ.ball_eq_handle_iff j p (mem_ball_of_norm_le_one hp.1) q hq).1 e
      left
      have := hp.1
      rw [← e', norm_collarMap T (f j) (by linarith [hs.2])] at this
      linarith
    · obtain ⟨i, q', hq', e⟩ := mem_iUnion.1 h
      obtain ⟨-, rfl⟩ := Θ.handle_eq i j q' (mem_handleBox_of_mem_bidisc hq') q hq e
      exact Or.inr (mem_closedBall_zero_iff.1 hq'.2)
  · intro h
    by_cases h1 : 1 ≤ ‖q.1‖
    · obtain ⟨hz1, hz2⟩ := hz.resolve_left (not_lt.2 h1)
      have hd := hr.le
      have hab := abs_lt.1 hz1
      have hs : q ∈ shell := ⟨by linarith, by linarith [hab.2]⟩
      have hn : ‖collarMap T (f j) q‖ = 2 - ‖q.1‖ := norm_collarMap T (f j) (by linarith [hs.2])
      have hp : collarMap T (f j) q ∈ hollowBall S ε :=
        ⟨by linarith, fun a ha => by linarith [hr.collar j q hz1 hz2 a ha, hr.pos]⟩
      exact Or.inl ⟨_, hp,
        (Θ.ball_eq_handle_iff j _ (mem_ball_of_norm_le_one hp.1) q hq).2 ⟨hs, rfl⟩⟩
    · exact Or.inr (mem_iUnion.2 ⟨j, q, ⟨mem_closedBall_zero_iff.2 (le_of_not_ge h1),
        mem_closedBall_zero_iff.2 (h.resolve_left h1)⟩, rfl⟩)

include hr in
/-- Near the torus of a dot a point lies in the body exactly where `‖u‖ ≤ 1 ≤ ‖v‖`. -/
theorem ball_dotCoords_mem_body_iff (h : IsHollowData T f S ε) {a : ℂ} (ha : a ∈ S) {q : ℂ × ℂ}
    (h1 : |‖q.1‖ - 1| < δ) (h2 : |‖q.2‖ - 1| < δ) :
    dotCoords a ε q ∈ Metric.ball 0 (5 / 4) ∧
      (Θ.ball (dotCoords a ε q) ∈ Θ.body S ε ↔ ‖q.1‖ ≤ 1 ∧ 1 ≤ ‖q.2‖) := by
  obtain ⟨-, hε, hin, -⟩ := h.isDotConfiguration
  have hd := hr.le
  have hab := abs_lt.1 h1
  have hab2 := abs_lt.1 h2
  have hwa : ‖secondCoord (dotCoords a ε q) - a‖ = ε * ‖q.2‖ := by
    rw [secondCoord_dotCoords, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hε.le]
  have hε1 : ε < 1 := by linarith [hin a ha, norm_nonneg a]
  have hnear : ε * ‖q.2‖ < ε + δ := by nlinarith
  have hw : ‖a + ε * q.2‖ < 1 := by
    have := norm_add_le a (ε * q.2)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le] at this
    linarith [hr.inside a ha]
  have hsq : ‖dotCoords a ε q‖ ^ 2 =
      (1 - ‖a + ε * q.2‖ ^ 2) * ‖q.1‖ ^ 2 + ‖a + ε * q.2‖ ^ 2 := norm_overDisc_sq hw.le
  have hw0 := norm_nonneg (a + ε * q.2)
  have hw2 : 0 < 1 - ‖a + ε * q.2‖ ^ 2 := by nlinarith
  have hp1 : ‖dotCoords a ε q‖ < 1 + δ := by
    refine (sq_lt_sq₀ (norm_nonneg _) (by linarith [hr.pos])).1 ?_
    rw [hsq]
    have : ‖q.1‖ ^ 2 < (1 + δ) ^ 2 := by nlinarith [hab.2, norm_nonneg q.1]
    have h3 : (1 : ℝ) ≤ (1 + δ) ^ 2 := by nlinarith [hr.pos]
    nlinarith [mul_lt_mul_of_pos_left this hw2,
      mul_nonneg (sq_nonneg ‖a + ε * q.2‖) (sub_nonneg.2 h3)]
  have hp : dotCoords a ε q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) (5 / 4) :=
    mem_ball_zero_iff.2 (by linarith)
  refine ⟨hp, ?_, fun h' => Or.inl ⟨_,
    ⟨norm_overDisc_le_one (q := (q.1, a + ε * q.2)) h'.1 hw.le, fun b hb => ?_⟩, rfl⟩⟩
  · rintro (⟨p', hp', e⟩ | hh)
    · obtain rfl := Θ.injOn_ball (mem_ball_of_norm_le_one hp'.1) hp e
      refine ⟨le_of_not_gt fun hu => ?_, le_of_not_gt fun hv => ?_⟩
      · have hu2 : 1 < ‖q.1‖ ^ 2 := by nlinarith
        have := (sq_le_one_iff₀ (norm_nonneg _)).2 hp'.1
        rw [hsq] at this
        nlinarith [mul_lt_mul_of_pos_left hu2 hw2]
      · have := hp'.2 a ha
        rw [hwa] at this
        nlinarith
    · obtain ⟨j, q', hq', e⟩ := mem_iUnion.1 hh
      obtain ⟨hs, e'⟩ := (Θ.ball_eq_handle_iff j _ hp q'
        (mem_handleBox_of_mem_bidisc hq')).1 e.symm
      exfalso
      have hx : 1 - δ < ‖q'.1‖ := by
        rw [← e', norm_collarMap T (f j) (by linarith [hs.2])] at hp1
        linarith
      have := hr.collar j q' (abs_lt.2 ⟨by linarith,
        by linarith [mem_closedBall_zero_iff.1 hq'.1, hr.pos]⟩)
        ((mem_closedBall_zero_iff.1 hq'.2).trans (by norm_num)) a ha
      rw [e', hwa] at this
      linarith
  · show ε ≤ ‖secondCoord (dotCoords a ε q) - b‖
    rcases eq_or_ne b a with rfl | hne
    · rw [hwa]
      nlinarith [h'.2]
    · have hs := hr.separated a ha b hb hne.symm
      have htri := norm_sub_le_norm_sub_add_norm_sub a (secondCoord (dotCoords a ε q)) b
      rw [norm_sub_rev a (secondCoord (dotCoords a ε q)), hwa] at htri
      linarith [hr.pos]

/-- Near a point of the ball that is in no bidisc the body is the hollow ball. -/
theorem eventually_ball_mem_body_iff {p : EuclideanSpace ℝ (Fin 4)}
    (hp : p ∈ Metric.ball 0 (5 / 4))
    (hno : ∀ j, ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1, Θ.handle j q ≠ Θ.ball p) :
    ∀ᶠ x in 𝓝 p, Θ.ball x ∈ Θ.body S ε ↔ x ∈ hollowBall S ε := by
  have hK : IsClosed (⋃ j, Θ.handle j '' (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1)) :=
    isClosed_iUnion_of_finite fun j => (((isCompact_closedBall _ _).prod
      (isCompact_closedBall _ _)).image_of_continuousOn fun q hq =>
        (Θ.isLocalDiffeomorphAt_handle j q
          (mem_handleBox_of_mem_bidisc hq)).contMDiffAt.continuousAt.continuousWithinAt).isClosed
  have hpK : Θ.ball p ∈ (⋃ j, Θ.handle j '' (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1))ᶜ :=
    fun h => let ⟨j, q, hq, e⟩ := mem_iUnion.1 h; hno j q hq e
  filter_upwards [isOpen_ball.mem_nhds hp,
    (Θ.isLocalDiffeomorphAt_ball p hp).contMDiffAt.continuousAt.preimage_mem_nhds
      (hK.isOpen_compl.mem_nhds hpK)] with x hx hxK
  constructor
  · rintro (⟨p', hp', e⟩ | h)
    · rwa [← Θ.injOn_ball (mem_ball_of_norm_le_one hp'.1) hx e]
    · exact absurd h hxK
  · exact fun h => Or.inl ⟨x, h, rfl⟩

end Thickening

end HandleCalculus.Handlebody

end
