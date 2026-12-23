/-
The components of the singular set of the completion.
-/
import Canon.Lemmas.Hyperbolic.Branched.AxisTurns
import Canon.Lemmas.Hyperbolic.Branched.CompletionLoops

/-!
# Singular components of the completion

A component of the set of points over the singular set is a closed convex line, fixed by the turns
about its points, and it lies over a whole component of the singular set; over a compact one it
is translated along itself by a deck transformation.  If the singular set is compact, distinct
components are uniformly apart.

## Main results

* `Hyperbolic.Branched.isHypBall_completion`.
* `Hyperbolic.Branched.fixedPoints_deckAction`, `component_eq_of_image_eq`.
* `Hyperbolic.Branched.proj_image_component`, `exists_translation`,
  `exists_uniform_separation`.
-/

open Set Metric Filter Topology HypConvex
open UniformSpace (Completion)

noncomputable section

namespace Hyperbolic.Branched

open InfiniteCone LiftedSpace

variable {E Y : Type*} [TopologicalSpace E] [MetricSpace Y] [CompleteSpace Y] {Sing : Set Y}
  {π : E → Y} {h : IsLiftCover π}

/-- An axis ball is an axis model of the extended developing map. -/
theorem IsAxisBall.exists_isAxisModel {y : Y} {C : AxisChart Y Sing y}
    {x : Completion (LiftedSpace h)} {Φ : InfiniteCone → Completion (LiftedSpace h)}
    {s : InfiniteCone → E} (hb : IsAxisBall C x Φ s) (hrange : range π = Singᶜ)
    {dev : E → UpperHalfSpace}
    (hdev : ∀ p, ∃ U ∈ 𝓝 p, ∀ q ∈ U, ∀ q' ∈ U, dist (dev q) (dev q') = dist (π q) (π q')) :
    ∃ g, IsAxisModel (extend dev) (singularSet h) x Φ (C.radius / 8) g := by
  obtain ⟨g, hg⟩ := hb.exists_extend_eq hdev
  have hR := C.radius_pos
  exact ⟨g, by positivity, hb.map_center, hb.dist_eq, hb.image_eq, fun p hp => by
    rw [mem_singularSet_iff hrange, hb.proj_eq p hp,
      C.mem_sing_iff (ball_subset_ball (by linarith) hp)], hg⟩

/-- **A point over the centre of a chart is near** every point of the covering space whose
projection is near the centre. -/
theorem exists_over_center {y : Y} (C : AxisChart Y Sing y) (hrange : range π = Singᶜ)
    (hfree : MeridianFree C π) (q : LiftedSpace h) (hq : dist (base q) y < C.radius / 4) :
    ∃ x : Completion (LiftedSpace h), proj x = y ∧
      dist (q : Completion (LiftedSpace h)) x ≤ dist (base q) y := by
  have hR := C.radius_pos
  obtain ⟨v, hv, hve⟩ : base q ∈ C.fold '' punctured C.radius := by
    rw [C.image_fold_punctured]
    exact ⟨hq.trans (by linarith), hrange ▸ mem_range_self (f := π) q⟩
  obtain ⟨s, hs, hsv⟩ := exists_isAxisSheet h hrange hv hve.symm
  obtain ⟨Φ, hd, hA, hproj⟩ := hs.exists_extension (h := h) hrange hfree
  have hv4 : dist v (axisPt 0) < C.radius / 4 := by rwa [← C.dist_fold_center hv.1, hve]
  have ho := mem_ball_self (x := axisPt 0) (ε := C.radius / 4) (by linarith)
  refine ⟨Φ (axisPt 0), (hproj _ ho).trans C.fold_center, ?_⟩
  have e := hd v hv4 _ ho
  rw [hA v ⟨hv4, hv.2⟩, hsv] at e
  rw [e, ← C.dist_fold_center hv.1, hve]

variable [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] (hrange : range π = Singᶜ)
  (hS : ∀ y ∈ Sing, ∃ C : AxisChart Y Sing y, MeridianFree C π)
include hrange hS

/-- All balls of the completion are hyperbolically convex. -/
theorem isHypBall_completion (x : Completion (LiftedSpace h)) (r : ℝ) (hr : 0 < r) :
    IsHypBall x r := by
  have hloc : ∀ x : Completion (LiftedSpace h), ∃ r, IsHypBall x r := fun x =>
    (exists_isHypBall_completion hrange hS x).imp fun _ h => h.1
  have := simplyConnectedSpace_completion (h := h) hrange hS
  exact isHypBall_global hloc (LiftedSpace.isLengthMetric hloc) x hr

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- About every point over the singular set there is an axis model. -/
theorem exists_isAxisModel {dev : E → UpperHalfSpace}
    (hdev : ∀ p, ∃ U ∈ 𝓝 p, ∀ q ∈ U, ∀ q' ∈ U, dist (dev q) (dev q') = dist (π q) (π q'))
    (a : Completion (LiftedSpace h)) (ha : a ∈ singularSet h) :
    ∃ Ψ r g, IsAxisModel (extend dev) (singularSet h) a Ψ r g := by
  obtain ⟨C, hC⟩ := hS _ ((mem_singularSet_iff hrange).1 ha)
  obtain ⟨Φ, s, hb⟩ := exists_isAxisBall hrange hC (x := a) rfl
  obtain ⟨g, hg⟩ := hb.exists_isAxisModel hrange hdev
  exact ⟨Φ, _, g, hg⟩

/-- A component over the singular set is convex. -/
theorem segment_mapsTo_singularComponent {x p q : Completion (LiftedSpace h)}
    (hp : p ∈ connectedComponentIn (singularSet h) x)
    (hq : q ∈ connectedComponentIn (singularSet h) x) {c : ℝ → Completion (LiftedSpace h)}
    (hc : IsSegment c p q) : MapsTo c (Icc 0 1) (connectedComponentIn (singularSet h) x) := by
  obtain ⟨dev, hdev⟩ := exists_dev h
  exact segment_mapsTo_component (isHypBall_completion hrange hS) isOpen_range_coe.isClosed_compl
    (exists_isAxisModel hrange hS hdev) hp hq hc

variable {x : Completion (LiftedSpace h)} (hx : x ∈ singularSet h)
include hx

/-- A component over the singular set develops isometrically onto a whole line. -/
theorem exists_image_eq_range {dev : E → UpperHalfSpace}
    (hdev : ∀ p, ∃ U ∈ 𝓝 p, ∀ q ∈ U, ∀ q' ∈ U, dist (dev q) (dev q') = dist (π q) (π q')) :
    ∃ γ : ℝ → UpperHalfSpace, Isometry γ ∧
      extend dev '' connectedComponentIn (singularSet h) x = range γ ∧
      ∀ p ∈ connectedComponentIn (singularSet h) x,
        ∀ q ∈ connectedComponentIn (singularSet h) x,
          dist (extend dev p) (extend dev q) = dist p q := by
  have hX := isHypBall_completion (h := h) hrange hS
  have hax := exists_isAxisModel (h := h) hrange hS hdev
  obtain ⟨Ψ, r, g, M⟩ := hax x hx
  exact ⟨_, Isometry.of_dist_eq fun s t => by
      rw [g.dist_eq, dist_toHalfSpace_axisPt, Real.dist_eq],
    image_component hX isOpen_range_coe.isClosed_compl hax M,
    fun p hp q hq => dist_map_component hX isOpen_range_coe.isClosed_compl hax hp hq⟩

/-- **A nontrivial deck transformation fixing a singular point** fixes exactly its component. -/
theorem fixedPoints_deckAction {φ : deckTransformations π} (hφ : φ ≠ 1)
    (hfix : deckAction h φ x = x) :
    {z | deckAction h φ z = z} = connectedComponentIn (singularSet h) x := by
  obtain ⟨dev, hdev⟩ := exists_dev h
  refine fixedPoints_eq_component (D := extend dev) (isHypBall_completion hrange hS)
    isOpen_range_coe.isClosed_compl _ hx hfix fun p hp hpfix => ?_
  obtain ⟨C, hC⟩ := hS _ ((mem_singularSet_iff hrange).1 hp)
  obtain ⟨Φ, s, hb⟩ := exists_isAxisBall hrange hC (x := p) rfl
  obtain ⟨g, hg⟩ := hb.exists_isAxisModel hrange hdev
  obtain ⟨k, hk, hkΦ⟩ := exists_shift_of_fixed hrange hb hpfix
  refine ⟨Φ, _, g, hg, k * C.angle, fun v hv he => ?_, hkΦ⟩
  have h1 := congrArg InfiniteCone.ang he
  rw [ang_shift hv.ne'] at h1
  have hk0 : k = 0 := by
    exact_mod_cast (mul_eq_zero.1 (by linarith : (k : ℝ) * C.angle = 0)).resolve_right
      C.angle_pos.ne'
  refine hφ (deck_ext_of_eq h (e := s (ofPolar (C.radius / 2) 0 0 (half_pos C.radius_pos).le)) ?_)
  rw [hk _ (circle_mem_punctured C 0), hk0, Int.cast_zero, zero_mul, shift_apply, add_zero,
    ofPolar_rad_ang_height]
  rfl

/-- A deck transformation fixing a component pointwise preserves no other component. -/
theorem component_eq_of_image_eq {φ : deckTransformations π} (hφ : φ ≠ 1)
    (hfix : deckAction h φ x = x) {x' : Completion (LiftedSpace h)} (hx' : x' ∈ singularSet h)
    (himg : deckAction h φ '' connectedComponentIn (singularSet h) x' =
      connectedComponentIn (singularSet h) x') :
    connectedComponentIn (singularSet h) x' = connectedComponentIn (singularSet h) x := by
  have hX := isHypBall_completion (h := h) hrange hS
  have hK : ∀ {c : ℝ → Completion (LiftedSpace h)} {p q},
      IsSegment c p q → p ∈ connectedComponentIn (singularSet h) x' →
        q ∈ connectedComponentIn (singularSet h) x' →
          MapsTo c (Icc 0 1) (connectedComponentIn (singularSet h) x') :=
    fun hc hp hq => segment_mapsTo_singularComponent hrange hS hp hq hc
  obtain ⟨a, ha, hfoot⟩ := exists_foot hX hK ⟨x', mem_connectedComponentIn hx'⟩
    (isClosed_component isOpen_range_coe.isClosed_compl x') x
  have ha' : deckAction h φ a ∈ connectedComponentIn (singularSet h) x' :=
    himg.subset (mem_image_of_mem _ ha)
  have hd : dist x (deckAction h φ a) = dist x a := by
    conv_lhs => arg 1; rw [← hfix]
    exact IsometryEquiv.dist_eq _ _ _
  have haK : a ∈ connectedComponentIn (singularSet h) x := by
    rw [← fixedPoints_deckAction hrange hS hx hφ hfix]
    exact (foot_unique hX hK ha hfoot ha' hd.le).symm
  rw [connectedComponentIn_eq ha, connectedComponentIn_eq haK]

omit hS [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- A deck transformation carries the component of a point onto that of its image. -/
theorem image_component_deckAction (φ : deckTransformations π) :
    deckAction h φ '' connectedComponentIn (singularSet h) x =
      connectedComponentIn (singularSet h) (deckAction h φ x) := by
  have := (deckAction h φ).toHomeomorph.image_connectedComponentIn hx
  rwa [IsometryEquiv.coe_toHomeomorph, image_deckAction_singularSet hrange φ] at this

/-- **A component lies over a whole component of the singular set.** -/
theorem proj_image_component :
    proj '' connectedComponentIn (singularSet h) x = connectedComponentIn Sing (proj x) := by
  set K := connectedComponentIn (singularSet h) x
  set T := connectedComponentIn Sing (proj x)
  have hxS := (mem_singularSet_iff hrange).1 hx
  have hsub : proj '' K ⊆ T :=
    (isPreconnected_connectedComponentIn.image _
      lipschitz_proj_completion.continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn hx))
      (image_subset_iff.2 fun z hz =>
        (mem_singularSet_iff hrange).1 (connectedComponentIn_subset _ _ hz))
  refine Subset.antisymm hsub ?_
  -- near every point of `T` either all singular points or none are in the image
  have key : ∀ y' ∈ T, ∃ ρ > 0, ∀ z ∈ K, dist (proj z) y' < ρ →
      Sing ∩ ball y' ρ ⊆ proj '' K := fun y' hy' => by
    obtain ⟨C, hC⟩ := hS _ (connectedComponentIn_subset _ _ hy')
    have hR := C.radius_pos
    refine ⟨C.radius / 64, by positivity, fun z hz hzy w hw => ?_⟩
    obtain ⟨q, hq⟩ := Metric.denseRange_iff.1 Completion.denseRange_coe z (C.radius / 64)
      (by positivity)
    have hqy : dist (base q) y' < C.radius / 32 := by
      have := dist_proj_le (q : Completion (LiftedSpace h)) z
      rw [proj_coe, dist_comm _ z] at this
      linarith [dist_triangle (base q) (proj z) y']
    obtain ⟨x', hx'y, hqx'⟩ := exists_over_center C hrange hC q (by linarith)
    obtain ⟨Φ, s, hb⟩ := exists_isAxisBall hrange hC hx'y
    obtain ⟨dev, hdev⟩ := exists_dev h
    obtain ⟨g, hg⟩ := hb.exists_isAxisModel hrange hdev
    have hzb : z ∈ ball x' (C.radius / 8) := by
      rw [mem_ball]
      linarith [dist_triangle z (q : Completion (LiftedSpace h)) x']
    have hz' := hg.mem_component hzb (connectedComponentIn_subset _ _ hz)
    obtain ⟨p, hp, hpw, -⟩ :=
      C.exists_fold (ball_subset_ball (by linarith) hw.2) 0
    have hp8 : p ∈ ball (axisPt 0) (C.radius / 8) := by
      rw [mem_ball, ← C.dist_fold_center hp, hpw]
      linarith [mem_ball.1 hw.2]
    refine ⟨Φ p, ?_, (hb.proj_eq p hp8).trans hpw⟩
    have hps : Φ p ∈ singularSet h :=
      (hg.mem_sing_iff p hp8).2 ((C.mem_sing_iff hp).1 (hpw ▸ hw.1))
    rw [show K = connectedComponentIn (singularSet h) z from connectedComponentIn_eq hz,
      ← connectedComponentIn_eq hz']
    exact hg.mem_component (hb.image_eq.subset ⟨p, hp8, rfl⟩) hps
  have : PreconnectedSpace T := Subtype.preconnectedSpace isPreconnected_connectedComponentIn
  have hclopen : IsClopen {y' : T | (y' : Y) ∈ proj '' K} := by
    constructor
    · refine isClosed_of_closure_subset fun y' hy' => ?_
      obtain ⟨ρ, hρ, hk⟩ := key y' y'.2
      obtain ⟨w, ⟨z, hz, hzw⟩, hwy⟩ := Metric.mem_closure_iff.1 hy' ρ hρ
      exact hk z hz (by rw [hzw, dist_comm]; exact hwy)
        ⟨connectedComponentIn_subset _ _ y'.2, mem_ball_self hρ⟩
    · refine isOpen_iff_mem_nhds.2 fun y' ⟨z, hz, hzy⟩ => ?_
      obtain ⟨ρ, hρ, hk⟩ := key y' y'.2
      filter_upwards [ball_mem_nhds y' hρ] with w hw
      exact hk z hz (by rw [hzy, dist_self]; exact hρ) ⟨connectedComponentIn_subset _ _ w.2, hw⟩
  exact fun y' hy' => ((hclopen.eq_univ ⟨⟨proj x, mem_connectedComponentIn hxS⟩,
    x, mem_connectedComponentIn hx, rfl⟩).symm.subset (mem_univ (⟨y', hy'⟩ : T)) : _)

/-- **Over a compact component of the singular set** a component is translated along itself. -/
theorem exists_translation (hc : IsCompact (connectedComponentIn Sing (proj x))) :
    ∃ φ, deckAction h φ '' connectedComponentIn (singularSet h) x =
        connectedComponentIn (singularSet h) x ∧
      ∀ z ∈ connectedComponentIn (singularSet h) x, deckAction h φ z ≠ z := by
  set K := connectedComponentIn (singularSet h) x
  set T := connectedComponentIn Sing (proj x)
  by_cases hinj : InjOn proj K
  · exfalso
    obtain ⟨dev, hdev⟩ := exists_dev h
    have himgT := proj_image_component hrange hS hx
    let f : K → T := fun z =>
      ⟨proj (z : Completion (LiftedSpace h)), himgT.subset (mem_image_of_mem _ z.2)⟩
    have hbij : Function.Bijective f :=
      ⟨fun z z' e => Subtype.ext (hinj z.2 z'.2 (congrArg Subtype.val e)), fun t => by
        obtain ⟨z, hz, hzt⟩ := himgT.symm.subset t.2
        exact ⟨⟨z, hz⟩, Subtype.ext hzt⟩⟩
    have hopen : IsOpenMap f := by
      intro U hU
      refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU z hz
      have hzS := connectedComponentIn_subset _ _ z.2
      obtain ⟨C, hC⟩ := hS _ ((mem_singularSet_iff hrange).1 hzS)
      obtain ⟨Φ, s, hb⟩ := exists_isAxisBall hrange hC (x := (z : Completion (LiftedSpace h))) rfl
      obtain ⟨g, hg⟩ := hb.exists_isAxisModel hrange hdev
      have hR := C.radius_pos
      filter_upwards [ball_mem_nhds _ (lt_min hε (show 0 < C.radius / 8 by positivity))] with t ht
      have ht' : dist (t : Y) (proj (z : Completion (LiftedSpace h))) < min ε (C.radius / 8) := ht
      obtain ⟨p, hp, hpt, -⟩ := C.exists_fold
        (mem_ball.2 (ht'.trans_le ((min_le_right _ _).trans (by linarith)))) 0
      have hdp : dist p (axisPt 0) < min ε (C.radius / 8) := by
        rwa [← C.dist_fold_center hp, hpt]
      have hp8 : p ∈ ball (axisPt 0) (C.radius / 8) := hdp.trans_le (min_le_right _ _)
      have hps : Φ p ∈ singularSet h := (hg.mem_sing_iff p hp8).2
        ((C.mem_sing_iff hp).1 (hpt ▸ connectedComponentIn_subset _ _ t.2))
      have hpK : Φ p ∈ K := by
        rw [show K = connectedComponentIn (singularSet h) z from connectedComponentIn_eq z.2]
        exact hg.mem_component (hb.image_eq.subset ⟨p, hp8, rfl⟩) hps
      refine ⟨⟨Φ p, hpK⟩, hεU ?_, Subtype.ext ((hb.proj_eq p hp8).trans hpt)⟩
      show dist (Φ p) z < ε
      rw [← hb.map_center, hb.dist_eq p hp8 _ (mem_ball_self (by positivity))]
      exact hdp.trans_le (min_le_left _ _)
    have hcont : Continuous f :=
      (lipschitz_proj_completion.continuous.comp continuous_subtype_val).subtype_mk _
    have : CompactSpace T := isCompact_iff_compactSpace.1 hc
    have : CompactSpace K :=
      ((Equiv.ofBijective _ hbij).toHomeomorphOfContinuousOpen hcont hopen).symm.compactSpace
    obtain ⟨γ, hγ, himg, -⟩ := exists_image_eq_range hrange hS hx hdev
    have hD := (isDeveloping_extension (h := h) hdev).lipschitz.continuous
    have hb := ((isCompact_iff_compactSpace.2 this : IsCompact K).image hD).isBounded
    rw [himg] at hb
    obtain ⟨R, hR⟩ := hb.subset_closedBall (γ 0)
    have h1 := hR (mem_range_self (|R| + 1))
    rw [mem_closedBall, hγ.dist_eq, Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1
    linarith [le_abs_self R]
  · simp only [InjOn, not_forall] at hinj
    obtain ⟨z, hz, z', hz', hzz', hne⟩ := hinj
    have hzS := connectedComponentIn_subset _ _ hz
    obtain ⟨φ, hφ⟩ := exists_deckAction_eq hrange hS hzS hzz'.symm
    have hK : K = connectedComponentIn (singularSet h) z := connectedComponentIn_eq hz
    refine ⟨φ, ?_, fun w hw hfix => hne ?_⟩
    · rw [hK, image_component_deckAction hrange hzS, hφ]
      rw [← hK]
      exact (connectedComponentIn_eq hz').symm
    · rcases eq_or_ne φ 1 with rfl | hφ1
      · rwa [map_one, IsometryEquiv.coe_one, id] at hφ
      have hfix' := fixedPoints_deckAction hrange hS (connectedComponentIn_subset _ _ hw) hφ1 hfix
      have : z ∈ {v | deckAction h φ v = v} := by rw [hfix', ← connectedComponentIn_eq hw]; exact hz
      exact (show deckAction h φ z = z from this).symm.trans hφ

omit hx

/-- **Uniform separation** over a compact singular set: distinct components are `δ` apart, a deck
transformation moves a singular point by at least `δ` or not at all, and a point within `δ` of a
singular point downstairs is as near to a point over it. -/
theorem exists_uniform_separation (h : IsLiftCover π) (hcompact : IsCompact Sing) :
    ∃ δ > 0,
      (∀ x ∈ singularSet h, ∀ x' ∈ singularSet h, dist x x' < δ →
        connectedComponentIn (singularSet h) x' = connectedComponentIn (singularSet h) x) ∧
      (∀ x ∈ singularSet h, ∀ φ, dist (deckAction h φ x) x < δ → deckAction h φ x = x) ∧
      ∀ q : LiftedSpace h, ∀ y ∈ Sing, dist (base q) y < δ →
        ∃ x, proj x = y ∧ dist (q : Completion (LiftedSpace h)) x ≤ dist (base q) y := by
  obtain ⟨dev, hdev⟩ := exists_dev h
  choose C hC using hS
  obtain ⟨t, ht⟩ := hcompact.elim_finite_subcover
    (fun y : Sing => ball (y : Y) ((C y y.2).radius / 128)) (fun y => isOpen_ball)
    fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (by linarith [(C y hy).radius_pos])⟩
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ > 0, ∀ y ∈ t, δ ≤ (C y.1 y.2).radius / 128 := by
    rcases t.eq_empty_or_nonempty with rfl | htne
    · exact ⟨1, one_pos, fun y hy => absurd hy (Finset.notMem_empty y)⟩
    · exact ⟨t.inf' htne fun y => (C y.1 y.2).radius / 128, (Finset.lt_inf'_iff htne).2 fun y _ =>
        by linarith [(C y.1 y.2).radius_pos], fun y hy => Finset.inf'_le _ hy⟩
  have hpick : ∀ y ∈ Sing, ∃ y₀ : Sing, δ ≤ (C y₀.1 y₀.2).radius / 128 ∧
      dist y y₀.1 < (C y₀.1 y₀.2).radius / 128 := fun y hy => by
    obtain ⟨y₀, hy₀, hlt⟩ := mem_iUnion₂.1 (ht hy)
    exact ⟨y₀, hδ y₀ hy₀, hlt⟩
  -- about any singular point there is a nearby axis ball
  have hball : ∀ x ∈ singularSet h, ∀ x' ∈ singularSet h, dist x x' < δ →
      ∃ y₀ : Sing, ∃ x₀ Φ, ∃ g, IsAxisModel (extend dev) (singularSet h) x₀ Φ
        ((C y₀.1 y₀.2).radius / 8) g ∧ x ∈ ball x₀ ((C y₀.1 y₀.2).radius / 8) ∧
        x' ∈ ball x₀ ((C y₀.1 y₀.2).radius / 8) ∧
        ∀ p ∈ ball (axisPt 0) ((C y₀.1 y₀.2).radius / 8), proj (Φ p) = (C y₀.1 y₀.2).fold p := by
    intro x hx x' _ hd
    obtain ⟨y₀, hy₀, hlt⟩ := hpick _ ((mem_singularSet_iff hrange).1 hx)
    have hR := (C y₀.1 y₀.2).radius_pos
    obtain ⟨q, hq⟩ := Metric.denseRange_iff.1 Completion.denseRange_coe x
      ((C y₀.1 y₀.2).radius / 128) (by positivity)
    have hqy : dist (base q) y₀.1 < (C y₀.1 y₀.2).radius / 64 := by
      have := dist_proj_le (q : Completion (LiftedSpace h)) x
      rw [proj_coe, dist_comm _ x] at this
      linarith [dist_triangle (base q) (proj x) y₀.1]
    obtain ⟨x₀, hx₀, hqx₀⟩ := exists_over_center _ hrange (hC y₀.1 y₀.2) q (by linarith)
    obtain ⟨Φ, s, hb⟩ := exists_isAxisBall hrange (hC y₀.1 y₀.2) hx₀
    obtain ⟨g, hg⟩ := hb.exists_isAxisModel hrange hdev
    refine ⟨y₀, x₀, Φ, g, hg, ?_, ?_, hb.proj_eq⟩ <;> rw [mem_ball]
    · linarith [dist_triangle x (q : Completion (LiftedSpace h)) x₀]
    · linarith [dist_triangle4 x' x (q : Completion (LiftedSpace h)) x₀, dist_comm x x']
  refine ⟨δ, hδ0, fun x hx x' hx' hd => ?_, fun x hx φ hd => ?_, fun q y hy hd => ?_⟩
  · obtain ⟨y₀, x₀, Φ, g, hg, hxb, hxb', -⟩ := hball x hx x' hx' hd
    rw [← connectedComponentIn_eq (hg.mem_component hxb hx),
      ← connectedComponentIn_eq (hg.mem_component hxb' hx')]
  · have hx' : deckAction h φ x ∈ singularSet h := by
      rw [mem_singularSet_iff hrange, proj_deckAction, ← mem_singularSet_iff hrange]
      exact hx
    obtain ⟨y₀, x₀, Φ, g, hg, hxb, hxb', hproj⟩ := hball x hx _ hx' (by rwa [dist_comm])
    obtain ⟨u, hu, hue⟩ := hg.exists_eq_axisPt hxb hx
    obtain ⟨u', hu', hue'⟩ := hg.exists_eq_axisPt hxb' hx'
    have hp := hproj _ (axisPt_mem_ball.2 hu)
    have hp' := hproj _ (axisPt_mem_ball.2 hu')
    rw [hue, ← proj_deckAction φ, ← hue', hp'] at hp
    have hR := (C y₀.1 y₀.2).radius_pos
    have hd' := (C y₀.1 y₀.2).dist_fold (axisPt_mem_ball.2 (hu'.trans (by linarith)))
      (axisPt_mem_ball.2 (hu.trans (by linarith))) (Or.inl rfl)
    rw [hp, dist_self] at hd'
    rw [← hue', dist_eq_zero.1 hd'.symm, hue]
  · obtain ⟨y₀, hy₀, hlt⟩ := hpick y hy
    have hR := (C y₀.1 y₀.2).radius_pos
    have hqy : dist (base q) y₀.1 < (C y₀.1 y₀.2).radius / 64 := by
      linarith [dist_triangle (base q) y y₀.1]
    obtain ⟨x₀, hx₀, hqx₀⟩ := exists_over_center _ hrange (hC y₀.1 y₀.2) q (by linarith)
    obtain ⟨Φ, s, hb⟩ := exists_isAxisBall hrange (hC y₀.1 y₀.2) hx₀
    obtain ⟨v, hv, hvq⟩ := hb.image_eq.symm.subset
      (mem_ball.2 (by linarith :
        dist (q : Completion (LiftedSpace h)) x₀ < (C y₀.1 y₀.2).radius / 8))
    obtain ⟨p, hp, hpy, -⟩ := (C y₀.1 y₀.2).exists_fold (mem_ball.2 (hlt.trans (by linarith))) 0
    have hp8 : p ∈ ball (axisPt 0) ((C y₀.1 y₀.2).radius / 8) := by
      rw [mem_ball, ← (C y₀.1 y₀.2).dist_fold_center hp, hpy]
      linarith
    refine ⟨Φ p, (hb.proj_eq p hp8).trans hpy, le_of_eq ?_⟩
    rw [← hvq, hb.dist_eq v hv p hp8, ← (C y₀.1 y₀.2).dist_fold
      (ball_subset_ball (by linarith) hv) hp
      (Or.inr (Or.inl (((C y₀.1 y₀.2).mem_sing_iff hp).1 (hpy ▸ hy)))),
      ← hb.proj_eq v hv, hvq, proj_coe, hpy]

end Hyperbolic.Branched
