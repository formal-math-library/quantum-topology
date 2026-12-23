/-
The star of a point of a space glued from tetrahedra.
-/
import Canon.Lemmas.KnotResurgence.EdgeLoops
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# The star of a point

In a space glued from truncated tetrahedra the points near a given point move to it along segments
of the tetrahedra.  These motions agree on the faces, so a neighbourhood of the point contracts to
it in the space, and paths in this neighbourhood with the same ends are homotopic.

## Main result

* `TuraevViro.GluedTetrahedra.exists_nhds_homotopic`: near a point paths with the same ends are
  homotopic.
-/

noncomputable section

open Set Topology
open scoped unitInterval

namespace TuraevViro.GluedTetrahedra

open PotentialHolonomy

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

namespace PointStar

/-- The motion of the point `q` to a point `p` of the same tetrahedron, along the segment. -/
def slide {p q : Point T} (h : p.1 = q.1) (s : I) : Point T :=
  ⟨q.1, (1 - (s : ℝ)) • q.2.1 + (s : ℝ) • p.2.1,
    EdgeLoops.convex_truncatedTetrahedron _ q.2.2 (h ▸ p.2.2) (by linarith [s.2.2]) s.2.1 (by ring)⟩

theorem slide_zero {p q : Point T} (h : p.1 = q.1) : slide h 0 = q :=
  Sigma.ext rfl (heq_of_eq (Subtype.ext (by simp [slide])))

theorem slide_one {p q : Point T} (h : p.1 = q.1) : slide h 1 = p := by
  obtain ⟨t, x⟩ := p
  obtain ⟨t', x'⟩ := q
  obtain rfl : t = t' := h
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext (by simp [slide])))

/-- Glued pairs of points stay glued. -/
theorem slide_step {f : T.Face} {p p' q q' : Point T} (hp : Step f p p') (hq : Step f q q')
    (h : p.1 = q.1) (h' : p'.1 = q'.1) (s : I) : Step f (slide h s) (slide h' s) := by
  refine ⟨hq.1, ?_, hq.2.2.1, ?_⟩
  · simp [slide, hp.2.1, hq.2.1]
  · simp only [slide, hp.2.2.2, hq.2.2.2]
    rfl

/-- The motion to a near point passes to glued points. -/
theorem exists_near_slide {q r : Point T} (h : cls q = cls r) (p : Point T) (hp : Near p q) :
    ∃ (p' : Point T) (hp' : Near p' r), cls p' = cls p ∧
      ∀ s, cls (slide hp'.1 s) = cls (slide hp.1 s) := by
  suffices ∀ q r : Point T, Relation.EqvGen (GlueStep T.side T.perm T.ideal) q r →
      (∀ p (hp : Near p q), ∃ (p' : Point T) (hp' : Near p' r), cls p' = cls p ∧
        ∀ s, cls (slide hp'.1 s) = cls (slide hp.1 s)) ∧
      ∀ p (hp : Near p r), ∃ (p' : Point T) (hp' : Near p' q), cls p' = cls p ∧
        ∀ s, cls (slide hp'.1 s) = cls (slide hp.1 s) from
    (this q r (Quot.eqvGen_exact h)).1 p hp
  intro q r h
  induction h with
  | rel q r h =>
    obtain ⟨f, hs⟩ : ∃ f, Step f q r := h
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · obtain ⟨p', hp'⟩ := exists_step (hp.1.trans hs.1) (hp.eq_zero hs.2.1)
      exact ⟨p', (hp'.near_iff hs).2 hp, hp'.cls_eq.symm, fun s =>
        (slide_step hp' hs _ _ s).cls_eq.symm⟩
    · obtain ⟨p', hp'⟩ := exists_step_back (hp.1.trans hs.2.2.1)
        (hp.eq_zero (by rw [hs.2.2.2]; simp [hs.2.1]))
      exact ⟨p', (hp'.near_iff hs).1 hp, hp'.cls_eq, fun s => (slide_step hp' hs _ _ s).cls_eq⟩
  | refl q => exact ⟨fun p hp => ⟨p, hp, rfl, fun _ => rfl⟩, fun p hp => ⟨p, hp, rfl, fun _ => rfl⟩⟩
  | symm q r _ ih => exact ih.symm
  | trans q r s _ _ ih ih' =>
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · obtain ⟨p₁, n₁, e₁, d₁⟩ := ih.1 p hp
      obtain ⟨p₂, n₂, e₂, d₂⟩ := ih'.1 p₁ n₁
      exact ⟨p₂, n₂, e₂.trans e₁, fun s => (d₂ s).trans (d₁ s)⟩
    · obtain ⟨p₁, n₁, e₁, d₁⟩ := ih'.2 p hp
      obtain ⟨p₂, n₂, e₂, d₂⟩ := ih.2 p₁ n₁
      exact ⟨p₂, n₂, e₂.trans e₁, fun s => (d₂ s).trans (d₁ s)⟩

/-- The **open star** of a point: the points of the space that have a point of its class near
them. -/
def openStar (p₀ : Point T) : Set M :=
  {y | ∃ q ∈ ⋃ p ∈ {p | cls p = cls p₀}, {q | Near p q}, T.homeo (cls q) = y}

theorem isOpen_openStar (p₀ : Point T) : IsOpen (openStar p₀) :=
  isOpen_image (isOpen_biUnion fun p _ => isOpen_near p) (by
    intro r r' h hr
    obtain ⟨p, hp, hn⟩ := Set.mem_iUnion₂.1 hr
    obtain ⟨p', hn', e, -⟩ := exists_near_slide h p hn
    exact Set.mem_iUnion₂.2 ⟨p', e.trans hp, hn'⟩)

theorem exists_near_of_mem {p₀ q : Point T} (hq : T.homeo (cls q) ∈ openStar p₀) :
    ∃ p, Near p q ∧ cls p = cls p₀ := by
  obtain ⟨r, hr, e⟩ := hq
  obtain ⟨p, hp, hn⟩ := Set.mem_iUnion₂.1 hr
  obtain ⟨p', hn', e', -⟩ := exists_near_slide (T.homeo.injective e) p hn
  exact ⟨p', hn', e'.trans hp⟩

open Classical in
/-- The motion to the point `p`, on its tetrahedron only. -/
def move (p q : Point T) (s : I) : M :=
  if h : p.1 = q.1 then T.homeo (cls (slide h s)) else T.homeo (cls q)

theorem move_of_eq {p q : Point T} (h : p.1 = q.1) (s : I) :
    move p q s = T.homeo (cls (slide h s)) :=
  dif_pos h

theorem continuous_move (p : Point T) : Continuous fun x : Point T × I => move p x.1 x.2 := by
  rw [← Homeomorph.sigmaProdDistrib.symm.comp_continuous_iff']
  refine continuous_sigma fun t => ?_
  by_cases h : p.1 = t
  · subst h
    refine ((EdgeLoops.inclusion p.1).continuous.comp (Continuous.subtype_mk (f := fun x :
      truncatedTetrahedron (T.ideal p.1) × I => (1 - (x.2 : ℝ)) • x.1.1 + (x.2 : ℝ) • p.2.1)
        (by fun_prop) fun x => EdgeLoops.convex_truncatedTetrahedron _ x.1.2 p.2.2
          (by linarith [x.2.2.2]) x.2.2.1 (by ring))).congr fun x => ?_
    exact (move_of_eq (p := p) (q := ⟨p.1, x.1⟩) rfl x.2).symm
  · refine ((EdgeLoops.inclusion t).continuous.comp continuous_fst).congr fun x => ?_
    exact (show move p ⟨t, x.1⟩ x.2 = T.homeo (cls ⟨t, x.1⟩) from dif_neg h).symm

/-- The motion of the open star to its centre. -/
theorem exists_contraction (p₀ : Point T) :
    ∃ H : I × openStar p₀ → M, Continuous H ∧ (∀ y, H (0, y) = y) ∧
      ∀ y, H (1, y) = T.homeo (cls p₀) := by
  have hsurj : ∀ y : openStar p₀, ∃ (p q : Point T) (_ : Near p q), cls p = cls p₀ ∧
      T.homeo (cls q) = y := fun ⟨y, q, hq, e⟩ => by
    obtain ⟨p, hp, hn⟩ := Set.mem_iUnion₂.1 hq
    exact ⟨p, q, hn, hp, e⟩
  choose p q hn hp hq using hsurj
  -- the motion does not depend on the point of the class
  have key : ∀ (y : openStar p₀) (p' q' : Point T), Near p' q' → cls p' = cls p₀ →
      T.homeo (cls q') = y → ∀ s, move (p y) (q y) s = move p' q' s := by
    intro y p' q' hn' hp' hq' s
    obtain ⟨r, hr, e, hs⟩ := exists_near_slide
      (T.homeo.injective ((hq y).trans hq'.symm)) (p y) (hn y)
    obtain rfl : r = p' := hr.eq hn' (values_eq_of_cls_eq (hp'.trans ((hp y).symm.trans e.symm)))
    rw [move_of_eq (hn y).1, move_of_eq hr.1, hs]
  refine ⟨fun x => move (p x.2) (q x.2) x.1, ?_, fun y => ?_, fun y => ?_⟩
  · have hπ : IsQuotientMap fun q : Point T => T.homeo (cls q) :=
      T.homeo.isQuotientMap.comp isQuotientMap_quot_mk
    refine (hπ.restrictPreimage_isOpen (isOpen_openStar p₀)).continuous_lift_prod_right
      (continuous_iff_continuousAt.2 fun x => ?_)
    obtain ⟨r, hr, e⟩ := exists_near_of_mem x.2.2
    have hc : Continuous fun x : I × (fun q : Point T => T.homeo (cls q)) ⁻¹' openStar p₀ =>
        move r x.2.1 x.1 := (continuous_move r).comp
      ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)
    refine hc.continuousAt.congr ?_
    filter_upwards [((isOpen_near r).preimage
      (continuous_subtype_val.comp continuous_snd)).mem_nhds hr] with x hx
    exact (key _ r x.2.1 hx e rfl x.1).symm
  · show move (p y) (q y) 0 = _
    rw [move_of_eq (hn y).1, slide_zero, hq]
  · show move (p y) (q y) 1 = _
    rw [move_of_eq (hn y).1, slide_one, hp]

end PointStar

/-- **Near a point paths with the same ends are homotopic.** -/
theorem exists_nhds_homotopic (T : GluedTetrahedra M) (y₀ : M) :
    ∃ V, IsOpen V ∧ y₀ ∈ V ∧ ∀ {y y' : M} (q q' : Path y y'),
      (∀ s, q s ∈ V) → (∀ s, q' s ∈ V) → q.Homotopic q' := by
  obtain ⟨p₀, hp₀⟩ := Quot.exists_rep (T.homeo.symm y₀)
  obtain ⟨H, hH, h0, h1⟩ := PointStar.exists_contraction p₀
  refine ⟨PointStar.openStar p₀, PointStar.isOpen_openStar p₀,
    ⟨p₀, Set.mem_iUnion₂.2 ⟨p₀, rfl, near_refl p₀⟩, by rw [cls, hp₀, T.homeo.apply_symm_apply]⟩,
    fun {y y'} q q' hq hq' => ?_⟩
  let F : ContinuousMap.Homotopy
      (⟨Subtype.val, continuous_subtype_val⟩ : C(PointStar.openStar p₀, M))
      (ContinuousMap.const _ (T.homeo (cls p₀))) :=
    { toFun := H
      continuous_toFun := hH
      map_zero_left := h0
      map_one_left := h1 }
  have hy : y ∈ PointStar.openStar p₀ := by simpa using hq 0
  have hy' : y' ∈ PointStar.openStar p₀ := by simpa using hq 1
  let lift : ∀ r : Path y y', (∀ s, r s ∈ PointStar.openStar p₀) →
      Path (⟨y, hy⟩ : PointStar.openStar p₀) ⟨y', hy'⟩ := fun r hr =>
    { toFun := fun s => ⟨r s, hr s⟩
      continuous_toFun := r.continuous.subtype_mk _
      source' := Subtype.ext r.source
      target' := Subtype.ext r.target }
  have key : ∀ (r : Path y y') (_ : ∀ s, r s ∈ PointStar.openStar p₀),
      (Path.Homotopic.Quotient.mk r).trans (Path.Homotopic.Quotient.mk (F.evalAt ⟨y', hy'⟩)) =
        Path.Homotopic.Quotient.mk (F.evalAt ⟨y, hy⟩) := fun r hr => by
    have h := Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt F (lift r hr))
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans] at h
    exact h.trans (Path.Homotopic.Quotient.trans_refl _)
  have h := (key q hq).trans (key q' hq').symm
  have h' := congrArg (fun c => Path.Homotopic.Quotient.trans c
    (Path.Homotopic.Quotient.mk (F.evalAt ⟨y', hy'⟩)).symm) h
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl] at h'
  exact Path.Homotopic.Quotient.eq.1 h'

end TuraevViro.GluedTetrahedra

end
