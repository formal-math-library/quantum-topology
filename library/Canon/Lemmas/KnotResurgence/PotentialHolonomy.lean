/-
Holonomies of ideal triangulations from potentials on their tetrahedra.
-/
import Canon.KnotResurgence.ShapeHolonomy
import Canon.Lemmas.Covering.LocalCocycle

/-!
# Holonomies from potentials

A potential gives every point of every tetrahedron an element of a group, two points glued by the
face `f` differing by a factor `B f`.  It is the discrete form of a flat connection: a point and a
nearby point of the same tetrahedron compare by their quotient, which does not depend on the
representatives, so that a local cocycle and a homomorphism of the fundamental group arise.

## Main results

* `TuraevViro.GluedTetrahedra.PotentialHolonomy.isLocalCocycle`: the cocycle of a potential.
* `TuraevViro.GluedTetrahedra.PotentialHolonomy.transport_crossingPath`: through the face `f` it
  gives `B f`.
-/

noncomputable section

open Filter Topology
open scoped unitInterval

namespace TuraevViro.GluedTetrahedra.PotentialHolonomy

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {G : Type*} [Group G]

/-- The points of the tetrahedra. -/
abbrev Point (T : GluedTetrahedra M) : Type :=
  Σ t : T.Tet, truncatedTetrahedron (T.ideal t)

/-- The class of a point in the glued space. -/
abbrev cls (p : Point T) : GluedSpace T.side T.perm T.ideal :=
  Quot.mk _ p

/-- The values of the coordinates of a point, and zero. -/
def values (x : Fin 4 → ℝ) : Set ℝ :=
  insert 0 (Set.range x)

theorem finite_values (x : Fin 4 → ℝ) : (values x).Finite :=
  (Set.finite_range x).insert 0

/-- The point `q` is near `p`: in the same tetrahedron, each of its coordinates is nearest, among
the values of `p`, to that of `p`. -/
def Near (p q : Point T) : Prop :=
  p.1 = q.1 ∧ ∀ a, ∀ v ∈ values p.2, v ≠ p.2.1 a → |q.2.1 a - p.2.1 a| < |q.2.1 a - v|

theorem near_refl (p : Point T) : Near p p :=
  ⟨rfl, fun a v _ hv => by simpa [abs_pos, sub_eq_zero] using hv.symm⟩

/-- A vanishing coordinate of a near point vanishes. -/
theorem Near.eq_zero {p q : Point T} (h : Near p q) {a : Fin 4} (hq : q.2.1 a = 0) :
    p.2.1 a = 0 := by
  by_contra hp
  have := h.2 a 0 (Set.mem_insert _ _) (Ne.symm hp)
  simp [hq] at this
  exact (abs_nonneg _).not_gt this

/-- Two points with the same values near one point are equal. -/
theorem Near.eq {p p' q : Point T} (h : Near p q) (h' : Near p' q)
    (hv : values p'.2 = values p.2) : p = p' := by
  obtain ⟨t, x, hx⟩ := p
  obtain ⟨t', x', hx'⟩ := p'
  obtain rfl : t = t' := h.1.trans h'.1.symm
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun a => ?_)))
  by_contra hne
  have h1 := h.2 a (x' a) (hv ▸ Set.mem_insert_of_mem _ (Set.mem_range_self a)) (Ne.symm hne)
  have h2 := h'.2 a (x a) (hv.symm ▸ Set.mem_insert_of_mem _ (Set.mem_range_self a)) hne
  exact lt_asymm h1 h2

/-- The points near `p` form an open set. -/
theorem isOpen_near (p : Point T) : IsOpen {q | Near p q} := by
  refine isOpen_sigma_iff.2 fun t => ?_
  have hc : ∀ a, Continuous fun y : truncatedTetrahedron (T.ideal t) => (y : Fin 4 → ℝ) a :=
    fun a => (continuous_apply a).comp continuous_subtype_val
  have e : Sigma.mk t ⁻¹' {q | Near p q} = {_y : truncatedTetrahedron (T.ideal t) | p.1 = t} ∩
      ⋂ a : Fin 4, ⋂ v ∈ (finite_values p.2).toFinset, {y : truncatedTetrahedron (T.ideal t) |
        v ≠ p.2.1 a → |y.1 a - p.2.1 a| < |y.1 a - v|} := by
    ext y
    simp [Near]
  refine (congrArg IsOpen e).mpr (isOpen_const.inter (isOpen_iInter_of_finite fun a =>
    isOpen_biInter_finset fun v _ => ?_))
  by_cases hv : v = p.2.1 a
  · simp [hv]
  · simpa [hv] using isOpen_lt ((hc a).sub continuous_const).abs ((hc a).sub continuous_const).abs

/-- The point `q` is glued to `p` by the face `f`. -/
def Step (f : T.Face) (p q : Point T) : Prop :=
  p.1 = (T.side (f, false)).1 ∧ p.2.1 (T.side (f, false)).2 = 0 ∧ q.1 = (T.side (f, true)).1 ∧
    q.2.1 = p.2.1 ∘ (T.perm f).symm

theorem Step.cls_eq {f : T.Face} {p q : Point T} (h : Step f p q) : cls p = cls q :=
  Quot.sound ⟨f, h⟩

theorem Step.values_eq {f : T.Face} {p q : Point T} (h : Step f p q) :
    values q.2 = values p.2 := by
  rw [values, values, h.2.2.2, (T.perm f).symm.surjective.range_comp]

/-- Glued pairs are near together. -/
theorem Step.near_iff {f : T.Face} {p p' q q' : Point T} (h : Step f p p') (h' : Step f q q') :
    Near p' q' ↔ Near p q := by
  rw [Near, Near, h.values_eq, (T.perm f).surjective.forall]
  simp only [h.2.2.2, h'.2.2.2, Function.comp_apply, Equiv.symm_apply_apply, h.1, h'.1, h.2.2.1,
    h'.2.2.1, true_and]

/-- A point on the first side of a face is glued to one on the second. -/
theorem exists_step {f : T.Face} {p : Point T} (ht : p.1 = (T.side (f, false)).1)
    (h0 : p.2.1 (T.side (f, false)).2 = 0) : ∃ q, Step f p q := by
  obtain ⟨t, x, hx⟩ := p
  obtain rfl : t = (T.side (f, false)).1 := ht
  refine ⟨⟨(T.side (f, true)).1, x ∘ (T.perm f).symm, ⟨fun a => hx.1.1 _, ?_⟩, fun a ha => ?_⟩,
    rfl, h0, rfl, rfl⟩
  · exact (Equiv.sum_comp (T.perm f).symm x).trans hx.1.2
  · rcases eq_or_ne ((T.perm f).symm a) (T.side (f, false)).2 with h | h
    · simp only [Function.comp_apply, h]
      exact h0.trans_le (by norm_num)
    · exact hx.2 _ ((T.ideal_perm f _ h).1 (by rwa [Equiv.apply_symm_apply]))

/-- A point on the second side of a face is glued to one on the first. -/
theorem exists_step_back {f : T.Face} {q : Point T} (ht : q.1 = (T.side (f, true)).1)
    (h0 : q.2.1 (T.perm f (T.side (f, false)).2) = 0) : ∃ p, Step f p q := by
  obtain ⟨t, x, hx⟩ := q
  obtain rfl : t = (T.side (f, true)).1 := ht
  refine ⟨⟨(T.side (f, false)).1, x ∘ T.perm f, ⟨fun a => hx.1.1 _, ?_⟩, fun a ha => ?_⟩,
    rfl, h0, rfl, funext fun a => by simp⟩
  · exact (Equiv.sum_comp (T.perm f) x).trans hx.1.2
  · rcases eq_or_ne a (T.side (f, false)).2 with h | h
    · simp only [Function.comp_apply, h]
      exact h0.trans_le (by norm_num)
    · exact hx.2 _ ((T.ideal_perm f a h).2 ha)

/-- A **potential** with the factors `B`: glued points differ by the factor of their face. -/
def IsPotential (B : T.Face → G) (D : Point T → G) : Prop :=
  ∀ f p q, Step f p q → D q = D p * B f

variable {B : T.Face → G} {D : Point T → G}

/-- Nearness and the quotient of a potential pass to glued points. -/
theorem exists_near (hD : IsPotential B D) {q r : Point T} (h : cls q = cls r) :
    ∀ p, Near p q → ∃ p', cls p' = cls p ∧ Near p' r ∧ D p * (D q)⁻¹ = D p' * (D r)⁻¹ := by
  suffices ∀ q r : Point T, Relation.EqvGen (GlueStep T.side T.perm T.ideal) q r →
      (∀ p, Near p q → ∃ p', cls p' = cls p ∧ Near p' r ∧ D p * (D q)⁻¹ = D p' * (D r)⁻¹) ∧
      ∀ p, Near p r → ∃ p', cls p' = cls p ∧ Near p' q ∧ D p * (D r)⁻¹ = D p' * (D q)⁻¹ from
    (this q r (Quot.eqvGen_exact h)).1
  intro q r h
  induction h with
  | rel q r h =>
    obtain ⟨f, hs⟩ : ∃ f, Step f q r := h
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · obtain ⟨p', hp'⟩ := exists_step (hp.1.trans hs.1) (hp.eq_zero hs.2.1)
      refine ⟨p', hp'.cls_eq.symm, (hp'.near_iff hs).2 hp, ?_⟩
      rw [hD f p p' hp', hD f q r hs]
      group
    · obtain ⟨p', hp'⟩ := exists_step_back (hp.1.trans hs.2.2.1)
        (hp.eq_zero (by rw [hs.2.2.2]; simp [hs.2.1]))
      refine ⟨p', hp'.cls_eq, (hp'.near_iff hs).1 hp, ?_⟩
      rw [hD f p' p hp', hD f q r hs]
      group
  | refl q => exact ⟨fun p hp => ⟨p, rfl, hp, rfl⟩, fun p hp => ⟨p, rfl, hp, rfl⟩⟩
  | symm q r _ ih => exact ih.symm
  | trans q r s _ _ ih ih' =>
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · obtain ⟨p₁, e₁, n₁, d₁⟩ := ih.1 p hp
      obtain ⟨p₂, e₂, n₂, d₂⟩ := ih'.1 p₁ n₁
      exact ⟨p₂, e₂.trans e₁, n₂, d₁.trans d₂⟩
    · obtain ⟨p₁, e₁, n₁, d₁⟩ := ih'.2 p hp
      obtain ⟨p₂, e₂, n₂, d₂⟩ := ih.2 p₁ n₁
      exact ⟨p₂, e₂.trans e₁, n₂, d₁.trans d₂⟩

/-- Points of one class have the same values. -/
theorem values_eq_of_cls_eq {p q : Point T} (h : cls p = cls q) : values p.2 = values q.2 :=
  congrArg (Quot.lift (fun x : Point T => values x.2) fun _ _ ⟨_, hs⟩ =>
    (Step.values_eq hs).symm) h

/-- Three points, the outer two near the middle and each other, pass to glued points. -/
theorem triple_iff (x y : GluedSpace T.side T.perm T.ideal) {r r' : Point T} (h : cls r = cls r') :
    (∃ p q, cls p = x ∧ cls q = y ∧ Near p q ∧ Near q r ∧ Near p r) ↔
      ∃ p q, cls p = x ∧ cls q = y ∧ Near p q ∧ Near q r' ∧ Near p r' := by
  refine iff_of_eq (congrArg (Quot.lift (fun r : Point T =>
    ∃ p q, cls p = x ∧ cls q = y ∧ Near p q ∧ Near q r ∧ Near p r) ?_) h)
  rintro r r' ⟨f, hs⟩
  have hs : Step f r r' := hs
  refine propext ⟨fun ⟨p, q, hx, hy, hpq, hqr, hpr⟩ => ?_,
    fun ⟨p, q, hx, hy, hpq, hqr, hpr⟩ => ?_⟩
  · obtain ⟨p', hp⟩ := exists_step (hpr.1.trans hs.1) (hpr.eq_zero hs.2.1)
    obtain ⟨q', hq⟩ := exists_step (hqr.1.trans hs.1) (hqr.eq_zero hs.2.1)
    exact ⟨p', q', hp.cls_eq.symm.trans hx, hq.cls_eq.symm.trans hy, (hp.near_iff hq).2 hpq,
      (hq.near_iff hs).2 hqr, (hp.near_iff hs).2 hpr⟩
  · have h0 : r'.2.1 (T.perm f (T.side (f, false)).2) = 0 := by rw [hs.2.2.2]; simp [hs.2.1]
    obtain ⟨p', hp⟩ := exists_step_back (hpr.1.trans hs.2.2.1) (hpr.eq_zero h0)
    obtain ⟨q', hq⟩ := exists_step_back (hqr.1.trans hs.2.2.1) (hqr.eq_zero h0)
    exact ⟨p', q', hp.cls_eq.trans hx, hq.cls_eq.trans hy, (hp.near_iff hq).1 hpq,
      (hq.near_iff hs).1 hqr, (hp.near_iff hs).1 hpr⟩

open Classical in
/-- The cocycle of a potential: the quotient of its values at near representatives. -/
def cocycle (D : Point T → G) (x y : M) : G :=
  if h : ∃ pq : Point T × Point T,
      T.homeo (cls pq.1) = x ∧ T.homeo (cls pq.2) = y ∧ Near pq.1 pq.2
  then D h.choose.1 * (D h.choose.2)⁻¹ else 1

/-- The cocycle at near points. -/
theorem cocycle_eq (hD : IsPotential B D) {p q : Point T} (h : Near p q) :
    cocycle D (T.homeo (cls p)) (T.homeo (cls q)) = D p * (D q)⁻¹ := by
  classical
  have hex : ∃ pq : Point T × Point T, T.homeo (cls pq.1) = T.homeo (cls p) ∧
      T.homeo (cls pq.2) = T.homeo (cls q) ∧ Near pq.1 pq.2 := ⟨(p, q), rfl, rfl, h⟩
  rw [cocycle, dif_pos hex]
  obtain ⟨h1, h2, h3⟩ := hex.choose_spec
  obtain ⟨p', e, hn, hd⟩ := exists_near hD (T.homeo.injective h2) _ h3
  obtain rfl : p = p' :=
    h.eq hn (values_eq_of_cls_eq (e.trans (T.homeo.injective h1)))
  exact hd

/-- A saturated open set of points gives an open set of the space. -/
theorem isOpen_image {S : Set (Point T)} (hS : IsOpen S)
    (hsat : ∀ r r', cls r = cls r' → r ∈ S → r' ∈ S) :
    IsOpen {y | ∃ q ∈ S, T.homeo (cls q) = y} := by
  have e : {y | ∃ q ∈ S, T.homeo (cls q) = y} = T.homeo '' (cls '' S) := by
    ext y
    simp
  rw [e, T.homeo.isOpen_image]
  refine (isQuotientMap_quot_mk (r := GlueStep T.side T.perm T.ideal)).isOpen_preimage.1 ?_
  have e' : cls ⁻¹' (cls '' S) = S :=
    Set.Subset.antisymm (fun r ⟨q, hq, h⟩ => hsat q r h hq) (Set.subset_preimage_image _ _)
  exact e'.symm ▸ hS

/-- The cocycle of a potential is a local cocycle. -/
theorem isLocalCocycle (hD : IsPotential B D) : IsLocalCocycle (cocycle D) := by
  have hsurj : ∀ x : M, ∃ p : Point T, T.homeo (cls p) = x := fun x => by
    obtain ⟨p, hp⟩ := Quot.exists_rep (T.homeo.symm x)
    exact ⟨p, by rw [cls, hp, T.homeo.apply_symm_apply]⟩
  refine ⟨fun x => ?_, fun x => ?_⟩
  · obtain ⟨p, rfl⟩ := hsurj x
    rw [cocycle_eq hD (near_refl p), mul_inv_cancel]
  · obtain ⟨p₀, rfl⟩ := hsurj x
    have hV := isOpen_image (S := ⋃ p ∈ {p | cls p = cls p₀}, {q | Near p q})
      (isOpen_biUnion fun p _ => isOpen_near p) (by
        intro r r' h hr
        obtain ⟨p, hp, hn⟩ := Set.mem_iUnion₂.1 hr
        obtain ⟨p', e, hn', -⟩ := exists_near hD h p hn
        exact Set.mem_iUnion₂.2 ⟨p', e.trans hp, hn'⟩)
    filter_upwards [hV.mem_nhds
      ⟨p₀, Set.mem_iUnion₂.2 ⟨p₀, rfl, near_refl p₀⟩, rfl⟩] with y hy
    obtain ⟨q, hq, rfl⟩ := hy
    obtain ⟨p, hp, hpq⟩ := Set.mem_iUnion₂.1 hq
    have hS : IsOpen {r : Point T | ∃ p' q', cls p' = cls p₀ ∧ cls q' = cls q ∧ Near p' q' ∧
        Near q' r ∧ Near p' r} := by
      have e : {r : Point T | ∃ p' q', cls p' = cls p₀ ∧ cls q' = cls q ∧ Near p' q' ∧
          Near q' r ∧ Near p' r} = ⋃ (i : {i : Point T × Point T //
            cls i.1 = cls p₀ ∧ cls i.2 = cls q ∧ Near i.1 i.2}),
              {r | Near i.1.2 r} ∩ {r | Near i.1.1 r} := by
        ext r
        refine ⟨fun ⟨p', q', a, b, c, d, e⟩ => Set.mem_iUnion.2 ⟨⟨(p', q'), a, b, c⟩, d, e⟩,
          fun h => ?_⟩
        obtain ⟨i, d, e⟩ := Set.mem_iUnion.1 h
        exact ⟨_, _, i.2.1, i.2.2.1, i.2.2.2, d, e⟩
      exact e ▸ isOpen_iUnion fun i => (isOpen_near _).inter (isOpen_near _)
    have hW := isOpen_image hS fun r r' h hr => (triple_iff _ _ h).1 hr
    filter_upwards [hW.mem_nhds ⟨q, ⟨p, q, hp, rfl, hpq, near_refl q, hpq⟩, rfl⟩] with z hz
    obtain ⟨r, ⟨p', q', hp', hq', h1, h2, h3⟩, rfl⟩ := hz
    rw [← hp', ← hq', cocycle_eq hD h1, cocycle_eq hD h2, cocycle_eq hD h3]
    group

variable (hD : IsPotential B D)

/-- The transport along a class of paths. -/
def transport {x y : M} (γ : Path.Homotopic.Quotient x y) : G :=
  ((isLocalCocycle hD).isCoveringMap.monodromy γ ⟨⟨x, 1⟩, rfl⟩).1.value

/-- Transport composes. -/
theorem transport_trans {x y z : M} (a : Path.Homotopic.Quotient x y)
    (b : Path.Homotopic.Quotient y z) :
    transport hD (a.trans b) = transport hD a * transport hD b := by
  have hφ := isLocalCocycle hD
  rw [transport, hφ.isCoveringMap.monodromy_trans_apply]
  generalize hp : hφ.isCoveringMap.monodromy a ⟨⟨x, 1⟩, rfl⟩ = p
  obtain ⟨⟨q, g⟩, hq⟩ := p
  obtain rfl : q = y := hq
  rw [show transport hD a = g from congrArg (fun u => u.1.value) hp]
  exact hφ.monodromy_mul_left b g

/-- The constant path transports by one. -/
theorem transport_refl (x : M) : transport hD (Path.Homotopic.Quotient.refl x) = 1 :=
  congrArg (fun p : (IsLocalCocycle.Total.point : IsLocalCocycle.Total (cocycle D) → M) ⁻¹' {x} =>
    p.1.value) (congrFun (isLocalCocycle hD).isCoveringMap.monodromy_refl ⟨⟨x, 1⟩, rfl⟩)

/-- Backwards the transport is inverted. -/
theorem transport_symm {x y : M} (a : Path.Homotopic.Quotient x y) :
    transport hD a.symm = (transport hD a)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← transport_trans, Path.Homotopic.Quotient.trans_symm, transport_refl]

/-- The holonomy of a loop is the inverse of its transport. -/
theorem holonomy_eq_transport {x : M} (γ : FundamentalGroup M x) :
    (isLocalCocycle hD).holonomy x γ = (transport hD γ)⁻¹ :=
  rfl

/-- Along a path through one tetrahedron the transport is the quotient of the potential. -/
theorem transport_of_lift {x y : M} (γ : Path x y) (p : I → Point T) (hp : Continuous p)
    (h : ∀ s, T.homeo (cls (p s)) = γ s) :
    transport hD (Path.Homotopic.Quotient.mk γ) = D (p 0) * (D (p 1))⁻¹ := by
  have hh : ∀ t, ∀ᶠ s in 𝓝 t, D (p 0) * (D (p s))⁻¹ =
      D (p 0) * (D (p t))⁻¹ * cocycle D (γ t) (γ s) := fun t => by
    filter_upwards [(hp.tendsto t).eventually ((isOpen_near (p t)).mem_nhds (near_refl _))]
      with s hs
    rw [← h t, ← h s, cocycle_eq hD hs]
    group
  have := (isLocalCocycle hD).monodromy_mk γ (fun s => D (p 0) * (D (p s))⁻¹) hh
  simp only [mul_inv_cancel] at this
  rw [transport, this]

/-- The centre of a tetrahedron as a point. -/
def centrePoint (t : T.Tet) : Point T :=
  ⟨t, ⟨towardsSide 0 0, towardsSide_mem 0 0 _⟩⟩

/-- Through a face the transport is its factor, for a potential that is one at the centres. -/
theorem transport_crossingPath (hc : ∀ t, D (centrePoint t) = 1) (f : T.Face) :
    transport hD (Path.Homotopic.Quotient.mk (T.crossingPath f)) = B f := by
  have hseg : ∀ (t : T.Tet) (a : Fin 4), Continuous fun s : I =>
      (⟨t, towardsSide a s, towardsSide_mem a s _⟩ : Point T) := fun t a => by
    refine continuous_sigmaMk.comp (Continuous.subtype_mk (continuous_pi fun b => ?_) _)
    simp only [towardsSide]
    split_ifs <;> fun_prop
  have h0 : ∀ (t : T.Tet) (a : Fin 4),
      (⟨t, towardsSide a 0, towardsSide_mem a 0 _⟩ : Point T) = centrePoint t := fun t a =>
    Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun b => by simp [towardsSide, centrePoint])))
  have hs : Step f ⟨(T.side (f, false)).1, towardsSide (T.side (f, false)).2 1,
      towardsSide_mem _ _ _⟩
      ⟨(T.side (f, true)).1, towardsSide (T.side (f, true)).2 1, towardsSide_mem _ _ _⟩ := by
    refine ⟨rfl, by simp [towardsSide], rfl, funext fun b => ?_⟩
    have h : b = (T.side (f, true)).2 ↔ (T.perm f).symm b = (T.side (f, false)).2 := by
      rw [← T.perm_apex f, Equiv.symm_apply_eq]
    simp only [towardsSide, Function.comp_apply, h]
  rw [crossingPath, Path.Homotopic.Quotient.mk_trans, transport_trans,
    Path.Homotopic.Quotient.mk_symm, transport_symm,
    transport_of_lift hD _ _ (hseg _ _) fun _ => rfl,
    transport_of_lift hD _ _ (hseg _ _) fun _ => rfl, h0, h0, hc, hc, hD f _ _ hs]
  group

/-- The holonomy of the loop through a face, along paths with trivial transport. -/
theorem holonomy_crossingLoop (hc : ∀ t, D (centrePoint t) = 1) {x₀ : M}
    (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t)) (hγ : ∀ t, transport hD (γ t) = 1)
    (f : T.Face) : (isLocalCocycle hD).holonomy x₀ (T.crossingLoop γ f) = (B f)⁻¹ := by
  rw [holonomy_eq_transport]
  refine congrArg Inv.inv ?_
  show transport hD (((γ _).trans _).trans (γ _).symm) = _
  rw [transport_trans, transport_trans, transport_symm, hγ, hγ, transport_crossingPath hD hc]
  group

end TuraevViro.GluedTetrahedra.PotentialHolonomy

end
