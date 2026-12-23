/-
The conditions on the edges of matched ideal tetrahedra and the official ones.
-/
import Canon.Lemmas.Links2.EdgeDegree
import Canon.Lemmas.Links2.HyperbolicGluing.Group
import Canon.Lemmas.Links2.Proofs.GluedTriangulation.EdgeWalk
import Canon.Lemmas.Links2.Proofs.Hyperbolic.FlagRatio
import Canon.Lemmas.Links2.Proofs.IdealGluing.Gluing
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealGluing.EdgeWalk

/-!
# The edges of matched ideal tetrahedra

Matched ideal tetrahedra form an official gluing `Published2.Links.IdealGluing.gluing`. The dihedral
angles, the products of the pairings around the edges and the conditions on the edges of the proofs
are the official ones of this gluing.

## Main results

* `Published2.Links.IdealGluing.angle_eq`: the dihedral angles.
* `Published2.Links.IdealGluing.cycleElt_smul`: the products of the pairings around an edge.
* `Published2.Links.IdealGluing.isEdgeCycle_iff`: the conditions on one edge.
* `Published2.Links.IdealGluing.isGauge_iff`: the conditions on all edges.
* `Published2.Links.IdealGluing.group_eq`: the groups of the pairings.
-/

noncomputable section

open Canon (UpperHalfSpace3)
open Hyperbolic.UpperHalfSpace (toOther)
open Published2.EdgeDegree (Corner next)
open Published2.IdealTetrahedron (dihedralAngle edgeInvariant)
open scoped MatrixGroups

namespace Published2.Links.IdealGluing

/-! ### The official conditions depend only on the edge -/

/-- The invariant of an edge does not depend on the order of its two faces. -/
theorem edgeInvariant_comm {v : Fin 4 → OnePoint ℂ} (hv : Function.Injective v)
    (h : (Hyperbolic.shapeParameter v).im ≠ 0) {a b : Fin 4} (hab : a ≠ b) :
    edgeInvariant v a b = edgeInvariant v b a := by
  obtain ⟨ρ, rfl, rfl, hρ⟩ := IdealTetrahedron.exists_perm hv h hab
  obtain ⟨σ, h0, h1, h2, h3⟩ : ∃ σ : Equiv.Perm (Fin 4), σ 0 = ρ 1 ∧ σ 1 = ρ 0 ∧ σ 2 = ρ 3 ∧
    σ 3 = ρ 2 := ⟨ρ * Equiv.swap 0 1 * Equiv.swap 2 3, rfl, rfl, rfl, rfl⟩
  have e : Hyperbolic.shapeParameter (v ∘ σ) = Hyperbolic.shapeParameter (v ∘ ρ) := by
    simp only [Hyperbolic.shapeParameter, Function.comp_apply, h0, h1, h2, h3]
    ring
  rw [IdealTetrahedron.edgeInvariant_eq hv ρ hρ, ← h2, ← h3,
    IdealTetrahedron.edgeInvariant_eq hv σ (e ▸ hρ), e]

variable {ι : Type*}

/-- Walking back leads to the first place, in the other direction. -/
theorem iterate_flip (T : TetrahedralGluing ι) (n : ℕ) (x : Corner ι) :
    (next T)^[n] ((next T)^[n] x).flip = x.flip := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', EdgeDegree.next_flip_next, ih]

/-- A walk and the walk in the other direction return after the same number of steps. -/
theorem minimalPeriod_flip (T : TetrahedralGluing ι) (x : Corner ι) :
    Function.minimalPeriod (next T) x.flip = Function.minimalPeriod (next T) x := by
  refine Function.minimalPeriod_eq_minimalPeriod_iff.2 fun n => ⟨fun hn => ?_, fun hn => ?_⟩
  · have := iterate_flip T n x.flip
    rwa [hn.eq] at this
  · have := iterate_flip T n x
    rwa [hn.eq] at this

/-- A product over a cycle does not depend on its first place. -/
theorem prod_iterate_succ {α M : Type*} [CommMonoid M] (φ : α → M) {f : α → α} {x : α} {m : ℕ}
    (hx : f^[m] x = x) :
    ∏ i ∈ Finset.range m, φ (f^[i + 1] x) = ∏ i ∈ Finset.range m, φ (f^[i] x) := by
  cases m with
  | zero => rfl
  | succ m => rw [Finset.prod_range_succ, hx, Finset.prod_range_succ', Function.iterate_zero_apply]

/-- A product over a walk around an edge that returns does not depend on the direction. -/
theorem prod_iterate_flip {M : Type*} [CommMonoid M] (T : TetrahedralGluing ι) {φ : Corner ι → M}
    (hφ : ∀ y : Corner ι, φ y.flip = φ y) {x : Corner ι} {m : ℕ} (hx : (next T)^[m] x = x) :
    ∏ i ∈ Finset.range m, φ ((next T)^[i] x.flip) = ∏ i ∈ Finset.range m, φ ((next T)^[i] x) := by
  cases m with
  | zero => rfl
  | succ n =>
    rw [← prod_iterate_succ φ hx, ← Finset.prod_flip]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi := Finset.mem_range_succ_iff.1 hi
    have e := iterate_flip T (n - i) ((next T)^[i + 1] x)
    rw [← Function.iterate_add_apply, show n - i + (i + 1) = n + 1 by omega, hx] at e
    rw [e, hφ]

/-- There are tetrahedra around every edge. -/
theorem pos_of_isEdgeCycle {G : HyperbolicGluing ι} {x : Corner ι} {m : ℕ}
    (hx : G.IsEdgeCycle x m) : 0 < m := by
  refine Nat.pos_of_ne_zero ?_
  rintro rfl
  exact Real.two_pi_pos.ne hx.2.2

/-- Whether the tetrahedra fit together around an edge depends only on the edge: the walk may start
at the next place and it may run in the other direction. -/
theorem isEdgeCycle_next {G : HyperbolicGluing ι} {x : Corner ι} {m : ℕ} (hx : G.IsEdgeCycle x m) :
    G.IsEdgeCycle (next G.toTetrahedralGluing x) m ∧ G.IsEdgeCycle x.flip m := by
  let φ (y : Corner ι) : ℂ := edgeInvariant (G.idealVertex y.1.1) y.1.2.1 y.1.2.2
  have hφ (y : Corner ι) : φ y.flip = φ y :=
    edgeInvariant_comm (G.idealVertex_injective _) (G.im_shapeParameter_ne_zero _) y.2.symm
  obtain ⟨hm, h1, h2⟩ := (G.isEdgeCycle_iff x m).1 hx
  have hper : (next G.toTetrahedralGluing)^[m] x = x := hm ▸ Function.iterate_minimalPeriod
  have hmem : x ∈ Function.periodicPts (next G.toTetrahedralGluing) :=
    ⟨m, pos_of_isEdgeCycle hx, hper⟩
  constructor
  · exact (G.isEdgeCycle_iff _ m).2 ⟨(Function.minimalPeriod_apply hmem).trans hm,
      (prod_iterate_succ φ hper).trans h1,
      (prod_iterate_succ (M := Multiplicative ℝ) (fun y => (φ y).arg) hper).trans h2⟩
  · exact (G.isEdgeCycle_iff _ m).2 ⟨(minimalPeriod_flip _ x).trans hm,
      (prod_iterate_flip (φ := φ) _ hφ hper).trans h1,
      (prod_iterate_flip (M := Multiplicative ℝ) (φ := fun y => (φ y).arg) _
        (fun y => congrArg Complex.arg (hφ y)) hper).trans h2⟩

/-! ### One edge -/

variable {D : Canon.IdealGluing ι} (h : D.IsMatched)

/-- **The dihedral angles agree**: the angle at the edge of a flag is the official dihedral angle
between the two faces of the flag, for all flags of matched ideal tetrahedra. -/
theorem angle_eq (F : Canon.IdealGluing.Flag ι) :
    D.angle F = dihedralAngle ((gluing D h).idealVertex F.1) (F.2 2) (F.2 3) := by
  have hv := (gluing D h).idealVertex_injective F.1
  have hv' := (gluing D h).im_shapeParameter_ne_zero F.1
  have hF := hv.comp F.2.injective
  rw [dihedralAngle, edgeInvariant_comm hv hv' (F.2.injective.ne (by decide)), ← dihedralAngle,
    IdealTetrahedron.dihedralAngle_eq_abs_arg hv hv', Canon.IdealGluing.angle,
    arg_flagRatio (h.independent F.1)]
  exact congrArg (fun z : ℂ => |z.arg|) (IdealTetrahedron.shapeParameter_eq
    (hF.ne (show (0 : Fin 4) ≠ 1 by decide)) (hF.ne (show (2 : Fin 4) ≠ 3 by decide)))

/-- The walks around an edge agree. -/
theorem corner_iterate_next (F : Canon.IdealGluing.Flag ι) (n : ℕ) :
    corner (D.next^[n] F) = (next (gluing D h).toTetrahedralGluing)^[n] (corner F) :=
  Function.Semiconj.iterate_right (corner_next h) n F

variable {H : Type*} [Group H] [MulAction H UpperHalfSpace3] {p : ι → Fin 4 → H}
  (hp : ∀ i a (x : UpperHalfSpace3), p i a • x = D.pairing i a • x)

include hp in
/-- **The placing elements agree**: for elements of any group that act on hyperbolic space as the
pairings, the element that places the tetrahedron met after `n` crossings acts as the official one,
for all flags of matched ideal tetrahedra. -/
theorem cycleElt_smul (F : Canon.IdealGluing.Flag ι) (n : ℕ) (x : Hyperbolic.UpperHalfSpace) :
    D.cycleElt p F n • toOther x = toOther ((gluing D h).cycleElement (corner F) n x) := by
  induction n generalizing x with
  | zero => exact one_smul _ _
  | succ n ih =>
    rw [Canon.IdealGluing.cycleElt, HyperbolicGluing.cycleElement, mul_smul, ← corner_iterate_next]
    refine Eq.trans ?_ (ih _)
    congr 1
    rw [inv_smul_eq_iff, hp, ← Hyperbolic.UpperHalfSpace.toOther_smul]
    exact congrArg toOther ((Hyperbolic.moebius _).apply_symm_apply x).symm

include hp in
/-- The product around an edge is one exactly when the official one is, for a faithful action. -/
theorem cycleElt_eq_one_iff [FaithfulSMul H UpperHalfSpace3] (F : Canon.IdealGluing.Flag ι)
    (n : ℕ) : D.cycleElt p F n = 1 ↔ (gluing D h).cycleElement (corner F) n = 1 := by
  have key := cycleElt_smul h hp F n
  constructor
  · intro e
    refine IsometryEquiv.ext fun x => toOther.injective ?_
    rw [← key, e, one_smul]
    rfl
  · intro e
    refine eq_of_smul_eq_smul fun q : UpperHalfSpace3 => ?_
    obtain ⟨x, rfl⟩ := toOther.surjective q
    rw [key, e, one_smul]
    rfl

/-- A flag with the ends of the edge exchanged. -/
def swapEnds (F : Canon.IdealGluing.Flag ι) : Canon.IdealGluing.Flag ι :=
  (F.1, F.2 * Equiv.swap 0 1)

/-- Two flags give one place exactly when they agree up to the order of the ends of the edge. -/
theorem corner_eq_corner_iff {F F' : Canon.IdealGluing.Flag ι} :
    corner F' = corner F ↔ F' = F ∨ F' = swapEnds F := by
  obtain ⟨i, τ⟩ := F
  obtain ⟨j, τ'⟩ := F'
  obtain ⟨σ, rfl⟩ : ∃ σ, τ' = τ * σ := ⟨τ⁻¹ * τ', by simp⟩
  have key : ∀ σ : Equiv.Perm (Fin 4), σ 2 = 2 ∧ σ 3 = 3 ↔ σ = 1 ∨ σ = Equiv.swap 0 1 := by decide
  simp [corner, swapEnds, key, ← and_or_left]

include h in
/-- When the walk around an edge returns, its ends are not exchanged. -/
theorem next_iterate_eq {F : Canon.IdealGluing.Flag ι} {n : ℕ}
    (hn : corner (D.next^[n] F) = corner F) : D.next^[n] F = F := by
  have hpos : ∀ n, 0 < (D.flagRatio (D.next^[n] F)).im ↔ 0 < (D.flagRatio F).im := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Canon.IdealGluing.flagRatio_next_im_pos_iff h, ih]
  refine (corner_eq_corner_iff.1 hn).resolve_right fun e => ?_
  have hconj : D.flagRatio (swapEnds F) = (starRingEnd ℂ) (D.flagRatio F) := by
    simp [Canon.IdealGluing.flagRatio, swapEnds, Canon.IdealGluing.direction, mul_comm]
    rfl
  have := hpos n
  rw [e, hconj, Complex.conj_im, Left.neg_pos_iff] at this
  rcases (Canon.IdealGluing.flagRatio_im_ne_zero h F).lt_or_gt with h1 | h1
  exacts [(this.1 h1).not_gt h1, (this.2 h1).not_gt h1]

/-- Two flags have one edge exactly when their places agree up to the direction. -/
theorem sameEdge_iff {F F' : Canon.IdealGluing.Flag ι} : Canon.IdealGluing.SameEdge F F' ↔
    corner F' = corner F ∨ corner F' = (corner F).flip := by
  simp only [Canon.IdealGluing.SameEdge, corner, EdgeDegree.Corner.flip, Subtype.mk.injEq,
    Prod.mk.injEq, ← and_or_left]
  grind

include hp in
/-- **The conditions on the edges agree**: for elements of any group that acts faithfully on
hyperbolic space, if they act as the pairings, the flags from `F` on form an edge cycle exactly when
the tetrahedra fit together around the edge of `F` in the official sense. -/
theorem isEdgeCycle_iff [FaithfulSMul H UpperHalfSpace3] (F : Canon.IdealGluing.Flag ι) (m : ℕ) :
    D.IsEdgeCycle p F m ↔ (gluing D h).IsEdgeCycle (corner F) m := by
  have hangle : ∑ t ∈ Finset.range m, D.angle (D.next^[t] F) =
      ∑ t ∈ Finset.range m, dihedralAngle ((gluing D h).idealVertex (corner (D.next^[t] F)).1.1)
        (corner (D.next^[t] F)).1.2.1 (corner (D.next^[t] F)).1.2.2 :=
    Finset.sum_congr rfl fun t _ => angle_eq h _
  simp only [corner_iterate_next h] at hangle
  constructor
  · intro hF
    have hm : 0 < m := by
      refine Nat.pos_of_ne_zero ?_
      rintro rfl
      exact Real.two_pi_pos.ne hF.sum_angle
    have hper : Function.IsPeriodicPt (next (gluing D h).toTetrahedralGluing) m (corner F) := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← corner_iterate_next, hF.iterate_eq]
    refine ⟨(hper.minimalPeriod_le hm).antisymm (not_lt.1 fun hlt => ?_),
      (cycleElt_eq_one_iff h hp F m).1 hF.cycleElt_eq, hangle.symm.trans hF.sum_angle⟩
    refine hF.not_sameEdge 0 _ (hper.minimalPeriod_pos hm) hlt (sameEdge_iff.2 (.inl ?_))
    rw [corner_iterate_next h]
    exact Function.iterate_minimalPeriod
  · rintro ⟨rfl, hg, hs⟩
    refine ⟨next_iterate_eq h ?_, (cycleElt_eq_one_iff h hp F _).2 hg, fun s t hst ht hF => ?_,
      hangle.trans hs⟩
    · rw [corner_iterate_next h]
      exact Function.iterate_minimalPeriod
    · rw [sameEdge_iff, corner_iterate_next h, corner_iterate_next h] at hF
      rcases hF with hF | hF
      · exact hst.ne' (Function.iterate_injOn_Iio_minimalPeriod ht (hst.trans ht) hF)
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hst.le
        rw [Function.iterate_add_apply] at hF
        refine EdgeDegree.zpow_ne_flip (g := (gluing D h).toTetrahedralGluing) k _ (Eq.trans ?_ hF)
        rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]
        rfl

/-! ### All edges -/

/-- Two elements that act on hyperbolic space as matrices are equal exactly when the official
isometries of these matrices are, for a faithful action. -/
theorem eq_iff_moebius_eq [FaithfulSMul H UpperHalfSpace3] {q q' : H} {g g' : SL(2, ℂ)}
    (hq : ∀ x : UpperHalfSpace3, q • x = g • x) (hq' : ∀ x : UpperHalfSpace3, q' • x = g' • x) :
    q = q' ↔ Hyperbolic.moebius g = Hyperbolic.moebius g' := by
  constructor
  · rintro rfl
    refine IsometryEquiv.ext fun x => toOther.injective ?_
    change toOther (g • x) = toOther (g' • x)
    rw [Hyperbolic.UpperHalfSpace.toOther_smul, Hyperbolic.UpperHalfSpace.toOther_smul, ← hq, hq']
  · intro e
    refine eq_of_smul_eq_smul fun y : UpperHalfSpace3 => ?_
    obtain ⟨x, rfl⟩ := toOther.surjective y
    rw [hq, hq', ← Hyperbolic.UpperHalfSpace.toOther_smul, ← Hyperbolic.UpperHalfSpace.toOther_smul]
    exact congrArg toOther (DFunLike.congr_fun e x)

/-- Flags at one edge of a tetrahedron give one place, up to the direction. -/
theorem corner_eq_or_eq_flip {F E : Canon.IdealGluing.Flag ι} (h1 : E.1 = F.1)
    (h2 : E.2 0 = F.2 0 ∧ E.2 1 = F.2 1 ∨ E.2 0 = F.2 1 ∧ E.2 1 = F.2 0) :
    corner F = corner E ∨ corner F = (corner E).flip := by
  obtain ⟨i, τ⟩ := F
  obtain ⟨j, τ'⟩ := E
  obtain rfl : j = i := h1
  obtain ⟨σ, rfl⟩ : ∃ σ, τ' = τ * σ := ⟨τ⁻¹ * τ', by simp⟩
  have key : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 ∧ σ 1 = 1 ∨ σ 0 = 1 ∧ σ 1 = 0 →
      2 = σ 2 ∧ 3 = σ 3 ∨ 2 = σ 3 ∧ 3 = σ 2 := by decide
  simpa [corner, EdgeDegree.Corner.flip] using key σ (by simpa using h2)

include hp in
/-- **The conditions for all edges agree**: elements of a group that acts faithfully on hyperbolic
space, and that act as the pairings, satisfy the conditions of the proofs exactly when the face
pairings are proper in the official sense and faces whose pairing is the identity connect all
tetrahedra. -/
theorem isGauge_iff [FaithfulSMul H UpperHalfSpace3] :
    D.IsGauge p ↔ (gluing D h).IsProper ∧ ∀ i j, Relation.EqvGen (fun i j => ∃ a,
      ((gluing D h).partner (i, a)).1 = j ∧ Hyperbolic.moebius ((gluing D h).pairing (i, a)) = 1)
        i j := by
  have hone (i : ι) (a : Fin 4) : p i a = 1 ↔ Hyperbolic.moebius (D.pairing i a) = 1 := by
    rw [← map_one Hyperbolic.moebius]
    exact eq_iff_moebius_eq (hp i a) fun x => (one_smul H x).trans (one_smul SL(2, ℂ) x).symm
  constructor
  · intro hG
    refine ⟨fun x => ?_, fun i j => ?_⟩
    · obtain ⟨F, rfl⟩ := corner_surjective x
      obtain ⟨E, m, t, hE, -, h1, h2⟩ :=
        hG.exists_cycle F.1 (F.2 0) (F.2 1) (F.2.injective.ne (by decide))
      have hrot : (gluing D h).IsEdgeCycle (corner (D.next^[t] E)) m := by
        clear h1 h2
        induction t with
        | zero => exact (isEdgeCycle_iff h hp E m).1 hE
        | succ t ih =>
          rw [Function.iterate_succ_apply', corner_next h]
          exact (isEdgeCycle_next ih).1
      refine ⟨m, ?_⟩
      rcases corner_eq_or_eq_flip h1 h2 with e | e
      · exact e ▸ hrot
      · exact e ▸ (isEdgeCycle_next hrot).2
    · refine Relation.EqvGen.mono ?_ i j (hG.connected i j)
      rintro i j ⟨a, ha, ha'⟩
      exact ⟨a, ha, (hone i a).1 ha'⟩
  · rintro ⟨hG, hc⟩
    refine ⟨hp, fun i a => ?_, fun i k l hkl => ?_, fun i j => ?_⟩
    · refine (eq_iff_moebius_eq (g' := (D.pairing i a)⁻¹) (hp _ _) fun x => ?_).2 ?_
      · rw [inv_smul_eq_iff, hp, smul_inv_smul]
      · rw [map_inv]
        exact (gluing D h).moebius_pairing_partner (i, a)
    · obtain ⟨τ, rfl, rfl⟩ : ∃ τ : Equiv.Perm (Fin 4), τ 0 = k ∧ τ 1 = l := by
        decide +revert
      obtain ⟨m, hm⟩ := hG (corner (i, τ))
      exact ⟨(i, τ), m, 0, (isEdgeCycle_iff h hp _ m).2 hm, pos_of_isEdgeCycle hm, rfl,
        .inl ⟨rfl, rfl⟩⟩
    · refine Relation.EqvGen.mono ?_ i j (hc i j)
      rintro i j ⟨a, ha, ha'⟩
      exact ⟨a, ha, (hone i a).2 ha'⟩

/-- **The groups of the pairings agree** for all matched ideal tetrahedra: the isometries of the
proofs that the pairings generate correspond to the official ones. -/
theorem group_eq : Hyperbolic.otherGroup (gluing D h).group = D.group := by
  rw [Hyperbolic.otherGroup, HyperbolicGluing.group, MonoidHom.map_closure, ← Set.range_comp]
  exact congrArg _ (congrArg _ (funext fun f => Hyperbolic.isometryGroupEquiv_moebius _))

end Published2.Links.IdealGluing

end
