/-
Closed orbifolds are cut open along two copies of a surface and glued again crosswise.
-/
import Canon.Lemmas.Manifold.PartialGluing
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Union.Agree
import Canon.Lemmas.FurtherProofs.Orbifold.Union.LocalGroups

/-!
# Existence of crossings

The complement of the middles of the two collars is glued to the collars, with their positive halves
exchanged.

## Main results

* `FurtherProofs.Orbifold.Join.IsPair.exists_isCrossing`: the orbifold exists.
* `FurtherProofs.Orbifold.Join.IsCrossing.isLocallyDouble`,
  `FurtherProofs.Orbifold.Join.IsCrossing.isSharp`: its local groups are those of the given one.
-/

open scoped Topology
open Set Filter Function

noncomputable section

namespace FurtherProofs.Orbifold.Join

open OrbifoldSpace

section Topology

variable {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y]
  {u : Bool → OpenPartialHomeomorph (ℝ × S) Y} {A B : Set ℝ} {y : Y}

/-- The part of the collars over `A`. -/
private def part (u : Bool → OpenPartialHomeomorph (ℝ × S) Y) (A : Set ℝ) : Set Y :=
  ⋃ b, u b '' (Prod.fst ⁻¹' A)

/-- The exchange of the positive halves of the collars. -/
private def exchange (u : Bool → OpenPartialHomeomorph (ℝ × S) Y) : Y → Y :=
  extend (fun p : Bool × ℝ × S => u p.1 p.2) (fun p => u (if 0 < p.2.1 then !p.1 else p.1) p.2) id

private theorem part_mono (h : A ⊆ B) : part u A ⊆ part u B :=
  iUnion_mono fun _ => image_mono (preimage_mono h)

namespace IsPair

variable (h : IsPair u)
include h

private theorem mem_part_iff {b : Bool} {p : ℝ × S} : u b p ∈ part u A ↔ p.1 ∈ A := by
  simp [part, h.apply_eq_iff]

private theorem part_compl : part u Aᶜ = part u univ \ part u A := by
  refine subset_antisymm (fun y hy => ?_) fun y hy => ?_
  · obtain ⟨b, p, hp, rfl⟩ := mem_iUnion.1 hy
    exact ⟨h.mem_part_iff.2 (mem_univ _), fun h1 => hp (h.mem_part_iff.1 h1)⟩
  · obtain ⟨b, p, -, rfl⟩ := mem_iUnion.1 hy.1
    exact h.mem_part_iff.2 fun h1 => hy.2 (h.mem_part_iff.2 h1)

private theorem isOpen_part (hA : IsOpen A) : IsOpen (part u A) :=
  isOpen_iUnion fun b => (u b).isOpen_image_of_subset_source (hA.preimage continuous_fst)
    fun _ _ => h.mem_source b _

private theorem isCompact_part [CompactSpace S] (hA : IsCompact A) : IsCompact (part u A) :=
  isCompact_iUnion fun b => by
    refine IsCompact.image_of_continuousOn ?_ ((u b).continuousOn.mono fun _ _ => h.mem_source b _)
    simpa [prod_univ] using hA.prod (isCompact_univ (X := S))

private theorem exchange_apply (b : Bool) (p : ℝ × S) :
    exchange u (u b p) = u (if 0 < p.1 then !b else b) p :=
  Injective.extend_apply (fun _ _ h1 => Prod.ext (h.apply_eq_iff.1 h1).1 (h.apply_eq_iff.1 h1).2)
    _ _ (b, p)

private theorem exchange_mem (hy : y ∈ part u A) : exchange u y ∈ part u A := by
  obtain ⟨b, p, hp, rfl⟩ := mem_iUnion.1 hy
  exact h.exchange_apply b p ▸ h.mem_part_iff.2 hp

private theorem exchange_exchange (hy : y ∈ part u A) : exchange u (exchange u y) = y := by
  obtain ⟨b, p, -, rfl⟩ := mem_iUnion.1 hy
  rw [h.exchange_apply, h.exchange_apply]
  split_ifs <;> simp

/-- The complement of the middles and the collars are glued. -/
private theorem exists_glued [T2Space Y] [CompactSpace Y] [CompactSpace S] [Nonempty S]
    {e : OpenPartialHomeomorph Y Y} (he : e.source = part u {0}ᶜ) (he' : ∀ y, e y = exchange u y) :
    ∃ (Y' : Type) (_ : TopologicalSpace Y') (a i : OpenPartialHomeomorph Y Y') (Ψ : Y ≃ Y'),
      T2Space Y' ∧ CompactSpace Y' ∧ a.source = part u univ ∧ i.source = (part u {0})ᶜ ∧
        i.target ∪ a.target = univ ∧ (a.trans i.symm).source ⊆ e.source ∧
          EqOn (a.trans i.symm) e (a.trans i.symm).source ∧ EqOn Ψ i i.source ∧
            EqOn a (Ψ ∘ exchange u) a.source := by
  classical
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have h1 : part u {0}ᶜ = part u univ \ part u {0} := h.part_compl
  obtain ⟨Y', _, _, a, i, ha, hi, hY', hai⟩ := Topology.exists_glued
    (U := part u univ) (W := (part u {0})ᶜ) (e := e) (h.isOpen_part isOpen_univ)
    (h.isCompact_part isCompact_singleton).isClosed.isOpen_compl
    ⟨u true (0, s₀), h.mem_part_iff.2 (mem_univ _)⟩
    ⟨u true (1, s₀), fun h2 => one_ne_zero (h.mem_part_iff.1 h2)⟩
    (he.le.trans (part_mono (subset_univ _)))
    (fun y hy => by
      rw [← e.right_inv hy, he']
      exact (h1.le (h.exchange_mem (he.le (e.map_target hy)))).2)
    fun y hy hy' z hz hz' => by
      have h2 : y ∈ part u {0} := by
        by_contra h2
        exact hy' (he.ge (h1.ge ⟨hy, h2⟩))
      have h3 : z ∉ part u univ := fun h3 => hz' <| by
        have h4 := h1.ge ⟨h3, hz⟩
        rw [← h.exchange_exchange h4, ← he']
        exact e.map_source (he.ge (h.exchange_mem h4))
      refine ⟨part u (Ioo (-1) 1), (h.isOpen_part isOpen_Ioo).mem_nhds (part_mono (by simp) h2),
        (part u (Icc (-1) 1))ᶜ, (h.isCompact_part isCompact_Icc).isClosed.isOpen_compl.mem_nhds
          fun h4 => h3 (part_mono (subset_univ _) h4), fun w hw _ h4 => h4 ?_⟩
      exact he' w ▸ h.exchange_mem (part_mono Ioo_subset_Icc_self hw)
  have hglue {y : Y} (hy : y ∈ part u {0}ᶜ) : a y = i (exchange u y) :=
    (hai y (h1.le hy).1 _ (h1.le (h.exchange_mem hy)).2).2 ⟨he.ge hy, he' y⟩
  have hΨ : Bijective fun y => if y ∈ part u {0} then a y else i y := by
    refine ⟨fun y z hyz => ?_, fun z => ?_⟩
    · have h2 {y : Y} (hy : y ∈ part u {0}) : y ∈ part u univ := part_mono (subset_univ _) hy
      by_cases hy : y ∈ part u {0} <;> by_cases hz : z ∈ part u {0} <;>
        simp only [hy, hz, if_true, if_false] at hyz
      · exact a.injOn (ha.ge (h2 hy)) (ha.ge (h2 hz)) hyz
      · exact absurd hy (h1.le (he.le ((hai y (h2 hy) z hz).1 hyz).1)).2
      · exact absurd hz (h1.le (he.le ((hai z (h2 hz) y hy).1 hyz.symm).1)).2
      · exact i.injOn (hi.ge hy) (hi.ge hz) hyz
    · rcases hY'.ge (mem_univ z) with hz | hz
      · by_cases hy : a.symm z ∈ part u {0}
        · exact ⟨_, (if_pos hy).trans (a.right_inv hz)⟩
        · have h2 := h1.ge ⟨ha.le (a.map_target hz), hy⟩
          exact ⟨_, (if_neg (h1.le (h.exchange_mem h2)).2).trans
            ((hglue h2).symm.trans (a.right_inv hz))⟩
      · exact ⟨_, (if_neg (hi.le (i.map_target hz))).trans (i.right_inv hz)⟩
  let Ψ : Y ≃ Y' := .ofBijective _ hΨ
  have hΨi : EqOn Ψ i i.source := fun y hy => if_neg (hi.le hy)
  have hΨa : EqOn a (Ψ ∘ exchange u) a.source := fun y hy => by
    by_cases hy' : y ∈ part u {0}
    · obtain ⟨b, p, hp, rfl⟩ := mem_iUnion.1 hy'
      have h2 : exchange u (u b p) = u b p := by
        rw [h.exchange_apply, if_neg (show p.1 = 0 from hp).not_gt]
      exact ((congrArg Ψ h2).trans (if_pos hy')).symm
    · have h2 := h1.ge ⟨ha.le hy, hy'⟩
      exact (hglue h2).trans (hΨi (hi.ge (h1.le (h.exchange_mem h2)).2)).symm
  have key {y : Y} (hy : y ∈ (a.trans i.symm).source) : y ∈ e.source ∧ e y = i.symm (a y) :=
    (hai y (ha.le hy.1) _ (hi.le (i.map_target hy.2))).1 (i.right_inv hy.2).symm
  refine ⟨Y', _, a, i, Ψ, ‹_›, ⟨?_⟩, ha, hi, union_comm _ _ ▸ hY', fun y hy => (key hy).1,
    fun y hy => (key hy).2.symm, hΨi, hΨa⟩
  have h2 : (part u (Ioo (-1) 1))ᶜ ⊆ i.source := (compl_subset_compl.2 (part_mono (by simp))).trans
    hi.ge
  have h3 : part u (Icc (-1) 1) ⊆ a.source := (part_mono (subset_univ _)).trans ha.ge
  refine (((h.isOpen_part isOpen_Ioo).isClosed_compl.isCompact.image_of_continuousOn
    (i.continuousOn.mono h2)).union ((h.isCompact_part isCompact_Icc).image_of_continuousOn
      (a.continuousOn.mono h3))).of_isClosed_subset isClosed_univ fun z _ => ?_
  obtain ⟨y, rfl⟩ := Ψ.surjective z
  by_cases hy : y ∈ part u (Ioo (-1) 1)
  · have h4 := part_mono Ioo_subset_Icc_self (h.exchange_mem hy)
    exact .inr ⟨_, h4, (hΨa (h3 h4)).trans (congrArg Ψ (h.exchange_exchange hy))⟩
  · exact .inl ⟨y, hy, (hΨi (h2 hy)).symm⟩

end IsPair

end Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {Y : Type} [TopologicalSpace Y]
  [OrbifoldSpace I Y]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {S : Type}
  [TopologicalSpace S] [OrbifoldSpace I' S] {n : ℕ} {T : MetricFrame I Y (n + 1)}
  {TS : MetricFrame I' S n} {F : QuaternionBundle T} {G : QuaternionBundle TS}
  {u : Bool → OpenPartialHomeomorph (ℝ × S) Y}

/-- **Crossings exist.** -/
theorem IsPair.exists_isCrossing [I.Boundaryless] [T2Space Y] [CompactSpace Y] [T2Space S]
    [CompactSpace S] [Nonempty S] (h : IsPair u)
    (hu : ∀ b, G.cylinder.AgreesAlong F.toMetricBundle (u b)) :
    ∃ (Y' : Type) (_ : TopologicalSpace Y') (_ : OrbifoldSpace I Y') (T' : MetricFrame I Y' (n + 1))
      (F' : QuaternionBundle T') (v : Bool → OpenPartialHomeomorph (ℝ × S) Y') (Ψ : Y ≃ Y'),
      T2Space Y' ∧ CompactSpace Y' ∧ IsCrossing G F F' u v Ψ := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have : Nonempty Y := ⟨u true (0, s₀)⟩
  -- the exchange keeps the bundle off the middles
  obtain ⟨e, he, he', h1⟩ := MetricBundle.exists_agreesAlong_of_agreesAt (F := F.toMetricBundle)
    (F' := F.toMetricBundle) (h.isOpen_part isOpen_compl_singleton) (U := part u {0}ᶜ)
    (f := exchange u)
    (fun y hy z hz h1 => by rw [← h.exchange_exchange hy, h1, h.exchange_exchange hz])
    fun y hy => by
      obtain ⟨b, p, hp, rfl⟩ := mem_iUnion.1 hy
      refine ((hu b).agreesAt (h.mem_source b p)).of_comp_eq
        ((hu (if 0 < p.1 then !b else b)).agreesAt (h.mem_source _ p)) ?_
      have h2 : ∀ᶠ q : ℝ × S in 𝓝 p, 0 < q.1 ↔ 0 < p.1 := by
        rcases (show p.1 ≠ 0 from hp).lt_or_gt with h2 | h2
        · filter_upwards [continuous_fst.continuousAt.eventually_lt_const h2] with q hq
          exact iff_of_false hq.not_gt h2.not_gt
        · filter_upwards [continuous_fst.continuousAt.eventually_const_lt h2] with q hq
          exact iff_of_true hq h2
      filter_upwards [h2] with q hq
      simp only [h.exchange_apply, hq]
  obtain ⟨Y', _, a, i, Ψ, _, _, ha, hi, hY', h2, h3, hΨi, hΨa⟩ := h.exists_glued he he'
  have hua (b : Bool) (p : ℝ × S) : u b p ∈ a.source := ha.ge (h.mem_part_iff.2 (mem_univ _))
  have hui (b : Bool) : u b (1, s₀) ∈ i.source := hi.ge fun h4 => one_ne_zero (h.mem_part_iff.1 h4)
  obtain ⟨_, T', F', h4, h5⟩ := QuaternionBundle.exists_agreesAlong_of_nonempty ⟨_, hui true⟩
    ⟨_, hua true (0, s₀)⟩ hY' (h1.of_eqOn h2 h3)
  refine ⟨Y', _, _, T', F', fun b => (u b).trans a, Ψ, ‹_›, ‹_›, h,
    ⟨fun b => eq_univ_of_forall fun p => ⟨h.mem_source b p, hua b p⟩, ?_⟩,
    fun b x s hx => ?_, fun b x s hx => ?_, hu, fun b => (hu b).trans h5, fun y hy => ?_⟩
  · refine disjoint_left.2 fun z hz hz' => ?_
    obtain ⟨p, -, rfl⟩ := ((u false).trans a).image_source_eq_target.ge hz
    obtain ⟨q, -, h6⟩ := ((u true).trans a).image_source_eq_target.ge hz'
    exact Bool.noConfusion (h.apply_eq_iff.1 (a.injOn (hua true q) (hua false p) h6)).1
  · refine .trans ?_ (hΨa (hua b (x, s))).symm
    rw [comp_apply, h.exchange_apply, if_neg hx.not_gt]
  · refine .trans ?_ (hΨa (hua (!b) (x, s))).symm
    rw [comp_apply, h.exchange_apply, if_pos hx, Bool.not_not]
  · have h6 : y ∈ i.source := hi.ge fun h6 => by
      obtain ⟨b, ⟨x, s⟩, rfl, h7⟩ := mem_iUnion.1 h6
      exact hy b s h7
    exact (h4.agreesAt h6).congr (hΨi.eventuallyEq_of_mem (i.open_source.mem_nhds h6))

variable {Y' : Type} [TopologicalSpace Y'] [OrbifoldSpace I Y'] {T' : MetricFrame I Y' (n + 1)}
  {F' : QuaternionBundle T'} {v : Bool → OpenPartialHomeomorph (ℝ × S) Y'} {Ψ : Y ≃ Y'}

/-- Near each point the crossing is part of the given orbifold. -/
private theorem IsCrossing.exists_isPositive (h : IsCrossing G F F' u v Ψ) (z : Y') :
    ∃ j : OpenPartialHomeomorph Y Y', z ∈ j.target ∧ T.IsPositive T' j := by
  obtain ⟨y, rfl⟩ := Ψ.surjective z
  by_cases hy : ∀ b s, u b (0, s) ≠ y
  · obtain ⟨j, hj, h1, h2⟩ := h.agreesAt y hy
    exact ⟨j, h1.eq_of_nhds ▸ j.map_source hj, h2.isPositive⟩
  · push Not at hy
    obtain ⟨b, s, rfl⟩ := hy
    have h1 : (u b).symm (u b (0, s)) = (0, s) := (u b).left_inv (h.isPair.mem_source _ _)
    have h2 : u b (0, s) ∈ ((u b).symm.trans (v b)).source :=
      ⟨(u b).map_source (h.isPair.mem_source _ _), h.isPair'.mem_source _ _⟩
    refine ⟨_, ?_, ((h.agreesAlong b).symm.trans (h.agreesAlong' b)).isPositive⟩
    rw [h.apply_of_nonpos b 0 s le_rfl, ← h1]
    exact OpenPartialHomeomorph.map_source _ h2

/-- Crossings have local groups of order at most two if the given orbifold does. -/
theorem IsCrossing.isLocallyDouble [I.Boundaryless] (h : IsCrossing G F F' u v Ψ)
    (hY : IsLocallyDouble I Y) : IsLocallyDouble I Y' := hasOrder_two_iff.1 fun y => by
  obtain ⟨j, hj, h1⟩ := h.exists_isPositive (proj y)
  exact h1.hasOrderAt (hasOrder_two_iff.2 hY) hj

/-- Crossings have all regular points if the given orbifold does. -/
theorem IsCrossing.isSharp (h : IsCrossing G F F' u v Ψ) (hY : IsSharp I Y) : IsSharp I Y' := by
  rintro y ⟨V, hV, hi⟩
  obtain ⟨j, hj, h1⟩ := h.exists_isPositive (proj y)
  exact h1.mem_regular hY hj hV hi

end FurtherProofs.Orbifold.Join
