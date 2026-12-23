/-
The strata of crossings.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Given
import Canon.Lemmas.FurtherProofs.Orbifold.Union.LocalGroups

/-!
# Strata of crossings

An orbifold is cut along two copies of a surface and glued again crosswise.  The local groups stay
the same.  The parts which lie between the collars become open and closed, and so the vertices may
lie in other components than the rest.

## Main results

* `FurtherProofs.Orbifold.Join.IsFrameCrossing.isClopen_image`: parts of a crossing.
* `FurtherProofs.Orbifold.Join.IsFrameCrossing.isLocallyDouble_part`: the parts without vertices.
-/

open scoped Manifold Topology
open Set Filter

namespace FurtherProofs.Orbifold.Join

open OrbifoldSpace

variable {S Y Y' : Type*} [TopologicalSpace S] [TopologicalSpace Y] [TopologicalSpace Y']
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [OrbifoldSpace I Y] [OrbifoldSpace I Y']
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [OrbifoldSpace I' S] {n : ℕ}
  {T : MetricFrame I Y (n + 1)} {T' : MetricFrame I Y' (n + 1)} {TS : MetricFrame I' S n}
  {u : Bool → OpenPartialHomeomorph (ℝ × S) Y} {v : Bool → OpenPartialHomeomorph (ℝ × S) Y'}
  {Ψ : Y ≃ Y'} (h : IsFrameCrossing TS T T' u v Ψ)
include h

/-- **The local groups of a crossing** are those of the given orbifold. -/
theorem IsFrameCrossing.hasOrderAt {q : ℕ} {y : Y} (hy : HasOrderAt I q (lift y)) :
    HasOrderAt I q (lift (Ψ y)) := by
  by_cases hy' : ∀ b s, u b (0, s) ≠ y
  · obtain ⟨j, hj, h1, h2⟩ := h.exists_isPositive y hy'
    obtain ⟨e, he, -⟩ := h2 y hj
    exact h1.eq_of_nhds ▸ he.hasOrderAt hy
  · push Not at hy'
    obtain ⟨b, s, rfl⟩ := hy'
    obtain ⟨e, he, -⟩ := ((h.isPositive b).symm.trans (h.isPositive' b)) (u b (0, s))
      ⟨(u b).map_source (h.isPair.mem_source _ _), h.isPair'.mem_source _ _⟩
    have h1 : (u b).symm.trans (v b) (u b (0, s)) = Ψ (u b (0, s)) :=
      (congrArg (v b) ((u b).left_inv (h.isPair.mem_source _ _))).trans
        (h.apply_of_nonpos b 0 s le_rfl).symm
    exact h1 ▸ he.hasOrderAt hy

/-- **Parts of a crossing.**  The open set `Q` ends at some components `P` of the middles of the
collars, at one of them on the side of the negative numbers and at the other one on the side of the
positive numbers.  Then it becomes a part of the crossing which is open and closed. -/
theorem IsFrameCrossing.isClopen_image {Q : Set Y} (hQ : IsOpen Q) {P : Set S} (hP : IsClopen P)
    (hQ' : closure Q ⊆ Q ∪ ⋃ b, range fun s => u b (0, s)) {b : Bool}
    (hb : ∀ x s, u b (x, s) ∈ Q ↔ x < 0 ∧ s ∈ P) (hb' : ∀ x s, u (!b) (x, s) ∈ Q ↔ 0 < x ∧ s ∈ P) :
    IsClopen (Ψ '' (Q ∪ (fun s => u b (0, s)) '' P)) := by
  set A : Set Y := Q ∪ (fun s => u b (0, s)) '' P
  have hu := h.isPair
  have hA (x : ℝ) (s : S) : u b (x, s) ∈ A ↔ x ≤ 0 ∧ s ∈ P := by
    have h1 : u b (x, s) ∈ (fun s => u b (0, s)) '' P ↔ x = 0 ∧ s ∈ P := by
      simp [hu.apply_eq_iff, eq_comm, and_comm]
    rw [mem_union, h1, hb, ← or_and_right, le_iff_lt_or_eq]
  have hA' (x : ℝ) (s : S) : u (!b) (x, s) ∈ A ↔ 0 < x ∧ s ∈ P := by
    simp [A, hb', hu.apply_eq_iff]
  have hAQ : A ⊆ closure Q := by
    refine union_subset subset_closure ?_
    rintro _ ⟨s, hs, rfl⟩
    have h1 : Tendsto (fun x : ℝ => u b (x, s)) (𝓝[<] 0) (𝓝 (u b (0, s))) :=
      (((u b).continuousAt (hu.mem_source b (0, s))).comp (f := fun x : ℝ => (x, s))
        (by fun_prop)).mono_left nhdsWithin_le_nhds
    exact mem_closure_of_tendsto h1 (by
      filter_upwards [self_mem_nhdsWithin] with x hx using (hb x s).2 ⟨hx, hs⟩)
  -- the points near a point
  have key (y : Y) : ∀ᶠ z in 𝓝 (Ψ y), (z ∈ Ψ '' A ↔ y ∈ A) := by
    by_cases hy : ∀ c s, u c (0, s) ≠ y
    · obtain ⟨j, hj, h1, -⟩ := h.exists_isPositive y hy
      have h2 : ∀ᶠ y' in 𝓝 y, (y' ∈ A ↔ y ∈ A) := by
        by_cases hyQ : y ∈ Q
        · filter_upwards [hQ.mem_nhds hyQ] with y' hy' using iff_of_true (.inl hy') (.inl hyQ)
        · have h3 : y ∉ closure Q := fun h3 => by
            obtain ⟨c, s, hs⟩ := mem_iUnion.1 ((hQ' h3).resolve_left hyQ)
            exact hy c s hs
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h3] with y' hy'
            using iff_of_false (fun h => hy' (hAQ h)) fun h => h3 (hAQ h)
      rw [← h1.eq_of_nhds, ← j.map_nhds_eq hj, eventually_map]
      filter_upwards [h1, h2] with y' h3 h4
      rw [h3, Ψ.injective.mem_set_image, h4]
    · push Not at hy
      obtain ⟨c, s, rfl⟩ := hy
      have hs : ∀ᶠ q : ℝ × S in 𝓝 (0, s), (q.2 ∈ P ↔ s ∈ P) := by
        refine continuous_snd.continuousAt.eventually (p := fun s' => s' ∈ P ↔ s ∈ P) ?_
        by_cases hs : s ∈ P
        · filter_upwards [hP.isOpen.mem_nhds hs] with s' hs' using iff_of_true hs' hs
        · filter_upwards [hP.compl.isOpen.mem_nhds hs] with s' hs' using iff_of_false hs' hs
      rw [h.apply_of_nonpos c 0 s le_rfl, ← (v c).map_nhds_eq (h.isPair'.mem_source _ _),
        eventually_map]
      filter_upwards [hs] with ⟨x, s'⟩ hs'
      have h3 : v c (x, s') ∈ Ψ '' A ↔ if 0 < x then u (!c) (x, s') ∈ A else u c (x, s') ∈ A := by
        split_ifs with hx
        · rw [← Ψ.injective.mem_set_image, h.apply_of_pos (!c) x s' hx, Bool.not_not]
        · rw [← Ψ.injective.mem_set_image, h.apply_of_nonpos c x s' (not_lt.1 hx)]
      rw [h3]
      obtain rfl | rfl : c = b ∨ c = !b := by cases b <;> cases c <;> simp
      · split_ifs with hx <;> simp [hA, hA', hx, hs', not_lt.1]
      · split_ifs with hx <;> simp [hA, hA', hx]
  have hset (z : Y') : ∀ᶠ z' in 𝓝 z, (z' ∈ Ψ '' A ↔ z ∈ Ψ '' A) := by
    obtain ⟨y, rfl⟩ := Ψ.surjective z
    simpa only [Ψ.injective.mem_set_image] using key y
  exact ⟨⟨isOpen_iff_mem_nhds.2 fun z hz => (hset z).mono fun z' h => h.not.2 hz⟩,
    isOpen_iff_mem_nhds.2 fun z hz => (hset z).mono fun z' h => h.2 hz⟩

/-- **Parts of a crossing without vertices.**  If the local groups of the given orbifold have order
at most two off the set `A`, which becomes open and closed in the crossing, then so have those of a
connected part of the crossing which is not contained in it. -/
theorem IsFrameCrossing.isLocallyDouble_part [I.Boundaryless] {A : Set Y}
    (hA : IsClopen (Ψ '' A)) (hd : ∀ y ∉ A, IsDoubleAt I (lift y)) {X : Type*} [TopologicalSpace X]
    [OrbifoldSpace I X] [PreconnectedSpace X] {TX : MetricFrame I X (n + 1)}
    {p : OpenPartialHomeomorph X Y'} (hp : p.source = univ) (hpT : TX.IsPositive T' p) {x : X}
    (hx : p x ∉ Ψ '' A) : IsLocallyDouble I X := hasOrder_two_iff.1 fun y => by
  have h1 : IsClopen (p ⁻¹' (Ψ '' A)) :=
    hA.preimage (continuousOn_univ.1 (hp ▸ p.continuousOn))
  have h2 : p (proj y) ∉ Ψ '' A := fun h2 => by
    obtain h3 | h3 := isClopen_iff.1 h1
    · exact h3.le h2
    · exact hx (h3.ge (mem_univ x))
  obtain ⟨z, hz⟩ := Ψ.surjective (p (proj y))
  have h4 := h.hasOrderAt (hasOrderAt_two_iff.2 (hd z fun h3 => h2 ⟨z, h3, hz⟩))
  obtain ⟨e, he, -⟩ := hpT.symm _ (p.map_source (hp ▸ mem_univ (proj y)))
  have h5 := he.hasOrderAt (hz ▸ h4)
  exact h5.of_proj_eq ((proj_lift _).trans (p.left_inv (hp ▸ mem_univ (proj y))))

end FurtherProofs.Orbifold.Join
