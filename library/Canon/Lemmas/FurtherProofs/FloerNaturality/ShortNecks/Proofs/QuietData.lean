/-
Data for several families of circles that are standard over a disc.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.BentSystems

/-!
# Data that are standard over a disc

Finitely many marked points and a closed set off the circles of a multi-diagram have data whose
open set contains all the tuples with a point in the closed set and lies in any given open set that
does.  So families of circles off a disc have data that are standard over a smaller disc.

## Main definition

* `FurtherProofs.FloerNaturality.NeckPlace.IsQuietSet`: open sets that are standard over a disc.

## Main results

* `FurtherProofs.FloerNaturality.exists_data_between`: data with a given closed set.
* `FurtherProofs.FloerNaturality.exists_quietData`: data that are standard over the disc.
-/

open Set Function Metric HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- **Data with a given closed set.**  Marked points in a closed set off the circles belong to data
whose open set contains all the tuples with a point in the closed set and lies in a given open set
that does. -/
theorem exists_data_between {n : ℕ} (D : MultiDiagram n) {Q K : Set D.Surface}
    {O : Set (SymmetricProductSpace D.Surface D.d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : D.Surface => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg : ∀ (p : D.Surface) (v w : ℂ),
      g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)
    (hQ : Q.Finite) (hw : ∀ m, D.w m ∈ Q)
    (hmeet : ∀ p ∉ ⋃ i, ⋃ c, range (D.curve i c),
      ∃ z ∈ Q, z ∈ connectedComponentIn (⋃ i, ⋃ c, range (D.curve i c))ᶜ p)
    (hK : IsClosed K) (hQK : Q ⊆ K) (hoff : ∀ i c t, D.curve i c t ∉ K) (hO : IsOpen O)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin D.d → D.Surface | ¬ Injective p} ⊆ O)
    (hKO : ∀ x, (∃ a ∈ SymmetricProductSpace.points x, a ∈ K) → x ∈ O) :
    ∃ Δ : MultiAnalyticData D, Δ.marked = Q ∧ Δ.metric = g ∧ Δ.nearDiagonal ⊆ O ∧
      ∀ x, (∃ a ∈ SymmetricProductSpace.points x, a ∈ K) → x ∈ Δ.nearDiagonal := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  let T : Set (SymmetricProductSpace D.Surface D.d) := ⋃ i, torus (range ∘ D.curve i)
  let F : Set (SymmetricProductSpace D.Surface D.d) :=
    ({x | (SymmetricProductSpace.points x).Nodup} ∩
      {x | ∀ a ∈ SymmetricProductSpace.points x, a ∈ Kᶜ})ᶜ
  have hF : IsClosed F := (SymmetricProductSpace.isOpen_setOf_nodup.inter
    (SymmetricProductSpace.isOpen_setOf_forall_mem hK.isOpen_compl)).isClosed_compl
  have hT : IsClosed T := isClosed_iUnion_of_finite fun i =>
    FloerTheory.BorderedUniqueness.isClosed_torus_of_isCompact fun k =>
      isCompact_range ((D.isCurveFamily_curve i).continuous k)
  have hFO : F ⊆ O ∩ Tᶜ := by
    refine fun x hx => ⟨?_, fun hxT => hx ?_⟩
    · by_cases h : ∃ a ∈ SymmetricProductSpace.points x, a ∈ K
      · exact hKO x h
      · obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
        exact hdiag ⟨p, fun hp => hx ⟨SymmetricProductSpace.nodup_points_mk.2 hp,
          fun a ha haK => h ⟨a, ha, haK⟩⟩, rfl⟩
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hxT
      refine ⟨SymmetricProductSpace.nodup_points_mk.2 fun k l hkl => ?_, fun a ha => ?_⟩
      · by_contra hne
        exact disjoint_left.1 (D.curve_disjoint i hne) (hp k) (hkl ▸ hp l)
      · obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 ha
        obtain ⟨t, ht⟩ := hp k
        exact ht ▸ hoff i k t
  obtain ⟨V, hV, hFV, hVO⟩ := normal_exists_closure_subset hF (hO.inter hT.isOpen_compl) hFO
  have hVT : ∀ i, Disjoint (closure V) (torus (range ∘ D.curve i)) := fun i =>
    disjoint_left.2 fun x hx hxT => (hVO hx).2 (mem_iUnion.2 ⟨i, hxT⟩)
  have hKV : ∀ x, (∃ a ∈ SymmetricProductSpace.points x, a ∈ K) → x ∈ V := fun x ⟨a, ha, haK⟩ =>
    hFV fun h => h.2 a ha haK
  have hdV : SymmetricProductSpace.mk '' {p : Fin D.d → D.Surface | ¬ Injective p} ⊆ V := by
    rintro _ ⟨p, hp, rfl⟩
    exact hFV fun h => hp (SymmetricProductSpace.nodup_points_mk.1 h.1)
  refine ⟨⟨Q, V, g, ⟨_, fun i j => ⟨⟨hQ, ?_, hV, hdV, ?_, ?_, hg⟩,
    ComplexStructurePath.isNearlySymmetricPathFor_smul_I hdV g⟩⟩, hmeet, hw, hVT⟩, rfl, rfl,
      subset_closure.trans fun x hx => (hVO hx).1, hKV⟩
  · refine disjoint_left.2 fun x hx h => ?_
    obtain ⟨k, ⟨t, rfl⟩ | ⟨t, rfl⟩⟩ := mem_iUnion.1 h
    exacts [hoff i k t (hQK hx), hoff j k t (hQK hx)]
  · rintro _ ⟨p, ⟨k, hk⟩, rfl⟩
    exact hKV _ ⟨_, SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩, hQK hk⟩
  · exact disjoint_union_right.2 ⟨(hVT i).mono_left subset_closure,
      (hVT j).mono_left subset_closure⟩

variable {E : PointedDiagram}

/-- The tuples with a point in the disc are in the open set. -/
def NeckPlace.IsQuietSet (N : NeckPlace E) (V : Set (SymmetricProductSpace E.Surface E.d)) : Prop :=
  ∀ x : SymmetricProductSpace E.Surface E.d,
    (∃ a ∈ SymmetricProductSpace.points x, a ∈ (N.coord.coord 0).source) → x ∈ V

/-- The closed disc of radius two. -/
def NeckPlace.closedDisc (M : NeckPlace E) : Set E.Surface :=
  (M.coord.coord 0).symm '' closedBall 0 2

/-- The closed disc lies in the disc. -/
theorem NeckPlace.closedDisc_subset (M : NeckPlace E) :
    M.closedDisc ⊆ (M.coord.coord 0).source := by
  rintro _ ⟨z, hz, rfl⟩
  exact (M.coord.coord 0).map_target (M.target ▸ closedBall_subset_ball (by norm_num) hz)

/-- The closed disc is closed. -/
theorem NeckPlace.isClosed_closedDisc (M : NeckPlace E) : IsClosed M.closedDisc :=
  ((isCompact_closedBall (0 : ℂ) 2).image_of_continuousOn ((M.coord.coord 0).continuousOn_symm.mono
    (M.target ▸ closedBall_subset_ball (by norm_num)))).isClosed

/-- **Families off the closed disc** have data whose open set contains the tuples with a point in
it. -/
theorem exists_data_closedDisc (M : NeckPlace E) {n : ℕ} {c : Fin n → CircleFamily E}
    (h : AreFamilies E c) (hM : ∀ i k t, c i k t ∉ M.closedDisc) :
    ∃ Δ : MultiAnalyticData h.multi, ∀ x : SymmetricProductSpace E.Surface E.d,
      (∃ a ∈ SymmetricProductSpace.points x, a ∈ M.closedDisc) → x ∈ Δ.nearDiagonal := by
  obtain ⟨Δ⟩ := h.multi.nonempty_multiAnalyticData
  obtain ⟨J, hJ⟩ := Δ.exists_isNearlySymmetric
  have hi : 0 < n := zero_lt_two.trans_le h.two_le
  have hfin : Δ.marked.Finite := (hJ ⟨0, hi⟩ ⟨0, hi⟩).1.1
  have hoff : ∀ i k t, c i k t ∉ Δ.marked ∪ M.closedDisc := by
    rintro i k t (hx | hx)
    · exact disjoint_left.1 (hJ i i).1.2.1 hx (mem_iUnion.2 ⟨k, .inl ⟨t, rfl⟩⟩)
    · exact hM i k t hx
  obtain ⟨Δ', -, -, -, hΔ⟩ := exists_data_between h.multi (hJ ⟨0, hi⟩ ⟨0, hi⟩).1.2.2.2.2.2.2 hfin
    Δ.w_mem Δ.meetsEveryRegion (hfin.isClosed.union M.isClosed_closedDisc) subset_union_left hoff
    isOpen_univ (subset_univ _) fun _ _ => mem_univ _
  exact ⟨Δ', fun x ⟨a, ha, haM⟩ => hΔ x ⟨a, ha, .inr haM⟩⟩

variable {M N : NeckPlace E} (hN : IsShrunkCoordinate N.coord M.coord (1 / 2))
include hN

/-- The smaller disc lies in the closed disc. -/
theorem NeckPlace.source_subset_closedDisc : (N.coord.coord 0).source ⊆ M.closedDisc := by
  intro x hx
  obtain ⟨h, h'⟩ := (hN.mem_source x).1 hx
  refine ⟨M.coord.coord 0 x, ?_, (M.coord.coord 0).left_inv h⟩
  rw [mem_closedBall_zero_iff]
  linarith

/-- **Families off a disc have quiet data** for a smaller one. -/
theorem exists_quietData {n : ℕ} {c : Fin n → CircleFamily E} (h : AreFamilies E c)
    (hM : ∀ i, M.Misses (c i)) :
    ∃ Δ : MultiAnalyticData h.multi, N.IsQuietSet Δ.nearDiagonal :=
  let ⟨Δ, hΔ⟩ := exists_data_closedDisc M h fun i k t ht => hM i k t (M.closedDisc_subset ht)
  ⟨Δ, fun x ⟨a, ha, haN⟩ => hΔ x ⟨a, ha, NeckPlace.source_subset_closedDisc hN haN⟩⟩

end FurtherProofs.FloerNaturality
