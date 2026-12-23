import Canon.Lemmas.LatticeDynamics.EvolutionLimit
import Canon.Published.LatticeDynamics.VolumeSequence

/-!
# Sequences of finite volumes: the two definitions

`Published.LatticeDynamics.VolumeSequence V` consists of the sequences of finite volumes of the
lattice `V`.

`LatticeDynamics.VolumeSequence` contains such a sequence, the supports of the terms of an
interaction, the terms inside each volume, and three choices that witness the finite range: a site
in every support, a common radius of the supports around these sites, and a bound for the number of
terms with the same site. Its lattice has finite balls of polynomial growth, and distances that are
natural numbers. Its volumes may grow as slowly or as fast as they like, so the sequences of the
first kind correspond to those whose volumes satisfy `HasGrowth`.

## Main results

* `Published.Links.VolumeSequence.equiv`: the sequences of the second kind whose volumes satisfy
  `HasGrowth` are those of the first kind together with the supports and the three choices.
* `Published.Links.VolumeSequence.nonempty_anchoring_iff`: the choices exist exactly when no support
  is empty, the supports have bounded diameter, and the number of terms at a site is bounded.
-/

open scoped NNReal

namespace Published.Links.VolumeSequence

/-- The distance of the sites of a lattice, with real values. -/
@[reducible]
def pseudoMetricSpace {V : Type*} (G : _root_.LatticeDynamics.SiteGeometry V) :
    PseudoMetricSpace V where
  dist x y := G.dist x y
  dist_self x := by rw [G.dist_self, Nat.cast_zero]
  dist_comm x y := by rw [G.dist_comm]
  dist_triangle x y z := by exact_mod_cast G.dist_triangle x z y

/-- With `pseudoMetricSpace` the distance of two sites is that of the lattice. -/
theorem dist_pseudoMetricSpace {V : Type*} (G : _root_.LatticeDynamics.SiteGeometry V) (x y : V) :
    letI := pseudoMetricSpace G
    dist x y = G.dist x y :=
  rfl

variable {V κ : Type*} [PseudoMetricSpace V] {G : _root_.LatticeDynamics.SiteGeometry V}

variable (G) in
/-- A site in the support of every term, with a common radius of the supports around these sites and
a bound for the number of terms with the same site. -/
structure Anchoring (supp : κ → Finset V) where
  /-- A site of the support of a term. -/
  anchor : κ → V
  /-- The radius. -/
  range : ℕ
  /-- The number of terms with the same site. -/
  mult : ℕ
  anchor_mem : ∀ i, anchor i ∈ supp i
  supp_subset : ∀ i, supp i ⊆ G.ball (anchor i) range
  card_le : ∀ (x : V) (s : Finset κ), (∀ i ∈ s, anchor i = x) → s.card ≤ mult

/-- The conditions on the growth of a sequence of volumes: a positive rate, and a polynomial bound
for the number of sites. They are those of `Published.LatticeDynamics.VolumeSequence`, where the
bound holds from `n = 0` on: the volume `0` is empty, and balls around a site begin with the
volume `1`. -/
def HasGrowth (volume : ℕ → Finset V) : Prop :=
  ∃ b₁ b₂ p : ℝ, 0 < b₁ ∧ 0 < b₂ ∧ 0 < p ∧
    (∀ m n : ℝ≥0, ∀ x ∈ volume ⌊m⌋₊, ∀ y ∉ volume ⌊n⌋₊, b₁ * (n - m) ≤ dist x y) ∧
      ∀ n : ℝ≥0, (volume ⌊n⌋₊).card ≤ b₂ * (n : ℝ) ^ p

variable {supp : κ → Finset V}

omit [PseudoMetricSpace V] in
/-- The number of terms that act at a site is bounded. -/
theorem Anchoring.boundedMultiplicity (A : Anchoring G supp) :
    ∃ K : ℕ, ∀ x, ∀ s : Finset κ, (∀ i ∈ s, x ∈ supp i) → s.card ≤ K := by
  classical
  refine ⟨⌈G.growth * (1 + A.range : ℝ) ^ G.dim⌉₊ * A.mult, fun x s hs => ?_⟩
  have hball : (G.ball x A.range).card ≤ ⌈G.growth * (1 + A.range : ℝ) ^ G.dim⌉₊ :=
    Nat.cast_le.1 ((G.card_ball_le x A.range).trans (Nat.le_ceil _))
  rw [mul_comm]
  refine (Finset.card_le_mul_card_image_of_maps_to (f := A.anchor) (t := G.ball x A.range)
    (fun i hi => ?_) A.mult fun a _ => ?_).trans (Nat.mul_le_mul_left _ hball)
  · rw [G.mem_ball, G.dist_comm, ← G.mem_ball]
    exact A.supp_subset i (hs i hi)
  · exact A.card_le a _ fun i hi => (Finset.mem_filter.1 hi).2

omit [PseudoMetricSpace V] in
/-- Finitely many terms act inside a finite volume. -/
theorem Anchoring.finite_terms (A : Anchoring G supp) (Λ : Finset V) :
    {i | supp i ⊆ Λ}.Finite := by
  have h (x : V) : {i | A.anchor i = x}.Finite := by
    by_contra hx
    obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hx (A.mult + 1)
    exact absurd (A.card_le x s fun i hi => hs hi) (by lia)
  exact (Λ.finite_toSet.biUnion fun x _ => h x).subset fun i hi =>
    Set.mem_biUnion (hi (A.anchor_mem i)) rfl

variable (hG : ∀ x y : V, dist x y = G.dist x y)

include hG in
/-- The sites, the radius and the bound can be chosen exactly when no support is empty and the
interaction has finite range: the supports have bounded diameter, and the number of terms that act
at a site is bounded. -/
theorem nonempty_anchoring_iff : Nonempty (Anchoring G supp) ↔ (∀ i, (supp i).Nonempty) ∧
    (∃ R : ℝ, ∀ i, ∀ x ∈ supp i, ∀ y ∈ supp i, dist x y ≤ R) ∧
      ∃ K : ℕ, ∀ x, ∀ s : Finset κ, (∀ i ∈ s, x ∈ supp i) → s.card ≤ K := by
  constructor
  · rintro ⟨A⟩
    refine ⟨fun i => ⟨_, A.anchor_mem i⟩, ⟨(A.range + A.range : ℕ), fun i x hx y hy => ?_⟩,
      A.boundedMultiplicity⟩
    have hx' := (G.mem_ball _ _ _).1 (A.supp_subset i hx)
    have hy' := (G.mem_ball _ _ _).1 (A.supp_subset i hy)
    rw [G.dist_comm] at hx'
    rw [hG]
    exact_mod_cast (G.dist_triangle x y (A.anchor i)).trans (add_le_add hx' hy')
  · rintro ⟨h, ⟨R, hR⟩, K, hK⟩
    choose a ha using h
    refine ⟨⟨a, ⌈R⌉₊, K, ha, fun i x hx => (G.mem_ball _ _ _).2 ?_,
      fun x s hs => hK x s fun i hi => hs i hi ▸ ha i⟩⟩
    have := (hR i _ (ha i) x hx).trans (Nat.le_ceil R)
    rw [hG] at this
    exact_mod_cast this

variable (κ G) in
/-- **The two notions of a sequence of finite volumes.** A sequence `LatticeDynamics.VolumeSequence`
whose volumes satisfy the conditions on their growth consists of a sequence
`Published.LatticeDynamics.VolumeSequence`, of the supports of the terms, and of a site in every
support, a radius and a bound. -/
noncomputable def equiv :
    {E : _root_.LatticeDynamics.VolumeSequence G κ // HasGrowth E.volume} ≃
      LatticeDynamics.VolumeSequence V × (supp : κ → Finset V) × Anchoring G supp where
  toFun E := ⟨⟨E.1.volume, E.1.volume_mono, E.1.exists_mem_volume, E.2⟩, E.1.supp,
    ⟨E.1.anchor, E.1.range, E.1.mult, E.1.anchor_mem, E.1.supp_subset, E.1.card_le⟩⟩
  invFun E :=
    { val :=
        { supp := E.2.1
          anchor := E.2.2.anchor
          range := E.2.2.range
          mult := E.2.2.mult
          volume := E.1.volume
          terms n := (E.2.2.finite_terms (E.1.volume n)).toFinset
          anchor_mem := E.2.2.anchor_mem
          supp_subset := E.2.2.supp_subset
          card_le := E.2.2.card_le
          volume_mono := E.1.monotone_volume
          exists_mem_volume := E.1.exists_mem_volume
          mem_terms _ _ := Set.Finite.mem_toFinset _ }
      property := E.1.exists_growth }
  left_inv E := by
    obtain ⟨⟨_, a, r, m, volume, terms, h₁, h₂, h₃, _, _, h⟩, _⟩ := E
    obtain rfl : terms = fun n =>
        (Anchoring.finite_terms ⟨a, r, m, h₁, h₂, h₃⟩ (volume n)).toFinset := by
      ext n i
      rw [h, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    rfl
  right_inv _ := rfl

/-- Corresponding sequences have the same volumes. -/
theorem equiv_volume (E : {E : _root_.LatticeDynamics.VolumeSequence G κ // HasGrowth E.volume}) :
    (equiv κ G E).1.volume = E.1.volume :=
  rfl

end Published.Links.VolumeSequence
