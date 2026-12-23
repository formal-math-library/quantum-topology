/-
The strata of standard cobordisms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Half
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Strata
import Canon.Lemmas.FurtherProofs.Orbifold.Union.LocalGroups
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.Proofs.StandardCobordism

/-!
# Strata of standard cobordisms

In a standard cobordism each component of a stratum contains a line, which goes from the early to
the late times.  The local groups are those of the given orbifold.

## Main results

* `FurtherProofs.Orbifold.Join.IsCobordism.exists_forall_mem`: lines in the strata.
* `FurtherProofs.Orbifold.Join.IsCobordism.hasIndexStep`: local groups of standard cobordisms.
* `FurtherProofs.Orbifold.Join.IsStandardCobordism.exists_time_pos`: the strata have ends.
-/

open scoped Manifold Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

section Strata

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]

/-- **Slices of a cylinder** have the strata of the orbifold. -/
theorem IsClopenOnStrata.slice {U : Set (ℝ × X)} (hU : IsClopenOnStrata (𝓘(ℝ, ℝ).prod I) U)
    (t : ℝ) : IsClopenOnStrata I {x | (t, x) ∈ U} := fun x => by
  obtain ⟨W, s, h1, h2, h3, h4⟩ := hU (t, x)
  refine ⟨{v | (t, v) ∈ W}, s, h1, ⟨h2.isOpen.preimage (Continuous.prodMk_right t),
    fun hm v hv => (h2.subset_source hm hv).2, fun hm v hv => h2.mapsTo hm hv, fun hu w hw => ?_,
      fun hu hr m hm m' hm' e => h2.injOn hu ⟨mem_univ t, hr⟩ hm hm' (Prod.ext rfl e)⟩,
        fun m hm => congrArg Prod.snd (h3 m hm), fun v hv hm =>
          h4 (t, v) hv fun m h => Prod.ext rfl (hm m h)⟩
  obtain ⟨m, hm, e⟩ := h2.surjOn hu ⟨hw.1, Prod.ext rfl hw.2⟩
  exact ⟨m, hm, congrArg Prod.snd e⟩

end Strata

namespace Join

variable {S Y N : Type*} [TopologicalSpace S] [TopologicalSpace Y] [TopologicalSpace N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [OrbifoldSpace I Y] {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [OrbifoldSpace I' S] {E₄ : Type*}
  [NormedAddCommGroup E₄] [NormedSpace ℝ E₄] [FiniteDimensional ℝ E₄] {H₄ : Type*}
  [TopologicalSpace H₄] {I₄ : ModelWithCorners ℝ E₄ H₄} [OrbifoldSpace I₄ N] {n : ℕ}
  {T : MetricFrame I Y (n + 1)} {TS : MetricFrame I' S n} {TN : MetricFrame I₄ N (n + 2)}
  {u : Bool → OpenPartialHomeomorph (ℝ × S) Y} {j : OpenPartialHomeomorph (ℝ × Y) N}
  {k : OpenPartialHomeomorph (ℝ × ℝ × S) N}

/-- **The strata of a standard cobordism** contain lines. -/
theorem IsCobordism.exists_forall_mem (h : IsCobordism u j k) (hu : IsPair u)
    (hj : T.cylinder.IsPositive TN j) (hk : TS.cylinder.cylinder.IsPositive TN k) {U : Set N}
    (hU : IsClopenOnStrata I₄ U) (hne : U.Nonempty) :
    ∃ y, (∀ b s, u b (0, s) ≠ y) ∧ ∀ t, j (t, y) ∈ U := by
  have key {q : ℝ × Y} (hq : q ∈ j.source) (hqU : j q ∈ U) :
      ∃ y, (∀ b s, u b (0, s) ≠ y) ∧ ∀ t, j (t, y) ∈ U := by
    have h1 := h.source_left.subset hq
    refine ⟨q.2, h1, fun t => (mem_iff_of_isClopenOnStratumAt (I := I) (U := j ⁻¹' U)
      isPreconnected_univ (fun s _ => ?_) trivial trivial).1 hqU⟩
    obtain ⟨e, he, -⟩ := hj (s, q.2) (h.source_left.superset h1)
    exact (hU _).preimage he
  obtain ⟨z, hz⟩ := hne
  by_cases hzj : z ∈ j.target
  · exact key (j.map_target hzj) ((j.right_inv hzj).symm ▸ hz)
  · obtain ⟨p, -, rfl⟩ := h.compl_target.subset hzj
    have h1 : IsClopenOnStrata (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I')) (k ⁻¹' U) :=
      hU.preimage fun q => let ⟨e, he, _⟩ := hk q (h.source_right ▸ mem_univ q); ⟨e, he⟩
    have h2 : ((1, 1, p.2.2) : ℝ × ℝ × S) ∈ k ⁻¹' U :=
      (h1.mem_iff _ p.1 1).1 (((h1.slice p.1).mem_iff p.2.2 p.2.1 1).1 hz)
    have h3 : (square (toPlane ((1, 1, p.2.2) : ℝ × ℝ × S))).re ≠ 0 := by
      rw [re_square]
      simp [toPlane]
    rw [mem_preimage, h.apply_right _ h3] at h2
    exact key (h.source_left.superset fun b s hs =>
      h3 (congrArg Prod.fst (hu.apply_eq_iff.1 hs).2).symm) h2

/-- **The local groups of a standard cobordism** are those of the given orbifold. -/
theorem IsCobordism.hasIndexStep (h : IsCobordism u j k) {b : Bool} (hu : (u b).source = univ)
    (hu' : TS.cylinder.IsPositive T (u b)) (hj : T.cylinder.IsPositive TN j)
    (hk : TS.cylinder.cylinder.IsPositive TN k) {ν : ℕ} (hY : HasIndexStep ν I Y) :
    HasIndexStep ν I₄ N :=
  ⟨hY.dvd, fun y => by
    by_cases hy : proj y ∈ j.target
    · exact hj.hasOrderAt hY.prod.hasOrder hy
    · have h1 : HasOrder (8 / ν) (𝓘(ℝ, ℝ).prod I') (ℝ × S) := fun q =>
        hu'.symm.hasOrderAt hY.hasOrder (hu.ge (mem_univ (proj q)))
      obtain ⟨p, -, hpy⟩ := h.compl_target.subset hy
      exact hk.hasOrderAt h1.prod (hpy ▸ k.map_source (h.source_right ▸ mem_univ p))⟩

namespace IsStandardCobordism

variable {S Y Y' M : Type} [TopologicalSpace S] [TopologicalSpace Y] [TopologicalSpace Y']
  [TopologicalSpace M] [OrbifoldSpace I Y] [OrbifoldSpace I Y'] [OrbifoldSpace I' S]
  [OrbifoldSpace I₄ M] {T : MetricFrame I Y 3} {T' : MetricFrame I Y' 3} {TS : MetricFrame I' S 2}
  {T₄ T₁ : MetricFrame I₄ M 4} {G : QuaternionBundle TS} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {F₄ : QuaternionBundle T₄} {F₁ : QuaternionBundle T₁}
  {u : Bool → OpenPartialHomeomorph (ℝ × S) Y} {v : Bool → OpenPartialHomeomorph (ℝ × S) Y'}
  {Ψ : Y ≃ Y'} {m : Bool → ℝ × S → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {j : OpenPartialHomeomorph (ℝ × Y) M}
  {k : OpenPartialHomeomorph (ℝ × ℝ × S) M} {a : OpenPartialHomeomorph (ℝ × Y) M}
  {d : OpenPartialHomeomorph (ℝ × Y') M} (h : IsStandardCobordism G F F' F₄ u v Ψ m j k a d)
include h

/-- **The local groups of a standard cobordism** are those of the given orbifold. -/
theorem hasIndexStep {ν : ℕ} (hY : HasIndexStep ν I Y) : HasIndexStep ν I₄ M :=
  h.isCobordism.hasIndexStep (h.isPair.source_eq true) (h.isPositive true) h.agreesAlong.isPositive
    h.isPositive_glued hY

/-- **The strata of a standard cobordism** have ends: if the lines reach an end, then each component
of a stratum does. -/
theorem exists_time_pos {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [FiniteDimensional ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀]
    {I₀ : ModelWithCorners ℝ E₀ H₀} {κ : Type*} {L : κ → SliceDatum I₀} {ε : κ → ℝ}
    {W : F₁.Ends L ε} {l : κ} {t : ℝ} (ht : 0 < ε l * t)
    (hW : ∀ y, (∀ b s, u b (0, s) ≠ y) → ∃ x s, (W.endAt l).map (t, x) = j (s, y)) (U : Set M)
    (hU : IsClopenOnStrata I₄ U) (hne : U.Nonempty) : ∃ z ∈ U, 0 < W.time z := by
  obtain ⟨y, hy, hyU⟩ := h.isCobordism.exists_forall_mem h.isPair h.agreesAlong.isPositive
    h.isPositive_glued hU hne
  obtain ⟨x, s, h1⟩ := hW y hy
  exact ⟨_, hyU s, ht.trans_eq ((W.time_map l (p := (t, x)) ht).symm.trans (congrArg W.time h1))⟩

end IsStandardCobordism

end Join

end FurtherProofs.Orbifold
