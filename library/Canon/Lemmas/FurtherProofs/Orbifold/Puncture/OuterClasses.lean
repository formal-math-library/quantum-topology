/-
Bundles over a four-orbifold with ends which are isomorphic over an open part.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.GluedConnections
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ChangedMaps
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SameFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Totals

/-!
# Bundles which are isomorphic without some points

Bundles over a four-orbifold with ends may be isomorphic without some points.  This is so if they
are the same bundle after these points are replaced by ends.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreIsomorphicOver W' W G O`: bundles which are
  isomorphic over `O`.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreIsomorphicOver.symm`,
  `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreIsomorphicOver.trans`: they form classes.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_isBundleMap_of_puncture`: bundles with the
  same punctures.
-/

open scoped Quaternion
open Set TopologicalSpace
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T T' T'' : MetricFrame I M 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {W' : F'.Ends N ε} {W'' : F''.Ends N ε}
  {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {O : Opens M}

/-- Over `O` the bundles with the ends `W'` and `W` are isomorphic, and far out on the end `k` the
isomorphism is an automorphism in `G k`. -/
def AreIsomorphicOver (W' : F'.Ends N ε) (W : F.Ends N ε)
    (G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])) (O : Opens M) : Prop :=
  ∃ (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (b : M → FormSpace),
    F'.IsBundleMap F (.ofSet O O.isOpen) U (fun _ => 1) b ∧
      ∃ R, ∀ k t, R < ε k * t → (∀ y, (W'.endAt k).map (t, y) = (W.endAt k).map (t, y)) ∧
        (fun y => U ((W'.endAt k).map (t, y))) ∈ G k

omit [I.Boundaryless] in
/-- Isomorphic bundles are isomorphic over each open set. -/
theorem AreIsomorphic.areIsomorphicOver (h : W'.AreIsomorphic W G) (O : Opens M) :
    W'.AreIsomorphicOver W G O := by
  obtain ⟨U, b, hU, hR⟩ := h
  exact ⟨U, b, (hU.restrOpen O.isOpen).of_eqOnSource ⟨(univ_inter _).symm, fun _ _ => rfl⟩, hR⟩

theorem AreIsomorphicOver.symm (h : W'.AreIsomorphicOver W G O) :
    W.AreIsomorphicOver W' G O := by
  obtain ⟨U, b, hU, R, hR⟩ := h
  have h1 := hU.symm hU.isPositive
  refine ⟨_, _, by simpa using h1, R, fun k t ht => ⟨fun y => ((hR k t ht).1 y).symm, ?_⟩⟩
  have h2 := inv_mem (hR k t ht).2
  simp_rw [← (hR k t ht).1]
  exact h2

omit [I.Boundaryless] in
theorem AreIsomorphicOver.trans (h : W''.AreIsomorphicOver W' G O)
    (h' : W'.AreIsomorphicOver W G O) : W''.AreIsomorphicOver W G O := by
  obtain ⟨U, b, hU, R, hR⟩ := h
  obtain ⟨U', b', hU', R', hR'⟩ := h'
  have h1 := (hU.trans hU').of_eqOnSource (i := .ofSet O O.isOpen)
    ⟨(inter_self _).symm, fun _ _ => rfl⟩
  refine ⟨_, _, by simpa using h1, max R R', fun k t ht => ?_⟩
  obtain ⟨h2, h3⟩ := hR k t ((le_max_left _ _).trans_lt ht)
  obtain ⟨h4, h5⟩ := hR' k t ((le_max_right _ _).trans_lt ht)
  refine ⟨fun y => (h2 y).trans (h4 y), ?_⟩
  have h6 := mul_mem h5 h3
  simp_rw [← h2] at h6
  exact h6

variable {ι : Type*} {N₀ : ι → SliceDatum J} {q : ι → M} {K : Set M}
  {j : OpenPartialHomeomorph O M} {T₀ : MetricFrame I O 4} {F₀ : QuaternionBundle T₀}
  {W₀ : F₀.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)}

/-- **Bundles with the same punctures** are isomorphic without the points, by the identity far from
them. -/
theorem exists_isBundleMap_of_puncture (hO : ∀ x, x ∈ O ↔ ∀ i, x ≠ q i)
    (hT : T'.IsIdentification T (.refl M)) (p : Puncture W₀ W j q K) (p' : Puncture W₀ W' j q K) :
    ∃ (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (b : M → FormSpace),
      F'.IsBundleMap F (.ofSet O O.isOpen) U (fun _ => 1) b ∧ ∀ x ∉ K, U x = .refl ℝ ℍ[ℝ] := by
  classical
  have hjO (x : M) (hx : x ∈ O) : j (j.symm x) = x := j.right_inv (p.target_eq.superset
    fun ⟨i, hi⟩ => (hO x).1 hx i hi.symm)
  have hKO (x : M) (hx : x ∉ K) : x ∈ O :=
    (hO x).2 fun i hi => hx (hi ▸ mem_of_mem_nhds (p.mem_nhds i))
  have h1 := ((p'.isBundleMap.symm p'.isPositive).trans p.isBundleMap).of_eqOnSource
    (i := .ofSet O O.isOpen) ⟨by ext x; simp [p.source_eq, p.target_eq, hO, eq_comm],
      fun x hx => (hjO x hx).symm⟩
  have hT' : T'.IsIdentification T (.ofSet O O.isOpen) :=
    (hT.restrOpen O.isOpen).of_eqOnSource ⟨(univ_inter _).symm, fun _ _ => rfl⟩
  obtain ⟨V, c, h2, h3⟩ := hT'.exists_isBundleMap h1.map_mul h1.isCovered
  set U₀ : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := fun x => (p'.turn (j.symm x)).symm.trans (p.turn (j.symm x))
  have hU₀ (x : M) (hx : x ∉ K) : U₀ x = .refl ℝ ℍ[ℝ] ∧
      (p'.matrix (j.symm x))⁻¹ * p.matrix (j.symm x) = 1 := by
    have h4 : j (j.symm x) ∉ K := (hjO x (hKO x hx)).symm ▸ hx
    simp only [U₀, (p.eq_of_notMem h4).1, (p'.eq_of_notMem h4).1, (p.eq_of_notMem h4).2.1,
      (p'.eq_of_notMem h4).2.1, inv_one, mul_one]
    exact ⟨rfl, trivial⟩
  let U (x : M) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := if x ∈ K then V x else U₀ x
  have hU {x : M} (hx : x ∈ O) (hr : lift x ∈ (regular : Set (Cover I M))) :
      V x = U x ∧ U₀ x = U x := by
    have h4 : V x = U₀ x := h3 x hx hr
    simp only [U, h4, ite_self, and_self]
  have key {V₁ : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {B c} (h : F'.IsBundleMap F (.ofSet O O.isOpen) V₁ B c)
      {x : M} (hx : x ∈ O) (hV : V₁ x = U x) (hB : B x = 1)
      (hr : ∀ y ∈ O, lift y ∈ (regular : Set (Cover I M)) → V₁ y = U y) :
      ∃ e W, F'.toMetricBundle.IsCoveredLift F.toMetricBundle (.ofSet O O.isOpen) U x e W ∧
        T'.cover.derivMatrix T.cover e (lift x) = 1 := by
    obtain ⟨e, W, C, c, he⟩ := h.exists_lift hx
    refine ⟨e, W, ⟨he.toIsLift, he.isBundleMap.isCovered, fun {y} hy hy' =>
      (he.apply_eq hy hy').1.trans ?_⟩, he.derivMatrix_eq.trans hB⟩
    obtain rfl | hy' := hy'
    · rwa [proj_lift]
    · exact hr _ (he.proj_mem_source hy) (lift_mem_regular_iff.2 hy')
  have hmul (x : M) (p q : ℍ[ℝ]) : U x (p * q) = U x p * U x q := by
    simp only [U]
    split_ifs
    exacts [h2.map_mul x p q, h1.map_mul x p q]
  obtain ⟨b, hb⟩ := exists_isBundleMap_of_derivMatrix (B := fun _ => 1) hT'.isPositive hmul
    fun x hx => by
      by_cases hxK : x ∈ K
      · exact key h2 hx (if_pos hxK).symm rfl fun y hy hr => (hU hy hr).1
      · exact key h1 hx (if_neg hxK).symm (hU₀ x hxK).2 fun y hy hr => (hU hy hr).2
  exact ⟨U, b, hb, fun x hx => (if_neg hx).trans (hU₀ x hx).1⟩

end FurtherProofs.Orbifold.QuaternionBundle.Ends
