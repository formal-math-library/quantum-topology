/-
Representatives of the bundles over a four-orbifold which are the same near a closed set.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Countable
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.GluedIsomorphisms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SameFrames

/-!
# Representatives of related bundles

The bundles over a four-orbifold which are the same near a closed set are countably many up to
isomorphism.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.exists_isBundleMap`: equivalences over
  the identity of the orbifold, whose matrices are one.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_representatives`: **one bundle of each kind**.
-/

open scoped Quaternion
open Set

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]

/-- **An equivalence over the identity** of two bundles with the same frames is a map of bundles
whose matrices are one.  At the singular points of `K` the isomorphisms of the fibres are chosen for
this. -/
theorem QuaternionBundle.IsEquivalence.exists_isBundleMap {n : ℕ} {T T' : MetricFrame I M n}
    {F : QuaternionBundle T} {F' : QuaternionBundle T'} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set M}
    (h : F'.IsEquivalence F (.refl M) U K) (hT : T'.IsIdentification T (.refl M)) :
    ∃ V b, F'.IsBundleMap F (.refl M) V (fun _ => 1) b ∧ ∀ x ∉ K, V x = .refl ℝ ℍ[ℝ] := by
  classical
  obtain ⟨V, b, hV, hVU⟩ := hT.exists_isBundleMap h.map_mul h.isCovered
  let V' (x : M) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := if x ∈ K then V x else .refl ℝ ℍ[ℝ]
  have h0 {x : M} (hx : x ∉ K) : V' x = .refl ℝ ℍ[ℝ] := if_neg hx
  have h1 {x : M} (hx : x ∈ K ∨ lift x ∈ (regular : Set (Cover I M))) : V' x = V x := by
    by_cases hxK : x ∈ K
    · exact if_pos hxK
    · rw [h0 hxK, hVU x (mem_univ x) (hx.resolve_left hxK), h.lift_eq hxK]
  have hmul (x : M) (p q : ℍ[ℝ]) : V' x (p * q) = V' x p * V' x q := by
    by_cases hx : x ∈ K
    · rw [h1 (.inl hx), hV.map_mul]
    · rw [h0 hx]
      rfl
  refine ⟨V', (exists_isBundleMap_of_derivMatrix (B := fun _ => 1) hT.isPositive hmul fun x _ => ?_)
    |>.imp fun _ hb => ⟨hb, fun x => h0⟩⟩
  by_cases hx : x ∈ K
  · obtain ⟨e, W, C, c, he⟩ := hV.exists_lift (mem_univ x)
    refine ⟨e, W, ⟨he.toIsLift, he.isBundleMap.isCovered, fun {y} hy hy' => ?_⟩, he.derivMatrix_eq⟩
    refine (he.apply_eq hy hy').1.trans (h1 ?_).symm
    obtain rfl | hr := hy'
    exacts [.inl (by rwa [proj_lift]), .inr (lift_mem_regular_iff.2 hr)]
  · have hxK : x ∈ ((OpenPartialHomeomorph.refl M).restr Kᶜ).source :=
      ⟨mem_univ x, h.isCompact.isClosed.isOpen_compl.interior_eq.symm ▸ hx⟩
    obtain ⟨e, W, C, c, he⟩ := (isBundleMap_of_isIdentification h.isIdentification).exists_lift hxK
    refine ⟨e, W, MetricBundle.IsCoveredLift.congr (j := (OpenPartialHomeomorph.refl M).restr Kᶜ)
      (U := fun _ => .refl ℝ ℍ[ℝ]) ⟨he.toIsLift, he.isBundleMap.isCovered, fun hy hy' =>
        (he.apply_eq hy hy').1⟩ fun y hy => ⟨mem_univ _, rfl, h0 ?_⟩, he.derivMatrix_eq⟩
    exact interior_subset (he.proj_mem_source hy).2

variable {T : MetricFrame I M 4} {C : Set M}

/-- **One bundle of each kind**, up to isomorphisms which are gauge transformations of the given
bundle near `D`. -/
theorem QuaternionBundle.exists_representatives (F : QuaternionBundle T) (hC : IsClosed C)
    {K : Set M} (hK : IsCompact K) (hCK : Cᶜ ⊆ K) {D : Set M} (hDC : D ⊆ C) :
    ∃ (ι : Type) (_ : Countable ι) (T' : ι → MetricFrame I M 4) (F' : ∀ i, QuaternionBundle (T' i)),
      (∀ i, (F' i).IsRelative F C) ∧ (∀ (T'' : MetricFrame I M 4) (F'' : QuaternionBundle T''),
        F''.IsRelative F C → ∃ i, F.AreIsomorphicAlong D F'' (F' i)) ∧
          ∀ i j, F.AreIsomorphicAlong D (F' i) (F' j) → i = j := by
  classical
  obtain ⟨T', F', h1, h2⟩ := F.exists_seq_isRelative hC hK hCK
  have h3 (T'' : MetricFrame I M 4) (F'' : QuaternionBundle T'') (h : F''.IsRelative F C) :
      ∃ i, F.AreIsomorphicAlong D F'' (F' i) := by
    obtain ⟨i, U, L, hL, hU⟩ := h2 T'' F'' h
    obtain ⟨V, b, hV, hV'⟩ := hU.exists_isBundleMap
      (by simpa using h.isIdentification_frame.trans (h1 i).isIdentification_frame.symm)
    refine ⟨i, V, b, 1, hV, ?_⟩
    filter_upwards [hU.isCompact.isClosed.isOpen_compl.mem_nhdsSet.2 fun x hx hxL =>
      disjoint_left.1 hL hxL (hDC hx)] with x hx
    exact ⟨⟨isSmooth_one.isSmoothAt x, norm_one⟩, fun q => by simp [hV' x hx]⟩
  let ι := {i : ℕ // ∀ j < i, ¬ F.AreIsomorphicAlong D (F' i) (F' j)}
  refine ⟨ι, inferInstance, fun i => T' i, fun i => F' i, fun i => h1 i, fun T'' F'' h => ?_,
    fun i j hij => ?_⟩
  · refine ⟨⟨Nat.find (h3 T'' F'' h), fun j hj hj' => Nat.find_min (h3 T'' F'' h) hj ?_⟩,
      Nat.find_spec (h3 T'' F'' h)⟩
    exact (Nat.find_spec (h3 T'' F'' h)).trans hj'
  · obtain h | h | h := lt_trichotomy (i : ℕ) j
    exacts [absurd hij.symm (j.2 i h), Subtype.ext h, absurd hij (i.2 j h)]

end FurtherProofs.Orbifold
