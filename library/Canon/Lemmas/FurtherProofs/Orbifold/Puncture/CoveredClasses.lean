/-
Bundles over orbifolds with ends which are isomorphic over a partial homeomorphism.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.CarriedPulls

/-!
# Bundles which are isomorphic by a partial homeomorphism

Bundles over two four-orbifolds with the same ends may be isomorphic by a homeomorphism between open
parts which contain the ends.  Without some points a bundle has further ends.  Bundles without the
points are isomorphic exactly if the bundles themselves are isomorphic outside the points.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreIsomorphicBy`

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.areIsomorphicBy`
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.areIsomorphic_iff`
-/

open scoped Quaternion
open Set
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [OrbifoldSpace I' M'] {E'' : Type*} [NormedAddCommGroup E'']
  [NormedSpace ℝ E''] [FiniteDimensional ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {M'' : Type*} [TopologicalSpace M''] [OrbifoldSpace I'' M'']
  {T : MetricFrame I M 4} {T' : MetricFrame I' M' 4} {T'' : MetricFrame I'' M'' 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {E₀ : Type*}
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀] [MeasurableSpace E₀]
  [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀] {J : ModelWithCorners ℝ E₀ H₀} {κ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {W' : F'.Ends N ε} {W'' : F''.Ends N ε}
  {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {i : OpenPartialHomeomorph M'' M'}
  {j : OpenPartialHomeomorph M' M}

/-- The partial homeomorphism `j` and isomorphisms of the fibres identify the bundles with the ends
`W'` and `W`.  Far out on the end `k` they are the identity and an automorphism in `G k`. -/
def AreIsomorphicBy (W' : F'.Ends N ε) (W : F.Ends N ε)
    (G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])) (j : OpenPartialHomeomorph M' M) : Prop :=
  ∃ U : M' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], F'.toMetricBundle.IsCovered F.toMetricBundle j U ∧
    (∀ x p q, U x (p * q) = U x p * U x q) ∧ ∃ R, ∀ k t, R < ε k * t →
      (∀ y, (W'.endAt k).map (t, y) ∈ j.source ∧
        j ((W'.endAt k).map (t, y)) = (W.endAt k).map (t, y)) ∧
          (fun y => U ((W'.endAt k).map (t, y))) ∈ G k

namespace AreIsomorphicBy

/-- Only the domain of `j` and its values there matter. -/
theorem of_eqOnSource {j' : OpenPartialHomeomorph M' M} (h : W'.AreIsomorphicBy W G j)
    (hj : j' ≈ j) : W'.AreIsomorphicBy W G j' := by
  obtain ⟨U, hU, hm, R, hR⟩ := h
  refine ⟨U, .of_forall fun x hx => ⟨U, .rfl, j, hj.1 ▸ hx, ?_, hU⟩, hm, R, fun k t ht =>
    ⟨fun y => ?_, (hR k t ht).2⟩⟩
  · exact Filter.eventually_of_mem (j'.open_source.mem_nhds hx) fun y hy => (hj.2 hy).symm
  · obtain ⟨h1, h2⟩ := (hR k t ht).1 y
    exact ⟨hj.1 ▸ h1, (hj.2 (hj.1 ▸ h1)).trans h2⟩

/-- Each bundle is isomorphic to itself over an open set with its ends. -/
theorem refl [I.Boundaryless] {O : Set M} (hO : IsOpen O) {R : ℝ}
    (h : ∀ k t y, R < ε k * t → (W.endAt k).map (t, y) ∈ O) :
    W.AreIsomorphicBy W G (.ofSet O hO) := by
  obtain ⟨b, hb⟩ := one_mem F.automorphisms
  exact ⟨1, .of_forall fun x _ => ⟨1, .rfl, .refl M, trivial, .rfl, hb.isCovered⟩, fun _ _ _ => rfl,
    R, fun k t ht => ⟨fun y => ⟨h k t y ht, rfl⟩, one_mem (G k)⟩⟩

theorem symm (h : W'.AreIsomorphicBy W G j) : W.AreIsomorphicBy W' G j.symm := by
  obtain ⟨U, hU, hm, R, hR⟩ := h
  refine ⟨_, hU.symm, fun x p q => (U (j.symm x)).injective (by simp [hm]), R, fun k t ht =>
    ⟨fun y => ?_, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := (hR k t ht).1 y
    rw [← h2]
    exact ⟨j.map_source h1, j.left_inv h1⟩
  · have h3 (y) : j.symm ((W.endAt k).map (t, y)) = (W'.endAt k).map (t, y) := by
      obtain ⟨h1, h2⟩ := (hR k t ht).1 y
      rw [← h2, j.left_inv h1]
    simp_rw [h3]
    exact inv_mem (hR k t ht).2

theorem trans (h : W''.AreIsomorphicBy W' G i) (h' : W'.AreIsomorphicBy W G j) :
    W''.AreIsomorphicBy W G (i.trans j) := by
  obtain ⟨U, hU, hm, R, hR⟩ := h
  obtain ⟨U', hU', hm', R', hR'⟩ := h'
  refine ⟨_, hU.trans hU', fun x p q => by simp [hm, hm'], max R R', fun k t ht => ?_⟩
  obtain ⟨h1, h2⟩ := hR k t ((le_max_left _ _).trans_lt ht)
  obtain ⟨h3, h4⟩ := hR' k t ((le_max_right _ _).trans_lt ht)
  refine ⟨fun y => ⟨⟨(h1 y).1, ?_⟩, (congrArg j (h1 y).2).trans (h3 y).2⟩, ?_⟩
  · show i _ ∈ j.source
    rw [(h1 y).2]
    exact (h3 y).1
  · simp_rw [(h1 _).2]
    exact mul_mem h4 h2

end AreIsomorphicBy

end FurtherProofs.Orbifold.QuaternionBundle.Ends

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M M' : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [TopologicalSpace M'] [OrbifoldSpace I M']
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ M₁' : Type*}
  [TopologicalSpace M₁] [OrbifoldSpace I₁ M₁] [TopologicalSpace M₁'] [OrbifoldSpace I₁ M₁']
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ ι ι₁ : Type*} {N : κ → SliceDatum J} {N₀ : ι → SliceDatum J}
  {N₁ : ι₁ → SliceDatum J} {ε : κ → ℝ} {j : OpenPartialHomeomorph M' M} {q : ι → M} {K : Set M}
  {j₁ : OpenPartialHomeomorph M₁' M₁} {q₁ : ι₁ → M₁} {K₁ : Set M₁}
  {T : MetricFrame I M 4} {T' : MetricFrame I M' 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {T₁ : MetricFrame I₁ M₁ 4} {T₁' : MetricFrame I₁ M₁' 4}
  {F₁ : QuaternionBundle T₁} {F₁' : QuaternionBundle T₁'}
  {W' : F'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)} {W : F.Ends N ε}
  {W₁' : F₁'.Ends (Sum.elim N N₁) (Sum.elim ε fun _ => 1)} {W₁ : F₁.Ends N ε}
  {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {e : OpenPartialHomeomorph M₁' M'}
  {U : M₁' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- Far out on the old ends nothing changes. -/
theorem turn_map_inl (p : Puncture W' W j q K) {k : κ} {t : ℝ} (ht : 0 < ε k * t)
    (y : (N k).Slice) : p.turn ((W'.endAt (.inl k)).map (t, y)) = .refl ℝ ℍ[ℝ] := by
  have h1 : j ((W'.endAt (.inl k)).map (t, y)) = (W.endAt k).map (t, y) := p.apply_inl k _ ht
  refine (p.eq_of_notMem fun h2 => ?_).1
  have h3 := p.time_nonpos h2
  rw [h1, W.time_map k (p := (t, y)) ht] at h3
  exact h3.not_gt ht

/-- **Isomorphisms without the points** are isomorphisms there. -/
theorem areIsomorphicBy (p₁ : Puncture W₁' W₁ j₁ q₁ K₁) (p : Puncture W' W j q K)
    (hU : F₁'.toMetricBundle.IsCovered F'.toMetricBundle e U)
    (hm : ∀ x a b, U x (a * b) = U x a * U x b) {R : ℝ}
    (hR : ∀ k t, R < ε k * t → (∀ y, (W₁'.endAt (.inl k)).map (t, y) ∈ e.source ∧
      e ((W₁'.endAt (.inl k)).map (t, y)) = (W'.endAt (.inl k)).map (t, y)) ∧
        (fun y => U ((W₁'.endAt (.inl k)).map (t, y))) ∈ G k) :
    W₁.AreIsomorphicBy W G ((j₁.symm.trans e).trans j) := by
  have hm₁ (y : M₁') (a b : ℍ[ℝ]) :
      (p₁.turn y).symm (a * b) = (p₁.turn y).symm a * (p₁.turn y).symm b :=
    (p₁.turn y).injective (by simp [p₁.isBundleMap.map_mul])
  have hs (y : M₁') : y ∈ j₁.source := p₁.source_eq ▸ mem_univ y
  refine ⟨_, (p₁.isBundleMap.isCovered.symm.trans hU).trans p.isBundleMap.isCovered,
    fun x a b => by simp [hm₁, p.isBundleMap.map_mul, hm], max R 0, fun k t ht => ?_⟩
  have ht0 := (le_max_right R 0).trans_lt ht
  obtain ⟨h1, h2⟩ := hR k t ((le_max_left R 0).trans_lt ht)
  have h3 (y : (N k).Slice) : j₁ ((W₁'.endAt (.inl k)).map (t, y)) = (W₁.endAt k).map (t, y) :=
    p₁.apply_inl k (t, y) ht0
  have h4 (y : (N k).Slice) :
      j₁.symm ((W₁.endAt k).map (t, y)) = (W₁'.endAt (.inl k)).map (t, y) := by
    rw [← h3, j₁.left_inv (hs _)]
  refine ⟨fun y => ?_, ?_⟩
  · have h5 : (j₁.symm.trans e).trans j ((W₁.endAt k).map (t, y)) = (W.endAt k).map (t, y) := by
      show j (e (j₁.symm _)) = _
      rw [h4, (h1 y).2]
      exact p.apply_inl k (t, y) ht0
    refine ⟨⟨⟨h3 y ▸ j₁.map_source (hs _), ?_⟩, p.source_eq ▸ mem_univ _⟩, h5⟩
    show j₁.symm _ ∈ e.source
    exact h4 y ▸ (h1 y).1
  · refine (congrArg (· ∈ G k) (funext fun y => ?_)).mpr h2
    have h5 : p.turn ((W'.endAt (.inl k)).map (t, y)) = .refl ℝ ℍ[ℝ] := p.turn_map_inl ht0 y
    have h6 : p₁.turn ((W₁'.endAt (.inl k)).map (t, y)) = .refl ℝ ℍ[ℝ] := p₁.turn_map_inl ht0 y
    show ((p₁.turn (j₁.symm _)).symm.trans (U (j₁.symm _))).trans (p.turn (e (j₁.symm _))) = _
    rw [h4, (h1 y).2, h5, h6]
    rfl

variable [I.Boundaryless] [J.Boundaryless] {T₁ T₂ : MetricFrame I M 4}
  {T₁' T₂' : MetricFrame I M' 4} {F₁ : QuaternionBundle T₁} {F₂ : QuaternionBundle T₂}
  {F₁' : QuaternionBundle T₁'} {F₂' : QuaternionBundle T₂'}
  {W₁' : F₁'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)}
  {W₂' : F₂'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)} {W₁ : F₁.Ends N ε} {W₂ : F₂.Ends N ε}

/-- **Isomorphic bundles without the points** are the bundles which are isomorphic there. -/
theorem areIsomorphic_iff (p₁ : Puncture W₁' W₁ j q K) (p₂ : Puncture W₂' W₂ j q K)
    (hT' : T₁'.IsIdentification T₂' (.refl M'))
    (hW' : ∀ k, (W₁'.endAt k).map = (W₂'.endAt k).map)
    (hG : ∀ k, G k ≤ (N k).bundle.automorphisms) :
    W₁'.AreIsomorphic W₂' (outerGroups N₀ G) ↔ W₁.AreIsomorphicBy W₂ G (j.symm.trans j) := by
  have hs (y : M') : y ∈ j.source := p₁.source_eq ▸ mem_univ y
  have hm₂ (y : M') (a b : ℍ[ℝ]) :
      (p₂.turn y).symm (a * b) = (p₂.turn y).symm a * (p₂.turn y).symm b :=
    (p₂.turn y).injective (by simp [p₂.isBundleMap.map_mul])
  constructor
  · rintro ⟨U, b, hU, R, hR⟩
    have h1 := p₁.areIsomorphicBy p₂ (G := G) hU.isCovered hU.map_mul (R := R) fun k t ht =>
      ⟨fun y => ⟨trivial, (hR (.inl k) t ht).1 y⟩, (hR (.inl k) t ht).2⟩
    rwa [OpenPartialHomeomorph.trans_refl] at h1
  · rintro ⟨V, hV, hm, R, hR⟩
    have h1 := (p₁.isBundleMap.isCovered.trans hV).trans p₂.isBundleMap.isCovered.symm
    have h3 : F₁'.toMetricBundle.IsCovered F₂'.toMetricBundle (.refl M') fun y =>
        (p₁.turn y).trans ((V (j y)).trans (p₂.turn y).symm) := by
      refine .of_forall fun y _ => ⟨_, .of_forall fun z => ?_, _, ?_, .of_forall fun z => ?_, h1⟩
      · show _ = _
        simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply, j.left_inv (hs _)]
        rfl
      · simp [hs, j.map_source]
      · simp [hs]
    obtain ⟨U, b, hU, hUV⟩ := hT'.exists_isBundleMap (fun y a b => by
      simp [hm₂, p₁.isBundleMap.map_mul, hm]) h3
    refine ⟨U, b, hU, max R 0, ?_⟩
    rintro (k | k) t ht
    · have ht0 : 0 < ε k * t := (le_max_right R 0).trans_lt ht
      refine ⟨fun y => by rw [hW'], ?_⟩
      let e₁ : F₁'.EndAt (N k) (ε k) := W₁'.endAt (.inl k)
      let e₂ : F₂'.EndAt (N k) (ε k) := W₂'.endAt (.inl k)
      obtain ⟨a, ha⟩ :=
        e₁.slice_mem_automorphisms (e₂ := e₂) (W₁.sign_mul_self k) (hW' (.inl k)) hU ht0
      have h4 := (hR k t ((le_max_left R 0).trans_lt ht)).2
      obtain ⟨a', ha'⟩ := hG k h4
      refine (congrArg (· ∈ G k) (ha.ext_of_regular ha' fun w hw => ?_)).mpr h4
      have h5 := hUV _ (mem_univ _)
        ((e₁.isIdentification.toIsIdentification.isPositive.lift_mem_regular_iff
          ((e₁.mem_source_map (t, proj w)).2 ht0)).2 ⟨trivial, lift_mem_regular_iff.2 hw⟩)
      have h6 : p₁.turn (e₁.map (t, proj w)) = .refl ℝ ℍ[ℝ] := p₁.turn_map_inl ht0 _
      have h7 : p₂.turn (e₁.map (t, proj w)) = .refl ℝ ℍ[ℝ] := by
        rw [show e₁.map = e₂.map from hW' (.inl k)]
        exact p₂.turn_map_inl ht0 _
      have h8 : j (e₁.map (t, proj w)) = (W₁.endAt k).map (t, proj w) :=
        p₁.apply_inl k (t, proj w) ht0
      rw [h6, h7, h8] at h5
      exact h5
    · have ht0 : 0 < 1 * t := (le_max_right R 0).trans_lt ht
      refine ⟨fun y => by rw [hW'], ?_⟩
      let e₁ : F₁'.EndAt (N₀ k) 1 := W₁'.endAt (.inr k)
      let e₂ : F₂'.EndAt (N₀ k) 1 := W₂'.endAt (.inr k)
      exact e₁.slice_mem_automorphisms (e₂ := e₂) (one_mul 1) (hW' (.inr k)) hU ht0

end FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture
