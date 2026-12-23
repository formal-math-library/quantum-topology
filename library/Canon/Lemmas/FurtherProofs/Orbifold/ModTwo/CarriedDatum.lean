/-
Regular data on equivalent bundles over orbifolds with ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.CarriedRegular
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.CylindricalFamilies
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.RegularDatum
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CarriedOrbits

/-!
# Regular data on equivalent bundles

Two four-dimensional orbifolds with ends have equivalent bundles, by a homeomorphism which is the
identity on the ends.  A regular datum whose metric is the given one and whose perturbation begins
late on the ends is carried over to a regular datum.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsLate.carry`: late terms.
* `FurtherProofs.Orbifold.ModTwoSlice.IsRegularDatum.carry`: **regular data**.
-/

open scoped Manifold ContDiff Quaternion
open Set
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  [I₁.Boundaryless] {M₁ : Type*} [TopologicalSpace M₁] [OrbifoldSpace I₁ M₁] [T2Space M₁]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {T₁ : MetricFrame I₁ M₁ 4}
  {F₁ : QuaternionBundle T₁} {j : OpenPartialHomeomorph M₁ M} {U : M₁ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {K : Set M₁}

/-- **Late terms which correspond.** -/
theorem QuaternionBundle.Ends.IsLate.carry {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {κ : Type} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
    {W₁ : F₁.Ends N ε} {R : ℝ} {q : (M → FormSpace) → M → FormSpace}
    {q₁ : (M₁ → FormSpace) → M₁ → FormSpace} (hq : W.IsLate q R) (e : F₁.IsEquivalence F j U K)
    (hj : ∀ k t y, 0 < ε k * t → j ((W₁.endAt k).map (t, y)) = (W.endAt k).map (t, y))
    (hK : ∀ x ∈ K, W₁.time x ≤ 0) (hR : 0 < R)
    (hqq : ∀ A, F.IsConnection A → ∀ x, q₁ (e.carry A) x = q A (j x)) : W₁.IsLate q₁ R where
  eq_zero {A x} hA hx := by
    obtain ⟨A, rfl⟩ := e.carry.surjective A
    refine (hqq A (e.isConnection_carry.1 hA) x).trans (hq.eq_zero (e.isConnection_carry.1 hA) ?_)
    exact ((le_max_right _ _).trans_eq (e.max_time_eq hj le_rfl le_rfl x)).trans_lt (max_lt hR hx)
  eq_of_slice k A B x hA hB hx hAB := by
    obtain ⟨A, rfl⟩ := e.carry.surjective A
    obtain ⟨B, rfl⟩ := e.carry.surjective B
    rw [hqq A (e.isConnection_carry.1 hA), hqq B (e.isConnection_carry.1 hB)]
    obtain ⟨⟨s, y⟩, hs, rfl⟩ := (W₁.endAt k).map.image_source_eq_target.superset hx
    have hs' : 0 < ε k * s := ((W₁.endAt k).mem_source_map _).1 hs
    have h1 (z : (N k).Slice) : (s, z) ∈ (W₁.endAt k).map.source :=
      ((W₁.endAt k).mem_source_map _).2 hs'
    have h2 (z : (N k).Slice) : (s, z) ∈ (W.endAt k).map.source :=
      ((W.endAt k).mem_source_map _).2 hs'
    have h3 (A : M → FormSpace) (z : (N k).Slice) :
        e.carry A ((W₁.endAt k).map (s, z)) = A ((W.endAt k).map (s, z)) :=
      (e.carry_eq fun h => (hK _ h).not_gt (hs'.trans_eq (W₁.isEndSystem.apply_map k _
        (h1 z)).symm)).trans (congrArg A (hj k s z hs'))
    rw [hj k s y hs']
    refine hq.eq_of_slice k (e.isConnection_carry.1 hA) (e.isConnection_carry.1 hB)
      ((W.endAt k).map.map_source (h2 y)) fun z hz hzt => ?_
    obtain ⟨⟨s', z⟩, h4, rfl⟩ := (W.endAt k).map.image_source_eq_target.superset hz
    rw [(W.endAt k).map.left_inv h4, (W.endAt k).map.left_inv (h2 y)] at hzt
    obtain rfl : s' = s := hzt
    rw [← h3 A, ← h3 B]
    refine hAB _ ((W₁.endAt k).map.map_source (h1 z)) ?_
    rw [(W₁.endAt k).map.left_inv (h1 z), (W₁.endAt k).map.left_inv hs]

namespace ModTwoSlice

variable [T2Space M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace M₁] [BorelSpace M₁] {κ : Type}
  {N : κ → ModTwoSlice} {G : ∀ k, Subgroup ((N k).datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {ε : κ → ℝ}
  {W : F.Ends (fun k => (N k).datum) ε} {W₁ : F₁.Ends (fun k => (N k).datum) ε} {C : Set M} {R : ℝ}

/-- **Regular data on equivalent bundles.** -/
theorem IsRegularDatum.carry {P : Family F Unit} (hP : IsRegularDatum P W G C)
    (hPR : P.IsWithin {x | R ≤ W.time x}) (e : F₁.IsEquivalence F j U K)
    (hC₀ : IsClosed {x | R ≤ W.time x}) (hKC : ∀ x ∈ K, j x ∉ {x | R ≤ W.time x})
    (hj : ∀ k t y, 0 < ε k * t → j ((W₁.endAt k).map (t, y)) = (W.endAt k).map (t, y))
    (hK : ∀ x ∈ K, W₁.time x ≤ 0) (hR : 0 < R) (hP1 : P.metric () = 1)
    (hPl : W.IsLate (P.term ()) R) :
    IsRegularDatum (P.carry hPR e hC₀ hKC) W₁ G (j ⁻¹' C) := by
  have h1 (l : Unit) (x : M) : ((P.metric l).toFun x).PosDef := by
    rw [show P.metric l = 1 from hP1]
    exact Matrix.PosDef.one
  exact {
    isCylindrical := hP.isCylindrical.carry hPR e hC₀ hKC hj
    exists_mem := by
      refine ⟨R, QuaternionBundle.Ends.mem_slicedData_of_isLate (R := 0) (hPl.carry e hj hK hR
        fun A hA x => Family.term_carry hPR e hC₀ hKC hA () x) (fun x hx => ?_) le_rfl hR⟩
      rw [Family.metric_carry hPR e hC₀ hKC (fun h => (hK x h).not_gt hx) (h1 () _), hP1]
      rfl
    mem_commutingData := fun U₁ hU₁ b₁ h₁ => by
      obtain ⟨U', hU', ⟨b, h⟩, h2⟩ := e.exists_isTurn_symm hj hU₁ h₁
      exact Family.keeps_carry hPR e hC₀ hKC h₁ h2 (hP.mem_commutingData U' hU' b h)
    isRegularBelow := by
      refine hP.isRegularBelow.carry e hj (fun x hx => hP.isRegularBelow.mem _ ?_) hKC hC₀
        (fun x hx => hP.isRegularBelow.mem x (hR.trans_le hx)) hPR h1
      by_contra! h2
      exact hx.not_ge ((le_max_right _ _).trans_eq
        ((e.max_time_eq hj le_rfl le_rfl x).symm.trans (max_eq_left h2))) }

end ModTwoSlice

end FurtherProofs.Orbifold
