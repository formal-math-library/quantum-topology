/-
The net of a complete structure and how it and the horoballs cover hyperbolic space.
-/
import Canon.Lemmas.Hyperbolic.FiniteOrder
import Canon.Lemmas.Hyperbolic.ThickTriangulation.Net
import Canon.Lemmas.Hyperbolic.ThickTriangulation.Separation

/-!
# The covering by the net and the horoballs

A complete structure with orientation preserving group has a net in the domain outside tubes and
horoballs and in the bands. Outside the tubes every point is in a horoball or near the net; in a
tube a point near the border is near the net and a deep one is near the band of the tube.

## Main results

* `Hyperbolic.CompleteStructure.isLift_matrixGroup`: the matrices of the group.
* `Hyperbolic.ThickTriangulation.nonempty_thickNet`: the net.
* `Hyperbolic.ThickTriangulation.ThickNet.exists_near_layer`, `exists_band_near`: the covering.
* `Hyperbolic.ThickTriangulation.ThickNet.exists_depth_bound`: the depths of the tubes are bounded.
-/

noncomputable section

open Complex Matrix MatrixGroups Set
open scoped ENNReal

namespace Hyperbolic

open ThickTriangulation SiteCells

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-- The matrices of the elements of the group. -/
def matrixGroup : Subgroup SL(2, ℂ) := S.Γ.comap moebius

variable {S} (hΓ : S.Γ ≤ orientationPreserving)

include hΓ in
/-- The matrices of the group form a discrete subgroup with no torsion but `-1`. -/
theorem isLift_matrixGroup : IsLift S.matrixGroup where
  discrete := (discreteTopology_comap_moebius_iff hΓ).2 S.properlyDiscontinuous
  neg_mem := by
    show moebius (-1) ∈ S.Γ
    rw [moebius_neg, map_one]
    exact S.Γ.one_mem
  eq_of_pow g hg k hk hgk := (moebius_eq_one_iff g).1
    (eq_one_of_isOfFinOrder_of_forall_fixed_eq_one hΓ S.free hg
      (isOfFinOrder_iff_pow_eq_one.2 ⟨k, hk, by rw [← map_pow, hgk, map_one]⟩))

include hΓ in
/-- Every element of the group is that of a matrix. -/
theorem exists_matrix {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ : γ ∈ S.Γ) :
    ∃ A ∈ S.matrixGroup, moebius A = γ := by
  obtain ⟨A, hA⟩ := MonoidHom.mem_range.1 (hΓ hγ)
  exact ⟨A, show moebius A ∈ S.Γ from hA.symm ▸ hγ, hA⟩

/-- The linear action is the congruence by a matrix. -/
theorem exists_linearAction_eq (γ : S.Γ) :
    ∃ A ∈ S.matrixGroup, moebius A = γ ∧ S.linearAction hΓ γ = congruence A := by
  obtain ⟨A, hA, he⟩ := S.exists_matrix hΓ γ.2
  exact ⟨A, hA, he, congruence_eq_of_moebius_eq
    ((MonoidHom.mem_range.1 (hΓ γ.2)).choose_spec.trans he.symm)⟩

end CompleteStructure

namespace ThickTriangulation

variable {X : Type*} [TopologicalSpace X]

/-- An invariant separated net of the domain outside tubes and horoballs and in the bands. -/
structure ThickNet (K : Scale) (S : CompleteStructure X) where
  /-- The points. -/
  carrier : Set UpperHalfSpace
  subset : carrier ⊆ netDomain S.matrixGroup K.E K.δ
  invariant : ∀ g ∈ S.Γ, ∀ p ∈ carrier, g p ∈ carrier
  separated : carrier.Pairwise fun p q => K.δ ≤ dist p q
  far : ∀ p ∈ carrier, ∀ g ∈ S.Γ, g ≠ 1 → K.δ ≤ dist p (g p)
  exists_dist_lt : ∀ p ∈ netDomain S.matrixGroup K.E K.δ, ∃ q ∈ carrier, dist p q < K.δ

/-- **The net exists.** -/
theorem nonempty_thickNet (K : Scale) {S : CompleteStructure X}
    (hΓ : S.Γ ≤ orientationPreserving) : Nonempty (ThickNet K S) := by
  have hD : ∀ g ∈ S.Γ, ∀ p ∈ netDomain S.matrixGroup K.E K.δ, g p ∈ netDomain S.matrixGroup K.E K.δ := by
    intro g hg p hp
    obtain ⟨A, hA, rfl⟩ := S.exists_matrix hΓ hg
    exact smul_mem_netDomain hA hp
  have hfar : ∀ p ∈ netDomain S.matrixGroup K.E K.δ, ∀ g ∈ S.Γ, g ≠ 1 → K.δ ≤ dist p (g p) := by
    intro p hp g hg hg1
    obtain ⟨A, hA, rfl⟩ := S.exists_matrix hΓ hg
    exact K.le_dist S.matrixGroup (CompleteStructure.isLift_matrixGroup hΓ) p hp A hA
      (fun h => hg1 (by rw [h, map_one])) fun h => hg1 (by rw [h, moebius_neg, map_one])
  obtain ⟨N, hN, hinv, hsep, hcov⟩ := exists_net S.Γ K.δ_pos hD hfar
  exact ⟨⟨N, hN, hinv, hsep, fun p hp => hfar p (hN hp), hcov⟩⟩

namespace ThickNet

variable {K : Scale} {S : CompleteStructure X} (Nt : ThickNet K S)
  (hΓ : S.Γ ≤ orientationPreserving)

/-- A point of the net is outside the horoballs. -/
theorem notInHoroball (hH : IsLift S.matrixGroup) {q : UpperHalfSpace} (hq : q ∈ Nt.carrier)
    (P : SL(2, ℂ)) : ¬ InHoroball S.matrixGroup K.E P q := by
  rcases Nt.subset hq with ⟨-, hball⟩ | ⟨Q, hQ⟩
  · exact hball P
  · intro hP
    have := K.not_near_horoball hH (hQ.inTube K.δ_pos) hP
    simp at this
    linarith

include hΓ

/-- A point of the net near a point of a tube is in its band or outside all tubes. -/
theorem inBand_or_outside {P : SL(2, ℂ)} (hP : IsTube S.matrixGroup K.E P) {p q : UpperHalfSpace}
    (hq : q ∈ Nt.carrier) (hp : InTube S.matrixGroup K.E P p) (hd : dist p q ≤ 1) :
    InBand S.matrixGroup K.E K.δ P q ∨ OutsideTubes S.matrixGroup K.E q := by
  rcases Nt.subset hq with ⟨hout, -⟩ | ⟨Q, hQ⟩
  · exact .inr hout
  · exact .inl (K.inBand_of_near (CompleteStructure.isLift_matrixGroup hΓ) hP hp hQ hd)

/-- **Near the band**: a point within the depth less three steps of the axis is near the band. -/
theorem exists_band_near {P : SL(2, ℂ)} (hP : IsTube S.matrixGroup K.E P) {p : UpperHalfSpace}
    (hp : axisDist (P • p) ≤ tubeDepth S.matrixGroup K.E P - 3 * K.δ) :
    ∃ q ∈ Nt.carrier, InBand S.matrixGroup K.E K.δ P q ∧
      dist p q < tubeDepth S.matrixGroup K.E P - 2 * K.δ - axisDist (P • p) := by
  have h4 := hP.four_le
  have hδ := K.δ_le
  have hδ0 := K.δ_pos
  obtain ⟨x, hx, hxd, -⟩ := exists_axisDist_eq (P • p)
    (s := tubeDepth S.matrixGroup K.E P - 3 * K.δ) (by linarith)
  have hband : InBand S.matrixGroup K.E K.δ P (P⁻¹ • x) := by
    refine ⟨hP, ?_⟩
    rw [smul_inv_smul, hx]
    constructor <;> linarith
  obtain ⟨q, hq, hqd⟩ := Nt.exists_dist_lt _ (.inr ⟨P, hband⟩)
  have hin := hband.inTube K.δ_pos
  refine ⟨q, hq, (Nt.inBand_or_outside hΓ hP hq hin (by linarith)).resolve_right fun hout => ?_, ?_⟩
  · refine hout P hP (inTube_iff.2 ?_)
    have h1 := abs_le.1 (abs_axisDist_sub_le (P • P⁻¹ • x) (P • q))
    rw [dist_smul, smul_inv_smul, hx] at h1
    linarith
  · refine (dist_triangle p (P⁻¹ • x) q).trans_lt ?_
    rw [← dist_smul P p (P⁻¹ • x), smul_inv_smul, hxd, abs_of_nonpos (by linarith)]
    linarith

omit hΓ in
/-- Outside the tubes a point is in a horoball or near the net. -/
theorem exists_near_outside {p : UpperHalfSpace} (hp : OutsideTubes S.matrixGroup K.E p) :
    (∃ P, InHoroball S.matrixGroup K.E P p) ∨ ∃ q ∈ Nt.carrier, dist p q < K.δ := by
  by_cases h : ∃ P, InHoroball S.matrixGroup K.E P p
  · exact .inl h
  · exact .inr (Nt.exists_dist_lt p (.inl ⟨hp, not_exists.1 h⟩))

omit hΓ in
/-- **Near the border of a tube** a point is within three steps of the net. -/
theorem exists_near_layer {P : SL(2, ℂ)} (hP : IsTube S.matrixGroup K.E P) {p : UpperHalfSpace}
    (hp : InTube S.matrixGroup K.E P p)
    (hlow : tubeDepth S.matrixGroup K.E P - 4 * K.δ ≤ axisDist (P • p)) :
    ∃ q ∈ Nt.carrier, dist p q < 3 * K.δ ∧
      (axisDist (P • p) ≤ tubeDepth S.matrixGroup K.E P - 2 * K.δ → dist p q < K.δ) := by
  have hδ0 := K.δ_pos
  rcases le_or_gt (axisDist (P • p)) (tubeDepth S.matrixGroup K.E P - 2 * K.δ) with h | h
  · obtain ⟨q, hq, hd⟩ := Nt.exists_dist_lt p (.inr ⟨P, hP, hlow, h⟩)
    exact ⟨q, hq, by linarith, fun _ => hd⟩
  · have h4 := hP.four_le
    obtain ⟨x, hx, hxd, -⟩ := exists_axisDist_eq (P • p)
      (s := tubeDepth S.matrixGroup K.E P - 2 * K.δ) (by linarith [K.δ_le])
    obtain ⟨q, hq, hd⟩ := Nt.exists_dist_lt (P⁻¹ • x) (.inr ⟨P, hP, by
      rw [smul_inv_smul, hx]; constructor <;> linarith⟩)
    refine ⟨q, hq, ?_, fun h' => absurd h' h.not_ge⟩
    refine (dist_triangle p (P⁻¹ • x) q).trans_lt ?_
    rw [← dist_smul P p (P⁻¹ • x), smul_inv_smul, hxd, abs_of_nonneg (by linarith)]
    linarith [inTube_iff.1 hp]

include Nt in
/-- **The depths of the tubes are bounded**, as their bands meet the net in finitely many
orbits. -/
theorem exists_depth_bound (hS : S.volume < ⊤) :
    ∃ D, 1 ≤ D ∧ ∀ P, IsTube S.matrixGroup K.E P → tubeDepth S.matrixGroup K.E P ≤ D := by
  have hH := CompleteStructure.isLift_matrixGroup hΓ
  obtain ⟨R, -, hR, -⟩ := exists_orbit_representatives S hS K.δ_pos Nt.invariant Nt.separated Nt.far
  have hf : ∀ r, ∃ d, 0 ≤ d ∧
      ∀ Q, InBand S.matrixGroup K.E K.δ Q r → tubeDepth S.matrixGroup K.E Q ≤ d := fun r => by
    by_cases h : ∃ Q, InBand S.matrixGroup K.E K.δ Q r
    · obtain ⟨Q₀, hQ₀⟩ := h
      refine ⟨|tubeDepth S.matrixGroup K.E Q₀|, abs_nonneg _, fun Q hQ => ?_⟩
      rw [tubeDepth, (K.tube_eq_of_near hH (hQ₀.inTube K.δ_pos) (hQ.inTube K.δ_pos)
        ((dist_self r).le.trans zero_le_one)).1]
      exact le_abs_self _
    · exact ⟨0, le_rfl, fun Q hQ => absurd ⟨Q, hQ⟩ h⟩
  choose f hf0 hf using hf
  refine ⟨1 + ∑ r ∈ R, f r, le_add_of_nonneg_right (Finset.sum_nonneg fun r _ => hf0 r),
    fun P hP => ?_⟩
  have h4 := hP.four_le
  obtain ⟨q, hq, hqP, -⟩ := Nt.exists_band_near hΓ hP (p := P⁻¹ • UpperHalfSpace.mk 0 1 one_pos) (by
    rw [smul_inv_smul, axisDist, radius]
    simp
    linarith [K.δ_le])
  obtain ⟨g, hg, hgR⟩ := hR q hq
  obtain ⟨A, hA, rfl⟩ := S.exists_matrix hΓ hg
  have hb : InBand S.matrixGroup K.E K.δ (P * A⁻¹) (A • q) := by
    rw [inBand_mul_mem (S.matrixGroup.inv_mem hA), inv_smul_smul]
    exact hqP
  have hle := (hf _ _ hb).trans (Finset.single_le_sum (fun r _ => hf0 r) hgR)
  rw [tubeDepth, tubeRadius_mul_mem (S.matrixGroup.inv_mem hA)] at hle
  rw [tubeDepth]
  linarith

end ThickNet

end ThickTriangulation

end Hyperbolic
