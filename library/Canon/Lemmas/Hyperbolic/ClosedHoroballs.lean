/-
Systems of closed horoballs of the cusps of a complete hyperbolic structure.
-/
import Canon.Lemmas.Hyperbolic.CuspEnds
import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Lemmas.Hyperbolic.PicardCuspBasis

/-!
# Systems of closed horoballs

A system of cusps of a complete hyperbolic structure is given by coordinates `g i` of open
horoballs on which two elements `m i`, `l i` of the group act as linearly independent
translations, such that an element of the group moves a point of one horoball into another only
if the two are the same and the element lies in the group of `m i` and `l i`, and such that the
translates of a compact set and of the horoballs cover `H³`. This file shrinks the horoballs.

## Main results

* `Hyperbolic.horoball_mul_dilationMatrix`: the horoball with coordinate
  `g * dilationMatrix c hc` is the set of the points of height greater than `c` in the
  coordinate `g`.
* `Hyperbolic.CompleteStructure.exists_isCompact_forall_exists_mem_mul_dilationMatrix`: changing
  the heights of the horoballs of a system of cusps keeps the complement compact.
* `Hyperbolic.CompleteStructure.closed_cusps_mul_dilationMatrix`: the closed horoballs of heights
  `c i > 1` in the coordinates of a system of cusps satisfy the separation property, and a
  compact set with the open horoballs of these heights still meets every orbit.
* `Hyperbolic.Picard.closed_cusp_data`: the closed horoballs of height two of the six cusps of
  the congruence subgroup of level `2 + i` of the Picard group.
* `Hyperbolic.Picard.mk_zero_one_mem_closedHoroball_zero`,
  `Hyperbolic.Picard.mk_zero_one_mem_closedHoroball_one`: the closed horoballs of height one of
  the cusps at infinity and at `0` touch at the point `(0, 1)`.
-/

open Matrix Set

noncomputable section

namespace Hyperbolic

open UpperHalfSpace

/-- The dilation by `c` maps the set of the points of height greater than `a` onto the set of the
points of height greater than `c a`. -/
theorem image_dilationMatrix_smul_setOf_lt (c : ℝ) (hc : 0 < c) (a : ℝ) :
    (fun p : UpperHalfSpace => dilationMatrix c hc • p) '' {p | a < p.t} = {p | c * a < p.t} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    change c * a < (dilationMatrix c hc • p).t
    rw [dilationMatrix_smul_t]
    exact mul_lt_mul_of_pos_left hp hc
  · intro hq
    refine ⟨(dilationMatrix c hc)⁻¹ • q, ?_, smul_inv_smul _ q⟩
    have h := dilationMatrix_smul_t c hc ((dilationMatrix c hc)⁻¹ • q)
    rw [smul_inv_smul] at h
    change a < ((dilationMatrix c hc)⁻¹ • q).t
    have hq' : c * a < q.t := hq
    rw [h] at hq'
    exact lt_of_mul_lt_mul_left hq' hc.le

/-- The open horoball with coordinate `g * dilationMatrix c hc` is the set of the points of
height greater than `c` in the coordinate `g`. -/
theorem horoball_mul_dilationMatrix (g : SpecialLinearGroup (Fin 2) ℂ) (c : ℝ) (hc : 0 < c) :
    horoball (g * dilationMatrix c hc) = (fun p : UpperHalfSpace => g • p) '' {p | c < p.t} := by
  unfold horoball
  have h := image_dilationMatrix_smul_setOf_lt c hc 1
  rw [mul_one] at h
  rw [← h, image_image]
  exact image_congr fun p _ => mul_smul g (dilationMatrix c hc) p

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-- Changing the heights of the horoballs of a system of cusps keeps the complement compact: if
two elements of the group act on each horoball as linearly independent translations, and the
translates of a compact set and of the horoballs cover `H³`, then so do the translates of a
compact set and of the horoballs of heights `c i` in the same coordinates. -/
theorem exists_isCompact_forall_exists_mem_mul_dilationMatrix {k : ℕ}
    {g : Fin k → SpecialLinearGroup (Fin 2) ℂ} {a b : Fin k → ℂ} {m l : Fin k → S.Γ}
    (hab : ∀ i, LinearIndependent ℝ ![a i, b i])
    (hm : ∀ i p, (m i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
      g i • UpperHalfSpace.shift (a i) p)
    (hl : ∀ i p, (l i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
      g i • UpperHalfSpace.shift (b i) p)
    {K : Set UpperHalfSpace} (hK : IsCompact K)
    (hcov : ∀ p, ∃ γ ∈ S.Γ, γ p ∈ K ∪ ⋃ i, horoball (g i))
    (c : Fin k → ℝ) (hc : ∀ i, 0 < c i) :
    ∃ K' : Set UpperHalfSpace, IsCompact K' ∧
      ∀ p, ∃ γ ∈ S.Γ, γ p ∈ K' ∪ ⋃ i, horoball (g i * dilationMatrix (c i) (hc i)) := by
  set E : Fin k → Set UpperHalfSpace :=
    fun i => {p | ‖p.z‖ ≤ ‖a i‖ + ‖b i‖ ∧ p.t ∈ Icc (1 : ℝ) (max 1 (c i))} with hE
  have hEc : ∀ i, IsCompact (moebius (g i) '' E i) := fun i =>
    (isCompact_setOf_norm_z_le_and_t_mem_Icc _ one_pos _).image (moebius (g i)).continuous
  refine ⟨K ∪ ⋃ i, moebius (g i) '' E i, hK.union (isCompact_iUnion hEc), fun p => ?_⟩
  obtain ⟨γ, hγ, hp⟩ := hcov p
  rcases hp with hp | hp
  · exact ⟨γ, hγ, Or.inl (Or.inl hp)⟩
  · obtain ⟨i, q, hq, hqp⟩ := mem_iUnion.1 hp
    have hqp' : γ p = g i • q := hqp.symm
    by_cases h2 : c i < q.t
    · refine ⟨γ, hγ, Or.inr (mem_iUnion.2 ⟨i, ?_⟩)⟩
      rw [horoball_mul_dilationMatrix, hqp']
      exact ⟨q, h2, rfl⟩
    · rw [not_lt] at h2
      obtain ⟨x, y, hxy⟩ := exists_int_norm_sub_le (hab i) q.z
      have hδ : (m i : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ (-x) *
          (l i : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ (-y) ∈ S.Γ :=
        S.Γ.mul_mem (S.Γ.zpow_mem (m i).2 _) (S.Γ.zpow_mem (l i).2 _)
      refine ⟨(m i : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ (-x) *
          (l i : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ (-y) * γ, S.Γ.mul_mem hδ hγ,
        Or.inl (Or.inr (mem_iUnion.2 ⟨i, ?_⟩))⟩
      change ((m i : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ (-x) *
          (l i : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ (-y)) (γ p) ∈ moebius (g i) '' E i
      rw [hqp', zpow_mul_zpow_apply_smul (hm i) (hl i)]
      refine ⟨UpperHalfSpace.shift (((-x : ℤ) : ℂ) * a i + ((-y : ℤ) : ℂ) * b i) q,
        ⟨?_, ⟨le_of_lt hq, h2.trans (le_max_right _ _)⟩⟩, rfl⟩
      have e : (UpperHalfSpace.shift (((-x : ℤ) : ℂ) * a i + ((-y : ℤ) : ℂ) * b i) q).z =
          q.z - (x * a i + y * b i) := by
        change q.z + _ = _
        push_cast
        ring
      rw [e]
      exact hxy

/-- Shrinking the horoballs of a system of cusps gives a system of closed horoballs. Let `g i`
be coordinates of open horoballs on which the elements `m i`, `l i` of the group act as linearly
independent translations, such that an element of the group moves a point of the `i`-th horoball
into the `j`-th only if `i = j` and it lies in the group generated by `m i` and `l i`, and such
that the translates of a compact set and of the horoballs cover `H³`. Then, for heights
`c i > 1`, in the coordinates `g i * dilationMatrix (c i) _` the elements `m i`, `l i` are again
linearly independent translations, the closed horoballs of these coordinates have the same
separation property, and the translates of a compact set and of their open horoballs cover
`H³`. -/
theorem closed_cusps_mul_dilationMatrix {k : ℕ}
    {g : Fin k → SpecialLinearGroup (Fin 2) ℂ} {a b : Fin k → ℂ} {m l : Fin k → S.Γ}
    (hab : ∀ i, LinearIndependent ℝ ![a i, b i])
    (hm : ∀ i p, (m i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
      g i • UpperHalfSpace.shift (a i) p)
    (hl : ∀ i p, (l i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
      g i • UpperHalfSpace.shift (b i) p)
    (hsep : ∀ i j, ∀ γ ∈ S.Γ, (γ '' horoball (g i) ∩ horoball (g j)).Nonempty →
      i = j ∧ γ ∈ Subgroup.closure
        {(m i : UpperHalfSpace ≃ᵢ UpperHalfSpace), (l i : UpperHalfSpace ≃ᵢ UpperHalfSpace)})
    {K : Set UpperHalfSpace} (hK : IsCompact K)
    (hcov : ∀ p, ∃ γ ∈ S.Γ, γ p ∈ K ∪ ⋃ i, horoball (g i))
    (c : Fin k → ℝ) (hc : ∀ i, 1 < c i) :
    (∀ i, ∃ a' b' : ℂ, LinearIndependent ℝ ![a', b'] ∧
      (∀ p, (m i : UpperHalfSpace ≃ᵢ UpperHalfSpace)
          ((g i * dilationMatrix (c i) (one_pos.trans (hc i))) • p) =
        (g i * dilationMatrix (c i) (one_pos.trans (hc i))) • UpperHalfSpace.shift a' p) ∧
      ∀ p, (l i : UpperHalfSpace ≃ᵢ UpperHalfSpace)
          ((g i * dilationMatrix (c i) (one_pos.trans (hc i))) • p) =
        (g i * dilationMatrix (c i) (one_pos.trans (hc i))) • UpperHalfSpace.shift b' p) ∧
    (∀ i j, ∀ γ ∈ S.Γ,
      (γ '' closedHoroball (g i * dilationMatrix (c i) (one_pos.trans (hc i))) ∩
        closedHoroball (g j * dilationMatrix (c j) (one_pos.trans (hc j)))).Nonempty →
      i = j ∧ γ ∈ Subgroup.closure
        {(m i : UpperHalfSpace ≃ᵢ UpperHalfSpace), (l i : UpperHalfSpace ≃ᵢ UpperHalfSpace)}) ∧
    ∃ K' : Set UpperHalfSpace, IsCompact K' ∧
      ∀ p, ∃ γ ∈ S.Γ, γ p ∈ K' ∪
        ⋃ i, horoball (g i * dilationMatrix (c i) (one_pos.trans (hc i))) := by
  refine ⟨fun i => ⟨a i / (c i : ℝ), b i / (c i : ℝ),
    linearIndependent_pair_div (hab i) (one_pos.trans (hc i)).ne',
    apply_mul_dilationMatrix_smul (hm i) _ _, apply_mul_dilationMatrix_smul (hl i) _ _⟩,
    fun i j γ hγ hne => hsep i j γ hγ (hne.mono (inter_subset_inter
      (image_mono (closedHoroball_mul_dilationMatrix_subset (g i) (hc i)))
      (closedHoroball_mul_dilationMatrix_subset (g j) (hc j)))),
    S.exists_isCompact_forall_exists_mem_mul_dilationMatrix hab hm hl hK hcov c
      fun i => one_pos.trans (hc i)⟩

end CompleteStructure

namespace Picard

/-- The closed horoballs of height two of the six cusps of the congruence subgroup of level
`2 + i` of the Picard group: in the coordinates `cuspCoord i * dilationMatrix 2 two_pos` the
meridian and the longitude of each cusp are linearly independent translations; an element of the
group that moves a point of one of the six closed horoballs into one of them fixes the cusp and
lies in the group generated by its meridian and longitude; and a compact set together with the
six open horoballs meets every orbit. -/
theorem closed_cusp_data :
    (∀ i, ∃ a b : ℂ, LinearIndependent ℝ ![a, b] ∧
      (∀ p, (isomMeridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace)
          ((cuspCoord i * dilationMatrix 2 two_pos) • p) =
        (cuspCoord i * dilationMatrix 2 two_pos) • UpperHalfSpace.shift a p) ∧
      ∀ p, (isomLongitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace)
          ((cuspCoord i * dilationMatrix 2 two_pos) • p) =
        (cuspCoord i * dilationMatrix 2 two_pos) • UpperHalfSpace.shift b p) ∧
    (∀ i j, ∀ γ ∈ isomGamma,
      (γ '' closedHoroball (cuspCoord i * dilationMatrix 2 two_pos) ∩
        closedHoroball (cuspCoord j * dilationMatrix 2 two_pos)).Nonempty →
      i = j ∧ γ ∈ Subgroup.closure
        {(isomMeridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace),
          (isomLongitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace)}) ∧
    ∃ K : Set UpperHalfSpace, IsCompact K ∧
      ∀ p, ∃ γ ∈ isomGamma, γ p ∈ K ∪
        ⋃ i, horoball (cuspCoord i * dilationMatrix 2 two_pos) := by
  obtain ⟨K, hK, hcov⟩ := exists_isCompact_forall_exists_mem_isomGamma
  exact picardModel.closed_cusps_mul_dilationMatrix (g := cuspCoord)
    (a := fun _ => 2 + Complex.I) (b := fun _ => -1 + 2 * Complex.I)
    (m := isomMeridian) (l := isomLongitude) (fun _ => linearIndependent_cusp)
    isomMeridian_apply isomLongitude_apply
    (fun _ _ _ hγ h => eq_and_mem_closure_of_image_inter hγ h) hK hcov (fun _ => 2)
    (fun _ => one_lt_two)

/-- The point `(0, 1)` lies on the closed horoball of height one of the cusp at infinity. -/
theorem mk_zero_one_mem_closedHoroball_zero :
    UpperHalfSpace.mk 0 1 one_pos ∈ closedHoroball (cuspCoord 0) := by
  refine ⟨UpperHalfSpace.mk 0 1 one_pos, le_refl (1 : ℝ), ?_⟩
  have h : cuspCoord 0 = 1 := by
    unfold cuspCoord cuspRep
    rw [if_pos rfl, map_one]
  change cuspCoord 0 • UpperHalfSpace.mk 0 1 one_pos = _
  rw [h, one_smul]

/-- The point `(0, 1)` lies on the closed horoball of height one of the cusp at `0`: the
inversion fixes it. -/
theorem mk_zero_one_mem_closedHoroball_one :
    UpperHalfSpace.mk 0 1 one_pos ∈ closedHoroball (cuspCoord 1) := by
  refine ⟨UpperHalfSpace.mk 0 1 one_pos, le_refl (1 : ℝ), ?_⟩
  have e : cuspRep 1 = transl 0 * invn := by
    unfold cuspRep
    rw [if_neg (by decide)]
    congr 2
  have h : cuspCoord 1 • UpperHalfSpace.mk 0 1 one_pos =
      toSL invn • UpperHalfSpace.mk 0 1 one_pos := by
    unfold cuspCoord
    rw [e, map_mul, mul_smul]
    apply UpperHalfSpace.ext
    · rw [transl_smul_z]
      simp
    · rw [transl_smul_t]
  obtain ⟨h00, h01, h10, h11⟩ := toSL_invn
  change cuspCoord 1 • UpperHalfSpace.mk 0 1 one_pos = _
  rw [h]
  apply UpperHalfSpace.ext
  · rw [Geodesic.smul_z]
    simp [h00, h01, h10, h11]
  · rw [Geodesic.smul_t]
    simp [h10, h11]

end Picard

end Hyperbolic
