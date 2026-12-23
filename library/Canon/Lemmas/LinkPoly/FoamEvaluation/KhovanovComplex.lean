/-
The chains of a diagram at zero as Khovanov's complex.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ChainsAtZero
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovCube

/-!
# Khovanov's complex

The choices of resolutions of an uncoloured diagram are its flattenings, with Khovanov's degrees and
shifts.  Isomorphisms between his groups of the flattenings and the state spaces at zero that
commute with the step foams make up an isomorphism of complexes, for any signs on the cube of
flattenings that make its squares anticommute.

## Main results

* `GlFoam.DrawnDiagram.stateDegree_flatteningState`,
  `GlFoam.DrawnDiagram.stateShift_flatteningState`: degree and shift of a flattening.
* `GlFoam.DrawnDiagram.IsCubeSign.exists_vertexSigns`: two choices of signs on a cube.
* `GlFoam.DrawnDiagram.mem_specialPart_iff_chainEquiv`,
  `GlFoam.DrawnDiagram.chainEquiv_specialDifferential`: degrees and differentials.
-/

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

namespace GlFoam

open Triangulation StateSpace

namespace DrawnDiagram

variable (D : DrawnDiagram)

/-- The number of crossings of writhe `1`. -/
noncomputable def numPositive : ℕ := Nat.card {c // D.IsPositive c}

/-- The number of crossings of writhe `-1`. -/
noncomputable def numNegative : ℕ := Nat.card {c // ¬ D.IsPositive c}

open Classical in
/-- The choice of a flattening at a crossing. -/
theorem flatteningState_val (J : Finset (Fin D.numCrossings)) (c : Fin D.numCrossings) :
    (D.flatteningState J c : ℕ) = if c ∈ J ↔ D.IsPositive c then 0 else 1 :=
  rfl

/-- The homological degree of a flattening. -/
theorem stateDegree_flatteningState (J : Finset (Fin D.numCrossings)) :
    D.stateDegree (D.flatteningState J) = J.card - D.numPositive := by
  classical
  have h₁ : (J.card : ℤ) = ∑ c, if c ∈ J then 1 else 0 := by simp
  have h₂ : (D.numPositive : ℤ) = ∑ c, if D.IsPositive c then 1 else 0 := by
    rw [numPositive, Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp
  rw [stateDegree, h₁, h₂, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [flatteningState_val, crossingSign]
  by_cases hc : c ∈ J <;> by_cases hp : D.IsPositive c <;> simp [hc, hp]

/-- The shift of a flattening. -/
theorem stateShift_flatteningState (h : D.IsUncoloured) (J : Finset (Fin D.numCrossings)) :
    D.stateShift 3 (D.flatteningState J) = 3 * D.numPositive - 2 * D.numNegative - J.card := by
  classical
  have h₁ : (J.card : ℤ) = ∑ c, if c ∈ J then 1 else 0 := by simp
  have h₂ : (D.numPositive : ℤ) = ∑ c, if D.IsPositive c then 1 else 0 := by
    rw [numPositive, Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp
  have h₃ : (D.numNegative : ℤ) = ∑ c, if D.IsPositive c then 0 else 1 := by
    rw [numNegative, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    simp only [ite_not, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_one]
  rw [stateShift, h₁, h₂, h₃, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hl : D.leftColour c = 1 := h _
  have hr : D.rightColour c = 1 := h _
  rw [flatteningState_val, crossingSign, baseShift, hl, hr]
  by_cases hc : c ∈ J <;> by_cases hp : D.IsPositive c <;> simp [hc, hp]

/-- A step to a flattening comes from the flattening without the crossing of the step. -/
theorem isStepAt_flatteningState_iff (h : D.IsUncoloured) {J : Finset (Fin D.numCrossings)}
    {c : Fin D.numCrossings} {r : D.State} :
    D.IsStepAt c r (D.flatteningState J) ↔ c ∈ J ∧ r = D.flatteningState (J.erase c) := by
  classical
  constructor
  · rintro ⟨h₁, h₂⟩
    have hl : D.leftColour c = 1 := h _
    have hr : D.rightColour c = 1 := h _
    have hc := (r c).2
    rw [flatteningState_val] at h₂
    have hJ : c ∈ J := by
      by_contra hJ
      by_cases hp : D.IsPositive c <;> simp [hp, hJ] at h₂; omega
    refine ⟨hJ, funext fun d => ?_⟩
    by_cases hd : d = c
    · subst hd
      refine Fin.ext ?_
      rw [flatteningState_val]
      by_cases hp : D.IsPositive d <;> simp [hp, hJ] at h₂ ⊢ <;> omega
    · exact (h₁ d hd).symm.trans ((D.isStepAt_flatteningState hJ).1 d hd)
  · rintro ⟨hc, rfl⟩
    exact D.isStepAt_flatteningState hc

/-- The choices of resolutions of an uncoloured diagram are its flattenings. -/
theorem flatteningState_bijective (h : D.IsUncoloured) : Function.Bijective D.flatteningState := by
  classical
  refine ⟨fun J J' e => Finset.ext fun c => ?_, fun r =>
    ⟨Finset.univ.filter fun c => (r c : ℕ) = 0 ↔ D.IsPositive c, funext fun c => Fin.ext ?_⟩⟩
  · have := congrArg (fun r : D.State => (r c : ℕ)) e
    simp only [flatteningState_val] at this
    by_cases hp : D.IsPositive c <;> by_cases h₁ : c ∈ J <;> by_cases h₂ : c ∈ J' <;>
      simp_all
  · have hl : D.leftColour c = 1 := h _
    have hr : D.rightColour c = 1 := h _
    have hc : (r c : ℕ) ≤ 1 := by
      have := (r c).2
      omega
    rw [flatteningState_val]
    by_cases hp : D.IsPositive c <;> rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hc with h₀ | h₀ <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hp, h₀, one_ne_zero] <;> simp

/-- The choice of resolutions of a flattening with its homological degree. -/
noncomputable abbrev flatteningIndex {i : ℤ}
    (J : {J : Finset (Fin D.numCrossings) // (J.card : ℤ) = i + D.numPositive}) :
    {r : D.State // D.stateDegree r = i} :=
  ⟨D.flatteningState J.1, by rw [stateDegree_flatteningState, J.2, add_sub_cancel_right]⟩

/-- The flattenings of one degree are the choices of resolutions of this degree. -/
noncomputable def flatteningEquiv (h : D.IsUncoloured) (i : ℤ) :
    {J : Finset (Fin D.numCrossings) // (J.card : ℤ) = i + D.numPositive} ≃
      {r : D.State // D.stateDegree r = i} :=
  Equiv.ofBijective D.flatteningIndex
    ⟨fun J J' e => Subtype.ext ((D.flatteningState_bijective h).1 (congrArg Subtype.val e)),
      fun r => by
        obtain ⟨J, hJ⟩ := (D.flatteningState_bijective h).2 r.1
        exact ⟨⟨J, sub_eq_iff_eq_add.1 ((D.stateDegree_flatteningState J).symm.trans
          (hJ ▸ r.2))⟩, Subtype.ext hJ⟩⟩

/-- Signs on the edges of the cube of flattenings that make its squares anticommute: `s J b`
belongs to the edge from `J` to `J` with `b`. -/
def IsCubeSign {n : ℕ} (s : Finset (Fin n) → Fin n → ℤˣ) : Prop :=
  ∀ J b c, b ∉ J → c ∉ J → b ≠ c → s J b * s (insert b J) c = -(s J c * s (insert c J) b)

/-- Two choices of signs on the edges of a cube differ by signs on its vertices. -/
theorem IsCubeSign.exists_vertexSigns {n : ℕ} {s s' : Finset (Fin n) → Fin n → ℤˣ}
    (hs : IsCubeSign s) (hs' : IsCubeSign s') :
    ∃ ε : Finset (Fin n) → ℤˣ, ∀ J b, b ∉ J → ε (insert b J) * s J b = s' J b * ε J := by
  let t : Finset (Fin n) → Fin n → ℤˣ := fun J b => s J b * s' J b
  have ht : ∀ J b c, b ∉ J → c ∉ J → b ≠ c →
      t J b * t (insert b J) c = t J c * t (insert c J) b := fun J b c hb hc hbc => by
    simp only [t]
    rw [mul_mul_mul_comm, hs J b c hb hc hbc, hs' J b c hb hc hbc, neg_mul_neg, mul_mul_mul_comm]
  let ε : Finset (Fin n) → ℤˣ := fun J => ∏ m ∈ J, t (J.filter (· < m)) m
  have key : ∀ J m, (∀ a ∈ J, a < m) → ε (insert m J) = ε J * t J m := by
    intro J m hm
    have hmJ : m ∉ J := fun h => (hm m h).false
    simp only [ε]
    rw [Finset.prod_insert hmJ, mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun a ha => ?_
      rw [Finset.filter_insert, if_neg (hm a ha).le.not_gt]
    · rw [Finset.filter_insert, if_neg (lt_irrefl m), Finset.filter_true_of_mem hm]
  have hε : ∀ J b, b ∉ J → ε (insert b J) = ε J * t J b := fun J => by
    induction J using Finset.induction_on_max with
    | empty => exact fun b _ => key ∅ b (by simp)
    | insert m J hm ih =>
      intro b hb
      rw [Finset.mem_insert, not_or] at hb
      have hmJ : m ∉ J := fun h => (hm m h).false
      rcases lt_or_gt_of_ne hb.1 with h | h
      · rw [Finset.insert_comm, key (insert b J) m (by simpa using ⟨h, hm⟩), ih b hb.2, key J m hm,
          mul_assoc (ε J), mul_assoc (ε J), ht J b m hb.2 hmJ hb.1]
      · exact key _ b (by simpa using ⟨h, fun a ha => (hm a ha).trans h⟩)
  refine ⟨ε, fun J b hb => ?_⟩
  rw [hε J b hb, mul_assoc, mul_comm (t J b), ← mul_assoc (s J b), Int.units_mul_self, one_mul,
    mul_comm]

/-- The sign of the step from a flattening at a crossing, as a unit. -/
noncomputable def flatteningSign (J : Finset (Fin D.numCrossings)) (b : Fin D.numCrossings) : ℤˣ :=
  (∑ d with d < b, ((D.flatteningState J d : ℕ) : ℤ)).negOnePow

/-- The signs of the steps make the squares of the cube anticommute. -/
theorem isCubeSign_flatteningSign : IsCubeSign D.flatteningSign := by
  classical
  have key : ∀ J b c, b ∉ J → b ≠ c → D.flatteningSign (insert b J) c =
      (if b < c then -1 else 1) * D.flatteningSign J c := by
    intro J b c hb hbc
    have hne : ∀ d ≠ b, D.flatteningState (insert b J) d = D.flatteningState J d := fun d hd =>
      Fin.ext (if_congr (by simp [hd]) rfl rfl)
    unfold flatteningSign
    split_ifs with hlt
    · have hm : b ∈ Finset.univ.filter (· < c) := by simp [hlt]
      rw [← Finset.add_sum_erase _ _ hm, ← Finset.add_sum_erase _ _ hm, Int.negOnePow_add,
        Int.negOnePow_add, ← mul_assoc, Finset.sum_congr rfl fun d hd => by
          rw [hne d (Finset.ne_of_mem_erase hd)], flatteningState_val, flatteningState_val]
      congr 1
      by_cases hp : D.IsPositive b <;> simp [hp, hb]
    · rw [one_mul, Finset.sum_congr rfl fun d hd => by
        rw [hne d (by rintro rfl; exact hlt (Finset.mem_filter.1 hd).2)]]
  intro J b c hb hc hbc
  rw [key J b c hb hbc, key J c b hc hbc.symm]
  rcases lt_or_gt_of_ne hbc with h | h
  · rw [if_pos h, if_neg h.not_gt]
    simp [mul_comm]
  · rw [if_pos h, if_neg h.not_gt]
    simp [mul_comm]

/-- Signs at the two ends of a map. -/
theorem smul_smul_map {M M' : Type*} [AddCommGroup M] [AddCommGroup M'] (f : M →ₗ[ℤ] M')
    {p q r s : ℤˣ} (h : p * q = r * s) (x : M) : p • (q : ℤ) • f x = r • f (s • x) := by
  rw [← Units.smul_def, smul_smul, h, Units.smul_def s, map_zsmul, ← Units.smul_def, smul_smul]

section Assembly

variable {D} (h : D.IsUncoloured)
  (E : ∀ r : D.State, KhovanovFoam.Space ((D.resolution r).thinWeb (D.isGl_resolution h r)) ≃ₗ[ℤ]
    AtZero 3 ℤ (D.resolution r)) (ε : Finset (Fin D.numCrossings) → ℤˣ)

/-- The chains at zero as families over the flattenings, with signs. -/
noncomputable def chainEquiv (i : ℤ) : D.SpecialChain 3 ℤ ℤ i ≃ₗ[ℤ]
    ∀ J : {J : Finset (Fin D.numCrossings) // (J.card : ℤ) = i + D.numPositive},
      KhovanovFoam.Space (D.flattening h J.1) :=
  (D.familyAtZero 3 ℤ i).trans
    ((LinearEquiv.piCongrLeft' ℤ (fun r : {r : D.State // D.stateDegree r = i} =>
      AtZero 3 ℤ (D.resolution r.1)) (D.flatteningEquiv h i).symm).trans
        (LinearEquiv.piCongrRight fun J => (E (D.flatteningState J.1)).symm.trans
          (LinearEquiv.smulOfUnit (ε J.1))))

/-- The member of a chain at a flattening. -/
theorem chainEquiv_apply (i : ℤ) (x : D.SpecialChain 3 ℤ ℤ i)
    (J : {J : Finset (Fin D.numCrossings) // (J.card : ℤ) = i + D.numPositive}) :
    chainEquiv h E ε i x J = ε J.1 •
      (E (D.flatteningState J.1)).symm (D.familyAtZero 3 ℤ i x (D.flatteningIndex J)) :=
  rfl

/-- The degrees of chains at zero are those of Khovanov, moved up by his shifts. -/
theorem mem_specialPart_iff_chainEquiv (hpart : ∀ r j x,
      x ∈ KhovanovFoam.Space.part ((D.resolution r).thinWeb (D.isGl_resolution h r)) j ↔
        E r x ∈ partAtZero 3 ℤ (D.resolution r) j) (i j : ℤ) (x : D.SpecialChain 3 ℤ ℤ i) :
    x ∈ D.specialPart 3 ℤ ℤ i j ↔ ∀ J, chainEquiv h E ε i x J ∈ KhovanovFoam.Space.part
      (D.flattening h J.1) (j - (3 * D.numPositive - 2 * D.numNegative - J.1.card)) := by
  rw [mem_specialPart_iff, ← (D.flatteningEquiv h i).forall_congr_right]
  refine forall_congr' fun J => ?_
  rw [chainEquiv_apply, ← D.stateShift_flatteningState h]
  refine Iff.trans ?_ (Submodule.smul_mem_iff' (G := ℤˣ) _ _).symm
  have key : ∀ y j, (E (D.flatteningState J.1)).symm y ∈ KhovanovFoam.Space.part
      ((D.resolution (D.flatteningState J.1)).thinWeb (D.isGl_resolution h _)) j ↔
        y ∈ partAtZero 3 ℤ (D.resolution (D.flatteningState J.1)) j := fun y j => by
    rw [hpart, LinearEquiv.apply_symm_apply]
  exact (key _ _).symm

/-- The part of the differential between two resolutions at zero. -/
theorem mapAtZero_transition (r r' : D.State) (y : AtZero 3 ℤ (D.resolution r)) :
    open Classical in mapAtZero 3 (D.transition 3 ℤ r r') y = ∑ c, if hs : D.IsStepAt c r r' then
      D.stepSign c r • mapAtZero 3 (foamMap 3 ℤ (D.stepFoam hs)) y else 0 := by
  classical
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [mapAtZero_mk, transition, LinearMap.sum_apply, ← Submodule.mkQ_apply, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs
  · rw [LinearMap.smul_apply, map_zsmul]
    rfl
  · exact map_zero _

/-- The flattening without one of its crossings, with its degree. -/
abbrev eraseIndex {i : ℤ} (J : {J : Finset (Fin D.numCrossings) //
      (J.card : ℤ) = i + 1 + D.numPositive}) (b : {b // b ∈ J.1}) :
    {J : Finset (Fin D.numCrossings) // (J.card : ℤ) = i + D.numPositive} :=
  ⟨J.1.erase b, by
    rw [Finset.card_erase_of_mem b.2, Nat.cast_sub (Finset.card_pos.2 ⟨_, b.2⟩), J.2]
    push_cast
    ring⟩

include h in
/-- The differential at zero at a flattening comes from the flattenings without one crossing. -/
theorem familyAtZero_specialDifferential_flattening (i : ℤ) (x : D.SpecialChain 3 ℤ ℤ i)
    (J : {J : Finset (Fin D.numCrossings) // (J.card : ℤ) = i + 1 + D.numPositive}) :
    D.familyAtZero 3 ℤ (i + 1) (D.specialDifferential 3 ℤ ℤ i (i + 1) x) (D.flatteningIndex J) =
      ∑ b : {b // b ∈ J.1}, D.stepSign b (D.flatteningState (J.1.erase b)) •
        mapAtZero 3 (foamMap 3 ℤ (D.stepFoam (D.isStepAt_flatteningState b.2)))
          (D.familyAtZero 3 ℤ i x (D.flatteningIndex (eraseIndex J b))) := by
  classical
  rw [familyAtZero_specialDifferential]
  have h₁ : ∀ u : {r : D.State // D.stateDegree r = i}, mapAtZero 3
      (D.transition 3 ℤ u.1 (D.flatteningIndex J).1) (D.familyAtZero 3 ℤ i x u) =
        ∑ c, if hs : D.IsStepAt c u.1 (D.flatteningState J.1) then D.stepSign c u.1 •
          mapAtZero 3 (foamMap 3 ℤ (D.stepFoam hs)) (D.familyAtZero 3 ℤ i x u) else 0 :=
    fun u => mapAtZero_transition _ _ _
  rw [Finset.sum_congr rfl fun u _ => h₁ u, Finset.sum_comm]
  have h₂ : ∀ c, (∑ u : {r : D.State // D.stateDegree r = i},
      if hs : D.IsStepAt c u.1 (D.flatteningState J.1) then D.stepSign c u.1 •
          mapAtZero 3 (foamMap 3 ℤ (D.stepFoam hs)) (D.familyAtZero 3 ℤ i x u) else 0) =
      if hc : c ∈ J.1 then D.stepSign c (D.flatteningState (J.1.erase c)) •
        mapAtZero 3 (foamMap 3 ℤ (D.stepFoam (D.isStepAt_flatteningState hc)))
          (D.familyAtZero 3 ℤ i x (D.flatteningIndex (eraseIndex J ⟨c, hc⟩))) else 0 := by
    intro c
    split_ifs with hc
    · rw [Finset.sum_eq_single (D.flatteningIndex (eraseIndex J ⟨c, hc⟩))]
      · exact dif_pos (D.isStepAt_flatteningState hc)
      · intro u _ hu
        exact dif_neg fun hs => hu (Subtype.ext ((D.isStepAt_flatteningState_iff h).1 hs).2)
      · exact fun hu => absurd (Finset.mem_univ _) hu
    · exact Finset.sum_eq_zero fun u _ =>
        dif_neg fun hs => hc ((D.isStepAt_flatteningState_iff h).1 hs).1
  rw [Finset.sum_congr rfl fun c _ => h₂ c,
    ← Finset.sum_subset (Finset.subset_univ J.1) fun c _ hc => dif_neg hc, ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun b _ => dif_pos b.2

/-- The differential at zero is that of Khovanov's cube with the signs `s`. -/
theorem chainEquiv_specialDifferential (hmap : ∀ {c r r'} (hs : D.IsStepAt c r r') x,
      E r' (KhovanovFoam.Space.map ((D.stepFoam hs).thinFoam
        ((D.stepFoam _).isThinLocal_of_thickness_le (D.thickness_stepFoam_le h _))
        (fun f => (D.thickness_stepFoam_le h _ f).trans (by norm_num)) (D.isGl_resolution h r)
        (D.isGl_resolution h r') 0) x) = mapAtZero 3 (foamMap 3 ℤ (D.stepFoam hs)) (E r x))
    {s : Finset (Fin D.numCrossings) → Fin D.numCrossings → ℤˣ}
    (hε : ∀ J b, b ∉ J → ε (insert b J) * D.flatteningSign J b = s J b * ε J)
    (i : ℤ) (x : D.SpecialChain 3 ℤ ℤ i)
    (J : {J : Finset (Fin D.numCrossings) // (J.card : ℤ) = i + 1 + D.numPositive}) :
    chainEquiv h E ε (i + 1) (D.specialDifferential 3 ℤ ℤ i (i + 1) x) J =
      ∑ b : {b // b ∈ J.1}, s (J.1.erase b) b •
        KhovanovFoam.Space.map (D.basicFoam h b.2) (chainEquiv h E ε i x (eraseIndex J b)) := by
  rw [chainEquiv_apply, familyAtZero_specialDifferential_flattening h, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hb : ∀ y, (E (D.flatteningState J.1)).symm (mapAtZero 3
      (foamMap 3 ℤ (D.stepFoam (D.isStepAt_flatteningState b.2))) y) =
        KhovanovFoam.Space.map (D.basicFoam h b.2)
          ((E (D.flatteningState (J.1.erase b))).symm y) := fun y => by
    rw [LinearEquiv.symm_apply_eq, basicFoam, hmap, LinearEquiv.apply_symm_apply]
  have hs := hε (J.1.erase b) b (Finset.notMem_erase _ _)
  rw [Finset.insert_erase b.2] at hs
  rw [map_zsmul, hb, chainEquiv_apply]
  exact smul_smul_map _ hs _

end Assembly

end DrawnDiagram

end GlFoam
