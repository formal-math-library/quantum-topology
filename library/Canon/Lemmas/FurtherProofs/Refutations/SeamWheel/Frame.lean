/-
A frame on configurations of three bulk and three boundary points.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.ConfigurationScales
import Canon.Lemmas.FurtherProofs.Refutations.SeamWheel.Wedge

/-!
# A frame on configurations of six points

Three bulk points are ordered by a permutation `ρ`; when the lowest moves it carries the middle one
along by a linear map `A`, and this the highest one by `B`.  The vectors of these motions and the
coordinate vectors of three boundary points make up a frame, in which products of forms of degree
three that see little of it are products of determinants.  Compared with the standard basis it gives
one constant, for all `ρ`, `A` and `B`.

## Main definitions

* `FurtherProofs.SeamWheel.frameBlock`: the frame, in seven blocks of three vectors.

## Main results

* `FurtherProofs.SeamWheel.wedgeValue_blockFrame`: products on a frame in which they are
  triangular.
* `FurtherProofs.SeamWheel.exists_wedgeValue_eq_frame`: **the comparison with the standard
  basis.**

This file contains lemmas and auxiliary definitions only.
-/

open Module BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.SeamWheel

/-- The coordinate vector. -/
abbrev unit {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1

variable (ρ : Equiv.Perm (Fin 3))
  (A B : EuclideanSpace ℝ (Fin (3 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (3 + 1)))

/-- The lowest point moves by `e` and carries the others along. -/
def lowVector (e : EuclideanSpace ℝ (Fin (3 + 1))) : ConfigurationVector 3 3 3 :=
  (![e, A e, B (A e)] ∘ ρ.symm, 0)

/-- The middle point moves by `e` and carries the highest along. -/
def middleVector (e : EuclideanSpace ℝ (Fin (3 + 1))) : ConfigurationVector 3 3 3 :=
  (![0, e, B e] ∘ ρ.symm, 0)

/-- The highest point moves by `e`. -/
def highVector (e : EuclideanSpace ℝ (Fin (3 + 1))) : ConfigurationVector 3 3 3 :=
  (![0, 0, e] ∘ ρ.symm, 0)

/-- A boundary point moves by `e`. -/
def boundaryVector (b : Fin 3) (e : EuclideanSpace ℝ (Fin 3)) : ConfigurationVector 3 3 3 :=
  (0, Pi.single b e)

/-- The vectors in blocks of three. -/
def frameBlock : Fin 7 → Fin 3 → ConfigurationVector 3 3 3 :=
  ![fun i => boundaryVector 2 (unit i), fun i => boundaryVector 0 (unit i),
    fun i => boundaryVector 1 (unit i),
    ![middleVector ρ B (unit 0), middleVector ρ B (unit 2), middleVector ρ B (unit 3)],
    ![highVector ρ (unit 2), highVector ρ (unit 1), highVector ρ (unit 3)],
    ![lowVector ρ A B (unit 1), highVector ρ (unit 0), middleVector ρ B (unit 1)],
    ![lowVector ρ A B (unit 0), lowVector ρ A B (unit 2), lowVector ρ A B (unit 3)]]

/-- The frame, block after block. -/
def blockFrame (f : Fin 7 → Fin 3 → ConfigurationVector 3 3 3) :
    Fin (3 + (3 + (3 + (3 + (3 + (3 + 3)))))) → ConfigurationVector 3 3 3 :=
  Fin.append (f 0) (Fin.append (f 1) (Fin.append (f 2) (Fin.append (f 3) (Fin.append (f 4)
    (Fin.append (f 5) (f 6))))))

theorem wedgeValue_blockFrame (f : Fin 7 → Fin 3 → ConfigurationVector 3 3 3)
    (π : Fin 7 → ConfigurationVector 3 3 3 →L[ℝ] (Fin 3 → ℝ))
    (h : ∀ s t, s < t → ∀ i, π s (f t i) = 0) :
    wedgeValue ((List.finRange 7).map fun t =>
      (⟨3, coordinateDet (π t)⟩ : HomForm (ConfigurationVector 3 3 3))) (blockFrame f) =
        ∏ t, (Matrix.of fun i => π t (f t i)).det := by
  let q : Fin 7 → HomForm (ConfigurationVector 3 3 3) := fun t => ⟨3, coordinateDet (π t)⟩
  have h5 := wedgeValue_coordinateDet_append (π 5) (l := [q 6]) (d := 3) rfl (f 5) (f 6)
    (h 5 6 (by decide))
  have h4 := wedgeValue_coordinateDet_append (π 4) (l := [q 5, q 6]) (d := 3 + 3) rfl (f 4)
    (Fin.append (f 5) (f 6)) (apply_append_eq_zero (h 4 5 (by decide)) (h 4 6 (by decide)))
  have h3 := wedgeValue_coordinateDet_append (π 3) (l := [q 4, q 5, q 6]) (d := 3 + (3 + 3)) rfl
    (f 3) (Fin.append (f 4) (Fin.append (f 5) (f 6))) (apply_append_eq_zero (h 3 4 (by decide))
      (apply_append_eq_zero (h 3 5 (by decide)) (h 3 6 (by decide))))
  have h2 := wedgeValue_coordinateDet_append (π 2) (l := [q 3, q 4, q 5, q 6])
    (d := 3 + (3 + (3 + 3))) rfl (f 2)
    (Fin.append (f 3) (Fin.append (f 4) (Fin.append (f 5) (f 6))))
    (apply_append_eq_zero (h 2 3 (by decide)) (apply_append_eq_zero (h 2 4 (by decide))
      (apply_append_eq_zero (h 2 5 (by decide)) (h 2 6 (by decide)))))
  have h1 := wedgeValue_coordinateDet_append (π 1) (l := [q 2, q 3, q 4, q 5, q 6])
    (d := 3 + (3 + (3 + (3 + 3)))) rfl (f 1)
    (Fin.append (f 2) (Fin.append (f 3) (Fin.append (f 4) (Fin.append (f 5) (f 6)))))
    (apply_append_eq_zero (h 1 2 (by decide)) (apply_append_eq_zero (h 1 3 (by decide))
      (apply_append_eq_zero (h 1 4 (by decide)) (apply_append_eq_zero (h 1 5 (by decide))
        (h 1 6 (by decide))))))
  have h0 := wedgeValue_coordinateDet_append (π 0) (l := [q 1, q 2, q 3, q 4, q 5, q 6])
    (d := 3 + (3 + (3 + (3 + (3 + 3))))) rfl (f 0)
    (Fin.append (f 1) (Fin.append (f 2) (Fin.append (f 3) (Fin.append (f 4)
      (Fin.append (f 5) (f 6))))))
    (apply_append_eq_zero (h 0 1 (by decide)) (apply_append_eq_zero (h 0 2 (by decide))
      (apply_append_eq_zero (h 0 3 (by decide)) (apply_append_eq_zero (h 0 4 (by decide))
        (apply_append_eq_zero (h 0 5 (by decide)) (h 0 6 (by decide)))))))
  refine h0.trans ?_
  rw [h1, h2, h3, h4, h5, wedgeValue_coordinateDet_singleton]
  simp only [Fin.prod_univ_succ]
  simp

/-! ### Comparison with the standard basis -/

/-- The frame, point after point. -/
def pointFrame : Fin (4 + (4 + (4 + (3 + (3 + 3))))) → ConfigurationVector 3 3 3 :=
  Fin.append (fun i => lowVector ρ A B (unit i)) (Fin.append (fun i => middleVector ρ B (unit i))
    (Fin.append (fun i => highVector ρ (unit i)) (Fin.append (fun i => boundaryVector 0 (unit i))
      (Fin.append (fun i => boundaryVector 1 (unit i)) fun i => boundaryVector 2 (unit i)))))

/-- The place in one order of the vectors of the other. -/
def framePlace : Fin 21 → Fin 21 :=
  ![18, 19, 20, 12, 13, 14, 15, 16, 17, 4, 6, 7, 10, 9, 11, 1, 8, 5, 0, 2, 3]

theorem bijective_framePlace : Function.Bijective framePlace := by
  decide +kernel

theorem blockFrame_frameBlock (i : Fin 21) :
    blockFrame (frameBlock ρ A B) i = pointFrame ρ A B (framePlace i) := by
  fin_cases i <;> rfl

/-- The coordinates of a bulk point. -/
def bulkCoordinates (v : Fin 3) : ConfigurationVector 3 3 3 →L[ℝ] (Fin (3 + 1) → ℝ) :=
  (EuclideanSpace.equiv (Fin (3 + 1)) ℝ).toContinuousLinearMap.comp
    ((ContinuousLinearMap.proj v).comp (ContinuousLinearMap.fst ℝ _ _))

/-- The coordinates of a boundary point. -/
def boundaryCoordinates (b : Fin 3) : ConfigurationVector 3 3 3 →L[ℝ] (Fin 3 → ℝ) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap.comp
    ((ContinuousLinearMap.proj b).comp (ContinuousLinearMap.snd ℝ _ _))

/-- The volume forms of the bulk points in the order of `L`, then those of the boundary points. -/
def pointVolumes (L : List (Fin 3)) : List (HomForm (ConfigurationVector 3 3 3)) :=
  L.map (fun v => ⟨3 + 1, coordinateDet (bulkCoordinates v)⟩) ++
    (List.finRange 3).map fun b => ⟨3, coordinateDet (boundaryCoordinates b)⟩

/-- The order of the bulk points does not matter. -/
theorem wedgeValue_pointVolumes_perm {L L' : List (Fin 3)} (h : L.Perm L') {N : ℕ}
    (w : Fin N → ConfigurationVector 3 3 3) :
    wedgeValue (pointVolumes L) w = wedgeValue (pointVolumes L') w :=
  wedgeValue_append_perm_of_even (h.map _) (fun a ha => by
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
    exact ⟨2, rfl⟩) _ w

theorem det_coordinates {m : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (π : V →L[ℝ] (Fin m → ℝ)) (v : EuclideanSpace ℝ (Fin m) → V)
    (h : ∀ e j, π (v e) j = e j) : (Matrix.of fun i => π (v (unit i))).det = 1 := by
  rw [← Matrix.det_one (n := Fin m) (R := ℝ)]
  refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
  rw [Matrix.of_apply, h, Matrix.one_apply]
  simp [eq_comm]

theorem wedgeValue_pointFrame :
    wedgeValue (pointVolumes [ρ 0, ρ 1, ρ 2]) (pointFrame ρ A B) = 1 := by
  let q : Fin 3 → HomForm (ConfigurationVector 3 3 3) :=
    fun v => ⟨3 + 1, coordinateDet (bulkCoordinates v)⟩
  let r : Fin 3 → HomForm (ConfigurationVector 3 3 3) :=
    fun b => ⟨3, coordinateDet (boundaryCoordinates b)⟩
  have hb : ∀ v b e, bulkCoordinates v (boundaryVector b e) = 0 := fun v b e => rfl
  have hbb : ∀ b b' e, b ≠ b' → boundaryCoordinates b (boundaryVector b' e) = 0 :=
    fun b b' e h => by
      show (EuclideanSpace.equiv (Fin 3) ℝ)
        ((Pi.single b' e : Fin 3 → EuclideanSpace ℝ (Fin 3)) b) = 0
      rw [Pi.single_eq_of_ne h, map_zero]
  have h5 := wedgeValue_coordinateDet_singleton (boundaryCoordinates 2)
    fun i => boundaryVector 2 (unit i)
  have h4 := wedgeValue_coordinateDet_append (boundaryCoordinates 1) (l := [r 2]) (d := 3) rfl
    (fun i => boundaryVector 1 (unit i)) (fun i => boundaryVector 2 (unit i))
    fun i => hbb 1 2 _ (by decide)
  have h3 := wedgeValue_coordinateDet_append (boundaryCoordinates 0) (l := [r 1, r 2])
    (d := 3 + 3) rfl (fun i => boundaryVector 0 (unit i))
    (Fin.append (fun i => boundaryVector 1 (unit i)) fun i => boundaryVector 2 (unit i))
    (apply_append_eq_zero (fun i => hbb 0 1 _ (by decide)) fun i => hbb 0 2 _ (by decide))
  have h2 := wedgeValue_coordinateDet_append (bulkCoordinates (ρ 2)) (l := [r 0, r 1, r 2])
    (d := 3 + (3 + 3)) rfl (fun i => highVector ρ (unit i))
    (Fin.append (fun i => boundaryVector 0 (unit i))
      (Fin.append (fun i => boundaryVector 1 (unit i)) fun i => boundaryVector 2 (unit i)))
    (apply_append_eq_zero (fun i => hb _ _ _)
      (apply_append_eq_zero (fun i => hb _ _ _) fun i => hb _ _ _))
  have h1 := wedgeValue_coordinateDet_append (bulkCoordinates (ρ 1)) (l := [q (ρ 2), r 0, r 1, r 2])
    (d := 4 + (3 + (3 + 3))) rfl (fun i => middleVector ρ B (unit i))
    (Fin.append (fun i => highVector ρ (unit i)) (Fin.append (fun i => boundaryVector 0 (unit i))
      (Fin.append (fun i => boundaryVector 1 (unit i)) fun i => boundaryVector 2 (unit i))))
    (apply_append_eq_zero (fun i => by simp [bulkCoordinates, highVector])
      (apply_append_eq_zero (fun i => hb _ _ _)
        (apply_append_eq_zero (fun i => hb _ _ _) fun i => hb _ _ _)))
  have h0 := wedgeValue_coordinateDet_append (bulkCoordinates (ρ 0))
    (l := [q (ρ 1), q (ρ 2), r 0, r 1, r 2])
    (d := 4 + (4 + (3 + (3 + 3)))) rfl (fun i => lowVector ρ A B (unit i))
    (Fin.append (fun i => middleVector ρ B (unit i)) (Fin.append (fun i => highVector ρ (unit i))
      (Fin.append (fun i => boundaryVector 0 (unit i))
        (Fin.append (fun i => boundaryVector 1 (unit i)) fun i => boundaryVector 2 (unit i)))))
    (apply_append_eq_zero (fun i => by simp [bulkCoordinates, middleVector])
      (apply_append_eq_zero (fun i => by simp [bulkCoordinates, highVector])
        (apply_append_eq_zero (fun i => hb _ _ _)
          (apply_append_eq_zero (fun i => hb _ _ _) fun i => hb _ _ _))))
  refine h0.trans ?_
  rw [h1, h2, h3, h4, h5]
  rw [det_coordinates (bulkCoordinates (ρ 0)) (lowVector ρ A B) fun e j => by
    simp [bulkCoordinates, lowVector]]
  rw [det_coordinates (bulkCoordinates (ρ 1)) (middleVector ρ B) fun e j => by
    simp [bulkCoordinates, middleVector]]
  rw [det_coordinates (bulkCoordinates (ρ 2)) (highVector ρ) fun e j => by
    simp [bulkCoordinates, highVector]]
  have hv : ∀ b : Fin 3, (Matrix.of fun i => boundaryCoordinates b (boundaryVector b (unit i))).det
      = 1 := fun b => det_coordinates (boundaryCoordinates b) (boundaryVector b) fun e j => by
    simp [boundaryCoordinates, boundaryVector]
  rw [hv, hv, hv]
  norm_num

/-- **The frame and the standard basis** differ by one factor for all forms of top degree,
whatever the order of the points and the way in which they are carried along. -/
theorem exists_wedgeValue_eq_frame : ∃ κ : ℝ, κ ≠ 0 ∧ ∀ (ρ : Equiv.Perm (Fin 3))
    (A B : EuclideanSpace ℝ (Fin (3 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (3 + 1)))
    (l : List (HomForm (ConfigurationVector 3 3 3))),
      wedgeValue l (configurationBasis 3 3 3) =
        κ * wedgeValue l (blockFrame (frameBlock ρ A B)) := by
  let σ : Equiv.Perm (Fin 21) := Equiv.ofBijective framePlace bijective_framePlace
  let c : ℝ := wedgeValue (pointVolumes [0, 1, 2]) (configurationBasis 3 3 3)
  have hperm : ∀ ρ : Equiv.Perm (Fin 3), [ρ 0, ρ 1, ρ 2].Perm [0, 1, 2] := by decide +kernel
  have hc : ∀ (ρ : Equiv.Perm (Fin 3))
      (A B : EuclideanSpace ℝ (Fin (3 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (3 + 1)))
      (l : List (HomForm (ConfigurationVector 3 3 3))),
      wedgeValue l (configurationBasis 3 3 3) = wedgeValue l (pointFrame ρ A B) * c :=
    fun ρ A B l => by
      have h := wedgeValue_mul_comm (configurationBasis 3 3 3) l (pointVolumes [ρ 0, ρ 1, ρ 2])
        (pointFrame ρ A B)
      rw [wedgeValue_pointFrame, mul_one, wedgeValue_pointVolumes_perm (hperm ρ)] at h
      exact h
  have hσ : ∀ (ρ : Equiv.Perm (Fin 3))
      (A B : EuclideanSpace ℝ (Fin (3 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (3 + 1)))
      (l : List (HomForm (ConfigurationVector 3 3 3))),
      wedgeValue l (blockFrame (frameBlock ρ A B)) =
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * wedgeValue l (pointFrame ρ A B) := fun ρ A B l => by
    obtain ⟨Ω, hΩ⟩ := exists_alternatingMap_eq_wedgeValue l 21
    have h := Ω.map_perm (pointFrame ρ A B) σ
    rw [hΩ] at h
    refine (congrArg (wedgeValue l) (funext fun i => blockFrame_frameBlock ρ A B i)).trans
      (h.trans ?_)
    rw [Units.smul_def, zsmul_eq_mul]
    exact congrArg _ (hΩ _)
  have hsq : ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  refine ⟨c * ((Equiv.Perm.sign σ : ℤ) : ℝ), mul_ne_zero (fun h0 => ?_) (fun h0 => ?_),
    fun ρ A B l => ?_⟩
  · refine wedgeValue_basis_ne_zero (configurationBasis 3 3 3) (l := pointVolumes [0, 1, 2])
      (F := pointFrame 1 0 0) ?_ h0
    exact (wedgeValue_pointFrame 1 0 0).trans_ne one_ne_zero
  · rw [h0, mul_zero] at hsq
    exact zero_ne_one hsq
  · rw [hσ, hc ρ A B]
    linear_combination (-(wedgeValue l (pointFrame ρ A B)) * c) * hsq

end FurtherProofs.SeamWheel

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
