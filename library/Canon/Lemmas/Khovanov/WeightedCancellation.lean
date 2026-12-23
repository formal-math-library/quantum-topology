/-
Matchings of weighted cubes give equivalences of their annular homologies with operators.
-/
import Canon.Lemmas.Homology.GradedMatching
import Canon.Lemmas.Khovanov.CircleWeightRelations
import Canon.Lemmas.Khovanov.LeeCube
import Canon.Lemmas.Khovanov.WeightedMatch
import Canon.Lemmas.Khovanov.WeightedMoves

/-!
# Cancellation in weighted cubes of resolutions

The chains of a weighted cube with Khovanov's differential are filtered by the annular degree;
the part of the differential that keeps it gives the annular homology, on which act the weighted
relabellings and the part that lowers the annular degree by two.  This file shows that two cubes
whose generators are matched in pairs by units, respecting the weights, and whose remaining
generators correspond with the same weights and, up to signs, the same reduced matrices, have
equivalent annular homologies, compatibly with the three gradings and the three operators.

## Main definitions and results

* `KhovanovB.WeightedCube.annularPart`, `KhovanovB.WeightedCube.weightOps`,
  `KhovanovB.WeightedCube.triDeg`: the differential, the operators and the gradings.
* `KhovanovB.WeightedCube.homologyEquivOver_cancel`: cancellation in one cube.
* `KhovanovB.WeightedCube.homologyEquivOver_of_matchings`: two cubes.
-/

namespace KhovanovB

namespace WeightedCube

open CircleWeight CubeCommutes CubeDegree HomogeneousPart Cancellation
open ReidemeisterII (Gen)

section Parts

variable {G Γ R : Type*} [Fintype G] [AddCommGroup Γ] [DecidableEq Γ] [CommRing R]

/-- The two parts of a square zero matrix with entries of degree `0` and `a` anticommute. -/
theorem part_anticomm {deg : G → Γ} {a : Γ} (ha : a ≠ 0) {B : Matrix G G R} (hsq : B * B = 0)
    (hs : ∀ x y, B x y ≠ 0 → deg y = deg x ∨ deg y = deg x + a) :
    part deg 0 B * part deg a B + part deg a B * part deg 0 B = 0 := by
  classical
  have e0 := mul_part_of_homogeneous (homogeneous_part deg 0 B) a B
  have e1 := mul_part_of_homogeneous (homogeneous_part deg a B) 0 B
  rw [zero_add] at e0
  rw [add_zero] at e1
  have hsum := eq_sum_part (deg := deg) {0, a} (M := B) fun x y h => by
    rcases hs x y h with h' | h' <;> simp [h']
  rw [Finset.sum_pair (Ne.symm ha)] at hsum
  rw [← e0, ← e1, ← part_add, ← Matrix.add_mul, ← hsum, hsq, part_zero]

omit [AddCommGroup Γ] [DecidableEq Γ] in
/-- A matrix that commutes with a differential up to a unit factor respects its homology. -/
theorem respectsHomology_vecMulLinear {d T : Matrix G G R} (c : R) (hc : IsUnit c)
    (h : d * T = c • (T * d)) : RespectsHomology d.vecMulLinear T.vecMulLinear :=
  respectsHomology_of_comm c (fun x => by
    show Matrix.vecMul (Matrix.vecMul x d) T = c • Matrix.vecMul (Matrix.vecMul x T) d
    rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, h, Matrix.vecMul_smul]) hc

end Parts

section Cube

variable {n : ℕ} {X : Type*} [Fintype X] {Circ : (Fin n → Bool) → Type*}
  [∀ s, DecidableEq (Circ s)] [∀ s, Fintype (Circ s)]

/-- The part of Khovanov's differential of annular degree `r`, with coefficients in `R`: Lee's
matrix `L` in degree `(0, r)`. -/
def annularPart (R : Type*) [CommRing R] (circ : ∀ s, X → Circ s) (w : X → ℤ)
    (L : Matrix (Gen Circ) (Gen Circ) ℤ) (r : ℤ) : Matrix (Gen Circ) (Gen Circ) R :=
  (part (biDeg circ w) (0, r) L).map fun z : ℤ => (z : R)

/-- The three operators on the annular chains: the two weighted relabellings and the part of
Khovanov's differential that lowers the annular degree by two. -/
def weightOps (R : Type*) [CommRing R] (circ : ∀ s, X → Circ s) (w : X → ℤ)
    (L : Matrix (Gen Circ) (Gen Circ) ℤ) : Fin 3 → Matrix (Gen Circ) (Gen Circ) R :=
  ![(weightLower circ w).map fun z : ℤ => (z : R), (weightRaise circ w).map fun z : ℤ => (z : R),
    annularPart R circ w L (-2)]

/-- The three gradings, the first two shifted by `a` and by `b`. -/
def triDeg (circ : ∀ s, X → Circ s) (w : X → ℤ) (a b : ℤ) (x : Gen Circ) : ℤ × ℤ × ℤ :=
  (height x + a, qDegree x + b, annularDeg circ w x)

variable {circ : ∀ s, X → Circ s} {w : X → ℤ}

/-- The weighted relabelling `f` is the relabelling operator of the weights of circles. -/
theorem weightLower_eq_lowerEntry (x y : Gen Circ) :
    weightLower circ w x y = lowerEntry (fun s => circleWeight (circ s) w) x y := by
  classical
  unfold weightLower lowerEntry
  refine Finset.sum_congr rfl fun C _ => ?_
  unfold setLabel
  convert rfl

/-- The weighted relabelling `e` is the transpose of `f`. -/
theorem weightRaise_eq (x y : Σ s : Fin n → Bool, Circ s → Bool) :
    weightRaise circ w x y = weightLower circ w y x := by
  obtain ⟨s, lx⟩ := x
  obtain ⟨t, ly⟩ := y
  by_cases h : t = s
  · subst h
    refine Finset.sum_congr rfl fun C _ => if_congr ?_ rfl rfl
    simp only [setLabel, Sigma.mk.injEq, heq_eq_eq, true_and]
    constructor
    · rintro ⟨hC, hy⟩
      refine ⟨by rw [hy]; exact Function.update_self C false lx, ?_⟩
      rw [hy, Function.update_idem, ← hC]
      exact (Function.update_eq_self C lx).symm
    · rintro ⟨hC, hy⟩
      refine ⟨by rw [hy]; exact Function.update_self C true ly, ?_⟩
      rw [hy, Function.update_idem, ← hC]
      exact (Function.update_eq_self C ly).symm
  · simp only [weightRaise, weightLower, Matrix.of_apply]
    rw [Finset.sum_eq_zero fun C _ => if_neg fun hC => h (congrArg Sigma.fst hC.2),
      Finset.sum_eq_zero fun C _ => if_neg fun hC => h (congrArg Sigma.fst hC.2).symm]



variable {p q : Fin n → X} {L : Matrix (Gen Circ) (Gen Circ) ℤ}

/-- Khovanov's incidence numbers are the part of Lee's matrix that keeps the degree. -/
theorem khovanov_eq (h : IsLeeCube circ w p q LeeCube.leeMul LeeCube.leeComul L)
    (x y : Gen Circ) :
    cubeIncidence circ p q mulCoeff comulCoeff x y = part qDegree 0 L x y := by
  rw [cubeIncidence_mulCoeff_eq p q h.surj h.mergeOrSplit (m := LeeCube.leeMul)
    (Δ := LeeCube.leeComul) (fun _ _ _ => rfl) (fun _ _ _ => rfl), part_apply, add_zero,
    h.incidence]

/-- An entry of Khovanov's matrix keeps the degree, raises the height by one, and keeps the
annular degree or lowers it by two. -/
theorem degree_of_khovanov_ne_zero
    (h : IsLeeCube circ w p q LeeCube.leeMul LeeCube.leeComul L) {x y : Gen Circ}
    (hne : cubeIncidence circ p q mulCoeff comulCoeff x y ≠ 0) :
    height y = height x + 1 ∧ qDegree y = qDegree x ∧
      (annularDeg circ w y = annularDeg circ w x ∨
        annularDeg circ w y = annularDeg circ w x + -2) := by
  obtain ⟨c, hc, hy, -, -⟩ := exists_of_cubeIncidence_ne_zero circ p q _ _ hne
  rw [khovanov_eq h, part_apply, add_zero] at hne
  by_cases hq : qDegree y = qDegree x
  · rw [if_pos hq] at hne
    have hd := h.degree_mem x y hne
    simp only [biDeg, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Prod.fst_sub,
      Prod.snd_sub] at hd
    exact ⟨height_of_update hc hy, hq, by omega⟩
  · exact absurd (if_neg hq) hne

variable (R : Type*) [CommRing R]

/-- The annular parts are the parts of Khovanov's matrix. -/
theorem part_khovanov_eq (h : IsLeeCube circ w p q LeeCube.leeMul LeeCube.leeComul L) (r : ℤ) :
    part (annularDeg circ w) r (Matrix.of fun x y =>
      (cubeIncidence circ p q mulCoeff comulCoeff x y : R)) = annularPart R circ w L r := by
  ext x y
  simp only [annularPart, Matrix.map_apply, part_apply, Matrix.of_apply, khovanov_eq h, biDeg,
    Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero]
  split_ifs <;> simp_all

/-- Khovanov's matrix squares to zero. -/
theorem khovanov_sq (h : IsLeeCube circ w p q LeeCube.leeMul LeeCube.leeComul L) :
    (Matrix.of fun x y : Gen Circ => (cubeIncidence circ p q mulCoeff comulCoeff x y : R)) *
      (Matrix.of fun x y : Gen Circ => (cubeIncidence circ p q mulCoeff comulCoeff x y : R)) =
      0 := by
  have e : (Matrix.of fun x y : Gen Circ => cubeIncidence circ p q mulCoeff comulCoeff x y) =
      part (biDeg circ w) (0, 0) L + part (biDeg circ w) (0, -2) L := by
    ext x y
    rw [Matrix.of_apply, khovanov_eq h, Matrix.add_apply, part_apply, part_apply, part_apply]
    simp only [biDeg, Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero]
    by_cases hq : qDegree y = qDegree x
    · by_cases hL : L x y = 0
      · simp [hL]
      · have hd := h.degree_mem x y hL
        simp only [biDeg, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Prod.fst_sub,
          Prod.snd_sub] at hd
        simp only [hq, true_and, if_true]
        split_ifs <;> omega
    · simp [hq]
  have e2 : (Matrix.of fun x y : Gen Circ => cubeIncidence circ p q mulCoeff comulCoeff x y) *
      (Matrix.of fun x y : Gen Circ => cubeIncidence circ p q mulCoeff comulCoeff x y) = 0 := by
    rw [e, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h.part_sq, h.down_sq, zero_add,
      add_zero, h.part_down]
  ext x y
  have e3 := congrArg (fun z : ℤ => (z : R)) (congrFun (congrFun e2 x) y)
  simpa [Matrix.mul_apply] using e3

/-- The operators respect the annular homology. -/
theorem respectsHomology_weightOps
    (h : IsLeeCube circ w p q LeeCube.leeMul LeeCube.leeComul L) (j : Fin 3) :
    RespectsHomology (annularPart R circ w L 0).vecMulLinear
      (weightOps R circ w L j).vecMulLinear := by
  have key : ∀ (M : Matrix (Gen Circ) (Gen Circ) ℤ) (c : ℤ),
      part (biDeg circ w) (0, 0) L * M = c • (M * part (biDeg circ w) (0, 0) L) →
      annularPart R circ w L 0 * M.map (fun z : ℤ => (z : R)) =
        (c : R) • (M.map (fun z : ℤ => (z : R)) * annularPart R circ w L 0) := by
    intro M c hM
    ext x y
    have e1 := congrArg (fun z : ℤ => (z : R)) (congrFun (congrFun hM x) y)
    simpa [annularPart, Matrix.mul_apply] using e1
  fin_cases j
  · exact respectsHomology_vecMulLinear ((1 : ℤ) : R) (by simp)
      (key _ 1 (by rw [one_smul, h.lower_comm_part]))
  · exact respectsHomology_vecMulLinear ((1 : ℤ) : R) (by simp)
      (key _ 1 (by rw [one_smul, h.raise_comm_part]))
  · exact respectsHomology_vecMulLinear ((-1 : ℤ) : R) (by simp)
      (key _ (-1) (by rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left h.part_down))

variable {R} {K W : Type*} [Fintype K] [DecidableEq K] [Fintype W] [DecidableEq W]

/-- **Cancellation in one weighted cube.**  A matching by units that respects the weights leaves
on the remaining generators the reduced matrix, when its entries keep the annular degree or lower
it by two, and carries the annular homology, with its three gradings and three operators, to that
of the part of this matrix that keeps the annular degree. -/
theorem homologyEquivOver_cancel (h : IsLeeCube circ w p q LeeCube.leeMul LeeCube.leeComul L)
    (e : K ⊕ K ⊕ W ≃ Gen Circ) (u : K → ℤ) (hu : ∀ k, u k * u k = 1)
    (hmatch : ∀ k k', cubeIncidence circ p q mulCoeff comulCoeff (e (Sum.inl k))
      (e (Sum.inr (Sum.inl k'))) = if k = k' then u k else 0)
    (hR : Respects (fun s => circleWeight (circ s) w) e) (B : Matrix W W ℤ)
    (hB : ∀ x y, B x y = cubeIncidence circ p q mulCoeff comulCoeff (e (Sum.inr (Sum.inr x)))
        (e (Sum.inr (Sum.inr y))) -
      ∑ k, cubeIncidence circ p q mulCoeff comulCoeff (e (Sum.inr (Sum.inr x)))
        (e (Sum.inr (Sum.inl k))) * u k *
        cubeIncidence circ p q mulCoeff comulCoeff (e (Sum.inl k)) (e (Sum.inr (Sum.inr y))))
    (hBs : ∀ x y, B x y ≠ 0 →
      annularDeg circ w (e (Sum.inr (Sum.inr y))) = annularDeg circ w (e (Sum.inr (Sum.inr x))) ∨
        annularDeg circ w (e (Sum.inr (Sum.inr y))) =
          annularDeg circ w (e (Sum.inr (Sum.inr x))) + -2)
    (a b : ℤ) :
    HomologyEquivOver (annularPart R circ w L 0).vecMulLinear (triDeg circ w a b)
      (fun j => (weightOps R circ w L j).vecMulLinear)
      ((part (fun x => annularDeg circ w (e (Sum.inr (Sum.inr x)))) 0
        (B.map fun z : ℤ => (z : R))).vecMulLinear)
      (fun x => triDeg circ w a b (e (Sum.inr (Sum.inr x))))
      (fun j => (![((weightLower circ w).submatrix (fun x => e (Sum.inr (Sum.inr x)))
            fun x => e (Sum.inr (Sum.inr x))).map fun z : ℤ => (z : R),
          ((weightRaise circ w).submatrix (fun x => e (Sum.inr (Sum.inr x)))
            fun x => e (Sum.inr (Sum.inr x))).map fun z : ℤ => (z : R),
          part (fun x => annularDeg circ w (e (Sum.inr (Sum.inr x)))) (-2)
            (B.map fun z : ℤ => (z : R))] j).vecMulLinear) ∧
      ∀ j, RespectsHomology
        ((part (fun x => annularDeg circ w (e (Sum.inr (Sum.inr x)))) 0
          (B.map fun z : ℤ => (z : R))).vecMulLinear)
        (![((weightLower circ w).submatrix (fun x => e (Sum.inr (Sum.inr x)))
              fun x => e (Sum.inr (Sum.inr x))).map fun z : ℤ => (z : R),
            ((weightRaise circ w).submatrix (fun x => e (Sum.inr (Sum.inr x)))
              fun x => e (Sum.inr (Sum.inr x))).map fun z : ℤ => (z : R),
            part (fun x => annularDeg circ w (e (Sum.inr (Sum.inr x)))) (-2)
              (B.map fun z : ℤ => (z : R))] j).vecMulLinear := by
  let εR : K → Rˣ := fun k => Units.mkOfMulEqOne (u k : R) (u k : R) (by exact_mod_cast congrArg (fun z : ℤ => (z : R)) (hu k))
  have hne : ∀ z : ℤ, (z : R) ≠ 0 → z ≠ 0 := fun z hz h0 => hz (by rw [h0, Int.cast_zero])
  have hu0 : ∀ k, u k ≠ 0 := fun k hk => by simpa [hk] using hu k
  have hd := fun k => degree_of_khovanov_ne_zero h
    (x := e (Sum.inl k)) (y := e (Sum.inr (Sum.inl k))) (by rw [hmatch, if_pos rfl]; exact hu0 k)
  have hpair : ∀ k, annularDeg circ w (e (Sum.inr (Sum.inl k))) =
      annularDeg circ w (e (Sum.inl k)) := fun k =>
    (hR.sum_pair (fun e b => |e| * labelSign b) (fun b => by simp) k).symm
  have hM : IsGradedMatching
      (Matrix.of fun x y : Gen Circ => (cubeIncidence circ p q mulCoeff comulCoeff x y : R)) e εR
      (B.map fun z : ℤ => (z : R)) (annularDeg circ w)
      (fun x => annularDeg circ w (e (Sum.inr (Sum.inr x)))) (-2) :=
    { ne := by decide
      two_ne := by decide
      sq := khovanov_sq R h
      matched := fun k k' => by
        rw [Matrix.of_apply, hmatch]
        split_ifs <;> simp [εR]
      reduced := fun x y => by
        simp only [Matrix.map_apply, Matrix.of_apply, hB, εR]
        push_cast
        rfl
      support := fun x y hxy => (degree_of_khovanov_ne_zero h (hne _ hxy)).2.2
      support_red := fun x y hxy => hBs x y (hne _ hxy)
      deg_pair := hpair
      deg_rest := fun _ => rfl }
  let AR := Matrix.of fun x y : Gen Circ => (cubeIncidence circ p q mulCoeff comulCoeff x y : R)
  let degW := fun x => annularDeg circ w (e (Sum.inr (Sum.inr x)))
  let BR := B.map fun z : ℤ => (z : R)
  have hF : ∀ (M : Matrix (Gen Circ) (Gen Circ) ℤ),
      M * part (biDeg circ w) (0, 0) L = part (biDeg circ w) (0, 0) L * M →
      (∀ k k', M (e (Sum.inl k)) (e (Sum.inl k')) =
        M (e (Sum.inr (Sum.inl k))) (e (Sum.inr (Sum.inl k')))) →
      (∀ k t, M (e (Sum.inl k)) (e (Sum.inr t)) = 0 ∧ M (e (Sum.inr t)) (e (Sum.inl k)) = 0) →
      (∀ k x, M (e (Sum.inr (Sum.inl k))) (e (Sum.inr (Sum.inr x))) = 0 ∧
        M (e (Sum.inr (Sum.inr x))) (e (Sum.inr (Sum.inl k))) = 0) →
      (M.map fun z : ℤ => (z : R)) * projMatrix (part (annularDeg circ w) 0 AR) e εR =
          projMatrix (part (annularDeg circ w) 0 AR) e εR *
            ((M.submatrix (fun x => e (Sum.inr (Sum.inr x)))
              fun x => e (Sum.inr (Sum.inr x))).map fun z : ℤ => (z : R)) ∧
        part degW 0 BR * ((M.submatrix (fun x => e (Sum.inr (Sum.inr x)))
              fun x => e (Sum.inr (Sum.inr x))).map fun z : ℤ => (z : R)) =
          ((M.submatrix (fun x => e (Sum.inr (Sum.inr x)))
              fun x => e (Sum.inr (Sum.inr x))).map fun z : ℤ => (z : R)) * part degW 0 BR := by
    intro M hcomm hdiag h0 h1
    have hc : (M.map fun z : ℤ => (z : R)) * part (annularDeg circ w) 0 AR =
        part (annularDeg circ w) 0 AR * M.map fun z : ℤ => (z : R) := by
      rw [part_khovanov_eq R h, annularPart]
      ext x y
      have e1 := congrArg (fun z : ℤ => (z : R)) (congrFun (congrFun hcomm x) y)
      simpa [Matrix.mul_apply] using e1
    have hP := hM.proj_comm_of_blockDiag (M.map fun z : ℤ => (z : R))
      ((M.submatrix (fun x => e (Sum.inr (Sum.inr x)))
        fun x => e (Sum.inr (Sum.inr x))).map fun z : ℤ => (z : R))
      ((M.submatrix (fun k => e (Sum.inl k)) fun k => e (Sum.inl k)).map fun z : ℤ => (z : R))
      (by ext (k | k | x) (k' | k' | x') <;>
        simp [hdiag, (h0 _ _).1, (h0 _ _).2, (h1 _ _).1, (h1 _ _).2]) hc
    refine ⟨hP, ?_⟩
    -- the projection is the identity on the remaining generators
    have hinj : ∀ N N' : Matrix W W R, projMatrix (part (annularDeg circ w) 0 AR) e εR * N =
        projMatrix (part (annularDeg circ w) 0 AR) e εR * N' → N = N' := by
      intro N N' hN
      ext x y
      simpa [Matrix.mul_apply, projMatrix_inr_inr] using
        congrFun (congrFun hN (e (Sum.inr (Sum.inr x)))) y
    refine hinj _ _ ?_
    rw [← Matrix.mul_assoc, ← hM.parts.2.2.1, Matrix.mul_assoc, ← hP, ← Matrix.mul_assoc, ← hc,
      Matrix.mul_assoc, hM.parts.2.2.1, ← Matrix.mul_assoc, hP, Matrix.mul_assoc]
  have hlower := hF _ h.lower_comm_part (fun k k' => by
      rw [weightLower_eq_lowerEntry, weightLower_eq_lowerEntry]
      exact hR.lower_pair k k') (fun k t => by
      rw [weightLower_eq_lowerEntry, weightLower_eq_lowerEntry]
      cases t with
      | inl k' => exact ⟨hR.inl_mid k k', hR.mid_inl k' k⟩
      | inr x => exact ⟨hR.inl_rest k x, hR.rest_inl x k⟩) fun k x => by
      rw [weightLower_eq_lowerEntry, weightLower_eq_lowerEntry]
      exact ⟨hR.mid_rest k x, hR.rest_mid x k⟩
  have hraise := hF _ h.raise_comm_part (fun k k' => by
      rw [weightRaise_eq, weightRaise_eq, weightLower_eq_lowerEntry, weightLower_eq_lowerEntry]
      exact hR.lower_pair k' k) (fun k t => by
      rw [weightRaise_eq, weightRaise_eq, weightLower_eq_lowerEntry, weightLower_eq_lowerEntry]
      cases t with
      | inl k' => exact ⟨hR.mid_inl k' k, hR.inl_mid k k'⟩
      | inr x => exact ⟨hR.rest_inl x k, hR.inl_rest k x⟩) fun k x => by
      rw [weightRaise_eq, weightRaise_eq, weightLower_eq_lowerEntry, weightLower_eq_lowerEntry]
      exact ⟨hR.rest_mid x k, hR.mid_rest k x⟩
  refine ⟨?_, fun j => ?_⟩
  swap
  · fin_cases j
    · exact respectsHomology_vecMulLinear 1 isUnit_one (by rw [one_smul]; exact hlower.2)
    · exact respectsHomology_vecMulLinear 1 isUnit_one (by rw [one_smul]; exact hraise.2)
    · exact respectsHomology_vecMulLinear (-1) isUnit_one.neg (by
        rw [neg_one_smul]
        exact eq_neg_of_add_eq_zero_left (part_anticomm hM.ne hM.sq_red hM.support_red))
  have key := hM.homologyEquivOver (triDeg circ w a b)
    (fun x => triDeg circ w a b (e (Sum.inr (Sum.inr x)))) (fun t => (t.1 + 1, t.2))
    (fun s t hst => by simpa [Prod.ext_iff] using hst) (fun x y hxy => ?_) (fun k => ?_)
    (fun _ => rfl) (weightOps R circ w L)
    ![((weightLower circ w).submatrix (fun x => e (Sum.inr (Sum.inr x)))
        fun x => e (Sum.inr (Sum.inr x))).map fun z : ℤ => (z : R),
      ((weightRaise circ w).submatrix (fun x => e (Sum.inr (Sum.inr x)))
        fun x => e (Sum.inr (Sum.inr x))).map fun z : ℤ => (z : R),
      part (fun x => annularDeg circ w (e (Sum.inr (Sum.inr x)))) (-2)
        (B.map fun z : ℤ => (z : R))] ?_
  · rw [part_khovanov_eq R h] at key
    exact key
  · rw [part_apply, add_zero] at hxy
    by_cases hk : annularDeg circ w y = annularDeg circ w x
    · rw [if_pos hk] at hxy
      obtain ⟨h1, h2, -⟩ := degree_of_khovanov_ne_zero h (hne _ hxy)
      simp only [triDeg, h1, h2, hk, Prod.mk.injEq, and_true]
      ring
    · exact absurd (if_neg hk) hxy
  · simp only [triDeg, (hd k).1, (hd k).2.1, hpair k, Prod.mk.injEq, and_true]
    ring
  · -- the operators
    intro j z hz
    fin_cases j
    · show Matrix.vecMul (Matrix.vecMul z _) _ - Matrix.vecMul (Matrix.vecMul z _) _ ∈ _
      rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul]
      erw [hlower.1, sub_self]
      exact zero_mem _
    · show Matrix.vecMul (Matrix.vecMul z _) _ - Matrix.vecMul (Matrix.vecMul z _) _ ∈ _
      rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul]
      erw [hraise.1, sub_self]
      exact zero_mem _
    · have e1 := hM.proj_shift_sub_mem z hz
      rw [part_khovanov_eq R h (-2)] at e1
      exact e1

end Cube

section Pair

variable {n n' : ℕ} {X X' : Type*} [Fintype X] [Fintype X']
  {Circ : (Fin n → Bool) → Type*} {Circ' : (Fin n' → Bool) → Type*}
  [∀ s, DecidableEq (Circ s)] [∀ s, Fintype (Circ s)]
  [∀ s, DecidableEq (Circ' s)] [∀ s, Fintype (Circ' s)]
  {circ : ∀ s, X → Circ s} {w : X → ℤ} {p q : Fin n → X} {L : Matrix (Gen Circ) (Gen Circ) ℤ}
  {circ' : ∀ s, X' → Circ' s} {w' : X' → ℤ} {p' q' : Fin n' → X'}
  {L' : Matrix (Gen Circ') (Gen Circ') ℤ}
  {K K' W W' : Type*} [Fintype K] [DecidableEq K] [Fintype K'] [DecidableEq K']
  [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']

/-- **Two weighted cubes with matchings.**  The matchings respect the weights, the remaining
generators correspond with the same weights and the same shifted height and degree, the reduced
matrices agree up to signs that depend on the state only, and each reduced entry is an incidence
number of one of the cubes.  Then the annular homologies are equivalent. -/
theorem homologyEquivOver_of_matchings (R : Type*) [CommRing R]
    (h : IsLeeCube circ w p q LeeCube.leeMul LeeCube.leeComul L)
    (h' : IsLeeCube circ' w' p' q' LeeCube.leeMul LeeCube.leeComul L')
    (e : K ⊕ K ⊕ W ≃ Gen Circ) (e' : K' ⊕ K' ⊕ W' ≃ Gen Circ') (u : K → ℤ) (u' : K' → ℤ)
    (hu : ∀ k, u k * u k = 1) (hu' : ∀ k, u' k * u' k = 1)
    (hmatch : ∀ k k', cubeIncidence circ p q mulCoeff comulCoeff (e (Sum.inl k))
      (e (Sum.inr (Sum.inl k'))) = if k = k' then u k else 0)
    (hmatch' : ∀ k k', cubeIncidence circ' p' q' mulCoeff comulCoeff (e' (Sum.inl k))
      (e' (Sum.inr (Sum.inl k'))) = if k = k' then u' k else 0)
    (hR : Respects (fun s => circleWeight (circ s) w) e)
    (hR' : Respects (fun s => circleWeight (circ' s) w') e')
    (B : Matrix W W ℤ) (B' : Matrix W' W' ℤ)
    (hB : ∀ x y, B x y = cubeIncidence circ p q mulCoeff comulCoeff (e (Sum.inr (Sum.inr x)))
        (e (Sum.inr (Sum.inr y))) -
      ∑ k, cubeIncidence circ p q mulCoeff comulCoeff (e (Sum.inr (Sum.inr x)))
        (e (Sum.inr (Sum.inl k))) * u k *
        cubeIncidence circ p q mulCoeff comulCoeff (e (Sum.inl k)) (e (Sum.inr (Sum.inr y))))
    (hB' : ∀ x y, B' x y = cubeIncidence circ' p' q' mulCoeff comulCoeff (e' (Sum.inr (Sum.inr x)))
        (e' (Sum.inr (Sum.inr y))) -
      ∑ k, cubeIncidence circ' p' q' mulCoeff comulCoeff (e' (Sum.inr (Sum.inr x)))
        (e' (Sum.inr (Sum.inl k))) * u' k *
        cubeIncidence circ' p' q' mulCoeff comulCoeff (e' (Sum.inl k))
          (e' (Sum.inr (Sum.inr y))))
    (β : W ≃ W') (v : W → ℤ) (hv : ∀ x, v x * v x = 1)
    (hvs : ∀ x y, (e (Sum.inr (Sum.inr y))).1 = (e (Sum.inr (Sum.inr x))).1 → v y = v x)
    (hred : ∀ x y, B' (β x) (β y) = v x * v y * B x y)
    (hedge : ∀ x y, B x y = cubeIncidence circ p q mulCoeff comulCoeff (e (Sum.inr (Sum.inr x)))
        (e (Sum.inr (Sum.inr y))) ∨
      B' (β x) (β y) = cubeIncidence circ' p' q' mulCoeff comulCoeff
        (e' (Sum.inr (Sum.inr (β x)))) (e' (Sum.inr (Sum.inr (β y)))))
    (hS : SameWeights (fun s => circleWeight (circ s) w) (fun s => circleWeight (circ' s) w')
      (fun x => e (Sum.inr (Sum.inr x))) fun x => e' (Sum.inr (Sum.inr (β x))))
    (a b a' b' : ℤ)
    (hdeg : ∀ x, height (e' (Sum.inr (Sum.inr (β x)))) + a' = height (e (Sum.inr (Sum.inr x))) + a ∧
      qDegree (e' (Sum.inr (Sum.inr (β x)))) + b' = qDegree (e (Sum.inr (Sum.inr x))) + b) :
    HomologyEquivOver (annularPart R circ' w' L' 0).vecMulLinear (triDeg circ' w' a' b')
      (fun j => (weightOps R circ' w' L' j).vecMulLinear)
      (annularPart R circ w L 0).vecMulLinear (triDeg circ w a b)
      (fun j => (weightOps R circ w L j).vecMulLinear) := by
  have hk : ∀ x, annularDeg circ' w' (e' (Sum.inr (Sum.inr (β x)))) =
      annularDeg circ w (e (Sum.inr (Sum.inr x))) := fun x =>
    hS.sum (fun e b => |e| * labelSign b) (fun b => by simp) x
  have hBs : ∀ x y, B x y ≠ 0 →
      annularDeg circ w (e (Sum.inr (Sum.inr y))) = annularDeg circ w (e (Sum.inr (Sum.inr x))) ∨
        annularDeg circ w (e (Sum.inr (Sum.inr y))) =
          annularDeg circ w (e (Sum.inr (Sum.inr x))) + -2 := by
    intro x y hxy
    rcases hedge x y with hxy' | hxy'
    · exact (degree_of_khovanov_ne_zero h (hxy' ▸ hxy)).2.2
    · have hne : B' (β x) (β y) ≠ 0 := by
        rw [hred]
        exact mul_ne_zero (mul_ne_zero (fun h0 => by simpa [h0] using hv x)
          fun h0 => by simpa [h0] using hv y) hxy
      rw [← hk, ← hk]
      exact (degree_of_khovanov_ne_zero h' (hxy' ▸ hne)).2.2
  have hBs' : ∀ x y, B' x y ≠ 0 →
      annularDeg circ' w' (e' (Sum.inr (Sum.inr y))) =
          annularDeg circ' w' (e' (Sum.inr (Sum.inr x))) ∨
        annularDeg circ' w' (e' (Sum.inr (Sum.inr y))) =
          annularDeg circ' w' (e' (Sum.inr (Sum.inr x))) + -2 := by
    intro x y hxy
    obtain ⟨x, rfl⟩ := β.surjective x
    obtain ⟨y, rfl⟩ := β.surjective y
    rw [hk, hk]
    exact hBs x y fun h0 => hxy (by rw [hred, h0, mul_zero])
  let sR : W → Rˣ := fun x => Units.mkOfMulEqOne (v x : R) (v x : R) (by exact_mod_cast congrArg (fun z : ℤ => (z : R)) (hv x))
  have hlow : ∀ x y, weightLower circ' w' (e' (Sum.inr (Sum.inr (β x))))
      (e' (Sum.inr (Sum.inr (β y)))) * v y =
        v x * weightLower circ w (e (Sum.inr (Sum.inr x))) (e (Sum.inr (Sum.inr y))) := by
    intro x y
    rw [weightLower_eq_lowerEntry, weightLower_eq_lowerEntry, hS.lower]
    by_cases hst : (e (Sum.inr (Sum.inr y))).1 = (e (Sum.inr (Sum.inr x))).1
    · rw [hvs x y hst, mul_comm]
    · rw [lowerEntry_eq_zero_of_state hst, zero_mul, mul_zero]
  have hparts : ∀ (t : ℤ) x y,
      part (fun z => annularDeg circ' w' (e' (Sum.inr (Sum.inr z)))) t
          (B'.map fun z : ℤ => (z : R)) (β x) (β y) * (sR y : R) =
        (sR x : R) * part (fun z => annularDeg circ w (e (Sum.inr (Sum.inr z)))) t
          (B.map fun z : ℤ => (z : R)) x y := by
    intro t x y
    have h2 : (v y : R) * (v y : R) = 1 := by exact_mod_cast congrArg (fun z : ℤ => (z : R)) (hv y)
    simp only [part_apply, hk, Matrix.map_apply, hred, sR, Units.val_mkOfMulEqOne]
    split_ifs
    · push_cast
      linear_combination (v x : R) * (B x y : R) * h2
    · rw [zero_mul, mul_zero]
  obtain ⟨k', -⟩ := homologyEquivOver_cancel (R := R) h' e' u' hu' hmatch' hR' B' hB' hBs' a' b'
  obtain ⟨k, hresp⟩ := homologyEquivOver_cancel (R := R) h e u hu hmatch hR B hB hBs a b
  refine (k'.trans (homologyEquivOver_scale _ _ _ _ β sR (hparts 0) (fun j x y => ?_) _ _
    fun x => ?_)).trans (k.symm (respectsHomology_weightOps R h) hresp)
  · fin_cases j
    · simpa [sR] using congrArg (fun z : ℤ => (z : R)) (hlow x y)
    · show ((weightRaise circ' w' _ _ : ℤ) : R) * (v y : R) =
        (v x : R) * ((weightRaise circ w _ _ : ℤ) : R)
      rw [weightRaise_eq, weightRaise_eq]
      have e1 := congrArg (fun z : ℤ => (z : R)) (hlow y x)
      push_cast at e1
      have h2 : (v x : R) * (v x : R) = 1 := by exact_mod_cast congrArg (fun z : ℤ => (z : R)) (hv x)
      by_cases hst : (e (Sum.inr (Sum.inr y))).1 = (e (Sum.inr (Sum.inr x))).1
      · rw [← hvs x y hst] at e1 ⊢
        exact e1
      · simp only [weightLower_eq_lowerEntry, hS.lower,
          lowerEntry_eq_zero_of_state (Ne.symm hst), Int.cast_zero, zero_mul, mul_zero]
    · exact hparts (-2) x y
  · simp only [triDeg, hk, (hdeg x).1, (hdeg x).2]

end Pair

end WeightedCube

end KhovanovB
