import Canon.Lemmas.StatementNotions.WebsterWilliamson.Braid.Closure
import Canon.StatementNotions.WebsterWilliamson.DiagramSpace

/-!
# From the diagram of a closed braid to its toric variety

The numbers on the edges of the diagram of a closed braid move the determinants of its matrices to
one. The second rows of the matrices are then coordinates of the closed braid. This gives a map from
the space of the diagram to that of the closed braid, which commutes with the Frobenius maps.

## Main definitions

* `FurtherNotions.WebsterWilliamson.toClosedBraid`: the map to the space of the closed braid.

## Main statements

* `FurtherNotions.WebsterWilliamson.toClosedBraid_frobenius`: it commutes with the Frobenius maps.
* `FurtherNotions.WebsterWilliamson.mem_wall_iff`: it takes the closed subsets of the letters to each
  other.
-/

open scoped lp
open Soergel WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- The letters after a given level whose first strand is the given one. -/
def lettersAfter (w : List (Fin (n - 1) × Bool)) (a : Fin (w.length + 1)) (q : Fin n) :
    Finset (Fin w.length) :=
  {b | a ≤ b.castSucc ∧ q = lo n (w.get b).1}

/-- The letters in `lettersAfter w a q` are those from the level `a` on whose first strand is `q`.
-/
theorem mem_lettersAfter {a : Fin (w.length + 1)} {q : Fin n} {b : Fin w.length} :
    b ∈ lettersAfter w a q ↔ a ≤ b.castSucc ∧ q = lo n (w.get b).1 := by
  simp [lettersAfter]

/-- A letter counts only on its first strand: on any other, the letters from it on are those after
it. -/
theorem lettersAfter_castSucc {a : Fin w.length} {q : Fin n} (h : q ≠ lo n (w.get a).1) :
    lettersAfter w a.castSucc q = lettersAfter w a.succ q := by
  ext b
  rw [mem_lettersAfter, mem_lettersAfter]
  refine and_congr_left fun hb ↦ ?_
  rw [Fin.castSucc_le_castSucc_iff, Fin.succ_le_castSucc_iff, le_iff_eq_or_lt, or_iff_right]
  rintro rfl
  exact h hb

/-- On the first strand of a letter, the letters from it on are this letter and those after it. -/
theorem lettersAfter_lo (a : Fin w.length) : lettersAfter w a.castSucc (lo n (w.get a).1) =
    insert a (lettersAfter w a.succ (lo n (w.get a).1)) := by
  ext b
  rw [Finset.mem_insert, mem_lettersAfter, mem_lettersAfter, Fin.castSucc_le_castSucc_iff,
    Fin.succ_le_castSucc_iff, le_iff_eq_or_lt, or_and_right, eq_comm]
  refine or_congr_left (and_iff_left_of_imp ?_)
  rintro rfl
  rfl

variable (w) in
/-- Numbers on the edges with given determinants at the letters: the number of a letter is put on
its first strand, on all levels before it. -/
def transfer : (Fin w.length → ℂˣ) →* edgeGroup w where
  toFun d := ⟨fun a q ↦ ∏ b ∈ lettersAfter w a q, d b, fun _ _ h _ ↦
    congrArg (fun s ↦ ∏ b ∈ s, d b) (lettersAfter_castSucc h)⟩
  map_one' := Subtype.ext (funext fun a ↦ funext fun q ↦
    Finset.prod_const_one (s := lettersAfter w a q))
  map_mul' _ _ := Subtype.ext (funext fun a ↦ funext fun q ↦
    Finset.prod_mul_distrib (s := lettersAfter w a q))

/-- The numbers on the edges depend continuously on the given determinants. -/
theorem continuous_transfer : Continuous (transfer w) :=
  .subtype_mk (continuous_pi fun _ ↦ continuous_pi fun _ ↦
    continuous_finsetProd _ fun b _ ↦ continuous_apply b) _

variable (w) in
/-- The determinants of numbers on the edges at the letters. -/
def edgeDet : edgeGroup w →* (Fin w.length → ℂˣ) where
  toFun t a := t.1 a.castSucc (lo n (w.get a).1) * t.1 a.castSucc (hi n (w.get a).1) /
    (t.1 a.succ (lo n (w.get a).1) * t.1 a.succ (hi n (w.get a).1))
  map_one' := funext fun _ ↦ by simp
  map_mul' t s := funext fun a ↦ by
    rw [Pi.mul_apply, div_mul_div_comm, mul_mul_mul_comm (t.1 a.castSucc _),
      mul_mul_mul_comm (t.1 a.succ _)]
    rfl

/-- The numbers on the edges that are made from given determinants have these determinants. -/
theorem edgeDet_transfer (d : Fin w.length → ℂˣ) : edgeDet w (transfer w d) = d := by
  funext a
  have h₁ : (transfer w d).1 a.castSucc (lo n (w.get a).1) =
      d a * (transfer w d).1 a.succ (lo n (w.get a).1) :=
    (congrArg (fun s ↦ ∏ b ∈ s, d b) (lettersAfter_lo a)).trans
      (Finset.prod_insert fun h ↦ Fin.castSucc_lt_succ.not_ge (mem_lettersAfter.1 h).1)
  have h₂ : (transfer w d).1 a.castSucc (hi n (w.get a).1) =
      (transfer w d).1 a.succ (hi n (w.get a).1) :=
    congrArg (fun s ↦ ∏ b ∈ s, d b) (lettersAfter_castSucc (Coordinates.lo_ne_hi _).symm)
  refine (congrArg (· / _) (congrArg₂ (· * ·) h₁ h₂)).trans ?_
  rw [mul_assoc, mul_div_cancel_right]

/-- The torus of the braid word consists of numbers on the edges. -/
theorem torus_le_edgeGroup : torus w ≤ edgeGroup w := fun _ ht a ↦ (ht a).1

/-- Numbers on the edges have all determinants one exactly if they lie in the torus of the word. -/
theorem edgeDet_eq_one_iff {t : edgeGroup w} : edgeDet w t = 1 ↔ t.1 ∈ torus w :=
  ⟨fun h a ↦ ⟨t.2 a, div_eq_one.1 (congrFun h a)⟩, fun h ↦ funext fun a ↦ div_eq_one.2 (h a).2⟩

/-- The numbers that do not change determinants, up to the numbers with given determinants. -/
theorem exists_eq_transfer_mul (t : edgeGroup w) :
    ∃ s : torus w, t = transfer w (edgeDet w t) * Subgroup.inclusion torus_le_edgeGroup s :=
  ⟨⟨((transfer w (edgeDet w t))⁻¹ * t).1, edgeDet_eq_one_iff.1 (by
    rw [map_mul, map_inv, edgeDet_transfer, inv_mul_cancel])⟩, (mul_inv_cancel_left _ _).symm⟩

/-- The diagonal matrix of the numbers on the two strands of a letter depends continuously on them.
-/
theorem continuous_block (i : Fin (n - 1)) : Continuous (block i) := by
  refine continuous_gl fun j k ↦ ?_
  fin_cases j <;> fin_cases k
  · exact Units.continuous_val.comp (continuous_apply _)
  · exact continuous_const
  · exact continuous_const
  · exact Units.continuous_val.comp (continuous_apply _)

instance : ContinuousSMul (edgeGroup w) (DiagramPoint w) where
  continuous_smul := by
    have h (a : Fin (w.length + 1)) :
        Continuous fun p : edgeGroup w × DiagramPoint w ↦ p.1.1 a :=
      (continuous_apply a).comp (continuous_subtype_val.comp continuous_fst)
    refine .prodMk (.prodMk (continuous_pi fun a ↦ ?_) (continuous_pi fun q ↦ ?_))
      (continuous_pi fun a ↦ continuous_pi fun q ↦ .subtype_mk ?_ _)
    · exact (((continuous_block _).comp (h a.castSucc)).mul
        ((DiagramPoint.continuous_matrix a).comp continuous_snd)).mul
          ((continuous_block _).comp (h a.succ)).inv
    · exact (((continuous_apply q).comp (h (Fin.last _))).mul ((continuous_apply q).comp
        (continuous_snd.comp (continuous_fst.comp continuous_snd)))).div'
          ((continuous_apply q).comp (h 0))
    · exact (Units.continuous_val.comp ((continuous_apply q).comp (h a))).smul
        ((DiagramPoint.continuous_vector a q).comp continuous_snd)

namespace DiagramPoint

/-- The determinants of the matrices. -/
def det (x : DiagramPoint w) (a : Fin w.length) : ℂˣ := (x.1.1 a).det

/-- Numbers on the edges multiply the determinants of a point by their own determinants. -/
theorem det_smul (t : edgeGroup w) (x : DiagramPoint w) : det (t • x) = edgeDet w t * det x := by
  funext a
  have h (i : Fin (n - 1)) (t : Fin n → ℂˣ) : (block i t).det = t (lo n i) * t (hi n i) :=
    Units.ext (Matrix.det_diagonal.trans (by simp))
  change (block _ (t.1 a.castSucc) * x.1.1 a * (block _ (t.1 a.succ))⁻¹).det = _
  rw [map_mul, map_mul, map_inv, h, h, mul_right_comm, ← div_eq_mul_inv]
  rfl

/-- The determinants of the matrices depend continuously on the point. -/
theorem continuous_det : Continuous (det : DiagramPoint w → Fin w.length → ℂˣ) :=
  continuous_pi fun a ↦
    Matrix.GeneralLinearGroup.continuous_det.comp (DiagramPoint.continuous_matrix a)

/-- The point of the same orbit with determinants one. -/
def normalise (x : DiagramPoint w) : DiagramPoint w := (transfer w (det x))⁻¹ • x

/-- All determinants of the normalised point are one. -/
theorem det_normalise (x : DiagramPoint w) : det (normalise x) = 1 := by
  rw [normalise, det_smul, map_inv, edgeDet_transfer, inv_mul_cancel]

/-- Points of one orbit have normalised points in one orbit of the torus. -/
theorem normalise_smul (t : edgeGroup w) (x : DiagramPoint w) :
    ∃ s : torus w, normalise (t • x) = Subgroup.inclusion torus_le_edgeGroup s • normalise x := by
  obtain ⟨s, hs⟩ := exists_eq_transfer_mul t
  refine ⟨s, ?_⟩
  rw [normalise, det_smul, map_mul, smul_smul, normalise, smul_smul, mul_inv, mul_right_comm,
    inv_mul_eq_iff_eq_mul.2 hs]

/-- The Frobenius map squares the determinants. -/
theorem det_frobenius (x : DiagramPoint w) : det x.frobenius = det x ^ 2 := by
  refine funext fun a ↦ Units.ext ?_
  have h : ((x.1.1 a).det : ℂ) * ↑(x.1.1 a).det⁻¹ = 1 := (x.1.1 a).det.mul_inv
  have h' : ((x.1.1 a).det : ℂ) = x.1.1 a 0 0 * x.1.1 a 1 1 - x.1.1 a 0 1 * x.1.1 a 1 0 :=
    Matrix.det_fin_two _
  refine (Matrix.det_fin_two_of ..).trans ?_
  change _ = ((x.1.1 a).det : ℂ) ^ 2
  rw [h'] at h ⊢
  linear_combination (x.1.1 a 0 0 * x.1.1 a 1 1 - x.1.1 a 0 1 * x.1.1 a 1 0) ^ 2 * h

/-- Normalising commutes with the Frobenius map. -/
theorem normalise_frobenius (x : DiagramPoint w) :
    normalise x.frobenius = (normalise x).frobenius := by
  rw [normalise, det_frobenius, map_pow, ← inv_pow, ← DiagramPoint.frobenius_smul, normalise]

/-- Normalising does not change whether the lower left entry of a matrix is zero. -/
theorem normalise_entry_eq_zero_iff (x : DiagramPoint w) (a : Fin w.length) :
    (normalise x).1.1 a 1 0 = 0 ↔ x.1.1 a 1 0 = 0 :=
  x.smul_entry_eq_zero_iff _ a

/-- The second rows of the matrices, the vectors after the last letter and the numbers of the
strands of the closure. -/
def lower (x : DiagramPoint w) : ClosedCoordinates w :=
  ((fun a ↦ ⟨(x.1.1 a 1 0, x.1.1 a 1 1), fun h ↦ (x.1.1 a).det.ne_zero (by
      obtain ⟨h₀, h₁⟩ := Prod.ext_iff.1 h
      refine (Matrix.det_fin_two _).trans ?_
      dsimp only at h₀ h₁
      rw [h₀, h₁]
      simp)⟩, x.2 (Fin.last _)), x.1.2)

/-- Taking the second rows commutes with the action of the torus. -/
theorem lower_smul (t : torus w) (x : DiagramPoint w) :
    lower (Subgroup.inclusion torus_le_edgeGroup t • x) = t • lower x := by
  refine Prod.ext (Prod.ext (funext fun a ↦ Subtype.ext (Prod.ext ?_ ?_)) rfl) rfl
  · refine (block_mul_apply ..).trans ?_
    change _ = _ * _ / _
    rw [div_eq_mul_inv, ← Units.val_inv_eq_inv_val]
    rfl
  · refine (block_mul_apply ..).trans ?_
    change _ = _ * _ / _
    rw [div_eq_mul_inv, ← Units.val_inv_eq_inv_val]
    rfl

/-- The second rows, the last vectors and the numbers depend continuously on the point. -/
theorem continuous_lower : Continuous (lower : DiagramPoint w → ClosedCoordinates w) :=
  .prodMk (.prodMk (continuous_pi fun a ↦ .subtype_mk ((DiagramPoint.continuous_entry a 1 0).prodMk
    (DiagramPoint.continuous_entry a 1 1)) _) ((continuous_apply _).comp continuous_snd))
    (continuous_snd.comp continuous_fst)

/-- The coordinates of the closed braid for a point of the diagram. -/
def normalForm (x : DiagramPoint w) : ClosedCoordinates w := lower (normalise x)

/-- Points of one orbit have coordinates in one orbit of the torus. -/
theorem normalForm_smul (t : edgeGroup w) (x : DiagramPoint w) :
    ∃ s : torus w, normalForm (t • x) = s • normalForm x :=
  (normalise_smul t x).imp fun s h ↦ (congrArg lower h).trans (lower_smul s _)

/-- The normalised point depends continuously on the point. -/
theorem continuous_normalise : Continuous (normalise : DiagramPoint w → DiagramPoint w) :=
  (continuous_transfer.comp continuous_det).inv.smul continuous_id

/-- The coordinates of the closed braid depend continuously on the point of the diagram. -/
theorem continuous_normalForm : Continuous (normalForm : DiagramPoint w → ClosedCoordinates w) :=
  continuous_lower.comp continuous_normalise

end DiagramPoint

/-- The map from the space of the diagram to that of the closed braid. -/
def toClosedBraid : C(DiagramSpace w, ClosedBraid w) where
  toFun := Quotient.lift (fun x ↦ ClosedBraid.mk (DiagramPoint.normalForm x)) (by
    rintro _ x ⟨t, rfl⟩
    obtain ⟨s, hs⟩ := DiagramPoint.normalForm_smul t x
    exact (congrArg _ hs).trans (ClosedBraid.mk_smul s _))
  continuous_toFun :=
    (ClosedBraid.mk.continuous.comp DiagramPoint.continuous_normalForm).quotient_lift _

/-- The map commutes with the Frobenius maps. -/
theorem toClosedBraid_frobenius (y : DiagramSpace w) :
    toClosedBraid y.frobenius = (toClosedBraid y).frobenius := by
  obtain ⟨x⟩ := y
  exact congrArg (fun x ↦ ClosedBraid.mk (DiagramPoint.lower x))
    (DiagramPoint.normalise_frobenius x)

/-- The matrix of a letter is triangular if and only if its toric coordinates say so. -/
theorem mem_wall_iff {y : DiagramSpace w} {a : Fin w.length} :
    y ∈ DiagramSpace.wall a ↔ (toClosedBraid y).cut ∈ OpenBraid.wall a := by
  obtain ⟨x⟩ := y
  exact (DiagramPoint.normalise_entry_eq_zero_iff x a).symm

end FurtherNotions.WebsterWilliamson
