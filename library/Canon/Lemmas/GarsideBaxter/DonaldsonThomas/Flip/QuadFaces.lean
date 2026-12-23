import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.QuadFlip
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.SideIso

/-!
# The quadrilateral and its four triangles

The matrix of the quadrilateral is that of the arrows inside its two triangles, and the run of a
flip turns it into that of the two new triangles; before and after the flip the minors at the
vertices of a triangle are those of its three frames.

## Main statements

* `GarsideBaxter.DonaldsonThomas.quadMatrix_eq_amalgamate`: the two old triangles.
* `GarsideBaxter.DonaldsonThomas.foldl_quadMutations`: the two new triangles.
* `GarsideBaxter.DonaldsonThomas.stageMinor_firstLabel`, `stageMinor_secondLabel`,
  `stageMinor_upperLabel`, `stageMinor_lowerLabel`: the minors on the four triangles.
-/

open Cluster Cluster.FlipSeed FockGoncharov

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

section Glue

variable {I J : Type*} [Fintype J] [DecidableEq I]

/-- An injective labelling carries a matrix to the entries at its labels. -/
theorem amalgamate_apply_of_injective {g : J → I} (hg : Function.Injective g) (W : Matrix J J ℤ)
    (p r : J) : amalgamate g W (g p) (g r) = W p r := by
  classical
  simp [amalgamate, Finset.sum_filter, hg.eq_iff, Finset.sum_ite_eq']

/-- A vertex with no label has a zero row and column. -/
theorem amalgamate_eq_zero_of_ne {g : J → I} (W : Matrix J J ℤ) {a : I} (ha : ∀ p, g p ≠ a)
    (b : I) : amalgamate g W a b = 0 ∧ amalgamate g W b a = 0 := by
  simp [amalgamate, Finset.filter_false_of_mem (fun p _ => ha p)]

end Glue

variable {m : ℕ}

/-- The arrows inside a triangle are half of those of its matrix, off the sides. -/
theorem two_mul_innerArrows (p r : TriangleVertex m) :
    2 * innerArrows m p r =
      if (p.x = 0 ∧ r.x = 0) ∨ (p.y = 0 ∧ r.y = 0) ∨ (p.z = 0 ∧ r.z = 0) then 0
      else triangleMatrix m p r := by
  have := p.valid
  have := r.valid
  split_ifs with h
  · simp only [innerArrows, Matrix.of_apply, Surface.triangleExchange,
      Surface.SmallVertex.IsArrow, Fin.sum_univ_three, TriangleVertex.toSmallVertex]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
      show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, zero_add]
    split_ifs <;> omega
  · rw [triangleMatrix_eq p r, Fin.sum_univ_three]
    simp only [sideArrow, innerArrows, Matrix.of_apply]
    rw [if_neg (by simp [faceWeight]; omega), if_neg (by simp [faceWeight]; omega),
      if_neg (by simp [faceWeight]; omega)]
    ring

/-- The arrows inside the first triangle, on its points. -/
theorem innerArrows_firstPoint (p r : TriangleVertex m) :
    innerArrows m p r = if OnOneSide (m : ℤ) (firstPoint p) (firstPoint r) then 0
      else -pairing (firstPoint p) (firstPoint r) := by
  have h := two_mul_innerArrows p r
  have := p.valid
  have := r.valid
  have hside : OnOneSide (m : ℤ) (firstPoint p) (firstPoint r) ↔
      (p.x = 0 ∧ r.x = 0) ∨ (p.y = 0 ∧ r.y = 0) := by
    simp only [OnOneSide, firstPoint]; omega
  rw [if_congr hside rfl rfl]
  by_cases hz : p.z = 0 ∧ r.z = 0
  · rw [if_pos (.inr (.inr hz))] at h
    have hp : pairing (firstPoint p) (firstPoint r) = 0 := by
      simp [pairing, ind, firstPoint, hz.1, hz.2]
    rw [hp]
    split_ifs <;> omega
  · rw [triangleMatrix_firstPoint (by omega), quadForm, if_congr hside rfl rfl] at h
    split_ifs at h ⊢ <;> omega

/-- The arrows inside the second triangle, on its points. -/
theorem innerArrows_secondPoint (p r : TriangleVertex m) :
    innerArrows m p r = if OnOneSide (m : ℤ) (secondPoint p) (secondPoint r) then 0
      else -pairing (secondPoint p) (secondPoint r) := by
  have h := two_mul_innerArrows p r
  have := p.valid
  have := r.valid
  have hside : OnOneSide (m : ℤ) (secondPoint p) (secondPoint r) ↔
      (p.x = 0 ∧ r.x = 0) ∨ (p.y = 0 ∧ r.y = 0) := by
    simp only [OnOneSide, secondPoint]; omega
  rw [if_congr hside rfl rfl]
  by_cases hz : p.z = 0 ∧ r.z = 0
  · rw [if_pos (.inr (.inr hz))] at h
    have hp : pairing (secondPoint p) (secondPoint r) = 0 := by
      simp [pairing, ind, secondPoint, hz.1, hz.2]
    rw [hp]
    split_ifs <;> omega
  · rw [triangleMatrix_secondPoint (by omega), quadForm, if_congr hside rfl rfl] at h
    split_ifs at h ⊢ <;> omega

/-- The arrows inside the two triangles of a flip pair. -/
theorem amalgamate_innerArrows_quadVertex {I : Type*} [DecidableEq I] (hm : 2 ≤ m)
    {T₁ T₂ : TriangleVertex m → I} (hT : IsFlipPair hm T₁ T₂) {u w : ℤ × ℤ}
    (hu : InQuad (m : ℤ) u) (hw : InQuad (m : ℤ) w) :
    amalgamate T₁ (innerArrows m) (quadVertex hm T₁ T₂ u) (quadVertex hm T₁ T₂ w) +
        amalgamate T₂ (innerArrows m) (quadVertex hm T₁ T₂ u) (quadVertex hm T₁ T₂ w) =
      if OnOneSide (m : ℤ) u w then 0 else -pairing u w := by
  set W := innerArrows m
  set v := quadVertex hm T₁ T₂
  have h1 : ∀ {u}, InQuad (m : ℤ) u → 0 < u.2 → ∀ p, T₁ p ≠ v u := fun hu h p he => by
    have := congrArg Prod.snd (firstPoint_eq hm hT hu he)
    simp only [firstPoint] at this
    omega
  have h2 : ∀ {u}, InQuad (m : ℤ) u → u.2 < 0 → ∀ p, T₂ p ≠ v u := fun hu h p he => by
    have := congrArg Prod.snd (secondPoint_eq hm hT hu he)
    simp only [secondPoint] at this
    omega
  have hw1 : ∀ p r, amalgamate T₁ W (v (firstPoint p)) (v (firstPoint r)) = W p r := fun p r => by
    simp only [v, quadVertex_firstPoint, amalgamate_apply_of_injective (injective_fst hm hT)]
  have hw2 : ∀ p r, amalgamate T₂ W (v (secondPoint p)) (v (secondPoint r)) = W p r :=
    fun p r => by
      simp only [v, quadVertex_secondPoint hm hT,
        amalgamate_apply_of_injective (injective_snd hm hT)]
  have hz : ∀ (p r : TriangleVertex m), p.z = 0 → r.z = 0 → W p r = 0 := fun p r hp hr => by
    have := two_mul_innerArrows p r
    rw [if_pos (.inr (.inr ⟨hp, hr⟩))] at this
    change innerArrows m p r = 0
    omega
  rcases (by omega : (u.2 ≤ 0 ∧ w.2 ≤ 0 ∧ (u.2 < 0 ∨ w.2 < 0)) ∨
      (0 ≤ u.2 ∧ 0 ≤ w.2 ∧ (0 < u.2 ∨ 0 < w.2)) ∨ (u.2 = 0 ∧ w.2 = 0) ∨
      ((u.2 < 0 ∧ 0 < w.2) ∨ (w.2 < 0 ∧ 0 < u.2))) with h | h | h | h
  · obtain ⟨p, rfl⟩ := exists_firstPoint hu h.1
    obtain ⟨r, rfl⟩ := exists_firstPoint hw h.2.1
    rw [hw1, ← innerArrows_firstPoint]
    rcases h.2.2 with h' | h'
    · rw [(amalgamate_eq_zero_of_ne W (h2 hu h') _).1, add_zero]
    · rw [(amalgamate_eq_zero_of_ne W (h2 hw h') _).2, add_zero]
  · obtain ⟨p, rfl⟩ := exists_secondPoint hu h.1
    obtain ⟨r, rfl⟩ := exists_secondPoint hw h.2.1
    rw [hw2, ← innerArrows_secondPoint]
    rcases h.2.2 with h' | h'
    · rw [(amalgamate_eq_zero_of_ne W (h1 hu h') _).1, zero_add]
    · rw [(amalgamate_eq_zero_of_ne W (h1 hw h') _).2, zero_add]
  · have hp : pairing u w = 0 := by simp [pairing, ind, h.1, h.2]
    rw [hp, neg_zero, ite_self]
    obtain ⟨p, rfl⟩ := exists_firstPoint hu h.1.le
    obtain ⟨r, rfl⟩ := exists_firstPoint hw h.2.le
    simp only [firstPoint] at h
    have e : ∀ p : TriangleVertex m, p.z = 0 →
        ∃ p', p'.z = 0 ∧ v (firstPoint p) = T₂ p' := fun p hp => by
      have := p.valid
      exact ⟨.of p.y p.x 0 (by omega), rfl,
        (quadVertex_firstPoint hm T₁ T₂ p).trans (hT.1 p _ hp rfl rfl)⟩
    obtain ⟨p', hp', hpe⟩ := e p (by omega)
    obtain ⟨r', hr', hre⟩ := e r (by omega)
    rw [hw1, hpe, hre, amalgamate_apply_of_injective (injective_snd hm hT),
      hz p r (by omega) (by omega), hz p' r' hp' hr', add_zero]
  · have hp : pairing u w = 0 := by simp (disch := omega) only [pairing, ind, if_neg]; rfl
    rw [hp, neg_zero, ite_self]
    rcases h with h | h
    · rw [(amalgamate_eq_zero_of_ne W (h1 hw h.2) _).2,
        (amalgamate_eq_zero_of_ne W (h2 hu h.1) _).1, add_zero]
    · rw [(amalgamate_eq_zero_of_ne W (h1 hu h.2) _).1,
        (amalgamate_eq_zero_of_ne W (h2 hw h.1) _).2, add_zero]

/-- Turning a triangle keeps the amalgamation of the arrows inside it. -/
theorem amalgamate_innerArrows_fromCAB {I : Type*} [DecidableEq I] (T : TriangleVertex m → I) :
    amalgamate (fun p => T p.fromCAB) (innerArrows m) = amalgamate T (innerArrows m) := by
  ext a b
  simp only [amalgamate, Matrix.of_apply, Finset.sum_filter]
  refine Fintype.sum_equiv (rotate 1) _ _ fun p => if_congr Iff.rfl ?_ rfl
  exact Fintype.sum_equiv (rotate 1) _ _ fun r =>
    if_congr Iff.rfl (innerArrows_rotate 1 p r).symm rfl

/-- **The quadrilateral is glued from two triangles.** -/
theorem quadMatrix_eq_amalgamate (hm : 2 ≤ m) :
    quadMatrix m = amalgamate (firstLabel (m := m)) (innerArrows m) +
      amalgamate secondLabel (innerArrows m) := by
  ext u w
  have h := amalgamate_innerArrows_quadVertex hm (isFlipPair_label hm) u.2 w.2
  rw [quadVertex_label hm u.2, quadVertex_label hm w.2] at h
  exact h.symm

/-- The quarter turn keeps the sides and the arrows along them. -/
theorem pairing_turn_of_onOneSide {u w : ℤ × ℤ} (hu : InQuad (m : ℤ) u) (hw : InQuad (m : ℤ) w) :
    (OnOneSide (m : ℤ) (turn u) (turn w) ↔ OnOneSide (m : ℤ) u w) ∧
      (OnOneSide (m : ℤ) u w → pairing (turn u) (turn w) = pairing u w) := by
  obtain ⟨σ, x⟩ := u
  obtain ⟨τ, y⟩ := w
  simp only [InQuad, OnOneSide, turn] at *
  refine ⟨by omega, ?_⟩
  rintro (h | h | h | h)
  · rw [pairing_of_nonpos (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega),
      pairing_of_nonneg (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)]
    simp (disch := omega) only [ind, if_neg]
    split_ifs <;> omega
  · rw [pairing_of_nonneg (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega),
      pairing_of_nonpos (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)]
    simp (disch := omega) only [ind, if_neg]
    split_ifs <;> omega
  · rw [pairing_of_nonneg (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega),
      pairing_of_nonneg (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)]
    simp (disch := omega) only [ind, if_neg]
    split_ifs <;> omega
  · rw [pairing_of_nonpos (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega),
      pairing_of_nonpos (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)]
    simp (disch := omega) only [ind, if_neg]
    split_ifs <;> omega

/-- **The run of a flip gives the matrix of the two new triangles.** -/
theorem foldl_quadMutations (hm : 2 ≤ m) :
    (quadMutations m).foldl (matrixMutation id) (quadMatrix m) =
      amalgamate (Flip.upper (firstLabel (m := m)) secondLabel) (innerArrows m) +
        amalgamate (Flip.lower (firstLabel (m := m)) secondLabel) (innerArrows m) := by
  set T₁ : TriangleVertex m → QuadPoint m := firstLabel
  set T₂ : TriangleVertex m → QuadPoint m := secondLabel
  have hT : IsFlipPair hm T₁ T₂ := isFlipPair_label hm
  have hT' := isFlipPair_flip hm hT
  set v := quadVertex hm T₁ T₂
  have hv : ∀ u : QuadPoint m, v u.1 = u := fun u => quadVertex_label hm u.2
  set R : Matrix (QuadPoint m) (QuadPoint m) ℤ :=
    Matrix.of fun u w => if OnOneSide (m : ℤ) u.1 w.1 then pairing u.1 w.1 else 0 with hR
  have hrest : IsRest hm T₁ T₂ R := fun p hp b => by
    have hp' : (quadVertex hm T₁ T₂ p).1 = p :=
      congrArg Subtype.val (quadVertex_label hm (inQuad_of_isInner hp))
    simp only [hR, Matrix.of_apply, hp']
    rw [if_neg (by simp only [OnOneSide, IsInner] at *; omega),
      if_neg (by simp only [OnOneSide, IsInner] at *; omega)]
    exact ⟨rfl, rfl⟩
  have hc : ∀ a b : QuadPoint m, quadEta m (Pi.single a 1) (Pi.single b 1) =
      amalgamate T₁ (triangleMatrix m) a b + amalgamate T₂ (triangleMatrix m) a b + R a b :=
    fun a b => by
      have h := amalgamate_quadVertex hm hT a.2 b.2
      rw [show quadVertex hm T₁ T₂ a.1 = a from hv a,
        show quadVertex hm T₁ T₂ b.1 = b from hv b] at h
      rw [quadEta_single, h, hR, Matrix.of_apply, quadMatrix, Matrix.of_apply, quadForm]
      split_ifs <;> ring
  obtain ⟨-, -, -, hend⟩ :=
    flip_mutations (quadEta m) (fun x y => quadEta_skew y x) hm _ hT hrest hc
  ext a b
  have h := hend a b
  rw [form_seedAfter quadEta_skew _ (quadMatrix m) _ quadEta_single a b] at h
  have hturn : ∀ p : QuadPoint m, quadVertex hm (fun r => Flip.upper T₁ T₂ r.fromCAB)
      (fun r => Flip.lower T₁ T₂ r.fromCAB) (turn p.1) = p := fun p =>
    (quadVertex_turn hm hT p.2).trans (hv p)
  have h₁ := amalgamate_quadVertex hm hT' (inQuad_turn a.2) (inQuad_turn b.2)
  have h₂ := amalgamate_innerArrows_quadVertex hm hT' (inQuad_turn a.2) (inQuad_turn b.2)
  rw [hturn, hturn, amalgamate_fromCAB, amalgamate_fromCAB] at h₁
  rw [hturn, hturn, amalgamate_innerArrows_fromCAB, amalgamate_innerArrows_fromCAB] at h₂
  obtain ⟨hs, hp⟩ := pairing_turn_of_onOneSide a.2 b.2
  rw [Matrix.add_apply, h₂]
  rw [h₁, hR, Matrix.of_apply, quadForm] at h
  by_cases hside : OnOneSide (m : ℤ) a.1 b.1
  · rw [if_pos (hs.2 hside)] at h ⊢
    rw [if_pos hside, hp hside] at h
    change (quadMutations m).foldl (matrixMutation id) (quadMatrix m) a b = 0
    change 2 * (quadMutations m).foldl (matrixMutation id) (quadMatrix m) a b = _ at h
    omega
  · rw [if_neg (mt hs.1 hside)] at h ⊢
    rw [if_neg hside] at h
    change 2 * (quadMutations m).foldl (matrixMutation id) (quadMatrix m) a b = _ at h
    omega

section Minors

variable {K : Type*} [Field K] (G : Fin 4 → Matrix (Fin m) (Fin m) K) (r : TriangleVertex m)

/-- The minors on the first triangle before the flip. -/
theorem stageMinor_firstLabel :
    stageMinor G 0 (firstLabel r).1 = quadMinor (G 0) (G 1) (G 2) (G 3) r.y 0 r.x r.z := by
  have := r.valid
  refine stageMinor_eq G ?_ ?_ ?_ ?_ <;>
    (try simp only [firstLabel, firstPoint, stageExcess]) <;> omega

/-- The minors on the second triangle before the flip. -/
theorem stageMinor_secondLabel :
    stageMinor G 0 (secondLabel r).1 = quadMinor (G 0) (G 1) (G 2) (G 3) r.x r.z r.y 0 := by
  have := r.valid
  refine stageMinor_eq G ?_ ?_ ?_ ?_ <;>
    (try simp only [secondLabel, secondPoint, stageExcess]) <;> omega

/-- The minors on the upper triangle after the flip. -/
theorem stageMinor_upperLabel :
    stageMinor G (m - 1) (Flip.upper (firstLabel (m := m)) secondLabel r).1 =
      quadMinor (G 0) (G 1) (G 2) (G 3) 0 r.z r.y r.x := by
  have := r.valid
  rw [Flip.upper]
  split_ifs <;> refine stageMinor_eq G ?_ ?_ ?_ ?_ <;>
    (try simp only [firstLabel, secondLabel, firstPoint, secondPoint, stageExcess]) <;> omega

/-- The minors on the lower triangle after the flip. -/
theorem stageMinor_lowerLabel :
    stageMinor G (m - 1) (Flip.lower (firstLabel (m := m)) secondLabel r).1 =
      quadMinor (G 0) (G 1) (G 2) (G 3) r.y r.x 0 r.z := by
  have := r.valid
  rw [Flip.lower]
  split_ifs <;> refine stageMinor_eq G ?_ ?_ ?_ ?_ <;>
    (try simp only [firstLabel, secondLabel, firstPoint, secondPoint, stageExcess]) <;> omega

end Minors

end GarsideBaxter.DonaldsonThomas
