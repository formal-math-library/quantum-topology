/-
Independence of the homology of the cube on arcs of the arrows and the signs.
-/
import Canon.Lemmas.Khovanov.Odd.CheckerReflection
import Canon.Lemmas.Khovanov.Odd.PointHomology

/-!
# Independence of the choices

The homology of the cube on the arcs of a code does not depend on the arrows at under darts, on
the signs with the prescribed products, or on the convention on ladybug configurations: equal
products differ by a gauge, reversed arrows give the same signed edges for the signs changed at
their merges, and the two conventions are compared by the reflection along one colour of a
checkerboard colouring.

* `KhovanovOdd.nonempty_pointHomology_equiv`: independence of all choices.
* `KhovanovOdd.IsPointRelated.samePointHomology`: some choices give the same homology, hence all.
-/

namespace KhovanovOdd

open Diagram Function KhovanovB

universe u

variable {D : PD} (R : Type u) [CommRing R]

/-- An edge for reversed arrows is the edge, negated at a merge of a reversed arrow. -/
theorem pointEdge_flipArrows (k : D.Crossing → ZMod 4) (S : D.Crossing → Bool) (s : D.State)
    (c : D.Crossing) (x : ExteriorAlgebra R (D.Edge → R)) :
    pointEdge R D.circleOf (tailMark D (flipArrows k S)) (headMark D (flipArrows k S)) s c x =
      ((flipSign D S s c : ℤˣ) : ℤ) •
        pointEdge R D.circleOf (tailMark D k) (headMark D k) s c x := by
  have e : ∀ k' : D.Crossing → ZMod 4,
      D.circleOf s (tailMark D k' c) = D.circleOf s (headMark D k' c) ↔
        D.dartCircle s (c, 0) = D.dartCircle s (c, 2) :=
    fun k' => D.dartCircle_opp_iff_zero s c (k' c)
  by_cases h : D.dartCircle s (c, 0) = D.dartCircle s (c, 2)
  · rw [pointEdge_of_eq ((e _).2 h), pointEdge_of_eq ((e k).2 h), flipSign,
      if_neg fun hh => hh.2 h, Units.val_one, one_smul]
  · rw [pointEdge_of_ne fun hh => h ((e _).1 hh), pointEdge_of_ne fun hh => h ((e k).1 hh)]
    cases hS : S c
    · rw [flipSign, if_neg (by simp [hS]), Units.val_one, one_smul]
      simp only [tailMark, headMark, flipArrows, hS, Bool.false_eq_true, if_false, add_zero]
    · have e4 : k c + 2 + 2 = k c := by
        rw [add_assoc, show (2 : ZMod 4) + 2 = 0 from by decide, add_zero]
      rw [flipSign, if_pos ⟨hS, h⟩, Units.val_neg, Units.val_one, neg_one_smul, ← neg_mul,
        ← map_neg, neg_pointDiff]
      simp only [tailMark, headMark, flipArrows, hS, if_true, e4]

/-- Reversing arrows with the signs changed at their merges gives the same homology. -/
theorem nonempty_pointHomology_equiv_flip {k : D.Crossing → ZMod 4} {ty ty' : Bool}
    {S : D.Crossing → Bool} {ε ε' : D.State → D.Crossing → ℤˣ} (h : IsPointSign D k ty ε)
    (h' : IsPointSign D (flipArrows k S) ty' ε')
    (hsign : ∀ s c, s c = false → ε' s c * flipSign D S s c = ε s c) (i j : ℤ) :
    Nonempty (pointHomology R h i j ≃ₗ[R] pointHomology R h' i j) :=
  nonempty_homologyEquiv_of_involutions (isPointCube_marks D k) (isPointCube_marks D _)
    D.circleOf_surjective (h.isOddSign R) (h'.isOddSign R) j (fun _ => LinearMap.id)
    (fun _ _ hx => ⟨hx, rfl⟩)
    (fun s c hs x _ => by
      rw [LinearMap.id_apply, LinearMap.id_apply, pointEdge_flipArrows, smul_smul,
        ← Units.val_mul, hsign s c hs]) i

/-- Signs with the same products give the same homology. -/
theorem nonempty_pointHomology_equiv_gauge {k : D.Crossing → ZMod 4} {ty : Bool}
    {ε ε' : D.State → D.Crossing → ℤˣ} (h : IsPointSign D k ty ε) (h' : IsPointSign D k ty ε')
    (i j : ℤ) : Nonempty (pointHomology R h i j ≃ₗ[R] pointHomology R h' i j) := by
  have hu : ∀ u : ℤˣ, (u : ℤ) * u = 1 := fun u => by rw [← Units.val_mul, Int.units_mul_self]; rfl
  obtain ⟨η, hη, hrel⟩ := exists_gauge_of_faceProduct_eq (n := D.numCrossings)
    (fun s c => (ε s c : ℤ)) (fun s c => (ε' s c : ℤ)) (fun _ _ => hu _) (fun _ _ => hu _)
    fun s a b hab ha hb => by
      simpa only [Units.val_mul] using (h s a b hab ha hb).trans (h' s a b hab ha hb).symm
  refine nonempty_homologyEquiv_of_involutions (isPointCube_marks D k) (isPointCube_marks D k)
    D.circleOf_surjective (h.isOddSign R) (h'.isOddSign R) j (fun w => η w • LinearMap.id)
    (fun w x hx => ⟨zsmul_mem hx _, ?_⟩) (fun w c hc x _ => ?_) i
  · simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, hη, one_smul]
  · simp only [LinearMap.smul_apply, LinearMap.id_apply, map_zsmul, smul_smul, hrel w c hc]
    congr 1
    linear_combination (-(η (update w c true) * (ε w c : ℤ))) * hη w

/-- **The homology of the cube on arcs does not depend on the choices**: arrows at under darts,
signs with the prescribed products and the convention on ladybug configurations. -/
theorem nonempty_pointHomology_equiv {k k' : D.Crossing → ZMod 4} {ty ty' : Bool}
    {ε ε' : D.State → D.Crossing → ℤˣ} (hk : ∀ c, D.isOver (c, k c) = false)
    (hk' : ∀ c, D.isOver (c, k' c) = false) (h : IsPointSign D k ty ε)
    (h' : IsPointSign D k' ty' ε') (i j : ℤ) :
    Nonempty (pointHomology R h i j ≃ₗ[R] pointHomology R h' i j) := by
  -- one convention
  have same : ∀ {k k' : D.Crossing → ZMod 4} {ty : Bool} {ε ε' : D.State → D.Crossing → ℤˣ},
      (∀ c, D.isOver (c, k c) = false) → (∀ c, D.isOver (c, k' c) = false) →
      ∀ (h : IsPointSign D k ty ε) (h' : IsPointSign D k' ty ε'),
        Nonempty (pointHomology R h i j ≃ₗ[R] pointHomology R h' i j) := by
    intro k k' ty ε ε' hk hk' h h'
    obtain ⟨S, rfl⟩ := exists_flipArrows hk hk'
    obtain ⟨e₁⟩ := nonempty_pointHomology_equiv_flip R h (h.flip S)
      (fun s c _ => by rw [mul_assoc, Int.units_mul_self, mul_one]) i j
    obtain ⟨e₂⟩ := nonempty_pointHomology_equiv_gauge R (h.flip S) h' i j
    exact ⟨e₁.trans e₂⟩
  by_cases hty : ty = ty'
  · subst hty
    exact same hk hk' h h'
  obtain ⟨χ, h1, h2⟩ := D.isPlanar.exists_checkerboard
  obtain rfl : ty' = !ty := by cases ty <;> cases ty' <;> simp_all
  -- the other convention at the arrows reversed on one side of the colouring
  have h'' : IsPointSign D (flipArrows k' (D.checkerState χ)) ty ε' := fun s a b hab ha hb =>
    (h' s a b hab ha hb).trans (pointSquare_not h1 h2 k' ty hab ha hb)
  have hk'' : ∀ c, D.isOver (c, flipArrows k' (D.checkerState χ) c) = false := fun c => by
    unfold flipArrows
    split_ifs
    · rw [LadybugFace.isOver_add_two, hk']
    · rw [add_zero, hk']
  obtain ⟨e₁⟩ := same hk hk'' h h''
  -- as signs for the arrows `k'`
  have hodd : IsOddSign R D.circleOf (tailMark D k') (headMark D k')
      fun s c => ε' s c * flipSign D (D.checkerState χ) s c := by
    intro v a b hab ha hb ω hω
    have key := h''.isOddSign R v a b hab ha hb ω hω
    simpa only [pointEdge_flipArrows, map_zsmul, smul_smul, ← Units.val_mul,
      mul_mul_mul_comm] using key
  obtain ⟨e₂⟩ := nonempty_homologyEquiv_of_involutions (isPointCube_marks D _)
    (isPointCube_marks D k') D.circleOf_surjective (h''.isOddSign R) hodd j
    (fun _ => LinearMap.id) (fun _ _ hx => ⟨hx, rfl⟩)
    (fun s c _ x _ => by
      rw [LinearMap.id_apply, LinearMap.id_apply, pointEdge_flipArrows, smul_smul,
        ← Units.val_mul]) i
  obtain ⟨e₃⟩ := nonempty_homologyEquiv_checkerFlipSign h1 h2 k' hodd (h'.isOddSign R)
    (fun s c _ => by rw [mul_assoc, Int.units_mul_self, mul_one]) i j
  exact ⟨(e₁.trans e₂).trans e₃⟩

/-- A code has the same homology as itself for all choices. -/
theorem samePointHomology_self (X : Σ D : PD, D.Orientation) : SamePointHomology R X X :=
  fun _ _ _ hX _ _ _ hY uX uY i j =>
    nonempty_pointHomology_equiv R uX uY hX hY (rawHeight X i) (rawDegree X j)

/-- **Related codes have the same homology for all choices.** -/
theorem IsPointRelated.samePointHomology {X Y : Σ D : PD, D.Orientation}
    (h : IsPointRelated R X Y) : SamePointHomology R X Y := by
  obtain ⟨kX, tX, εX, hX, kY, tY, εY, hY, uX, uY, e⟩ := h
  intro kX' tX' εX' hX' kY' tY' εY' hY' uX' uY' i j
  obtain ⟨e₁⟩ := nonempty_pointHomology_equiv R uX' uX hX' hX (rawHeight X i) (rawDegree X j)
  obtain ⟨e₂⟩ := e i j
  obtain ⟨e₃⟩ := nonempty_pointHomology_equiv R uY uY' hY hY' (rawHeight Y i) (rawDegree Y j)
  exact ⟨(e₁.trans e₂).trans e₃⟩

end KhovanovOdd
