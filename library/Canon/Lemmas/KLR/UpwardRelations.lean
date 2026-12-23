import Canon.Lemmas.KLR.HalfTurn

/-!
# The quiver Hecke relations on upward strands

The half turns of the quiver Hecke relations on downward strands are those on upward strands.  So
the latter lie in every ideal that contains the former and the relations of biadjunction.
-/

noncomputable section

open CategoryTheory

namespace KLR

variable {I : Type*} {k : Type*} [CommRing k] {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {C : Matrix I I ℤ} {D : C.RootDatum X Y}
  {R : X → ∀ {w w' : Word I}, LocalHom k w w' → Prop}

section Upward

variable {S : D.SymmetrizedForm} {P : QParameters S k}
  (hR : ∀ {L : X} {w w' : Word I} {r : LocalHom k w w'}, AdjunctionRelation P r → R L r)
  (hQ : ∀ {L : X} {w w' : Word I} {r : LocalHom k w w'}, QuiverHeckeRelation P r →
    (∀ a ∈ w, a.2 = -1) → R L r)

include hR hQ

omit hR hQ in
/-- On downward strands the crossing of the quiver Hecke relations has no factor. -/
theorem heckeCrossing_down (i j : I) (u v : Word I) {w w' : Word I}
    (hb : u ++ [(i, -1), (j, -1)] ++ v = w) (ht : u ++ [(j, -1), (i, -1)] ++ v = w') :
    heckeCrossing P (-1) u i j v hb ht =
      lin k (gBetween u (.crossing (i, -1) (j, -1)) v hb ht) := by
  rw [heckeCrossing, crossingScalar, if_neg (by decide), one_smul]

omit hR hQ in
/-- A slide relation does not depend on an invertible factor of the crossing. -/
theorem slide_of_unit {L : X} {w w' : Word I} {a : LocalHom k w w} {b : LocalHom k w' w'}
    {x : LocalHom k w w'} {t c : k} (ht : IsUnit t)
    (h : InIdeal D R L (a ≫ (t • x) - (t • x) ≫ b)) :
    InIdeal D R L ((c • x) ≫ b - a ≫ (c • x)) := by
  obtain ⟨t, rfl⟩ := ht
  have h' := InIdeal.smul (-(c * ↑t⁻¹)) h
  rw [Linear.smul_comp, Linear.comp_smul, ← smul_sub, smul_smul, neg_mul, mul_assoc,
    Units.inv_mul, mul_one, neg_smul, ← smul_neg, neg_sub] at h'
  rwa [Linear.smul_comp, Linear.comp_smul, ← smul_sub]

/-- The first slide relation on upward strands. -/
theorem upward_slideLeft (ht : ∀ {i j : I}, i ≠ j → IsUnit (P.t i j)) (L : X) (i j : I) :
    InIdeal D R L
      (((heckeCrossing P 1 [] i j [] : LocalHom k [(i, 1), (j, 1)] [(j, 1), (i, 1)]) ≫
          lin k (gAt [(j, 1)] (.dot (i, 1)) []) : LocalHom k [(i, 1), (j, 1)] [(j, 1), (i, 1)]) -
        (lin k (gAt [] (.dot (i, 1)) [(j, 1)]) : LocalHom k [(i, 1), (j, 1)] [(i, 1), (j, 1)]) ≫
          (heckeCrossing P 1 [] i j [] : LocalHom k [(i, 1), (j, 1)] [(j, 1), (i, 1)]) -
        crossingIdentity 1 i j) := by
  have hc := isHalfTurn_crossing (R := R) hR i j
  have h1 := (hc.comp (isHalfTurn_dot_second (R := R) hR j i)).sub
    ((isHalfTurn_dot_first (R := R) hR i j).comp hc)
  have h0 : ∀ L', InIdeal D R L' _ := fun L' =>
    .rel (hQ (L := L') (QuiverHeckeRelation.slideLeft (P := P) (-1) i j) (by simp))
  by_cases hij : i = j
  · subst hij
    simp only [heckeCrossing_down, crossingIdentity, dite_true, eqToHom_refl] at h0
    have h3 := (h1.sub (isHalfTurn_id (lin k (cupTwo i i)))).inIdeal_two hR h0 L
    rw [show P.t i i = 1 from if_pos rfl, one_smul] at h3
    have e : heckeCrossing P 1 [] i i [] =
        -lin k (w := [(i, 1), (i, 1)]) (w' := [(i, 1), (i, 1)])
          (gAt [] (.crossing (i, 1) (i, 1)) []) := by
      rw [heckeCrossing, crossingScalar, if_pos rfl, if_pos rfl, neg_one_smul]
      rfl
    rw [e, crossingIdentity, dif_pos rfl, eqToHom_refl, Preadditive.neg_comp, Preadditive.comp_neg,
      neg_sub_neg]
    exact h3
  · simp only [heckeCrossing_down, crossingIdentity, dif_neg hij, sub_zero] at h0
    rw [crossingIdentity, dif_neg hij, sub_zero]
    exact slide_of_unit (ht (Ne.symm hij)) (h1.inIdeal_two hR h0 L)

/-- The second slide relation on upward strands. -/
theorem upward_slideRight (ht : ∀ {i j : I}, i ≠ j → IsUnit (P.t i j)) (L : X) (i j : I) :
    InIdeal D R L
      (((heckeCrossing P 1 [] i j [] : LocalHom k [(i, 1), (j, 1)] [(j, 1), (i, 1)]) ≫
          lin k (gAt [] (.dot (j, 1)) [(i, 1)]) : LocalHom k [(i, 1), (j, 1)] [(j, 1), (i, 1)]) -
        (lin k (gAt [(i, 1)] (.dot (j, 1)) []) : LocalHom k [(i, 1), (j, 1)] [(i, 1), (j, 1)]) ≫
          (heckeCrossing P 1 [] i j [] : LocalHom k [(i, 1), (j, 1)] [(j, 1), (i, 1)]) +
        crossingIdentity 1 i j) := by
  have hc := isHalfTurn_crossing (R := R) hR i j
  have h1 := (hc.comp (isHalfTurn_dot_first (R := R) hR j i)).sub
    ((isHalfTurn_dot_second (R := R) hR i j).comp hc)
  have h0 : ∀ L', InIdeal D R L' _ := fun L' =>
    .rel (hQ (L := L') (QuiverHeckeRelation.slideRight (P := P) (-1) i j) (by simp))
  by_cases hij : i = j
  · subst hij
    simp only [heckeCrossing_down, crossingIdentity, dite_true, eqToHom_refl] at h0
    have h3 := (h1.add (isHalfTurn_id (lin k (cupTwo i i)))).inIdeal_two hR h0 L
    rw [show P.t i i = 1 from if_pos rfl, one_smul] at h3
    have e : heckeCrossing P 1 [] i i [] =
        -lin k (w := [(i, 1), (i, 1)]) (w' := [(i, 1), (i, 1)])
          (gAt [] (.crossing (i, 1) (i, 1)) []) := by
      rw [heckeCrossing, crossingScalar, if_pos rfl, if_pos rfl, neg_one_smul]
      rfl
    rw [e, crossingIdentity, dif_pos rfl, eqToHom_refl, Preadditive.neg_comp, Preadditive.comp_neg,
      neg_sub_neg]
    exact h3
  · simp only [heckeCrossing_down, crossingIdentity, dif_neg hij, add_zero] at h0
    rw [crossingIdentity, dif_neg hij, add_zero]
    exact slide_of_unit (ht (Ne.symm hij)) (h1.inIdeal_two hR h0 L)

omit hR hQ in
/-- The product of the two factors of an upward double crossing. -/
theorem crossingScalar_mul_comm (i j : I) :
    crossingScalar P 1 i j * crossingScalar P 1 j i = P.t j i * P.t i j := by
  by_cases h : i = j
  · subst h
    simp [crossingScalar, QParameters.t]
  · simp [crossingScalar, h, Ne.symm h, mul_comm]

/-- The quadratic relation on upward strands. -/
theorem upward_quadratic (L : X) (i j : I) :
    InIdeal D R L
      ((heckeCrossing P 1 [] i j [] : LocalHom k [(i, 1), (j, 1)] [(j, 1), (i, 1)]) ≫
        heckeCrossing P 1 [] j i [] - polyDots 1 i j (P.Q i j)) := by
  have h1 := ((isHalfTurn_crossing (R := R) hR j i).comp (isHalfTurn_crossing (R := R) hR i j)).sub
    (isHalfTurn_polyDots (R := R) hR j i (P.Q j i))
  have h0 : ∀ L', InIdeal D R L' _ := fun L' =>
    .rel (hQ (L := L') (QuiverHeckeRelation.quadratic (P := P) (-1) j i) (by simp))
  simp only [heckeCrossing_down] at h0
  have h3 := h1.inIdeal_two hR h0 L
  rw [← P.Q_swap] at h3
  have e : ∀ {x : LocalHom k [(i, 1), (j, 1)] [(j, 1), (i, 1)]}
      {y : LocalHom k [(j, 1), (i, 1)] [(i, 1), (j, 1)]},
      (crossingScalar P 1 i j • x) ≫ (crossingScalar P 1 j i • y) =
        (P.t j i • x) ≫ (P.t i j • y) := fun {x y} => by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, crossingScalar_mul_comm, ← smul_smul,
      ← Linear.comp_smul, ← Linear.smul_comp]
  rw [heckeCrossing, heckeCrossing, e]
  exact h3

omit hR hQ in
/-- Scalars in a composite of three factors. -/
theorem smul_comp_three {w₀ w₁ w₂ w₃ : Word I} (a b c : k) (x : LocalHom k w₀ w₁)
    (y : LocalHom k w₁ w₂) (z : LocalHom k w₂ w₃) :
    (a • x) ≫ (b • y) ≫ (c • z) = (a * b * c) • (x ≫ y ≫ z) := by
  rw [Linear.smul_comp, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, Linear.comp_smul,
    smul_smul, smul_smul, mul_assoc]

omit hR hQ in
/-- A braid relation does not depend on invertible factors of the crossings. -/
theorem braid_of_unit {L : X} {w w' u₁ u₂ v₁ v₂ : Word I} {x₁ : LocalHom k w u₁}
    {x₂ : LocalHom k u₁ u₂} {x₃ : LocalHom k u₂ w'} {y₁ : LocalHom k w v₁} {y₂ : LocalHom k v₁ v₂}
    {y₃ : LocalHom k v₂ w'} {t₁ t₂ t₃ c₁ c₂ c₃ : k} (h₁ : IsUnit t₁) (h₂ : IsUnit t₂)
    (h₃ : IsUnit t₃)
    (h : InIdeal D R L
      (((t₁ • y₁) ≫ (t₂ • y₂)) ≫ (t₃ • y₃) - ((t₃ • x₁) ≫ (t₂ • x₂)) ≫ (t₁ • x₃))) :
    InIdeal D R L ((c₃ • x₁) ≫ (c₂ • x₂) ≫ (c₁ • x₃) - (c₁ • y₁) ≫ (c₂ • y₂) ≫ (c₃ • y₃)) := by
  obtain ⟨t, ht⟩ := (h₁.mul h₂).mul h₃
  have h' := InIdeal.smul (-(c₁ * c₂ * c₃ * ↑t⁻¹)) h
  rw [Category.assoc, Category.assoc, smul_comp_three, smul_comp_three,
    show t₃ * t₂ * t₁ = t₁ * t₂ * t₃ by ring, ← ht, ← smul_sub, smul_smul, neg_mul, mul_assoc,
    Units.inv_mul, mul_one, neg_smul, ← smul_neg, neg_sub] at h'
  rwa [smul_comp_three, smul_comp_three, show c₃ * c₂ * c₁ = c₁ * c₂ * c₃ by ring, ← smul_sub]

/-- The braid relation on upward strands, without correction. -/
theorem upward_braid (ht : ∀ {i j : I}, i ≠ j → IsUnit (P.t i j)) (L : X) (i j l : I)
    (h : ¬(i = l ∧ i ≠ j)) :
    InIdeal D R L
      ((heckeCrossing P 1 [(i, 1)] j l [] :
          LocalHom k [(i, 1), (j, 1), (l, 1)] [(i, 1), (l, 1), (j, 1)]) ≫
          (heckeCrossing P 1 [] i l [(j, 1)] : LocalHom k _ [(l, 1), (i, 1), (j, 1)]) ≫
          (heckeCrossing P 1 [(l, 1)] i j [] : LocalHom k _ [(l, 1), (j, 1), (i, 1)]) -
        (heckeCrossing P 1 [] i j [(l, 1)] :
          LocalHom k [(i, 1), (j, 1), (l, 1)] [(j, 1), (i, 1), (l, 1)]) ≫
          (heckeCrossing P 1 [(j, 1)] i l [] : LocalHom k _ [(j, 1), (l, 1), (i, 1)]) ≫
          (heckeCrossing P 1 [] j l [(i, 1)] : LocalHom k _ [(l, 1), (j, 1), (i, 1)])) := by
  have ht' : ∀ a b : I, IsUnit (P.t a b) := fun a b => by
    by_cases hab : a = b
    · rw [QParameters.t, if_pos hab]
      exact isUnit_one
    · exact ht hab
  have h1 := ((isHalfTurn_crossing_second (R := R) hR i j l).comp
    ((isHalfTurn_crossing_first (R := R) hR i l j).comp
      (isHalfTurn_crossing_second (R := R) hR l i j))).sub
    ((isHalfTurn_crossing_first (R := R) hR i j l).comp
    ((isHalfTurn_crossing_second (R := R) hR j i l).comp
      (isHalfTurn_crossing_first (R := R) hR j l i)))
  have h0 : ∀ L', InIdeal D R L' _ := fun L' =>
    .rel (hQ (L := L') (QuiverHeckeRelation.braid (P := P) (-1) i j l h) (by simp))
  simp only [heckeCrossing_down] at h0
  exact braid_of_unit (ht' j i) (ht' l i) (ht' l j) (h1.inIdeal_three hR h0 L)

/-- The braid relation on upward strands, with its correction. -/
theorem upward_braidCorr (L : X) (i j : I) (h : i ≠ j) :
    InIdeal D R L
      ((heckeCrossing P 1 [(i, 1)] j i [] :
          LocalHom k [(i, 1), (j, 1), (i, 1)] [(i, 1), (i, 1), (j, 1)]) ≫
          (heckeCrossing P 1 [] i i [(j, 1)] : LocalHom k _ [(i, 1), (i, 1), (j, 1)]) ≫
          (heckeCrossing P 1 [(i, 1)] i j [] : LocalHom k _ [(i, 1), (j, 1), (i, 1)]) -
        (heckeCrossing P 1 [] i j [(i, 1)] :
          LocalHom k [(i, 1), (j, 1), (i, 1)] [(j, 1), (i, 1), (i, 1)]) ≫
          (heckeCrossing P 1 [(j, 1)] i i [] : LocalHom k _ [(j, 1), (i, 1), (i, 1)]) ≫
          (heckeCrossing P 1 [] j i [(i, 1)] : LocalHom k _ [(i, 1), (j, 1), (i, 1)]) -
        braidCorrection 1 i j (P.Q i j)) := by
  have h1 := (((isHalfTurn_crossing_second (R := R) hR i j i).comp
    ((isHalfTurn_crossing_first (R := R) hR i i j).comp
      (isHalfTurn_crossing_second (R := R) hR i i j))).sub
    ((isHalfTurn_crossing_first (R := R) hR i j i).comp
    ((isHalfTurn_crossing_second (R := R) hR j i i).comp
      (isHalfTurn_crossing_first (R := R) hR j i i)))).sub
    (isHalfTurn_braidCorrection (R := R) hR i j (P.Q i j))
  have h0 : ∀ L', InIdeal D R L' _ := fun L' =>
    .rel (hQ (L := L') (QuiverHeckeRelation.braidCorr (P := P) (-1) i j h) (by simp))
  simp only [heckeCrossing_down] at h0
  have h3 := h1.inIdeal_three hR h0 L
  have e : ∀ {u₁ u₂ v₁ v₂ w w' : Word I} {x₁ : LocalHom k w u₁} {x₂ : LocalHom k u₁ u₂}
      {x₃ : LocalHom k u₂ w'} {y₁ : LocalHom k w v₁} {y₂ : LocalHom k v₁ v₂}
      {y₃ : LocalHom k v₂ w'},
      (crossingScalar P 1 j i • x₁) ≫ (crossingScalar P 1 i i • x₂) ≫
          (crossingScalar P 1 i j • x₃) -
        (crossingScalar P 1 i j • y₁) ≫ (crossingScalar P 1 i i • y₂) ≫
          (crossingScalar P 1 j i • y₃) =
      ((P.t j i • y₁) ≫ (P.t i i • y₂)) ≫ (P.t i j • y₃) -
        ((P.t i j • x₁) ≫ (P.t i i • x₂)) ≫ (P.t j i • x₃) := fun {_ _ _ _ _ _ _ _ _ _ _ _} => by
    rw [Category.assoc, Category.assoc, smul_comp_three, smul_comp_three, smul_comp_three,
      smul_comp_three, show P.t i i = 1 from if_pos rfl,
      show crossingScalar P 1 i i = -1 by simp [crossingScalar],
      show crossingScalar P 1 i j = P.t i j by simp [crossingScalar, h],
      show crossingScalar P 1 j i = P.t j i by simp [crossingScalar, h.symm]]
    module
  rw [heckeCrossing, heckeCrossing, heckeCrossing, heckeCrossing, heckeCrossing, heckeCrossing, e]
  exact h3

/-- Every quiver Hecke relation lies in the ideal of the relations of biadjunction and the quiver
Hecke relations on downward strands. -/
theorem QuiverHeckeRelation.inIdeal (ht : ∀ {i j : I}, i ≠ j → IsUnit (P.t i j)) (L : X)
    {w w' : Word I} {r : LocalHom k w w'} (h : QuiverHeckeRelation P r) : InIdeal D R L r := by
  have hd := hQ (L := L) h
  cases h with
  | slideLeft s i j =>
    obtain rfl | rfl := Int.units_eq_one_or s
    · exact upward_slideLeft hR hQ ht L i j
    · exact .rel (hd (by simp))
  | slideRight s i j =>
    obtain rfl | rfl := Int.units_eq_one_or s
    · exact upward_slideRight hR hQ ht L i j
    · exact .rel (hd (by simp))
  | quadratic s i j =>
    obtain rfl | rfl := Int.units_eq_one_or s
    · exact upward_quadratic hR hQ L i j
    · exact .rel (hd (by simp))
  | braid s i j l h =>
    obtain rfl | rfl := Int.units_eq_one_or s
    · exact upward_braid hR hQ ht L i j l h
    · exact .rel (hd (by simp))
  | braidCorr s i j h =>
    obtain rfl | rfl := Int.units_eq_one_or s
    · exact upward_braidCorr hR hQ L i j h
    · exact .rel (hd (by simp))

end Upward

end KLR
