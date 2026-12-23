import Canon.Lemmas.KhovanovRozansky.Moves.AttachCrossing
import Canon.Lemmas.KhovanovRozansky.Moves.BraidMixed

/-!
# Moves II and III on strands, in terms of attached crossings

The wirings of move III for three upward strands with crossings of one sign, and of move II for
two upward strands, are arcs with crossings attached one after the other: the arcs are
contracted, and each crossing is glued on top of the wiring below it.  Hence the two moves
follow from equivalences between complexes of the form `attach … (attach … arcs)`
(`WiringCalculus.wiringBraid_of_attach`, `WiringCalculus.wiringBigonParallel_of_attach`), which
are complexes over the ends of the strands alone.

## Main definitions

* `KhovanovRozansky.strandArcs₃`, `KhovanovRozansky.strandArcs₂`: the complexes of three and of
  two parallel arcs.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

variable {n : ℕ}

/-- The complex of three parallel arcs. -/
noncomputable def strandArcs₃ (n : ℕ) :
    CochainComplex (GradedFactorization (Fin (3 + 3)) n (strandPotential n 3)) ℤ :=
  wiringComplex n [PieceCode.arc (0 : Fin (3 + 3)) 3, .arc 1 4, .arc 2 5] id (strandPotential n 3)

/-- The potential of three strands stays the same when a crossing is attached at the first two
strands. -/
theorem strandPotential_three_attach_left (n : ℕ) :
    MvPolynomial.rename (attachMap (3 : Fin (3 + 3)) 4) (strandPotential n 3)
        + crossingPotential n (Sum.inl 3) (Sum.inl 4) (Sum.inr 1) (Sum.inr 0)
      = MvPolynomial.rename Sum.inl (strandPotential n 3) := by
  simp [strandPotential, Fin.sum_univ_three, attachMap, crossingPotential]
  ring

/-- The potential of three strands stays the same when a crossing is attached at the last two
strands. -/
theorem strandPotential_three_attach_right (n : ℕ) :
    MvPolynomial.rename (attachMap (4 : Fin (3 + 3)) 5) (strandPotential n 3)
        + crossingPotential n (Sum.inl 4) (Sum.inl 5) (Sum.inr 1) (Sum.inr 0)
      = MvPolynomial.rename Sum.inl (strandPotential n 3) := by
  simp [strandPotential, Fin.sum_univ_three, attachMap, crossingPotential]
  ring

/-- The potential of three parallel arcs is the potential of three strands. -/
theorem wiringPiece_strandArcs₃_fst (n : ℕ) :
    (wiringPiece n [PieceCode.arc (0 : Fin (3 + 3)) 3, .arc 1 4, .arc 2 5]).1
      = MvPolynomial.rename id (strandPotential n 3) := by
  rw [wiringPiece_fst]
  simp [strandPotential, Fin.sum_univ_three, PieceCode.potential]
  ring

/-- The variables of a wiring of three arcs with three attached crossings. -/
abbrev AttachVar₃ : Type := ((Fin (3 + 3) ⊕ Fin 2) ⊕ Fin 2) ⊕ Fin 2

/-- The nine variables of the left side of the braid relation among the variables of three arcs
with three attached crossings. -/
def braidLeftVar : Fin 9 → AttachVar₃ :=
  ![.inl (.inl (.inl 0)), .inl (.inl (.inl 1)), .inl (.inl (.inl 2)), .inr 0, .inr 1,
    .inl (.inr 1), .inl (.inl (.inr 0)), .inl (.inl (.inr 1)), .inl (.inr 0)]

/-- The names in the left side of the braid relation of the variables of three arcs with three
attached crossings, the two ends of every arc having the same name. -/
def braidLeftName : AttachVar₃ → Fin 9 :=
  Sum.elim (Sum.elim (Sum.elim ![0, 1, 2, 0, 1, 2] ![6, 7]) ![8, 5]) ![3, 4]

/-- The left side of the braid relation, for crossings of one sign, is three arcs with crossings
attached in the positions `(1, 2)`, `(2, 3)`, `(1, 2)`: the three arcs are contracted. -/
theorem WiringCalculus.complexEquiv_braidLeft_attach (C : WiringCalculus n) (s : Bool) :
    ComplexEquiv
      (wiringComplex n
        [PieceCode.crossing s (6 : Fin 9) 7 1 0, .crossing s 8 5 2 7, .crossing s 3 4 8 6]
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 9) (strandPotential n 3))
      (attach n s 3 4 (strandPotential_three_attach_left n)
        (attach n s 4 5 (strandPotential_three_attach_right n)
          (attach n s 3 4 (strandPotential_three_attach_left n) (strandArcs₃ n)))) := by
  have h34 : (3 : Fin (3 + 3)) ≠ 4 := by decide
  have h45 : (4 : Fin (3 + 3)) ≠ 5 := by decide
  have hw0 := wiringPiece_strandArcs₃_fst n
  have hw1 := wiringPiece_attach_fst s h34 _ id hw0 (strandPotential_three_attach_left n)
  have hj1 := attachBoundary_injective h34 (jν := (id : Fin (3 + 3) → Fin (3 + 3)))
    Function.injective_id
  have hw2 := wiringPiece_attach_fst s h45 _ _ hw1 (strandPotential_three_attach_right n)
  have hj2 := attachBoundary_injective h45 hj1
  have hw3 := wiringPiece_attach_fst s h34 _ _ hw2 (strandPotential_three_attach_left n)
  have e1 := complexEquiv_wiringComplex_attach s h34 _ id Function.injective_id hw0
    (strandPotential_three_attach_left n)
  have e2 := complexEquiv_wiringComplex_attach s h45 _ _ hj1 hw1
    (strandPotential_three_attach_right n)
  have e3 := complexEquiv_wiringComplex_attach s h34 _ _ hj2 hw2
    (strandPotential_three_attach_left n)
  refine ComplexEquiv.trans ?_ (e3.trans ((e2.trans (e1.attach s 4 5 _)).attach s 3 4 _))
  have hb : braidLeftVar ∘ (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 9)
      = attachBoundary 3 4 (attachBoundary 4 5 (attachBoundary 3 4 id)) := by decide
  rw [← hb] at hw3 ⊢
  refine (C.complexEquiv_of_contracted braidLeftVar (by decide) braidLeftName (by decide)
    [.inl (.inl (.inl 3)), .inl (.inl (.inl 4)), .inl (.inl (.inl 5))] (by decide)
    (by simp only [List.mem_cons, List.mem_nil_iff, or_false]; decide)
    (fun x => braidLeftVar (braidLeftName x)) (fun _ => true) (by decide)
    (by
      intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> decide) _ (by decide) _
    [PieceCode.crossing s (.inl (.inl (.inr 0))) (.inl (.inl (.inr 1))) (.inl (.inl (.inl 4)))
        (.inl (.inl (.inl 3))),
      .crossing s (.inl (.inr 0)) (.inl (.inr 1)) (.inl (.inl (.inl 5))) (.inl (.inl (.inr 1))),
      .crossing s (.inr 0) (.inr 1) (.inl (.inr 0)) (.inl (.inl (.inr 0)))]
    _ _ (List.Perm.of_eq rfl) (List.Perm.of_eq rfl) hw3).symm

/-- The nine variables of the right side of the braid relation among the variables of three arcs
with three attached crossings. -/
def braidRightVar : Fin 9 → AttachVar₃ :=
  ![.inl (.inl (.inl 0)), .inl (.inl (.inl 1)), .inl (.inl (.inl 2)), .inl (.inr 0), .inr 0,
    .inr 1, .inl (.inl (.inr 0)), .inl (.inl (.inr 1)), .inl (.inr 1)]

/-- The names in the right side of the braid relation of the variables of three arcs with three
attached crossings, the two ends of every arc having the same name. -/
def braidRightName : AttachVar₃ → Fin 9 :=
  Sum.elim (Sum.elim (Sum.elim ![0, 1, 2, 0, 1, 2] ![6, 7]) ![3, 8]) ![4, 5]

/-- The right side of the braid relation, for crossings of one sign, is three arcs with
crossings attached in the positions `(2, 3)`, `(1, 2)`, `(2, 3)`: the three arcs are
contracted. -/
theorem WiringCalculus.complexEquiv_braidRight_attach (C : WiringCalculus n) (s : Bool) :
    ComplexEquiv
      (wiringComplex n
        [PieceCode.crossing s (6 : Fin 9) 7 2 1, .crossing s 3 8 6 0, .crossing s 4 5 7 8]
        (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 9) (strandPotential n 3))
      (attach n s 4 5 (strandPotential_three_attach_right n)
        (attach n s 3 4 (strandPotential_three_attach_left n)
          (attach n s 4 5 (strandPotential_three_attach_right n) (strandArcs₃ n)))) := by
  have h34 : (3 : Fin (3 + 3)) ≠ 4 := by decide
  have h45 : (4 : Fin (3 + 3)) ≠ 5 := by decide
  have hw0 := wiringPiece_strandArcs₃_fst n
  have hw1 := wiringPiece_attach_fst s h45 _ id hw0 (strandPotential_three_attach_right n)
  have hj1 := attachBoundary_injective h45 (jν := (id : Fin (3 + 3) → Fin (3 + 3)))
    Function.injective_id
  have hw2 := wiringPiece_attach_fst s h34 _ _ hw1 (strandPotential_three_attach_left n)
  have hj2 := attachBoundary_injective h34 hj1
  have hw3 := wiringPiece_attach_fst s h45 _ _ hw2 (strandPotential_three_attach_right n)
  have e1 := complexEquiv_wiringComplex_attach s h45 _ id Function.injective_id hw0
    (strandPotential_three_attach_right n)
  have e2 := complexEquiv_wiringComplex_attach s h34 _ _ hj1 hw1
    (strandPotential_three_attach_left n)
  have e3 := complexEquiv_wiringComplex_attach s h45 _ _ hj2 hw2
    (strandPotential_three_attach_right n)
  refine ComplexEquiv.trans ?_ (e3.trans ((e2.trans (e1.attach s 3 4 _)).attach s 4 5 _))
  have hb : braidRightVar ∘ (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 9)
      = attachBoundary 4 5 (attachBoundary 3 4 (attachBoundary 4 5 id)) := by decide
  rw [← hb] at hw3 ⊢
  refine (C.complexEquiv_of_contracted braidRightVar (by decide) braidRightName (by decide)
    [.inl (.inl (.inl 3)), .inl (.inl (.inl 4)), .inl (.inl (.inl 5))] (by decide)
    (by simp only [List.mem_cons, List.mem_nil_iff, or_false]; decide)
    (fun x => braidRightVar (braidRightName x)) (fun _ => true) (by decide)
    (by
      intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> decide) _ (by decide) _
    [PieceCode.crossing s (.inl (.inl (.inr 0))) (.inl (.inl (.inr 1))) (.inl (.inl (.inl 5)))
        (.inl (.inl (.inl 4))),
      .crossing s (.inl (.inr 0)) (.inl (.inr 1)) (.inl (.inl (.inr 0))) (.inl (.inl (.inl 3))),
      .crossing s (.inr 0) (.inr 1) (.inl (.inl (.inr 1))) (.inl (.inr 1))]
    _ _ (List.Perm.of_eq rfl) (List.Perm.of_eq rfl) hw3).symm

/-- **Move III for crossings of one sign, from attached crossings.**  If attaching three
crossings of one sign to three arcs in the positions `(1, 2)`, `(2, 3)`, `(1, 2)` and in the
positions `(2, 3)`, `(1, 2)`, `(2, 3)` gives equivalent complexes, then move III holds for the
wirings of three strands with crossings of one sign. -/
theorem WiringCalculus.wiringBraid_of_attach (C : WiringCalculus n)
    (h : ∀ s : Bool, ComplexEquiv
      (attach n s 3 4 (strandPotential_three_attach_left n)
        (attach n s 4 5 (strandPotential_three_attach_right n)
          (attach n s 3 4 (strandPotential_three_attach_left n) (strandArcs₃ n))))
      (attach n s 4 5 (strandPotential_three_attach_right n)
        (attach n s 3 4 (strandPotential_three_attach_left n)
          (attach n s 4 5 (strandPotential_three_attach_right n) (strandArcs₃ n))))) :
    WiringBraid n := by
  intro s
  rw [castLE_six_nine]
  exact ((C.complexEquiv_braidLeft_attach s).trans (h s)).trans
    (C.complexEquiv_braidRight_attach s).symm

/-! ### Two strands -/

/-- The complex of two parallel arcs. -/
noncomputable def strandArcs₂ (n : ℕ) :
    CochainComplex (GradedFactorization (Fin (2 + 2)) n (strandPotential n 2)) ℤ :=
  wiringComplex n [PieceCode.arc (0 : Fin (2 + 2)) 2, .arc 1 3] id (strandPotential n 2)

/-- The potential of two strands stays the same when a crossing is attached. -/
theorem strandPotential_two_attach (n : ℕ) :
    MvPolynomial.rename (attachMap (2 : Fin (2 + 2)) 3) (strandPotential n 2)
        + crossingPotential n (Sum.inl 2) (Sum.inl 3) (Sum.inr 1) (Sum.inr 0)
      = MvPolynomial.rename Sum.inl (strandPotential n 2) := by
  simp [strandPotential, Fin.sum_univ_two, attachMap, crossingPotential]
  ring

/-- The potential of two parallel arcs is the potential of two strands. -/
theorem wiringPiece_strandArcs₂_fst (n : ℕ) :
    (wiringPiece n [PieceCode.arc (0 : Fin (2 + 2)) 2, .arc 1 3]).1
      = MvPolynomial.rename id (strandPotential n 2) := by
  rw [wiringPiece_fst]
  simp [strandPotential, Fin.sum_univ_two, PieceCode.potential]
  ring

/-- The variables of a wiring of two arcs with two attached crossings. -/
abbrev AttachVar₂ : Type := (Fin (2 + 2) ⊕ Fin 2) ⊕ Fin 2

/-- The six variables of two crossings on two strands among the variables of two arcs with two
attached crossings. -/
def bigonVar : Fin 6 → AttachVar₂ :=
  ![.inl (.inl 0), .inl (.inl 1), .inr 0, .inr 1, .inl (.inr 0), .inl (.inr 1)]

/-- The names among six variables of the variables of two arcs with two attached crossings, the
two ends of every arc having the same name. -/
def bigonName : AttachVar₂ → Fin 6 :=
  Sum.elim (Sum.elim ![0, 1, 0, 1] ![4, 5]) ![2, 3]

/-- Two crossings of opposite signs on two upward strands are two arcs with the two crossings
attached: the two arcs are contracted. -/
theorem WiringCalculus.complexEquiv_bigon_attach (C : WiringCalculus n) (s : Bool) :
    ComplexEquiv
      (wiringComplex n [PieceCode.crossing s (4 : Fin 6) 5 1 0, .crossing (!s) 2 3 5 4]
        (![0, 1, 2, 3] : Fin 4 → Fin 6) (strandPotential n 2))
      (attach n (!s) 2 3 (strandPotential_two_attach n)
        (attach n s 2 3 (strandPotential_two_attach n) (strandArcs₂ n))) := by
  have h23 : (2 : Fin (2 + 2)) ≠ 3 := by decide
  have hw0 := wiringPiece_strandArcs₂_fst n
  have hw1 := wiringPiece_attach_fst s h23 _ id hw0 (strandPotential_two_attach n)
  have hj1 := attachBoundary_injective h23 (jν := (id : Fin (2 + 2) → Fin (2 + 2)))
    Function.injective_id
  have hw2 := wiringPiece_attach_fst (!s) h23 _ _ hw1 (strandPotential_two_attach n)
  have e1 := complexEquiv_wiringComplex_attach s h23 _ id Function.injective_id hw0
    (strandPotential_two_attach n)
  have e2 := complexEquiv_wiringComplex_attach (!s) h23 _ _ hj1 hw1
    (strandPotential_two_attach n)
  refine ComplexEquiv.trans ?_ (e2.trans (e1.attach (!s) 2 3 _))
  have hb : bigonVar ∘ (![0, 1, 2, 3] : Fin 4 → Fin 6)
      = attachBoundary 2 3 (attachBoundary 2 3 id) := by decide
  rw [← hb] at hw2 ⊢
  refine (C.complexEquiv_of_contracted bigonVar (by decide) bigonName (by decide)
    [.inl (.inl 2), .inl (.inl 3)] (by decide)
    (by simp only [List.mem_cons, List.mem_nil_iff, or_false]; decide)
    (fun x => bigonVar (bigonName x)) (fun _ => true) (by decide)
    (by
      intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx ⊢
      rcases hx with rfl | rfl <;> decide) _ (by decide) _
    [PieceCode.crossing s (.inl (.inr 0)) (.inl (.inr 1)) (.inl (.inl 3)) (.inl (.inl 2)),
      .crossing (!s) (.inr 0) (.inr 1) (.inl (.inr 1)) (.inl (.inr 0))]
    _ _ (List.Perm.of_eq rfl) (List.Perm.of_eq rfl) hw2).symm

/-- **Move II for two upward strands, from attached crossings.**  If attaching two crossings of
opposite signs to two arcs gives a complex equivalent to that of the two arcs, then move II
holds for the wirings of two strands with the same direction. -/
theorem WiringCalculus.wiringBigonParallel_of_attach (C : WiringCalculus n)
    (h : ∀ s : Bool, ComplexEquiv
      (attach n (!s) 2 3 (strandPotential_two_attach n)
        (attach n s 2 3 (strandPotential_two_attach n) (strandArcs₂ n)))
      (strandArcs₂ n)) :
    WiringBigonParallel n := by
  intro s
  rw [castLE_four_six]
  exact (C.complexEquiv_bigon_attach s).trans (h s)

end KhovanovRozansky
