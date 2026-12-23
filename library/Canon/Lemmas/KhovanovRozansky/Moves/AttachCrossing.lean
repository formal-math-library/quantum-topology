import Canon.Lemmas.KhovanovRozansky.Moves.GlueWiring
import Canon.Lemmas.KhovanovRozansky.Moves.MultiContract

/-!
# Attaching a crossing to a complex over the ends of strands

Let `Y` be a complex of graded factorizations over boundary variables `κ`, and let `a`, `b` be two
boundary variables at which strands leave.  *Attaching a crossing* to `Y` at `a` and `b` glues to
`Y` the complex of a crossing whose incoming strands carry the old variables of `a` (lower left)
and `b` (lower right) and whose outgoing strands carry new variables, which take the names `a`
(upper left) and `b` (upper right): the result is again a complex over `κ`, of the same
potential.  A wiring of a braid is obtained from arcs by attaching its crossings one after the
other (`complexEquiv_wiringComplex_attach`).

## Main definitions

* `KhovanovRozansky.attach`: the complex with a crossing attached.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

variable {κ ν : Type} [DecidableEq κ] {n : ℕ}

/-- The place of the old boundary variables among the variables of an attached crossing: the
variables `a` and `b` become the two incoming variables of the crossing, the others stay on the
boundary. -/
def attachMap (a b : κ) (x : κ) : κ ⊕ Fin 2 :=
  if x = a then Sum.inr 0 else if x = b then Sum.inr 1 else Sum.inl x

/-- The place of the new boundary variables among the variables of a wiring with an attached
crossing: `a` and `b` are the two outgoing variables of the crossing, the others are where they
were. -/
def attachBoundary (a b : κ) (jν : κ → ν) (x : κ) : ν ⊕ Fin 2 :=
  if x = a then Sum.inr 0 else if x = b then Sum.inr 1 else Sum.inl (jν x)

/-- The place of the variables of an attached crossing among the variables of the wiring. -/
def attachGlue (a b : κ) (jν : κ → ν) : κ ⊕ Fin 2 → ν ⊕ Fin 2 :=
  Sum.elim (attachBoundary a b jν) fun c => Sum.inl (jν (if c = 0 then a else b))

/-- The left variable becomes the lower left variable of the crossing. -/
theorem attachMap_left (a b : κ) : attachMap a b a = Sum.inr 0 :=
  if_pos rfl

/-- The right variable becomes the lower right variable of the crossing. -/
theorem attachMap_right {a b : κ} (hab : a ≠ b) : attachMap a b b = Sum.inr 1 := by
  rw [attachMap, if_neg hab.symm, if_pos rfl]

/-- The other variables stay on the boundary. -/
theorem attachMap_of_ne {a b x : κ} (ha : x ≠ a) (hb : x ≠ b) : attachMap a b x = Sum.inl x := by
  rw [attachMap, if_neg ha, if_neg hb]

/-- The new left boundary variable is the upper left variable of the crossing. -/
theorem attachBoundary_left (a b : κ) (jν : κ → ν) : attachBoundary a b jν a = Sum.inr 0 :=
  if_pos rfl

/-- The new right boundary variable is the upper right variable of the crossing. -/
theorem attachBoundary_right {a b : κ} (hab : a ≠ b) (jν : κ → ν) :
    attachBoundary a b jν b = Sum.inr 1 := by
  rw [attachBoundary, if_neg hab.symm, if_pos rfl]

/-- The other boundary variables are where they were. -/
theorem attachBoundary_of_ne {a b x : κ} (ha : x ≠ a) (hb : x ≠ b) (jν : κ → ν) :
    attachBoundary a b jν x = Sum.inl (jν x) := by
  rw [attachBoundary, if_neg ha, if_neg hb]

/-- The old boundary variables have different places among the variables of the crossing. -/
theorem attachMap_injective {a b : κ} (hab : a ≠ b) : Function.Injective (attachMap a b) := by
  intro x y h
  by_cases hxa : x = a
  · by_cases hya : y = a
    · rw [hxa, hya]
    · by_cases hyb : y = b
      · rw [hxa, hyb, attachMap_left, attachMap_right hab] at h
        simp at h
      · rw [hxa, attachMap_left, attachMap_of_ne hya hyb] at h
        simp at h
  · by_cases hxb : x = b
    · by_cases hya : y = a
      · rw [hxb, hya, attachMap_left, attachMap_right hab] at h
        simp at h
      · by_cases hyb : y = b
        · rw [hxb, hyb]
        · rw [hxb, attachMap_right hab, attachMap_of_ne hya hyb] at h
          simp at h
    · by_cases hya : y = a
      · rw [hya, attachMap_left, attachMap_of_ne hxa hxb] at h
        simp at h
      · by_cases hyb : y = b
        · rw [hyb, attachMap_right hab, attachMap_of_ne hxa hxb] at h
          simp at h
        · rw [attachMap_of_ne hxa hxb, attachMap_of_ne hya hyb] at h
          exact Sum.inl_injective h

/-- The new boundary variables have different places in the wiring. -/
theorem attachBoundary_injective {a b : κ} (hab : a ≠ b) {jν : κ → ν}
    (hjν : Function.Injective jν) : Function.Injective (attachBoundary a b jν) := by
  intro x y h
  by_cases hxa : x = a
  · by_cases hya : y = a
    · rw [hxa, hya]
    · by_cases hyb : y = b
      · rw [hxa, hyb, attachBoundary_left, attachBoundary_right hab] at h
        simp at h
      · rw [hxa, attachBoundary_left, attachBoundary_of_ne hya hyb] at h
        simp at h
  · by_cases hxb : x = b
    · by_cases hya : y = a
      · rw [hxb, hya, attachBoundary_left, attachBoundary_right hab] at h
        simp at h
      · by_cases hyb : y = b
        · rw [hxb, hyb]
        · rw [hxb, attachBoundary_right hab, attachBoundary_of_ne hya hyb] at h
          simp at h
    · by_cases hya : y = a
      · rw [hya, attachBoundary_left, attachBoundary_of_ne hxa hxb] at h
        simp at h
      · by_cases hyb : y = b
        · rw [hyb, attachBoundary_right hab, attachBoundary_of_ne hxa hxb] at h
          simp at h
        · rw [attachBoundary_of_ne hxa hxb, attachBoundary_of_ne hya hyb] at h
          exact hjν (Sum.inl_injective h)

/-- An old boundary variable has the same place in the wiring through the wiring below the
crossing and through the crossing. -/
theorem attachGlue_attachMap (a b : κ) (hab : a ≠ b) (jν : κ → ν) (x : κ) :
    attachGlue a b jν (attachMap a b x) = Sum.inl (jν x) := by
  by_cases hxa : x = a
  · rw [hxa, attachMap_left]
    rfl
  · by_cases hxb : x = b
    · rw [hxb, attachMap_right hab]
      rfl
    · rw [attachMap_of_ne hxa hxb]
      exact attachBoundary_of_ne hxa hxb jν

/-- The variables of the attached crossing have different places in the wiring. -/
theorem attachGlue_injective {a b : κ} (hab : a ≠ b) {jν : κ → ν}
    (hjν : Function.Injective jν) : Function.Injective (attachGlue a b jν) := by
  rintro (x | c) (y | d) h
  · exact congrArg Sum.inl (attachBoundary_injective hab hjν h)
  · exfalso
    change attachBoundary a b jν x = Sum.inl (jν (if d = 0 then a else b)) at h
    by_cases hxa : x = a
    · rw [hxa, attachBoundary_left] at h
      simp at h
    · by_cases hxb : x = b
      · rw [hxb, attachBoundary_right hab] at h
        simp at h
      · rw [attachBoundary_of_ne hxa hxb] at h
        have := hjν (Sum.inl_injective h)
        split_ifs at this
        · exact hxa this
        · exact hxb this
  · exfalso
    change Sum.inl (jν (if c = 0 then a else b)) = attachBoundary a b jν y at h
    by_cases hya : y = a
    · rw [hya, attachBoundary_left] at h
      simp at h
    · by_cases hyb : y = b
      · rw [hyb, attachBoundary_right hab] at h
        simp at h
      · rw [attachBoundary_of_ne hya hyb] at h
        have := hjν (Sum.inl_injective h)
        split_ifs at this
        · exact hya this.symm
        · exact hyb this.symm
  · have h' : jν (if c = 0 then a else b) = jν (if d = 0 then a else b) := Sum.inl_injective h
    have h'' := hjν h'
    congr 1
    fin_cases c <;> fin_cases d <;> simp_all

/-- The complex `Y` over the boundary variables `κ` with a crossing of sign `s` attached at the
boundary variables `a` (left) and `b` (right): the incoming strands of the crossing carry the old
variables of `a` and `b`, its outgoing strands the new ones. -/
noncomputable def attach (n : ℕ) (s : Bool) (a b : κ) {w : MvPolynomial κ ℚ}
    (hw : MvPolynomial.rename (attachMap a b) w
        + crossingPotential n (Sum.inl a) (Sum.inl b) (Sum.inr 1) (Sum.inr 0)
      = MvPolynomial.rename Sum.inl w)
    (Y : CochainComplex (GradedFactorization κ n w) ℤ) :
    CochainComplex (GradedFactorization κ n w) ℤ :=
  glueComplex (attachMap a b) Sum.inl Sum.inl_injective
    (crossingComplexB n s (Sum.inl a) (Sum.inl b) (Sum.inr 1) (Sum.inr 0)) hw Y

/-- Attaching a crossing to equivalent complexes gives equivalent complexes. -/
theorem _root_.MatrixFactorization.ComplexEquiv.attach (s : Bool) (a b : κ)
    {w : MvPolynomial κ ℚ}
    (hw : MvPolynomial.rename (attachMap a b) w
        + crossingPotential n (Sum.inl a) (Sum.inl b) (Sum.inr 1) (Sum.inr 0)
      = MvPolynomial.rename Sum.inl w)
    {Y Y' : CochainComplex (GradedFactorization κ n w) ℤ} (h : ComplexEquiv Y Y') :
    ComplexEquiv (KhovanovRozansky.attach n s a b hw Y) (KhovanovRozansky.attach n s a b hw Y') :=
  ComplexEquiv.glueComplex _ _ _ _ hw h

/-- The potential of a wiring with an attached crossing. -/
theorem wiringPiece_attach_fst (s : Bool) {a b : κ} (hab : a ≠ b) (l₁ : List (PieceCode ν))
    (jν : κ → ν) {w : MvPolynomial κ ℚ}
    (hw₁ : (wiringPiece n l₁).1 = MvPolynomial.rename jν w)
    (hw : MvPolynomial.rename (attachMap a b) w
        + crossingPotential n (Sum.inl a) (Sum.inl b) (Sum.inr 1) (Sum.inr 0)
      = MvPolynomial.rename Sum.inl w) :
    (wiringPiece n (l₁.map (PieceCode.map Sum.inl) ++
        [PieceCode.crossing s (Sum.inr 0) (Sum.inr 1) (Sum.inl (jν b)) (Sum.inl (jν a))])).1
      = MvPolynomial.rename (attachBoundary a b jν) w := by
  have h := congrArg (MvPolynomial.rename (attachGlue a b jν)) hw
  rw [map_add, MvPolynomial.rename_rename, MvPolynomial.rename_rename] at h
  have e1 : attachGlue a b jν ∘ attachMap a b = Sum.inl ∘ jν :=
    funext fun x => attachGlue_attachMap a b hab jν x
  have e2 : attachGlue a b jν ∘ Sum.inl = attachBoundary a b jν := rfl
  have e3 : MvPolynomial.rename (attachGlue a b jν)
        (crossingPotential n (Sum.inl a) (Sum.inl b) (Sum.inr 1) (Sum.inr 0))
      = (PieceCode.crossing s (Sum.inr 0) (Sum.inr 1) (Sum.inl (jν b))
          (Sum.inl (jν a)) : PieceCode (ν ⊕ Fin 2)).potential n := by
    have := PieceCode.potential_map (n := n) (attachGlue a b jν)
      (PieceCode.crossing s (Sum.inl a) (Sum.inl b) (Sum.inr 1) (Sum.inr 0))
    refine this.symm.trans ?_
    show (PieceCode.crossing s (attachBoundary a b jν a) (attachBoundary a b jν b) _ _).potential n
      = _
    rw [attachBoundary_left, attachBoundary_right hab]
    rfl
  rw [e1, e2, e3] at h
  rw [wiringPiece_append_fst, wiringPiece_map_fst, hw₁, MvPolynomial.rename_rename, ← h,
    wiringPiece_fst]
  simp

/-- **A wiring with one more crossing on top is the wiring with the crossing attached.**  Let
`l₁` be a wiring over the variables `ν` with boundary `jν : κ → ν`.  The wiring over `ν ⊕ Fin 2`
that consists of `l₁` and a crossing of sign `s` whose incoming strands carry the boundary
variables `jν a` (lower left) and `jν b` (lower right) of `l₁` and whose outgoing strands carry
the two new variables, which replace `a` and `b` on the boundary, has the complex of `l₁` with
the crossing attached. -/
theorem complexEquiv_wiringComplex_attach (s : Bool) {a b : κ} (hab : a ≠ b)
    (l₁ : List (PieceCode ν)) (jν : κ → ν) (hjν : Function.Injective jν) {w : MvPolynomial κ ℚ}
    (hw₁ : (wiringPiece n l₁).1 = MvPolynomial.rename jν w)
    (hw : MvPolynomial.rename (attachMap a b) w
        + crossingPotential n (Sum.inl a) (Sum.inl b) (Sum.inr 1) (Sum.inr 0)
      = MvPolynomial.rename Sum.inl w) :
    ComplexEquiv
      (wiringComplex n (l₁.map (PieceCode.map Sum.inl) ++
        [PieceCode.crossing s (Sum.inr 0) (Sum.inr 1) (Sum.inl (jν b)) (Sum.inl (jν a))])
        (attachBoundary a b jν) w)
      (attach n s a b hw (wiringComplex n l₁ jν w)) := by
  have h := complexEquiv_wiringComplex_glue (n := n) jν (Sum.inl : ν → ν ⊕ Fin 2)
    (attachGlue a b jν) (attachMap a b) (Sum.inl : κ → κ ⊕ Fin 2) Sum.inl_injective
    (attachGlue_injective hab hjν) (attachMap_injective hab) Sum.inl_injective
    (fun x => (attachGlue_attachMap a b hab jν x).symm)
    (fun x => by
      rcases x with x | c
      · exact Or.inl ⟨x, rfl⟩
      · refine Or.inr ?_
        fin_cases c
        · exact ⟨Sum.inl a, attachBoundary_left a b jν⟩
        · exact ⟨Sum.inl b, attachBoundary_right hab jν⟩)
    (fun x y hxy => by
      rcases y with y | c
      · change Sum.inl x = attachBoundary a b jν y at hxy
        by_cases hya : y = a
        · rw [hya, attachBoundary_left] at hxy
          simp at hxy
        · by_cases hyb : y = b
          · rw [hyb, attachBoundary_right hab] at hxy
            simp at hxy
          · rw [attachBoundary_of_ne hya hyb] at hxy
            exact ⟨y, (Sum.inl_injective hxy).symm⟩
      · exact ⟨_, (Sum.inl_injective hxy).symm⟩)
    l₁ [PieceCode.crossing s (Sum.inl a) (Sum.inl b) (Sum.inr 1) (Sum.inr 0)] w w hw₁ hw
  have e : [PieceCode.crossing s (Sum.inl a) (Sum.inl b) (Sum.inr 1) (Sum.inr 0)].map
        (PieceCode.map (attachGlue a b jν))
      = [PieceCode.crossing s (Sum.inr 0) (Sum.inr 1) (Sum.inl (jν b)) (Sum.inl (jν a))] := by
    show [PieceCode.crossing s (attachBoundary a b jν a) (attachBoundary a b jν b) _ _] = _
    rw [attachBoundary_left, attachBoundary_right hab]
    rfl
  rw [e] at h
  exact h

end KhovanovRozansky
