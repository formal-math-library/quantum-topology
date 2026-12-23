/-
Relabelled tangle diagrams have the same dart wiring, up to the names of the variables and the
order of the factors.
-/
import Canon.Lemmas.KhovanovRozansky.MarkAdjacency
import Canon.Lemmas.KhovanovRozansky.Wiring

/-!
# The dart wiring of a relabelled diagram

Two oriented tangle diagrams that differ by a bijection `e` of their crossings and rotations `r`
of the darts at each crossing, the end points being fixed and the arcs, the strands in front and
the directions being carried, have the same dart wiring: the bijection of the darts sends the
list of factors of the first to a permutation of the list of factors of the second.

## Main results

* `KhovanovRozansky.dartEquiv e r`: the bijection of the darts.
* `KhovanovRozansky.outIndex_dartEquiv`, `KhovanovRozansky.map_crossingCode`: the code of a
  crossing goes to the code of its image.
* `KhovanovRozansky.dartCodes_map_dartEquiv_perm`: the dart wiring goes to a permutation of the
  dart wiring.
* `KhovanovRozansky.complexEquiv_dartComplex_of_relabel`: the complexes of the dart wirings are
  equivalent, given that the complex of a wiring is kept by a bijection of the variables and by
  a permutation of the factors.
-/

open MatrixFactorization

namespace KhovanovRozansky

variable {a b : ℕ}

/-- The list of all darts of a diagram has no repetition. -/
theorem nodup_allDarts (D : TangleB.RawPD a b) : (Raw.allDarts D).Nodup := by
  have hlen : (Raw.allDarts D).length = Fintype.card D.Dart := by
    have h4 : ∀ l : List (List D.Dart), (∀ x ∈ l, x.length = 4) →
        l.flatten.length = 4 * l.length := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons x l ih =>
        intro h
        rw [List.flatten_cons, List.length_append, h x List.mem_cons_self,
          ih fun y hy => h y (List.mem_cons_of_mem _ hy), List.length_cons]
        ring
    unfold Raw.allDarts
    rw [List.length_append, List.length_append, List.length_ofFn, List.length_ofFn,
      h4 _ (by
        intro x hx
        obtain ⟨c, rfl⟩ := (List.mem_ofFn' _ _).1 hx
        rfl),
      List.length_ofFn]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    ring
  have huniv : (Raw.allDarts D).toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun d => List.mem_toFinset.2 (Raw.mem_allDarts D d)
  have hcard : (Raw.allDarts D).toFinset.card = (Raw.allDarts D).length := by
    rw [huniv, Finset.card_univ, hlen]
  exact Multiset.toFinset_card_eq_card_iff_nodup.1 hcard

/-- At the position `Raw.outIndex o c` and at the next one the strands leave the crossing `c`. -/
theorem out_outIndex {D : TangleB.RawPD a b} (o : D.Orientation) (c : D.Crossing) :
    o.out (Sum.inl (c, Raw.outIndex o c)) = true ∧
      o.out (Sum.inl (c, Raw.outIndex o c + 1)) = true := by
  have h2 : o.out (Sum.inl (c, 2)) = !o.out (Sum.inl (c, 0)) := o.out_opp (c, 0)
  have h3 : o.out (Sum.inl (c, 3)) = !o.out (Sum.inl (c, 1)) := o.out_opp (c, 1)
  unfold Raw.outIndex
  cases h0 : o.out (Sum.inl (c, 0)) <;> cases h1 : o.out (Sum.inl (c, 1)) <;>
    simp only [h0, h1, Bool.not_false, Bool.not_true] at h2 h3 <;>
    simp only [Bool.false_eq_true, if_false, if_true]
  · exact ⟨h2, h3⟩
  · exact ⟨h1, h2⟩
  · exact ⟨h3, h0⟩
  · exact ⟨h0, h1⟩

/-- The position `Raw.outIndex o c` is the only one at which, and at the next one, the strands leave
the crossing `c`. -/
theorem outIndex_eq_of_out {D : TangleB.RawPD a b} (o : D.Orientation) (c : D.Crossing)
    (j : ZMod 4) (hj : o.out (Sum.inl (c, j)) = true)
    (hj' : o.out (Sum.inl (c, j + 1)) = true) : Raw.outIndex o c = j := by
  have h2 : o.out (Sum.inl (c, 2)) = !o.out (Sum.inl (c, 0)) := o.out_opp (c, 0)
  have h3 : o.out (Sum.inl (c, 3)) = !o.out (Sum.inl (c, 1)) := o.out_opp (c, 1)
  have hfalse : ∀ x : Bool, true = (!x) → x = false := by decide
  have hcases : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  unfold Raw.outIndex
  rcases hcases j with rfl | rfl | rfl | rfl
  · have hj1 : o.out (Sum.inl (c, 1)) = true := hj'
    rw [if_pos hj, if_pos hj1]
  · have hj2 : o.out (Sum.inl (c, 2)) = true := hj'
    have h0 : o.out (Sum.inl (c, 0)) = false := hfalse _ (hj2.symm.trans h2)
    rw [if_neg (by rw [h0]; exact Bool.false_ne_true), if_pos hj]
  · have hj3 : o.out (Sum.inl (c, 3)) = true := hj'
    have h0 : o.out (Sum.inl (c, 0)) = false := hfalse _ (hj.symm.trans h2)
    have h1 : o.out (Sum.inl (c, 1)) = false := hfalse _ (hj3.symm.trans h3)
    rw [if_neg (by rw [h0]; exact Bool.false_ne_true),
      if_neg (by rw [h1]; exact Bool.false_ne_true)]
  · have h0 : o.out (Sum.inl (c, 0)) = true := hj'
    have h1 : o.out (Sum.inl (c, 1)) = false := hfalse _ (hj.symm.trans h3)
    rw [if_pos h0, if_neg (by rw [h1]; exact Bool.false_ne_true)]

section Relabel

variable {D D' : TangleB.RawPD a b}

/-- The bijection of the darts of two diagrams given by a bijection `e` of their crossings and a
rotation `r c` of the four darts at each crossing `c`: the dart `(c, j)` goes to
`(e c, j + r c)`, and every end point to itself. -/
def dartEquiv (e : D.Crossing ≃ D'.Crossing) (r : D.Crossing → ZMod 4) : D.Dart ≃ D'.Dart where
  toFun := Sum.map (fun x => (e x.1, x.2 + r x.1)) id
  invFun := Sum.map (fun y => (e.symm y.1, y.2 - r (e.symm y.1))) id
  left_inv d := by
    rcases d with ⟨c, j⟩ | p
    · simp
    · rfl
  right_inv d := by
    rcases d with ⟨c, j⟩ | p
    · simp
    · rfl

@[simp]
theorem dartEquiv_inl (e : D.Crossing ≃ D'.Crossing) (r : D.Crossing → ZMod 4)
    (x : D.Crossing × ZMod 4) : dartEquiv e r (Sum.inl x) = Sum.inl (e x.1, x.2 + r x.1) :=
  rfl

/-- The bijection of the darts fixes the end points. -/
theorem dartEquiv_comp_inr (e : D.Crossing ≃ D'.Crossing) (r : D.Crossing → ZMod 4) :
    (dartEquiv e r ∘ Sum.inr : Fin a ⊕ Fin b → D'.Dart) = Sum.inr :=
  rfl

variable (o : D.Orientation) (o' : D'.Orientation) (e : D.Crossing ≃ D'.Crossing)
  (r : D.Crossing → ZMod 4)

/-- When the directions are carried, the outgoing position at the image of a crossing is the
outgoing position at the crossing, rotated. -/
theorem outIndex_dartEquiv (hout : ∀ d, o'.out (dartEquiv e r d) = o.out d) (c : D.Crossing) :
    Raw.outIndex o' (e c) = Raw.outIndex o c + r c := by
  obtain ⟨h0, h1⟩ := out_outIndex o c
  refine outIndex_eq_of_out o' (e c) _ ?_ ?_
  · rw [← h0, ← hout]
    rfl
  · rw [← h1, ← hout, dartEquiv_inl, add_right_comm]

/-- When the strands in front and the directions are carried, the image of a crossing has the
sign of the crossing. -/
theorem isPositive_dartEquiv (hover : ∀ x : D.Crossing × ZMod 4,
      D'.isOver (e x.1, x.2 + r x.1) = D.isOver x)
    (hout : ∀ d, o'.out (dartEquiv e r d) = o.out d) (c : D.Crossing) :
    Raw.isPositive D' o' (e c) = Raw.isPositive D o c := by
  unfold Raw.isPositive
  rw [outIndex_dartEquiv o o' e r hout c]
  exact congrArg (!·) (hover (c, Raw.outIndex o c))

/-- When the strands in front and the directions are carried, the code of a crossing, with its
variables renamed by the bijection of the darts, is the code of the image of the crossing. -/
theorem map_crossingCode (hover : ∀ x : D.Crossing × ZMod 4,
      D'.isOver (e x.1, x.2 + r x.1) = D.isOver x)
    (hout : ∀ d, o'.out (dartEquiv e r d) = o.out d) (c : D.Crossing) :
    (Raw.crossingCode D o c).map (dartEquiv e r) = Raw.crossingCode D' o' (e c) := by
  unfold Raw.crossingCode
  rw [isPositive_dartEquiv o o' e r hover hout c, outIndex_dartEquiv o o' e r hout c]
  simp only [PieceCode.map, dartEquiv_inl, add_right_comm]

/-- The bijection of the darts sends the list of all darts to a permutation of the list of all
darts. -/
theorem allDarts_map_dartEquiv_perm :
    ((Raw.allDarts D).map (dartEquiv e r)).Perm (Raw.allDarts D') :=
  (List.perm_ext_iff_of_nodup ((nodup_allDarts D).map (dartEquiv e r).injective)
    (nodup_allDarts D')).2 fun d =>
    ⟨fun _ => Raw.mem_allDarts D' d, fun _ => List.mem_map.2
      ⟨(dartEquiv e r).symm d, Raw.mem_allDarts D _, (dartEquiv e r).apply_symm_apply d⟩⟩

/-- **Relabelled diagrams have the same dart wiring.**  Let two oriented tangle diagrams with the
same number of circles differ by a bijection `e` of their crossings and rotations `r` of the
darts at the crossings, the end points being fixed, such that the arcs, the strands in front and
the directions are carried.  Then the dart wiring of the first, with its variables renamed by
the bijection of the darts, is a permutation of the dart wiring of the second. -/
theorem dartCodes_map_dartEquiv_perm (hloops : D.loops = D'.loops)
    (hedge : ∀ d, D'.edge (dartEquiv e r d) = dartEquiv e r (D.edge d))
    (hover : ∀ x : D.Crossing × ZMod 4, D'.isOver (e x.1, x.2 + r x.1) = D.isOver x)
    (hout : ∀ d, o'.out (dartEquiv e r d) = o.out d) :
    ((Raw.dartCodes D o).map (PieceCode.map (dartEquiv e r))).Perm (Raw.dartCodes D' o') := by
  have hflat : ∀ (E : TangleB.RawPD a b) (oE : E.Orientation),
      ((List.finRange E.numCrossings).flatMap fun c =>
          if c ∈ ([] : List E.Crossing) then Raw.throughCodes E oE c
          else [Raw.crossingCode E oE c]) =
        (List.finRange E.numCrossings).map (Raw.crossingCode E oE) := by
    intro E oE
    rw [← List.flatMap_pure_eq_map]
    refine List.flatMap_congr fun c _ => ?_
    rw [if_neg List.not_mem_nil]
    rfl
  unfold Raw.dartCodes Raw.dartCodesErased
  rw [hflat, hflat, List.map_append, List.map_append]
  refine (List.Perm.append ?_ ?_).append ?_
  · -- the crossings
    rw [List.map_map]
    have h1 : (PieceCode.map (dartEquiv e r) ∘ Raw.crossingCode D o) = Raw.crossingCode D' o' ∘ e :=
      funext fun c => map_crossingCode o o' e r hover hout c
    rw [h1, ← List.map_map]
    refine List.Perm.map _ ?_
    exact (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map e.injective)
      (List.nodup_finRange _)).2 fun c =>
      ⟨fun _ => List.mem_finRange c, fun _ => List.mem_map.2
        ⟨e.symm c, List.mem_finRange _, e.apply_symm_apply c⟩⟩
  · -- the arcs along the edges
    unfold Raw.edgeCodes
    rw [List.map_map]
    have h2 : (PieceCode.map (dartEquiv e r) ∘ fun d => PieceCode.arc d (D.edge d)) =
        (fun d' => PieceCode.arc d' (D'.edge d')) ∘ dartEquiv e r :=
      funext fun d => by
        simp only [Function.comp_apply, PieceCode.map, hedge]
    rw [h2, ← List.map_map]
    refine List.Perm.map _ ?_
    have h3 : ((Raw.allDarts D).filter fun d => o.out d).map (dartEquiv e r) =
        ((Raw.allDarts D).map (dartEquiv e r)).filter fun d' => o'.out d' := by
      rw [List.filter_map]
      congr 1
      refine List.filter_congr fun d _ => ?_
      simp only [Function.comp_apply, hout]
    rw [h3]
    exact (allDarts_map_dartEquiv_perm e r).filter _
  · -- the circles
    rw [List.map_replicate, hloops]
    exact List.Perm.refl _

/-- **Relabelled diagrams have equivalent dart wiring complexes**, given the two facts of the
calculus of wirings that the proof uses: the complex of a wiring is kept, up to equivalence, by
a bijection of the variables (`hmap`) and by a permutation of the factors (`hperm`). -/
theorem complexEquiv_dartComplex_of_relabel (n : ℕ) (hloops : D.loops = D'.loops)
    (hedge : ∀ d, D'.edge (dartEquiv e r d) = dartEquiv e r (D.edge d))
    (hover : ∀ x : D.Crossing × ZMod 4, D'.isOver (e x.1, x.2 + r x.1) = D.isOver x)
    (hout : ∀ d, o'.out (dartEquiv e r d) = o.out d) (ε : Fin a ⊕ Fin b → Bool)
    (hmap : ∀ {ι ι' κ : Type} (g : ι ≃ ι') (l : List (PieceCode ι)) (f : κ → ι)
      (w : MvPolynomial κ ℚ),
      ComplexEquiv (wiringComplex n l f w) (wiringComplex n (l.map (PieceCode.map g)) (g ∘ f) w))
    (hperm : ∀ {ι κ : Type} {l l' : List (PieceCode ι)}, l.Perm l' → ∀ (f : κ → ι)
      (w : MvPolynomial κ ℚ), ComplexEquiv (wiringComplex n l f w) (wiringComplex n l' f w)) :
    ComplexEquiv (Raw.dartComplex n D o ε) (Raw.dartComplex n D' o' ε) := by
  unfold Raw.dartComplex
  have h1 := hmap (dartEquiv e r) (Raw.dartCodes D o) (Sum.inr : Fin a ⊕ Fin b → D.Dart)
    (boundaryPotential n ε)
  rw [dartEquiv_comp_inr] at h1
  exact h1.trans (hperm (dartCodes_map_dartEquiv_perm o o' e r hloops hedge hover hout) _ _)

end Relabel

end KhovanovRozansky
