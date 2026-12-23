/-
The complex of a diagram has potential zero.
-/
import Canon.Lemmas.FoamCategories.Comparison.FactorMorphic

/-!
# The complex of a diagram

The potentials of the pieces of a layer add up to the signed power sums of the marks above it
minus those of the marks below it, so they cancel over a diagram.

* `FoamCat.ColouredKR.sum_layerPotential`: the potential of a layer.
* `FoamCat.ColouredKR.isTotalComplex_factors`: the complex of a diagram.
-/

namespace FoamCat.ColouredKR

open MvPolynomial Diagram.Layered

variable {n : ℕ} {P : Type} {colP : P → ℕ} {M : Type*} [AddCommGroup M]

/-- The signed sum of a quantity over the marks on a word. -/
def signedSum (f : P → M) (w : List (Strand n)) (pt : Fin w.length → P) : M :=
  ∑ i : Fin w.length, if (w[(i : ℕ)]).forward then f (pt i) else -f (pt i)

/-- Signed sums over concatenated words. -/
theorem signedSum_append (f : P → M) (u v : List (Strand n)) (pt : Fin (u ++ v).length → P) :
    signedSum f (u ++ v) pt =
      signedSum f u (fun i => pt ⟨i, by simp; omega⟩) +
        signedSum f v fun i => pt ⟨u.length + i, by simp⟩ := by
  simp only [signedSum]
  rw [← Equiv.sum_comp (finCongr (List.length_append (as := u) (bs := v)).symm),
    Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_
  · simp [List.getElem_append_left, finCongr]
    rfl
  · simp [List.getElem_append_right, finCongr]
    rfl

/-- The signed sum over the word of a layer. -/
theorem signedSum_three (f : P → M) (p m q : List (Strand n))
    (pt : Fin (p ++ m ++ q).length → P) :
    signedSum f (p ++ m ++ q) pt =
      signedSum f p (fun i => pt ⟨i, by simp; omega⟩) +
        signedSum f m (fun i => pt ⟨p.length + i, by simp; omega⟩) +
        signedSum f q fun i => pt ⟨p.length + m.length + i, by simp [add_assoc]⟩ := by
  rw [signedSum_append, signedSum_append]
  congr 1
  simp only [List.length_append]

/-- The signed sum over a word of two strands. -/
theorem signedSum_pair (f : P → M) (u v : Strand n) (pt : Fin [u, v].length → P) :
    signedSum f [u, v] pt = (if u.forward then f (pt ⟨0, by simp⟩) else -f (pt ⟨0, by simp⟩)) +
      if v.forward then f (pt ⟨1, by simp⟩) else -f (pt ⟨1, by simp⟩) :=
  Fin.sum_univ_two _

/-- Arcs along straight strands. -/
theorem sum_straight (f : P → M) (w : List (Strand n)) (c d : Fin w.length → P)
    (h : ∀ i, colP (c i) = colP (d i)) :
    ((List.ofFn fun i => Arc.directed (w[(i : ℕ)]).forward (c i) (d i) (h i)).map
      fun A : Arc colP => f A.1.1 - f A.1.2).sum = signedSum f w c - signedSum f w d := by
  rw [List.map_ofFn, List.sum_ofFn, signedSum, signedSum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hb : (w[(i : ℕ)]).forward <;> simp [hb, Arc.directed, neg_add_eq_sub]

/-- The potentials of the pieces of a layer, for the quantity `f` of a mark. -/
def layerPotential (f : P → M) (l : LinkLayer n)
    (dp : Fin (l.dom Strand.reverse PEmpty.elim).length → P)
    (cp : Fin (l.cod Strand.reverse PEmpty.elim).length → P)
    (hd : ∀ j, colP (dp j) = ((l.dom Strand.reverse PEmpty.elim)[(j : ℕ)]).colour)
    (hc : ∀ j, colP (cp j) = ((l.cod Strand.reverse PEmpty.elim)[(j : ℕ)]).colour) : M :=
  ((layerArcs l dp cp hd hc).map fun A : Arc colP => f A.1.1 - f A.1.2).sum +
    ((layerCrossing l dp cp hd hc).map fun C : Corners colP =>
      f (C.2.2.2.1 2) + f (C.2.2.2.1 3) - (f (C.2.2.2.1 0) + f (C.2.2.2.1 1))).sum

/-- **The potential of a layer.** -/
theorem sum_layerPotential (f : P → M) : ∀ (l : LinkLayer n)
    (dp : Fin (l.dom Strand.reverse PEmpty.elim).length → P)
    (cp : Fin (l.cod Strand.reverse PEmpty.elim).length → P)
    (hd : ∀ j, colP (dp j) = ((l.dom Strand.reverse PEmpty.elim)[(j : ℕ)]).colour)
    (hc : ∀ j, colP (cp j) = ((l.cod Strand.reverse PEmpty.elim)[(j : ℕ)]).colour),
    layerPotential f l dp cp hd hc =
      signedSum f (l.cod Strand.reverse PEmpty.elim) cp -
        signedSum f (l.dom Strand.reverse PEmpty.elim) dp
  | (_, .inl e, _), _, _, _, _ => e.elim
  | (p, .inr pc, q), dp, cp, hd, hc => by
    have combine : ∀ {A B C X pc pd qc qd mc md : M}, A = pc - pd → B = qc - qd →
        C + X = mc - md → A + B + C + X = pc + mc + qc - (pd + md + qd) := by
      intro A B C X pc pd qc qd mc md hA hB hC
      rw [add_assoc (A + B), hC, hA, hB]
      abel
    rcases pc with x | x | ⟨x, y, over⟩
    · simp only [layerPotential, layerArcs, layerCrossing, List.map_append, List.sum_append]
      refine (combine (sum_straight f p _ _ _) (sum_straight f q _ _ _) ?_).trans
        (congrArg₂ (· - ·) (signedSum_three f p [] q cp)
          (signedSum_three f p [x.reverse, x] q dp)).symm
      refine Eq.trans ?_ (congrArg₂ (· - ·)
        (rfl : signedSum f ([] : List (Strand n)) _ = 0) (signedSum_pair f x.reverse x _)).symm
      rcases x with ⟨c, hc₁, hc₂, _ | _⟩ <;>
        simp [Arc.directed, Strand.reverse, signedSum, sub_eq_add_neg] <;> abel_nf <;> ac_rfl
    · simp only [layerPotential, layerArcs, layerCrossing, List.map_append, List.sum_append]
      refine (combine (sum_straight f p _ _ _) (sum_straight f q _ _ _) ?_).trans
        (congrArg₂ (· - ·) (signedSum_three f p [x, x.reverse] q cp)
          (signedSum_three f p [] q dp)).symm
      refine Eq.trans ?_ (congrArg₂ (· - ·) (signedSum_pair f x x.reverse _)
        (rfl : signedSum f ([] : List (Strand n)) _ = 0)).symm
      rcases x with ⟨c, hc₁, hc₂, _ | _⟩ <;>
        simp [Arc.directed, Strand.reverse, signedSum, sub_eq_add_neg] <;> abel_nf <;> ac_rfl
    · simp only [layerPotential, layerArcs, layerCrossing, List.map_append, List.sum_append]
      refine (combine (sum_straight f p _ _ _) (sum_straight f q _ _ _) ?_).trans
        (congrArg₂ (· - ·) (signedSum_three f p [y, x] q cp)
          (signedSum_three f p [x, y] q dp)).symm
      refine Eq.trans ?_
        (congrArg₂ (· - ·) (signedSum_pair f y x _) (signedSum_pair f x y _)).symm
      rcases x with ⟨c, hc₁, hc₂, _ | _⟩ <;> rcases y with ⟨c', hc₁', hc₂', _ | _⟩ <;>
        simp [sub_eq_add_neg] <;> abel_nf <;> ac_rfl

/-- A relation between the members of two lists built alike. -/
theorem forall_getElem_map_append {α β γ δ : Type*} (R : γ → δ → Prop) (L : List α) (L' : List β)
    {a : α → γ} {a' : α → δ} {b : β → γ} {b' : β → δ} (ha : ∀ x, R (a x) (a' x))
    (hb : ∀ x, R (b x) (b' x)) (i : ℕ) (h : i < (L.map a ++ L'.map b).length)
    (h' : i < (L.map a' ++ L'.map b').length) :
    R (L.map a ++ L'.map b)[i] (L.map a' ++ L'.map b')[i] := by
  by_cases hi : i < L.length
  · simp [List.getElem_append_left, hi, ha]
  · simp [List.getElem_append_right, not_lt.1 hi, hb]

section Diagram

variable {k : Type} [Field k] [CharZero k]

/-- **The complex of a diagram** has potential zero, its two differentials commute and the
differential of the factorizations has degree `n + 1`, for any family of morphisms at the steps
of the crossings. -/
theorem isTotalComplex_factors (D : LinkDiagram n)
    (χ : ∀ a b (_positive : Bool) (t t' : CrossingState a b),
      (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k)
    (hχ : ∀ a b positive t t', CrossingStep positive t t' →
      MarkedWeb.IsMorphism n (χ a b positive t t') 1) :
    IsTotalComplex (fun f : Fin (factors k D χ).length => (factors k D χ)[(f : ℕ)])
      MarkedWeb.varDegree ((n : ℤ) + 1) := by
  classical
  let f : Point D → MvPolynomial (Σ p, Fin (pointColour D p)) k :=
    boundaryPower k (pointColour D) n
  let pots : List (MvPolynomial (Σ p, Fin (pointColour D p)) k) :=
    (arcs D).map (fun A => f A.1.1 - f A.1.2) ++ (crossings D).map fun C =>
      f (C.2.2.2.1 2) + f (C.2.2.2.1 3) - (f (C.2.2.2.1 0) + f (C.2.2.2.1 1))
  have hlen : (factors k D χ).length = pots.length := by simp [factors, pots]
  refine isTotalComplex_of_potential (w := fun i => pots[(i : ℕ)]'(hlen ▸ i.isLt)) (fun i => ?_) ?_
  · exact forall_getElem_map_append
      (fun (F : Factor k (Σ p, Fin (pointColour D p))) w =>
        F.IsMorphic MarkedWeb.varDegree ((n : ℤ) + 1) w) (arcs D) (crossings D)
      (fun A => Arc.isMorphic_factor n A) (fun C => Corners.isMorphic_factor n C (hχ _ _ _))
      i _ _
  · rw [← Equiv.sum_comp (finCongr hlen.symm)]
    refine (Fin.sum_univ_getElem pots).trans ?_
    let g : ℕ → MvPolynomial (Σ p, Fin (pointColour D p)) k := fun i =>
      if h : i < D.1.length + 1 then
        signedSum f (wordAt [] D.1 i) fun j => ⟨⟨i, h⟩, j⟩ else 0
    have hg : ∀ (w : List (Strand n)) (i : ℕ) (hi : i < D.1.length + 1) (e : w = wordAt [] D.1 i),
        g i = signedSum f w fun j => ⟨⟨i, hi⟩, Fin.cast (congrArg List.length e) j⟩ := by
      intro w i hi e
      subst e
      exact dif_pos hi
    have hlayer : ∀ i : Fin D.1.length,
        layerPotential f _ (domPoint D i) (codPoint D i) (pointColour_domPoint D i)
          (pointColour_codPoint D i) = g ((i : ℕ) + 1) - g (i : ℕ) := fun i => by
      rw [sum_layerPotential, hg _ _ (by omega) (wordAt_succ [] D.1 i i.isLt).symm,
        hg _ _ (by omega) (wordAt_eq_dom [] [] D.1 D.2 i i.isLt).symm]
      rfl
    calc pots.sum = ∑ i : Fin D.1.length, (g ((i : ℕ) + 1) - g (i : ℕ)) := by
          simp only [← hlayer, layerPotential, Finset.sum_add_distrib, pots, List.sum_append]
          simp only [arcs, crossings, List.flatMap_def, List.map_flatten, List.sum_flatten,
            List.map_map, Fin.sum_univ_def]
          rfl
      _ = 0 := by
          rw [Fin.sum_univ_eq_sum_range fun i => g (i + 1) - g i, Finset.sum_range_sub]
          have hend : ∀ (u v : List (Strand n)) (ls : List (LinkLayer n)),
              IsTanglePath u ls v → wordAt u ls ls.length = v := by
            intro u v ls
            induction ls generalizing u with
            | nil => intro h; simpa [wordAt, IsPath] using h
            | cons l ls ih => intro h; exact ih _ h.2
          rw [hg [] _ (by omega) (hend _ _ _ D.2).symm,
            hg [] 0 (by omega) (by rw [wordAt])]
          simp [signedSum]

end Diagram

end FoamCat.ColouredKR
