/-
The deformed complexes of the two diagrams of a third Reidemeister move.
-/
import Canon.Lemmas.Filtration.HomotopyEquiv
import Canon.Lemmas.Khovanov.DeformedFace
import Canon.Lemmas.Khovanov.DeformedWeights
import Canon.Lemmas.KhovanovR3.DeformedPair
import Canon.Lemmas.KhovanovR3.FlipCube

/-!
# A strand moved across a triangle in a deformed cube

Let the planar code `D'` be the planar code `D` with a strand moved across a triangle whose three
sides do not alternate.  If coefficients at the crossings of `D` sum to zero over the triangle, and
those of `D'` are the same off the triangle and opposite on it, the two deformed complexes are
filtered homotopy equivalent for the filtration by minus the degree.  The coefficients of Batson
and Seed satisfy this: around a triangle the signs cancel, and the signs of `D'` are those of `D`
negated on the triangle.

## Main results

* `KhovanovB.CubeFace.isDeformedIncidence_deformedMatrix`: the deformed matrix is a deformed
  incidence function.
* `KhovanovR3.filteredHomotopyEquiv_deformedMatrix_of_isFlipVia`: the two complexes.
* `KhovanovR3.sum_weight_eq_zero_of_isTriangle`, `KhovanovR3.exists_signs_of_isFlipVia`: signs and
  weights at a triangle.
* `KhovanovR3.exists_signs_filteredHomotopyEquiv_of_isFlipVia`: the move for weights of the
  components.
-/

open Function

namespace KhovanovB

namespace CubeFace

open ReidemeisterII CubeCommutes KhovanovR3

section Pull

variable {ι ι' X' : Type*} [DecidableEq ι] [DecidableEq ι'] [Fintype X']
  {Circ' : (ι' → Bool) → Type*} [∀ s, DecidableEq (Circ' s)] {R : Type*} [CommRing R]
  {circ' : ∀ s, X' → Circ' s} {p' q' : ι' → X'} {m Δ : Bool → Bool → Bool → ℤ}
  {sgn' : (ι' → Bool) → ι' → ℤ} {a' : ι' → R} {A' : Gen Circ' → Gen Circ' → R}

/-- A deformed incidence function read through a bijection of the crossings. -/
theorem IsDeformedIncidence.pull (e : ι ≃ ι')
    (hA : IsDeformedIncidence circ' p' q' m Δ sgn' a' A') :
    IsDeformedIncidence (pullCircle e circ') (p' ∘ e) (q' ∘ e) m Δ
      (fun s c => sgn' (s ∘ e.symm) (e c)) (a' ∘ e)
      (fun x y => A' (push e Circ' x) (push e Circ' y)) where
  support x y h := by
    obtain ⟨c', hc'⟩ := hA.support _ _ h
    refine ⟨e.symm c', eq_update_of_comp_symm e ?_⟩
    rw [e.apply_symm_apply]
    exact hc'
  apply_eq x y c hy := by
    have hc : (push e Circ' y).1 = flipAt (push e Circ' x).1 (e c) := by
      show y.1 ∘ e.symm = flipAt (x.1 ∘ e.symm) (e c)
      rw [hy, flipAt, flipAt, update_comp_equiv_symm, comp_apply, e.symm_apply_apply]
    show A' (push e Circ' x) (push e Circ' y) = _
    rw [hA.apply_eq _ _ _ hc]
    have hd : dirWeight a' (push e Circ' x).1 (e c) = dirWeight (a' ∘ e) x.1 c := by
      show (if x.1 (e.symm (e c)) then a' (e c) else 1) = _
      rw [e.symm_apply_apply]
      rfl
    have hl : lowSign sgn' (push e Circ' x).1 (e c) =
        lowSign (fun s c => sgn' (s ∘ e.symm) (e c)) x.1 c := by
      show sgn' (update (x.1 ∘ e.symm) (e c) false) (e c) = _
      rw [← update_comp_equiv_symm]
      rfl
    rw [hd, hl]
    rfl

end Pull

variable {n : ℕ} {X : Type*} [Fintype X] {Circ : (Fin n → Bool) → Type*}
  [∀ s, DecidableEq (Circ s)] {R : Type*} [CommRing R]

/-- The deformed matrix of a cube is a deformed incidence function, with the standard signs. -/
theorem isDeformedIncidence_deformedMatrix (circ : ∀ s, X → Circ s) (p q : Fin n → X)
    (a : Fin n → R) :
    IsDeformedIncidence circ p q mulCoeff comulCoeff edgeSign a
      (fun x y => deformedMatrix circ p q a x y) where
  support x y h := by
    rw [deformedMatrix_apply] at h
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨c, deformedEntry_ne_zero_state (right_ne_zero_of_mul hc)⟩
  apply_eq x y c hy := by
    show ∑ k, (edgeSign x.1 k : R) * deformedEntry circ p q a k x y = _
    rw [Finset.sum_eq_single c (fun k _ hk => ?_) fun h => absurd (Finset.mem_univ _) h]
    · rw [lowSign, edgeSign_update_self, deformedEntry, edgeEntry, reverseEntry, dirWeight]
      cases hc : x.1 c
      · rw [flipAt_of_false hc] at hy
        rw [if_pos ⟨rfl, hy⟩, if_neg (fun h => Bool.false_ne_true h.1)]
        simp
      · rw [flipAt_of_true hc] at hy
        rw [if_neg (fun h => Bool.false_ne_true h.1.symm), if_pos ⟨rfl, hy⟩]
        simp only [if_true]
        push_cast
        ring
    · by_contra h
      exact hk (flipAt_injective x.1
        ((deformedEntry_ne_zero_state (right_ne_zero_of_mul h)).symm.trans hy))

end CubeFace

end KhovanovB

namespace KhovanovR3

open ReidemeisterII KhovanovB KhovanovB.CubeCommutes KhovanovB.CubeFace Diagram FilteredComplex
  LDart

variable {R : Type*} [CommRing R] {D D' : PD} {a b c : D.Dart} {e : D.Crossing ≃ D'.Crossing}
  {Φ : D.Dart ≃ D'.Dart}

/-- **A strand moved across a triangle in the deformed cube.**  The sides of the triangle do not
alternate, the coefficients sum to zero over it, and those of the second code are the opposite
ones there and the same elsewhere.  Then the two deformed complexes are filtered homotopy
equivalent. -/
theorem filteredHomotopyEquiv_deformedMatrix_of_isFlipVia (h : IsTriangle D a b c)
    (hF : IsFlipVia D D' a b c e Φ) (hl : D.loops = D'.loops) (hD : D.IsPlanar)
    (hD' : D'.IsPlanar) (hov : ¬ (D.isOver a = D.isOver b ∧ D.isOver b = D.isOver c))
    (v : D.Crossing → R) (v' : D'.Crossing → R)
    (hout : ∀ k, k ≠ a.1 → k ≠ b.1 → k ≠ c.1 → v' (e k) = v k)
    (htri : ∀ x, v' (e (corner a b c x).1) = -v (corner a b c x).1)
    (hsum : v a.1 + v b.1 + v c.1 = 0)
    (hsq : deformedMatrix D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) v *
      deformedMatrix D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) v = 0)
    (hsq' : deformedMatrix D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) v' *
      deformedMatrix D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) v' = 0)
    (k : ℤ) :
    FilteredHomotopyEquiv
      (deformedMatrix D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
        v).vecMulLinear
      (degreeFiltration (Pi.basisFun R (Σ st : D.State, D.Circle st → Bool))
        fun x => k - CubeDegree.qDegree x)
      (deformedMatrix D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2))
        v').vecMulLinear
      (degreeFiltration (Pi.basisFun R (Σ st : D'.State, D'.Circle st → Bool))
        fun x => k - CubeDegree.qDegree x) := by
  classical
  obtain ⟨x₁, x₂, x₃, h12, h13, h23, ho1, ho2⟩ := exists_corners hov
  have hP := isTrianglePair_of_isFlipVia h hF hl hD hD' h12 h13 h23 ho1 ho2
  have hT := hP.tri
  have hT' := hP.tri'
  have hW : IsTriangleWeights (corner a b c x₁).1 (corner a b c x₂).1 (corner a b c x₃).1 v
      (v' ∘ e) :=
    { sum := by
        clear hP hT hT' ho1 ho2
        revert h12 h13 h23
        fin_cases x₁ <;> fin_cases x₂ <;> fin_cases x₃ <;> intro h12 h13 h23 <;>
          first
          | exact absurd rfl h12
          | exact absurd rfl h13
          | exact absurd rfl h23
          | (simp only [corner]; linear_combination hsum)
      first := htri x₁
      second := htri x₂
      third := htri x₃
      outer := fun k h1 h2 h3 => by
        have hx : ∀ x : Fin 3, k ≠ (corner a b c x).1 := fun x => by
          rcases (by omega : x = x₁ ∨ x = x₂ ∨ x = x₃) with rfl | rfl | rfl
          exacts [h1, h2, h3]
        exact hout k (hx 0) (hx 1) (hx 2) }
  have hS : IsSignSystem (edgeSign (n := D.numCrossings)) :=
    ⟨CubeRelabel.edgeSign_mul_self, fun s _ _ hne hc hc' => edgeSign_antisymm s hne hc hc'⟩
  have hm := CubeRelabel.mulCoeff_comm
  have hΔ := CubeRelabel.comulCoeff_comm
  have hU : IsUnital mulCoeff comulCoeff := ⟨by decide, by decide, by decide, by decide⟩
  -- the cube of `D'` on the crossings of `D`, with the exchanged standard signs
  obtain ⟨η, hη, hg⟩ := exists_gauge_of_antisymm (pullSign e)
    (swapSign (corner a b c x₁).1 (corner a b c x₂).1) (pullSign_mul_self e) (pullSign_antisymm e)
    (swapSign_mul_self _ _) (swapSign_antisymm _ _)
  have hηR : ∀ s, (η s : R) * (η s : R) = 1 := fun s => by rw [← Int.cast_mul, hη, Int.cast_one]
  obtain ⟨A', hA'e⟩ : ∃ A' : Matrix (Gen (pullCirc e D'.Circle)) (Gen (pullCirc e D'.Circle)) R,
      ∀ x y, A' x y = (η x.1 : R) * deformedMatrix D'.circleOf (fun c => D'.edgeOf (c, 0))
        (fun c => D'.edgeOf (c, 2)) v' (push e D'.Circle x) (push e D'.Circle y) * (η y.1 : R) :=
    ⟨Matrix.of fun x y => _, fun _ _ => rfl⟩
  have hA := isDeformedIncidence_deformedMatrix D.circleOf (fun c => D.edgeOf (c, 0))
    (fun c => D.edgeOf (c, 2)) v
  have hA' : IsDeformedIncidence (pullCircle e D'.circleOf) ((fun k => D'.edgeOf (k, 0)) ∘ e)
      ((fun k => D'.edgeOf (k, 2)) ∘ e) mulCoeff comulCoeff
      (fun s k => edgeSign (s ∘ Equiv.swap (corner a b c x₁).1 (corner a b c x₂).1)
        (Equiv.swap (corner a b c x₁).1 (corner a b c x₂).1 k)) (v' ∘ e) (fun x y => A' x y) := by
    have h0 := (((isDeformedIncidence_deformedMatrix D'.circleOf (fun c => D'.edgeOf (c, 0))
      (fun c => D'.edgeOf (c, 2)) v').pull e).gauge η).congr_sgn
        (sgn' := swapSign (corner a b c x₁).1 (corner a b c x₂).1) fun s k hk => by
      show swapSign _ _ s k = η s * pullSign e s k * η (update s k true)
      rw [hg s k hk]
      linear_combination (-(swapSign (corner a b c x₁).1 (corner a b c x₂).1 s k)) *
        (η (update s k true) * η (update s k true) * hη s + hη (update s k true))
    simp only [hA'e]
    exact h0
  have hsqA' : A' * A' = 0 := by
    ext x z
    have h0 := congrFun (congrFun hsq' (push e D'.Circle x)) (push e D'.Circle z)
    rw [Matrix.mul_apply, ← (push e D'.Circle).sum_comp] at h0
    rw [Matrix.mul_apply, Matrix.zero_apply]
    calc ∑ y, A' x y * A' y z
        = (η x.1 : R) * (∑ y : Gen (pullCirc e D'.Circle),
            deformedMatrix D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) v'
              (push e D'.Circle x) (push e D'.Circle y) *
            deformedMatrix D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) v'
              (push e D'.Circle y) (push e D'.Circle z)) * (η z.1 : R) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [hA'e, hA'e]
          linear_combination ((η x.1 : R) * deformedMatrix D'.circleOf
            (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) v'
            (push e D'.Circle x) (push e D'.Circle y) * deformedMatrix D'.circleOf
            (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) v'
            (push e D'.Circle y) (push e D'.Circle z) * (η z.1 : R)) * hηR y.1
      _ = 0 := by rw [h0, Matrix.zero_apply, mul_zero, zero_mul]
  obtain ⟨e₁, e₂, β, hM, hM', hβ, hred⟩ :=
    hP.exists_deformed_matchings hm hΔ hU hS (fun _ _ => rfl) hA hA' hW
  -- matched pairs have unit entries
  have hε : ∀ (sgn : (Fin D.numCrossings → Bool) → Fin D.numCrossings → ℤ),
      (∀ s k, sgn s k * sgn s k = 1) → ∀ {C : (Fin D.numCrossings → Bool) → Type}
        (T : Src C (corner a b c x₁).1 (corner a b c x₂).1 (corner a b c x₃).1
            (D.isOver (corner a b c x₃)) ⊕
          Tgt C (corner a b c x₁).1 (corner a b c x₂).1 (corner a b c x₃).1
            (D.isOver (corner a b c x₃))),
        (matchSign (Λ := ℤ) sgn _ _ _ _ T : R) * (matchSign (Λ := ℤ) sgn _ _ _ _ T : R) = 1 := by
    intro sgn hsgn C T
    rw [← Int.cast_mul]
    rcases T with T | T <;> simp [matchSign, hsgn]
  have hMS : ∀ (P : PD), P.IsPlanar → ∀ (s s' : P.State) (k : P.Crossing), s k = false →
      s' = update s k true → MergeOrSplit (P.circleOf s) (P.circleOf s') (P.edgeOf (k, 0))
        (P.edgeOf (k, 2)) := fun P hP' =>
    mergeOrSplit_of_forall P.circleOf (fun c => P.edgeOf (c, 0)) (fun c => P.edgeOf (c, 2))
      fun st k hk => hP'.circleOf_merge_or_split st k hk
  have key1 := filteredHomotopyEquiv_matching
    (deformedMatrix D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) v) hsq e₁
    (fun T => (⟨_, _, hε _ hS.sq T, hε _ hS.sq T⟩ : Rˣ))
    (fun T T' => by
      by_cases hTT : T = T'
      · subst hTT
        rw [if_pos rfl]
        exact deformed_matched hM hT hA hU T
      · rw [if_neg hTT]
        exact deformed_offdiag hM hT hA hU hTT)
    (Matrix.of fun w w' => deformedRed (fun x y => deformedMatrix D.circleOf
      (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) v x y) e₁
      (fun T => (matchSign (Λ := ℤ) edgeSign _ _ _ _ T : R)) w.1 w'.1)
    (fun w w' => by rw [hM.rest w, hM.rest w']; rfl)
    (fun x => k - CubeDegree.qDegree x)
    (fun g g' hgg => by
      have := qDegree_le_of_deformedMatrix_ne_zero (hMS D hD) D.circleOf_surjective v hgg
      omega)
    (fun T => congrArg (k - ·) (hM.qDegree_matched hT T))
  have key2 := filteredHomotopyEquiv_matching A' hsqA' e₂
    (fun T => (⟨_, _, hε _ (swapSign_mul_self (corner a b c x₁).1 (corner a b c x₂).1) T,
      hε _ (swapSign_mul_self (corner a b c x₁).1 (corner a b c x₂).1) T⟩ : Rˣ))
    (fun T T' => by
      by_cases hTT : T = T'
      · subst hTT
        rw [if_pos rfl]
        exact deformed_matched hM' hT' hA' hU T
      · rw [if_neg hTT]
        exact deformed_offdiag hM' hT' hA' hU hTT)
    (Matrix.of fun w w' => deformedRed (fun x y => A' x y) e₂
      (fun T => (matchSign (Λ := ℤ) (swapSign (corner a b c x₁).1 (corner a b c x₂).1) _ _ _ _ T : R))
      w.1 w'.1)
    (fun w w' => by rw [hM'.rest w, hM'.rest w']; rfl)
    (fun x => k - CubeDegree.qDegree x)
    (fun g g' hgg => by
      rw [hA'e] at hgg
      have := qDegree_le_of_deformedMatrix_ne_zero (hMS D' hD') D'.circleOf_surjective v'
        (right_ne_zero_of_mul (left_ne_zero_of_mul hgg))
      rw [qDegree_push, qDegree_push] at this
      omega)
    (fun T => congrArg (k - ·) (hM'.qDegree_matched hT' T))
  have huR : ∀ s, ((triGauge edgeSign (corner a b c x₁).1 (corner a b c x₂).1 (corner a b c x₃).1
      (D.isOver (corner a b c x₃)) s : ℤ) : R) * (triGauge edgeSign (corner a b c x₁).1
        (corner a b c x₂).1 (corner a b c x₃).1 (D.isOver (corner a b c x₃)) s : ℤ) = 1 :=
    fun s => by rw [← Int.cast_mul, triGauge_mul_self hS, Int.cast_one]
  have key3 := filteredHomotopyEquiv_reindex
    (Matrix.of fun w w' => deformedRed (fun x y => A' x y) e₂
      (fun T => (matchSign (Λ := ℤ) (swapSign (corner a b c x₁).1 (corner a b c x₂).1) _ _ _ _ T : R))
      w.1 w'.1)
    (Matrix.of fun w w' => deformedRed (fun x y => deformedMatrix D.circleOf
      (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) v x y) e₁
      (fun T => (matchSign (Λ := ℤ) edgeSign _ _ _ _ T : R)) w.1 w'.1)
    β (fun w => (⟨_, _, huR w.1.1, huR w.1.1⟩ : Rˣ))
    (fun w w' => by
      rw [Matrix.of_apply, Matrix.of_apply]
      have h0 := hred w w'
      unfold swapSign at *
      rw [h0, mul_comm _ ((triGauge edgeSign (corner a b c x₁).1 (corner a b c x₂).1
        (corner a b c x₃).1 (D.isOver (corner a b c x₃)) w'.1.1 : ℤ) : R)]
      linear_combination ((triGauge edgeSign (corner a b c x₁).1 (corner a b c x₂).1
        (corner a b c x₃).1 (D.isOver (corner a b c x₃)) w'.1.1 : ℤ) : R) *
        deformedRed (fun x y => deformedMatrix D.circleOf (fun c => D.edgeOf (c, 0))
          (fun c => D.edgeOf (c, 2)) v x y) e₁ (fun T => (matchSign (Λ := ℤ) edgeSign _ _ _ _ T : R))
          w.1 w'.1 * huR w.1.1)
    (fun w => k - CubeDegree.qDegree (e₂ (Sum.inr (Sum.inr w))))
  have hdeg : (fun w => k - CubeDegree.qDegree (e₂ (Sum.inr (Sum.inr (β w))))) =
      fun w => k - CubeDegree.qDegree (e₁ (Sum.inr (Sum.inr w))) := by
    funext w
    rw [hM.rest w, hM'.rest (β w), (hβ w).1.qDegree_eq D.circleOf_surjective
      (surjective_pullCircle e D'.circleOf_surjective)]
    obtain ⟨-, hst⟩ := hβ w
    unfold partnerState at hst
    split_ifs at hst
    · unfold CubeDegree.height
      rw [hst]
    · exact height_eq_of_comp_swap _ _ hst
  rw [hdeg] at key3
  have key4 := filteredHomotopyEquiv_reindex
    (deformedMatrix D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) v') A'
    (push e D'.Circle) (fun x => (⟨_, _, hηR x.1, hηR x.1⟩ : Rˣ))
    (fun x y => by
      show (η x.1 : R) * _ = A' x y * (η y.1 : R)
      rw [hA'e, mul_assoc _ (η y.1 : R), hηR, mul_one])
    (fun x => k - CubeDegree.qDegree x)
  simp only [qDegree_push] at key4
  exact key1.trans (key3.symm.trans (key2.symm.trans key4.symm))

/-- The difference of the weights of the two strands at a crossing, read at any dart there. -/
theorem weight_sub_eq (w : D.Component → R) (d : D.Dart) :
    w (D.overComponent d.1) - w (D.underComponent d.1) =
      if D.isOver d then w (D.componentOf d) - w (D.componentOf (D.rot d))
      else w (D.componentOf (D.rot d)) - w (D.componentOf d) := by
  obtain ⟨k, i⟩ := d
  have h4 : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  have h02 : D.componentOf (k, 2) = D.componentOf (k, 0) := D.componentOf_opp (k, 0)
  have h13 : D.componentOf (k, 3) = D.componentOf (k, 1) := D.componentOf_opp (k, 1)
  have hr : ∀ j : ZMod 4, D.rot (k, j) = (k, j + 1) := fun _ => rfl
  rw [hr, PD.isOver_eq]
  unfold PD.overComponent PD.underComponent
  rcases h4 i with rfl | rfl | rfl | rfl <;> cases D.oddOver k <;>
    simp (config := { decide := true }) [h02, h13, show (1 + 1 : ZMod 4) = 2 from rfl,
      show (2 + 1 : ZMod 4) = 3 from rfl, show (3 + 1 : ZMod 4) = 0 from rfl]

variable {s : D.Crossing → ℤˣ}
  (hs : ∀ d : D.Dart, s d.1 * s (D.edge d).1 = if D.isOver d = D.isOver (D.edge d) then -1 else 1)

include hs in
/-- **Weights at a triangle.**  For signs as those of Batson and Seed and any weights of the
components, the coefficients at the three crossings of a triangle sum to zero. -/
theorem sum_weight_eq_zero_of_isTriangle (h : IsTriangle D a b c) (w : D.Component → R) :
    ((s a.1 : ℤ) : R) * (w (D.overComponent a.1) - w (D.underComponent a.1)) +
      ((s b.1 : ℤ) : R) * (w (D.overComponent b.1) - w (D.underComponent b.1)) +
      ((s c.1 : ℤ) : R) * (w (D.overComponent c.1) - w (D.underComponent c.1)) = 0 := by
  have hside : ∀ d d' : D.Dart, D.edge (D.rot d) = d' →
      (s d.1 : ℤ) * (if D.isOver d then 1 else -1) = (s d'.1 : ℤ) * (if D.isOver d' then 1 else -1)
        ∧ D.componentOf (D.rot d) = D.componentOf d' := by
    intro d d' hdd
    refine ⟨?_, by rw [← hdd, D.componentOf_edge]⟩
    have h1 := hs (D.rot d)
    rw [hdd, show D.isOver (D.rot d) = !D.isOver d from D.isOver_rot d.1 d.2] at h1
    change s d.1 * s d'.1 = _ at h1
    rcases Int.units_eq_one_or (s d.1) with e1 | e1 <;>
      rcases Int.units_eq_one_or (s d'.1) with e2 | e2 <;>
        cases hd : D.isOver d <;> cases hd' : D.isOver d' <;>
          simp [e1, e2, hd, hd'] at h1 ⊢
  obtain ⟨t1, c1⟩ := hside a b h.edge_a
  obtain ⟨t2, c2⟩ := hside b c h.edge_b
  obtain ⟨-, c3⟩ := hside c a h.edge_c
  have hd : ∀ d : D.Dart, ((s d.1 : ℤ) : R) * (w (D.overComponent d.1) - w (D.underComponent d.1)) =
      (((s d.1 : ℤ) * (if D.isOver d then 1 else -1) : ℤ) : R) *
        (w (D.componentOf d) - w (D.componentOf (D.rot d))) := fun d => by
    rw [weight_sub_eq w d]
    cases D.isOver d
    · simp only [Bool.false_eq_true, if_false, Int.cast_mul, Int.cast_neg, Int.cast_one]
      ring
    · simp
  rw [hd, hd, hd, c1, c2, c3, t1, t2]
  ring

include hs in
/-- **Signs after a move across a triangle.**  The signs negated on the triangle are signs for
the code with the strand moved. -/
theorem exists_signs_of_isFlipVia (h : IsTriangle D a b c) (hF : IsFlipVia D D' a b c e Φ) :
    ∃ s' : D'.Crossing → ℤˣ,
      (∀ d : D'.Dart,
        s' d.1 * s' (D'.edge d).1 = if D'.isOver d = D'.isOver (D'.edge d) then -1 else 1) ∧
      (∀ k, k ≠ a.1 → k ≠ b.1 → k ≠ c.1 → s' (e k) = s k) ∧
      ∀ x, s' (e (corner a b c x).1) = -s (corner a b c x).1 := by
  classical
  refine ⟨fun k' => if e.symm k' = a.1 ∨ e.symm k' = b.1 ∨ e.symm k' = c.1 then -s (e.symm k')
    else s (e.symm k'), ?_, fun k h1 h2 h3 => ?_, fun x => ?_⟩
  rotate_left
  · simp [h1, h2, h3]
  · fin_cases x <;> simp [corner]
  -- the sign seen at a dart, and at the dart that its passage is exchanged with
  have key : ∀ d : D.Dart,
      (if (D.trianglePerm a b c d).1 = a.1 ∨ (D.trianglePerm a b c d).1 = b.1 ∨
        (D.trianglePerm a b c d).1 = c.1 then -s (D.trianglePerm a b c d).1
        else s (D.trianglePerm a b c d).1) =
      s d.1 * (if D.isOver (D.trianglePerm a b c d) = D.isOver d then 1 else -1) := by
    intro d
    by_cases hd : IsTri a b c d
    · obtain ⟨u, rfl⟩ := hd
      rw [trianglePerm_chart h, if_pos ((isTri_iff_fst _).1 ⟨_, rfl⟩)]
      obtain ⟨v, hv, hvu, hev⟩ : ∃ v : LDart, inner v = true ∧ (v = u ∨ v = sh u) ∧
          (ehat v = tauL u ∨ ehat v = sh (tauL u)) := by
        revert u; decide
      have hsh : ∀ y : LDart, (chart a b c (sh y)).1 = (chart a b c y).1 ∧
          D.isOver (chart a b c (sh y)) = D.isOver (chart a b c y) := fun y => by
        have e1 : chart a b c (sh y) = D.opp (chart a b c y) :=
          (Prod.ext rfl (add_assoc _ _ _) : D.opp (chart a b c y) = chart a b c (sh y)).symm
        exact ⟨rfl, by rw [e1, isOver_opp]⟩
      have h1 : (chart a b c v).1 = (chart a b c u).1 ∧
          D.isOver (chart a b c v) = D.isOver (chart a b c u) := by
        rcases hvu with e1 | e1 <;> rw [e1]
        exacts [⟨rfl, rfl⟩, hsh u]
      have h2 : (chart a b c (ehat v)).1 = (chart a b c (tauL u)).1 ∧
          D.isOver (chart a b c (ehat v)) = D.isOver (chart a b c (tauL u)) := by
        rcases hev with e1 | e1 <;> rw [e1]
        exacts [⟨rfl, rfl⟩, hsh _]
      have h3 := hs (chart a b c v)
      rw [edge_chart h hv, h1.1, h2.1, h1.2, h2.2] at h3
      rcases Int.units_eq_one_or (s (chart a b c u).1) with e1 | e1 <;>
        rcases Int.units_eq_one_or (s (chart a b c (tauL u)).1) with e2 | e2 <;>
          cases o1 : D.isOver (chart a b c u) <;> cases o2 : D.isOver (chart a b c (tauL u)) <;>
            simp [e1, e2, o1, o2] at h3 ⊢
    · rw [trianglePerm_of_not_isTri hd, if_neg fun h' => hd ((isTri_iff_fst d).2 h')]
      simp
  intro d'
  obtain ⟨d₀, rfl⟩ := Φ.surjective d'
  obtain ⟨d, rfl⟩ := (D.trianglePerm a b c).surjective d₀
  rw [hF.edge]
  simp only [hF.fst, hF.isOver, e.symm_apply_apply, flipEdge, trianglePerm_trianglePerm h]
  rw [key, key, mul_mul_mul_comm, hs d]
  cases D.isOver d <;> cases D.isOver (D.edge d) <;> cases D.isOver (D.trianglePerm a b c d) <;>
    cases D.isOver (D.trianglePerm a b c (D.edge d)) <;> simp

include hs in
/-- **The third Reidemeister move for weights of the components.**  If a strand of the planar code
`D` is moved across a triangle whose sides do not alternate and the weights are carried along,
then for suitable signs of the new code the two deformed complexes are filtered homotopy
equivalent. -/
theorem exists_signs_filteredHomotopyEquiv_of_isFlipVia (h : IsTriangle D a b c)
    (hF : IsFlipVia D D' a b c e Φ) (hl : D.loops = D'.loops) (hD : D.IsPlanar)
    (hD' : D'.IsPlanar) (hov : ¬ (D.isOver a = D.isOver b ∧ D.isOver b = D.isOver c))
    (w : D.Component → R) (w' : D'.Component → R)
    (hw : ∀ d, w' (D'.componentOf (Φ d)) = w (D.componentOf d)) (k : ℤ) :
    ∃ s' : D'.Crossing → ℤˣ,
      (∀ d : D'.Dart,
        s' d.1 * s' (D'.edge d).1 = if D'.isOver d = D'.isOver (D'.edge d) then -1 else 1) ∧
      FilteredHomotopyEquiv
        (deformedMatrix D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
          (fun c => ((s c : ℤ) : R) *
            (w (D.overComponent c) - w (D.underComponent c)))).vecMulLinear
        (degreeFiltration (Pi.basisFun R (Σ st : D.State, D.Circle st → Bool))
          fun x => k - CubeDegree.qDegree x)
        (deformedMatrix D'.circleOf (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2))
          (fun c => ((s' c : ℤ) : R) *
            (w' (D'.overComponent c) - w' (D'.underComponent c)))).vecMulLinear
        (degreeFiltration (Pi.basisFun R (Σ st : D'.State, D'.Circle st → Bool))
          fun x => k - CubeDegree.qDegree x) := by
  obtain ⟨s', hs', hout, htri⟩ := exists_signs_of_isFlipVia hs h hF
  refine ⟨s', hs', ?_⟩
  have hv : ∀ i, w' (D'.overComponent (e i)) - w' (D'.underComponent (e i)) =
      w (D.overComponent i) - w (D.underComponent i) := fun i => by
    have h1 := weight_sub_eq (D := D') w' (Φ (i, 0))
    rw [hF.fst, hF.isOver, hF.rot, hw, hw] at h1
    exact h1.trans (weight_sub_eq w (i, 0)).symm
  refine filteredHomotopyEquiv_deformedMatrix_of_isFlipVia h hF hl hD hD' hov _ _
    (fun i h1 h2 h3 => by rw [hout i h1 h2 h3, hv])
    (fun x => by rw [htri x, hv, Units.val_neg, Int.cast_neg, neg_mul])
    (sum_weight_eq_zero_of_isTriangle hs h w)
    (PD.deformedMatrix_circleOf_mul_self hD s hs w)
    (PD.deformedMatrix_circleOf_mul_self hD' s' hs' w') k

end KhovanovR3
