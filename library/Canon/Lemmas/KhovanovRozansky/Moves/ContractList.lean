import Canon.Lemmas.KhovanovRozansky.Moves.MultiContract
import Canon.Lemmas.KhovanovRozansky.Moves.RootWiring

/-!
# Contraction of a list of arcs of a wiring

The contraction of a forest of arcs (`KhovanovRozansky.WiringCalculus.multiContract`) names the
arcs by a parent function on the variables.  Here the same result is stated for a list of arcs
given as pairs of variables, with a rank on the variables that decides which end of every arc
disappears: the end of larger rank, `KhovanovRozansky.contractRemoved`.  This is the form in
which the wirings of a tangle diagram are contracted onto its root wiring.

Like the contraction of a forest, both results are derived from the five elementary operations
on wirings, taken together as the hypothesis `KhovanovRozansky.WiringCalculus n`.

* `KhovanovRozansky.WiringCalculus.contractList`: contraction of a list of arcs.
* `KhovanovRozansky.WiringCalculus.loopList`: a list of arcs from a variable to itself gives
  circles.
-/

open MatrixFactorization

namespace KhovanovRozansky

variable {ι ι' κ : Type} {n : ℕ}

/-- **Contraction of a list of arcs.**  The arcs `A` are contracted one after the other; of the
two ends of an arc the one of larger rank `r` disappears.  The variables that disappear are
pairwise different and are exactly those outside the range of `e`, and `σ` is a retraction onto
the remaining variables that identifies the two ends of every arc of `A`.  (The ranks make the
arcs of `A` a forest: no hypothesis on the order of `A` is needed.) -/
theorem WiringCalculus.contractList (C : WiringCalculus n) (e : ι' → ι)
    (he : Function.Injective e) (σ : ι → ι') (hσe : ∀ x, σ (e x) = x) (A : List (ι × ι))
    (r : ι → ℕ) (hr : ∀ p ∈ A, r p.1 ≠ r p.2) (hA : (A.map (contractRemoved r)).Nodup)
    (hrange : ∀ x, x ∉ Set.range e ↔ x ∈ A.map (contractRemoved r))
    (hσ : ∀ p ∈ A, σ p.1 = σ p.2) (f' : κ → ι') (hf' : Function.Injective f')
    (w : MvPolynomial κ ℚ) (l : List (PieceCode ι))
    (hw : (wiringPiece n (A.map (fun p => PieceCode.arc p.1 p.2) ++ l)).1 =
      MvPolynomial.rename (e ∘ f') w) :
    ComplexEquiv (wiringComplex n (A.map (fun p => PieceCode.arc p.1 p.2) ++ l) (e ∘ f') w)
      (wiringComplex n (l.map (PieceCode.map σ)) f' w) := by
  classical
  -- the arc of `A` at which a variable disappears
  let pick : ι → ι × ι := fun x =>
    if h : ∃ q ∈ A, contractRemoved r q = x then h.choose else (x, x)
  have hpick : ∀ q ∈ A, pick (contractRemoved r q) = q := fun q hq => by
    have h : ∃ q' ∈ A, contractRemoved r q' = contractRemoved r q := ⟨q, hq, rfl⟩
    have h1 : pick (contractRemoved r q) = h.choose := dif_pos h
    rw [h1]
    exact List.inj_on_of_nodup_map hA h.choose_spec.1 hq h.choose_spec.2
  -- the other end of that arc, and the direction of the arc
  let par : ι → ι := fun x => if r (pick x).1 < r (pick x).2 then (pick x).1 else (pick x).2
  let dir : ι → Bool := fun x => decide (r (pick x).1 < r (pick x).2)
  have hpar : ∀ q ∈ A, par (contractRemoved r q) = if r q.1 < r q.2 then q.1 else q.2 :=
    fun q hq => by
      show (if r (pick (contractRemoved r q)).1 < r (pick (contractRemoved r q)).2 then
        (pick (contractRemoved r q)).1 else (pick (contractRemoved r q)).2) = _
      rw [hpick q hq]
  have hdir : ∀ q ∈ A, dir (contractRemoved r q) = decide (r q.1 < r q.2) := fun q hq => by
    show decide (r (pick (contractRemoved r q)).1 < r (pick (contractRemoved r q)).2) = _
    rw [hpick q hq]
  have harcs : (A.map (contractRemoved r)).map (parentArc par dir) =
      A.map fun p => PieceCode.arc p.1 p.2 := by
    rw [List.map_map]
    refine List.map_congr_left fun q hq => ?_
    show parentArc par dir (contractRemoved r q) = _
    rw [parentArc, hpar q hq, hdir q hq]
    by_cases h : r q.1 < r q.2
    · simp [contractRemoved, h]
    · simp [contractRemoved, h]
  refine C.multiContract e he σ hσe (A.map (contractRemoved r)) hA
    (fun x => (hrange x).symm) par dir r ?_ ?_ f' hf' w l _ (by rw [harcs]) hw
  · intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    rw [hpar q hq]
    by_cases h : r q.1 < r q.2
    · simp [contractRemoved, h, hσ q hq]
    · simp [contractRemoved, h, hσ q hq]
  · intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    rw [hpar q hq]
    by_cases h : r q.1 < r q.2
    · simp [contractRemoved, h]
    · simpa [contractRemoved, h] using lt_of_le_of_ne (not_lt.mp h) (hr q hq).symm

/-- **A list of circles.**  Arcs from a variable to itself, at pairwise different variables `T`
that occur in no other factor and are not on the boundary, may be replaced by circles, the
variables of `T` being removed. -/
theorem WiringCalculus.loopList (C : WiringCalculus n) (e : ι' → ι)
    (he : Function.Injective e) (T : List ι) (hT : T.Nodup)
    (hrange : ∀ x, x ∉ Set.range e ↔ x ∈ T) (f' : κ → ι') (hf' : Function.Injective f')
    (w : MvPolynomial κ ℚ) (l : List (PieceCode ι'))
    (hw : (wiringPiece n l).1 = MvPolynomial.rename f' w) :
    ComplexEquiv
      (wiringComplex n (T.map (fun t => PieceCode.arc t t) ++ l.map (PieceCode.map e)) (e ∘ f') w)
      (wiringComplex n (List.replicate T.length PieceCode.circle ++ l) f' w) :=
  C.multiLoop e he T hT (fun x => (hrange x).symm) f' hf' w l _ (List.Perm.refl _) hw

end KhovanovRozansky
