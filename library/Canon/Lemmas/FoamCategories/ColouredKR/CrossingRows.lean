import Canon.FoamCategories.CrossingWeb
import Canon.Lemmas.FoamCategories.ColouredKR.UnionPolynomial

/-!
# The rows of the webs of a crossing

The segments of `Γ_t` are the corners `inl 0`, `inl 1` at the bottom, `inl 2`, `inl 3` at the top
and the inner `inr 0`, …, `inr 3`.  A ring map kills the rows exactly if the generating
polynomials of the segments satisfy the equations of the four vertices, and the potential is the
same element of the ring of the corners for every `t`: the power sums of the top minus those of
the bottom.

## Main results

* `FoamCat.crossing_map_rowRight_eq_zero_iff`: the equations of the rows.
* `FoamCat.sum_rowLeft_mul_rowRight_crossingWeb`: the potential.
-/

open MvPolynomial

namespace FoamCat

variable {a b : ℕ}

/-- The inner segments of a web of a crossing can be compared. -/
instance decidableEqCrossingSegment (t : CrossingState a b) :
    DecidableEq (Fin 4 ⊕ (crossingWeb a b t).Inner) :=
  inferInstanceAs (DecidableEq (Fin 4 ⊕ Fin 4))

variable (k : Type) [CommRing k]

/-- The generating polynomial of a segment of a web of a crossing. -/
noncomputable def crossingPoly (t : CrossingState a b) (s : Fin 4 ⊕ Fin 4) :
    Polynomial (MvPolynomial (crossingWeb a b t).Var k) :=
  segmentPoly (crossingWeb a b t).colour k s

variable {k}

/-- A ring map kills the rows of a web of a crossing exactly if the images of the generating
polynomials satisfy the equations of the four vertices. -/
theorem crossing_map_rowRight_eq_zero_iff {A : Type*} [CommRing A] (t : CrossingState a b)
    (φ : MvPolynomial (crossingWeb a b t).Var k →+* A) :
    (∀ r, φ ((crossingWeb a b t).rowRight k r) = 0) ↔
      (crossingPoly k t (Sum.inr 1)).map φ =
          (crossingPoly k t (Sum.inl 0)).map φ * (crossingPoly k t (Sum.inr 0)).map φ ∧
        (crossingPoly k t (Sum.inr 0)).map φ * (crossingPoly k t (Sum.inr 2)).map φ =
          (crossingPoly k t (Sum.inl 1)).map φ ∧
        (crossingPoly k t (Sum.inl 2)).map φ * (crossingPoly k t (Sum.inr 3)).map φ =
          (crossingPoly k t (Sum.inr 1)).map φ ∧
        (crossingPoly k t (Sum.inl 3)).map φ =
          (crossingPoly k t (Sum.inr 3)).map φ * (crossingPoly k t (Sum.inr 2)).map φ := by
  rw [MarkedWeb.map_rowRight_eq_zero_iff]
  have one : ∀ x, ((crossingWeb a b t).unionPoly k [x]).map φ = (crossingPoly k t x).map φ :=
    fun x => congrArg (Polynomial.map φ) ((crossingWeb a b t).unionPoly_singleton k x)
  have two : ∀ x y, ((crossingWeb a b t).unionPoly k [x, y]).map φ =
      (crossingPoly k t x).map φ * (crossingPoly k t y).map φ := fun x y =>
    (congrArg (Polynomial.map φ) ((crossingWeb a b t).unionPoly_pair k x y)).trans
      (Polynomial.map_mul φ)
  constructor
  · intro h
    exact ⟨(one _).symm.trans ((h (0 : Fin 4)).trans (two _ _)),
      (two _ _).symm.trans ((h (1 : Fin 4)).trans (one _)),
      (two _ _).symm.trans ((h (2 : Fin 4)).trans (one _)),
      (one _).symm.trans ((h (3 : Fin 4)).trans (two _ _))⟩
  · rintro ⟨h₀, h₁, h₂, h₃⟩
    show ∀ v : Fin 4, _
    intro v
    fin_cases v
    · exact (one _).trans (h₀.trans (two _ _).symm)
    · exact (two _ _).trans (h₁.trans (one _).symm)
    · exact (two _ _).trans (h₂.trans (one _).symm)
    · exact (one _).trans (h₃.trans (two _ _).symm)

variable (k) (a b)

/-- The power sum of the alphabet at a corner, in the ring of the corners. -/
noncomputable def cornerPower (N : ℕ) (i : Fin 4) :
    MvPolynomial (Σ i, Fin (cornerColour a b i)) k :=
  aeval (fun j : Fin (cornerColour a b i) => X ⟨i, j⟩)
    (powerSumInElementary k (cornerColour a b i) N)

/-- The potential of a crossing: the power sums at the top minus those at the bottom. -/
noncomputable def cornerPotential (N : ℕ) : MvPolynomial (Σ i, Fin (cornerColour a b i)) k :=
  cornerPower a b k N 2 + cornerPower a b k N 3 - (cornerPower a b k N 0 + cornerPower a b k N 1)

variable {a b}

/-- The power sum at a corner in the ring of all segments. -/
theorem boundaryInclusion_cornerPower (N : ℕ) (t : CrossingState a b) (i : Fin 4) :
    (crossingWeb a b t).boundaryInclusion k (cornerPower a b k N i) =
      (crossingWeb a b t).segmentPower k N (Sum.inl i) := by
  rw [cornerPower, MarkedWeb.segmentPower, ← AlgHom.comp_apply, comp_aeval]
  simp [MarkedWeb.boundaryInclusion]
  rfl

variable {K : Type} [Field K] [CharZero K]

/-- **The potential of every web of a crossing is that of the crossing.** -/
theorem sum_rowLeft_mul_rowRight_crossingWeb (N : ℕ) (t : CrossingState a b) :
    ∑ r, (crossingWeb a b t).rowLeft K N r * (crossingWeb a b t).rowRight K r =
      (crossingWeb a b t).boundaryInclusion K (cornerPotential a b K N) := by
  rw [MarkedWeb.sum_rowLeft_mul_rowRight_eq]
  simp only [cornerPotential, map_sub, map_add, boundaryInclusion_cornerPower]
  set W := crossingWeb a b t with hW
  have hnd : ∀ l : List (List (Fin 4 ⊕ W.Inner)), l.flatten.Nodup → ∀ x ∈ l, x.Nodup :=
    fun l hl => (List.nodup_flatten.1 hl).1
  have hv : ∀ v, aeval (fun i : Fin (W.size v) => W.esymmUnion K (W.outs v) ((i : ℕ) + 1))
        (powerSumInElementary K (W.size v) N) -
      aeval (fun i : Fin (W.size v) => W.esymmUnion K (W.ins v) ((i : ℕ) + 1))
        (powerSumInElementary K (W.size v) N) =
      ((W.outs v).map (W.segmentPower K N)).sum - ((W.ins v).map (W.segmentPower K N)).sum :=
    fun v => congrArg₂ (· - ·)
      (W.aeval_powerSum_unionPoly N (hnd _ W.outs_nodup _ (List.mem_ofFn.2 ⟨v, rfl⟩))
        (m := W.size v) rfl)
      (W.aeval_powerSum_unionPoly N (hnd _ W.ins_nodup _ (List.mem_ofFn.2 ⟨v, rfl⟩))
        (W.sum_ins_eq_size v))
  have four : ∀ g : Fin W.numVertices → MvPolynomial W.Var K,
      ∑ v, g v = g (0 : Fin 4) + g (1 : Fin 4) + g (2 : Fin 4) + g (3 : Fin 4) :=
    fun g => Fin.sum_univ_four g
  have one : ∀ x, ([x].map (W.segmentPower K N)).sum = W.segmentPower K N x := fun x => by simp
  have two : ∀ x y, ([x, y].map (W.segmentPower K N)).sum =
      W.segmentPower K N x + W.segmentPower K N y := fun x y => by simp
  have e₀ := (hv (0 : Fin 4)).trans (congrArg₂ (· - ·) (one (Sum.inr (1 : Fin 4)))
    (two (Sum.inl 0) (Sum.inr (0 : Fin 4))))
  have e₁ := (hv (1 : Fin 4)).trans (congrArg₂ (· - ·)
    (two (Sum.inr (0 : Fin 4)) (Sum.inr (2 : Fin 4))) (one (Sum.inl 1)))
  have e₂ := (hv (2 : Fin 4)).trans (congrArg₂ (· - ·) (two (Sum.inl 2) (Sum.inr (3 : Fin 4)))
    (one (Sum.inr (1 : Fin 4))))
  have e₃ := (hv (3 : Fin 4)).trans (congrArg₂ (· - ·) (one (Sum.inl 3))
    (two (Sum.inr (3 : Fin 4)) (Sum.inr (2 : Fin 4))))
  rw [four, e₀, e₁, e₂, e₃]
  ring

end FoamCat
