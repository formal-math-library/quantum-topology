/-
What vanishes in categorified quantum sl_m vanishes in foams.
-/
import Canon.Lemmas.FoamCategories.Sl2.SkewHoweInverses
import Canon.Lemmas.FoamCategories.Sl2.UIntoA

/-!
# The relations of categorified `sl_m` in foams

The images of the generators of Rouquier's 2-category keep all its relations, over labels with
the differences of the weight.  Composed with Brundan's substitution they send the generators of
the 2-category of Khovanov and Lauda to foams, keeping all its relations.

* `FoamCat.Sl2.foamImage_mem_foamIdeal`: what vanishes in `A` vanishes in foams.
* `FoamCat.Sl2.uFoamImage`, `FoamCat.Sl2.uFoamImage_mem_foamIdeal`: the same for `U`.
-/

open PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} [FoamRelations m] {x : Option (Labels m)} {lam : Fin (m - 1) → ℤ}
  {u v : List (Step m)}

/-- **What vanishes in Rouquier's 2-category vanishes in foams.** -/
theorem foamImage_mem_foamIdeal (hx : IsOver x lam) {c : ACell m}
    (hc : c ∈ KacMoody.A.rel (slRoot m) (slCoroot m) ℤ (slQ ℤ m) lam u v) :
    foamImage x c ∈ foamIdeal x (singles u) (singles v) := by
  refine foamImage_mem_foamIdeal_of (fun y mu hy s t ρ hρ hρc => ?_) hx hc
  rcases hρ with h | h
  · exact foamImage_coreRel_mem h hρc
  · exact foamImage_invRel_mem hy h hρc

/-- The combinations of diagrams of the generators of the 2-category of Khovanov and Lauda. -/
abbrev UCell (m : ℕ) : Type :=
  PreCell ℤ (Step m) (KacMoody.Gen (Fin (m - 1)) (Fin (m - 1) → ℤ)
    (KacMoody.LeftGen (Fin (m - 1)) (Fin (m - 1) → ℤ)))

/-- The image in foams of a combination of diagrams of categorified quantum `sl_m`, seen from
the labels `x`. -/
def uFoamImage (x : Option (Labels m)) : UCell m →ₐ[ℤ] Cell m :=
  (foamImage x).comp (subst (KacMoody.imgUA ℤ (slRoot m) (slCoroot m) (slBubble ℤ m)))

omit [FoamRelations m] in
/-- The matrix of the scalars is symmetric under exchanging the variables. -/
theorem slQ_symm (i j : Fin (m - 1)) :
    slQ ℤ m i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (slQ ℤ m j i) := by
  by_cases h : i = j
  · subst h
    simp [slQ]
  by_cases ha : (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1
  · simp [slQ, h, Ne.symm h, ha, ha.symm, add_comm]
  · rw [not_or] at ha
    simp [slQ, h, Ne.symm h, ha.1, ha.2, slScalar]

/-- **What vanishes in categorified quantum `sl_m` vanishes in foams.** -/
theorem uFoamImage_mem_foamIdeal (hx : IsOver x lam) {c : UCell m}
    (hc : c ∈ KacMoody.U.rel (slRoot m) (slCoroot m) ℤ (slQ ℤ m) (slBubble ℤ m) lam u v) :
    uFoamImage x c ∈ foamIdeal x (singles u) (singles v) :=
  foamImage_mem_foamIdeal hx
    (subst_imgUA_mem_A_ideal (QuantumGroup.glCartan m) (fun _ _ => rfl) (fun i => by simp [slQ])
      slQ_symm slQ_isWeightedHomogeneous (slScalar ℤ m) (fun _ _ hij => coeff_slQ hij)
      (fun i => by simp [slScalar]) (slBubble ℤ m) slBubble_add_slRoot hc)

omit [FoamRelations m] in
/-- The image of a combination of diagrams of categorified quantum `sl_m` goes between the
ladders of its words. -/
theorem uFoamImage_mem_cells {c : UCell m}
    (hc : c ∈ cells ℤ (KacMoody.act (slRoot m)) (KacMoody.Gen.reg KacMoody.leftReg)
      (KacMoody.Gen.dom KacMoody.leftDom) (KacMoody.Gen.cod KacMoody.leftCod) lam u v) :
    uFoamImage x c ∈ foamCells x (singles u) (singles v) :=
  foamImage_mem_cells
    (subst_mem_cells (KacMoody.imgUA_mem_cells ℤ (slRoot m) (slCoroot m) (slBubble ℤ m)) hc)

end FoamCat.Sl2
