/-
Foams with integral coefficients over any commutative ring.
-/
import Canon.Lemmas.FurtherTheory.PresentedBaseChange
import Canon.Lemmas.FoamCategories.Bending.BentRelations
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Base change of foams

The relations of `sl_n` foams have integral coefficients, so an equality of integral combinations
of foams holds over every commutative ring. In particular the foams of the diagrams of
categorified `gl_m` keep its relations over every commutative ring.

* `FurtherTheory.FoamBaseChange.toRing_mem_foamRel`: integral relations of foams are relations
  over `k`.
* `FurtherTheory.FoamBaseChange.foamEq_toRing`: integral equalities of foams hold over `k`.
* `FurtherTheory.FoamBaseChange.respectsRelations`: the relations of categorified `gl_m`.
-/

universe u

open PresentedBicategory FoamCat FurtherTheory.PresentedBaseChange

noncomputable section

namespace FurtherTheory.FoamBaseChange

variable (k : Type u) [CommRing k]

/-- An integral multiple goes to the multiple by the image of the integer. -/
theorem toRing_smul {L G : Type*} (c : ℤ) (m : PreCell ℤ L G) :
    toRing k (@HSMul.hSMul ℤ _ _ (@instHSMul _ _ (FreeAlgebra.instSMul ℤ _ (A := ℤ))) c m) =
      (c : k) • toRing k m := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  congr 1
  simp

/-- A piece between sheets keeps its form. -/
@[simp]
theorem toRing_pieceCell (L : List ℕ) (π : FoamPiece) (R : List ℕ) :
    toRing k (pieceCell ℤ L π R) = pieceCell k L π R := by
  unfold pieceCell
  split_ifs <;> simp

/-- A piece placed in a web keeps its form. -/
@[simp]
theorem toRing_placed (u : List WebStep) (L : List ℕ) (π : FoamPiece) (R : List ℕ)
    (v : List WebStep) : toRing k (placed ℤ u L π R v) = placed k u L π R v := by
  rw [placed, toRing_whisk, toRing_pieceCell, placed]

/-- A decorated facet goes to the facet with the same decoration over `k`. -/
@[simp]
theorem toRing_facetDecor (L : List ℕ) (a : ℕ) (R : List ℕ) (P : MvPolynomial (Fin a) ℤ) :
    toRing k (facetDecor ℤ L a R P) = facetDecor k L a R (P.map (Int.castRingHom k)) := by
  classical
  rw [facetDecor, facetDecor, map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun d _ => ?_)
    (Finset.sum_subset (MvPolynomial.support_map_subset _ _) fun d _ hd => ?_).symm
  · rw [toRing_smul, map_list_prod, List.map_map, MvPolynomial.coeff_map]
    exact congrArg _ (congrArg List.prod (List.map_congr_left fun j _ => by simp))
  · rw [MvPolynomial.notMem_support_iff.1 hd, zero_smul]

/-- The elementary symmetric polynomials have integral coefficients. -/
@[simp]
theorem map_elemSymm (a : ℕ) (z : ℤ) :
    (elemSymm ℤ a z).map (Int.castRingHom k) = elemSymm k a z := by
  unfold elemSymm
  split_ifs <;> simp

/-- The Schur polynomials have integral coefficients. -/
@[simp]
theorem map_columnSchur (a : ℕ) {r : ℕ} (c : Fin r → ℕ) :
    (columnSchur ℤ a c).map (Int.castRingHom k) = columnSchur k a c := by
  rw [columnSchur, columnSchur, RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => map_elemSymm k a _)

/-- Signed sums over the partitions of a box go to such sums. -/
theorem toRing_boxSum (a b : ℕ)
    {f : MvPolynomial (Fin a) ℤ → MvPolynomial (Fin b) ℤ → FoamCell ℤ}
    {g : MvPolynomial (Fin a) k → MvPolynomial (Fin b) k → FoamCell k}
    (h : ∀ P Q, toRing k (f P Q) = g (P.map (Int.castRingHom k)) (Q.map (Int.castRingHom k))) :
    toRing k (boxSum ℤ a b f) = boxSum k a b g := by
  rw [boxSum, boxSum, map_sum]
  exact Finset.sum_congr rfl fun α _ => by simp [toRing_smul, h]

variable (L : List ℕ) (a b c e : ℕ) (R : List ℕ)

/-- The integral foam `mergeAssoc` goes to the one over `k`. -/
@[simp]
theorem toRing_mergeAssoc : toRing k (mergeAssoc ℤ L a b c R) = mergeAssoc k L a b c R := by
  simp [mergeAssoc]

/-- The integral foam `mergeCoassoc` goes to the one over `k`. -/
@[simp]
theorem toRing_mergeCoassoc : toRing k (mergeCoassoc ℤ L a b c R) = mergeCoassoc k L a b c R := by
  simp [mergeCoassoc]

/-- The integral foam `mergeAssocAlt` goes to the one over `k`. -/
@[simp]
theorem toRing_mergeAssocAlt :
    toRing k (mergeAssocAlt ℤ L a b c R) = mergeAssocAlt k L a b c R := by
  simp [mergeAssocAlt]

/-- The integral foam `mergeCoassocAlt` goes to the one over `k`. -/
@[simp]
theorem toRing_mergeCoassocAlt :
    toRing k (mergeCoassocAlt ℤ L a b c R) = mergeCoassocAlt k L a b c R := by
  simp [mergeCoassocAlt]

/-- The integral foam `squareToN` goes to the one over `k`. -/
@[simp]
theorem toRing_squareToN : toRing k (squareToN ℤ L a c e R) = squareToN k L a c e R := by
  simp [squareToN, toRing_whisk]

/-- The integral foam `squareToI` goes to the one over `k`. -/
@[simp]
theorem toRing_squareToI : toRing k (squareToI ℤ L a c e R) = squareToI k L a c e R := by
  simp [squareToI, toRing_whisk]

/-- The integral foam `slideLeftVertex` goes to the one over `k`. -/
@[simp]
theorem toRing_slideLeftVertex (n : ℕ) (w : Vertex) (M : List ℕ) :
    ∀ (z : List WebStep) (s : List ℕ),
      toRing k (slideLeftVertex ℤ n L w M R z s) = slideLeftVertex k n L w M R z s
  | [], _ => by simp [slideLeftVertex]
  | _ :: z, s => by
    simp [slideLeftVertex, toRing_whisk, toRing_slideLeftVertex n w M z]

/-- The integral foam `slideRightVertex` goes to the one over `k`. -/
@[simp]
theorem toRing_slideRightVertex (n : ℕ) (M : List ℕ) (w : Vertex) :
    ∀ (z : List WebStep) (s : List ℕ),
      toRing k (slideRightVertex ℤ n L M w R z s) = slideRightVertex k n L M w R z s
  | [], _ => by simp [slideRightVertex]
  | _ :: z, s => by
    simp [slideRightVertex, toRing_whisk, toRing_slideRightVertex n M w z]

variable {L a b c e R} {n : ℕ} {o : Option (List ℕ)} {x y : List WebStep} {ρ : FoamCell ℤ}

/-- The integral isotopy relations hold over `k`. -/
theorem toRing_mem_isotopyRel (h : ρ ∈ isotopyRel ℤ n o x y) :
    toRing k ρ ∈ isotopyRel k n o x y := by
  refine h.imp ?_ (Or.imp ?_ (Or.imp ?_ (Or.imp ?_ (Or.imp ?_ ?_))))
  · rintro ⟨L, a, b, R, ho, hx, hy, rfl | rfl⟩
    exacts [⟨L, a, b, R, ho, hx, hy, .inl (by simp)⟩, ⟨L, a, b, R, ho, hx, hy, .inr (by simp)⟩]
  · rintro ⟨L, a, b, R, ho, hx, hy, rfl | rfl⟩
    exacts [⟨L, a, b, R, ho, hx, hy, .inl (by simp)⟩, ⟨L, a, b, R, ho, hx, hy, .inr (by simp)⟩]
  · rintro ⟨L, u, M, v, R, ho, ⟨hx, hy, rfl⟩ | ⟨hx, hy, rfl⟩⟩
    exacts [⟨L, u, M, v, R, ho, .inl ⟨hx, hy, by simp⟩⟩,
      ⟨L, u, M, v, R, ho, .inr ⟨hx, hy, by simp⟩⟩]
  · rintro ⟨L, w, M, π, R, ho, hx, hy, rfl⟩
    exact ⟨L, w, M, π, R, ho, hx, hy, by simp⟩
  · rintro ⟨L, π, M, w, R, ho, hx, hy, rfl⟩
    exact ⟨L, π, M, w, R, ho, hx, hy, by simp⟩
  · rintro ⟨L, a, b, c, R, ho, ⟨hx, hy, rfl⟩ | ⟨hx, hy, rfl⟩⟩
    exacts [⟨L, a, b, c, R, ho, .inl ⟨hx, hy, by simp⟩⟩,
      ⟨L, a, b, c, R, ho, .inr ⟨hx, hy, by simp⟩⟩]

/-- The integral relations at seams hold over `k`. -/
theorem toRing_mem_seamRel (h : ρ ∈ seamRel ℤ o x y) : toRing k ρ ∈ seamRel k o x y := by
  obtain ⟨L, a, b, c, R, ho, ⟨hx, hy, rfl⟩ | ⟨hx, hy, rfl⟩⟩ := h
  exacts [⟨L, a, b, c, R, ho, .inl ⟨hx, hy, by simp⟩⟩,
    ⟨L, a, b, c, R, ho, .inr ⟨hx, hy, by simp⟩⟩]

/-- The integral relations of decorations hold over `k`. -/
theorem toRing_mem_decorationRel (h : ρ ∈ decorationRel ℤ o x y) :
    toRing k ρ ∈ decorationRel k o x y := by
  refine h.imp ?_ (Or.imp ?_ ?_)
  · rintro ⟨L, a, b, R, j, ho, hx, hy, rfl⟩
    exact ⟨L, a, b, R, j, ho, hx, hy, by simp [toRing_whisk]⟩
  · rintro ⟨L, b, R, α, hα, ho, hx, hy, rfl⟩
    exact ⟨L, b, R, α, hα, ho, hx, hy, by simp [toRing_whisk]⟩
  · rintro ⟨L, a, b, R, _, _, ⟨d, rfl⟩, ⟨d', rfl⟩, ho, hx, hy, rfl⟩
    exact ⟨L, a, b, R, _, _, ⟨d, rfl⟩, ⟨d', rfl⟩, ho, hx, hy, by simp [toRing_whisk, toRing_smul]⟩

/-- The integral nilHecke relations hold over `k`. -/
theorem toRing_mem_nilHeckeFoamRel (h : ρ ∈ nilHeckeFoamRel ℤ o x y) :
    toRing k ρ ∈ nilHeckeFoamRel k o x y := by
  refine h.imp ?_ ?_
  · rintro ⟨L, a, b, R, ho, hx, hy, rfl⟩
    refine ⟨L, a, b, R, ho, hx, hy, ?_⟩
    rw [map_sub, map_one, toRing_boxSum]
    intro P Q
    simp [toRing_whisk]
  · rintro ⟨L, a, b, c, d, R, ho, hx, hy, rfl⟩
    exact ⟨L, a, b, c, d, R, ho, hx, hy, by simp [toRing_whisk]⟩

/-- The integral foam `squareSum` goes to the one over `k`. -/
@[simp]
theorem toRing_squareSum (L : List ℕ) (a b c d : ℕ) (R : List ℕ) (W : List WebStep) :
    toRing k (squareSum ℤ L a b c d R W) = squareSum k L a b c d R W :=
  toRing_boxSum k _ _ fun P Q => by simp [toRing_whisk]

/-- The integral foam `tripleFirstA` goes to the one over `k`. -/
@[simp]
theorem toRing_tripleFirstA (L : List ℕ) (e : ℕ) (R : List ℕ) :
    toRing k (tripleFirstA ℤ n L e R) = tripleFirstA k n L e R := by
  unfold tripleFirstA
  split_ifs <;> simp [toRing_whisk]

/-- The integral foam `tripleSecondA` goes to the one over `k`. -/
@[simp]
theorem toRing_tripleSecondA (L : List ℕ) (e : ℕ) (R : List ℕ) :
    toRing k (tripleSecondA ℤ L e R) = tripleSecondA k L e R := by
  cases e <;> simp [tripleSecondA, toRing_whisk]

/-- The integral foam `tripleFirstB` goes to the one over `k`. -/
@[simp]
theorem toRing_tripleFirstB (L : List ℕ) (e : ℕ) (R : List ℕ) :
    toRing k (tripleFirstB ℤ n L e R) = tripleFirstB k n L e R := by
  unfold tripleFirstB
  split_ifs <;> simp [toRing_whisk]

/-- The integral foam `tripleSecondB` goes to the one over `k`. -/
@[simp]
theorem toRing_tripleSecondB (L : List ℕ) (e : ℕ) (R : List ℕ) :
    toRing k (tripleSecondB ℤ L e R) = tripleSecondB k L e R := by
  cases e <;> simp [tripleSecondB, toRing_whisk]

/-- The integral KLR relations hold over `k`. -/
theorem toRing_mem_klrFoamRel (h : ρ ∈ klrFoamRel ℤ n o x y) :
    toRing k ρ ∈ klrFoamRel k n o x y := by
  refine ⟨h.1, h.2.imp ?_ (Or.imp ?_ (Or.imp ?_ (Or.imp ?_ ?_)))⟩
  · rintro ⟨L, a, c, e, R, ha, hc, ho, hx, hy, rfl⟩
    exact ⟨L, a, c, e, R, ha, hc, ho, hx, hy, by simp⟩
  · rintro ⟨L, a, b, c, d, R, ha, hc, hs, ho, hx, hy, rfl⟩
    exact ⟨L, a, b, c, d, R, ha, hc, hs, ho, hx, hy, by simp⟩
  · rintro ⟨L, a, c, e, R, ha, hc, ho, hx, hy, rfl⟩
    refine ⟨L, a, c, e, R, ha, hc, ho, hx, hy, ?_⟩
    split_ifs <;> simp
  · rintro ⟨L, e, R, ho, hx, hy, rfl⟩
    exact ⟨L, e, R, ho, hx, hy, by simp⟩
  · rintro ⟨L, e, R, ho, hx, hy, rfl⟩
    exact ⟨L, e, R, ho, hx, hy, by simp⟩

/-- The integral pitchfork relations hold over `k`. -/
theorem toRing_mem_pitchforkRel (h : ρ ∈ pitchforkRel ℤ o x y) :
    toRing k ρ ∈ pitchforkRel k o x y := by
  refine h.imp ?_ ?_ <;> rintro ⟨L, a, b, d, e, R, ho, ⟨hx, hy, rfl⟩ | ⟨hx, hy, rfl⟩⟩
  exacts [⟨L, a, b, d, e, R, ho, .inl ⟨hx, hy, by simp [toRing_whisk]⟩⟩,
    ⟨L, a, b, d, e, R, ho, .inr ⟨hx, hy, by simp [toRing_whisk]⟩⟩,
    ⟨L, a, b, d, e, R, ho, .inl ⟨hx, hy, by simp [toRing_whisk]⟩⟩,
    ⟨L, a, b, d, e, R, ho, .inr ⟨hx, hy, by simp [toRing_whisk]⟩⟩]

/-- Integral relations of foams are relations over every commutative ring. -/
theorem toRing_mem_foamRel (h : ρ ∈ foamRel ℤ n o x y) : toRing k ρ ∈ foamRel k n o x y := by
  rcases h with ((((⟨ho, hx, rfl⟩ | h) | h) | (h | h)) | h) | h
  · exact .inl (.inl (.inl (.inl (.inl ⟨ho, hx, map_one _⟩))))
  · exact .inl (.inl (.inl (.inl (.inr (toRing_mem_isotopyRel k h)))))
  · exact .inl (.inl (.inl (.inr (toRing_mem_seamRel k h))))
  · exact .inl (.inl (.inr (.inl (toRing_mem_decorationRel k h))))
  · exact .inl (.inl (.inr (.inr (toRing_mem_nilHeckeFoamRel k h))))
  · exact .inl (.inr (toRing_mem_klrFoamRel k h))
  · exact .inr (toRing_mem_pitchforkRel k h)

/-- An equality of integral combinations of foams holds over every commutative ring. -/
theorem foamEq_toRing {p q : FoamCell ℤ} (h : FoamEq ℤ n o x y p q) :
    FoamEq k n o x y (toRing k p) (toRing k q) := by
  have e := toRing_mem_ideal (k := k) h
  rw [map_sub] at e
  refine Submodule.span_mono ?_ e
  rintro _ ⟨u, v, x', y', ρ, α, β, hR, hρ, hα, hβ, rfl⟩
  refine ⟨u, v, x', y', ρ, α, β, hR.imp_left ?_, hρ, hα, hβ, rfl⟩
  rintro ⟨σ, ⟨hσ, -⟩, rfl⟩
  exact toRing_mem_foamRel k hσ

section Generators

variable (L : List ℕ) (a b : ℕ) (R : List ℕ) (l : ℕ)

/-- The integral foam `cupEFFoam` goes to the one over `k`. -/
@[simp]
theorem toRing_cupEFFoam : toRing k (cupEFFoam ℤ L a b R) = cupEFFoam k L a b R := by
  simp [cupEFFoam]

/-- The integral foam `capEFFoam` goes to the one over `k`. -/
@[simp]
theorem toRing_capEFFoam : toRing k (capEFFoam ℤ L a b R) = capEFFoam k L a b R := by
  simp [capEFFoam]

/-- The integral foam `cupFEFoam` goes to the one over `k`. -/
@[simp]
theorem toRing_cupFEFoam : toRing k (cupFEFoam ℤ L a b R) = cupFEFoam k L a b R := by
  simp [cupFEFoam]

/-- The integral foam `capFEFoam` goes to the one over `k`. -/
@[simp]
theorem toRing_capFEFoam : toRing k (capFEFoam ℤ L a b R) = capFEFoam k L a b R := by
  simp [capFEFoam]

/-- The integral foam `bentSigma` goes to the one over `k`. -/
@[simp]
theorem toRing_bentSigma : toRing k (bentSigma ℤ L a b R) = bentSigma k L a b R := by
  simp [bentSigma, crossSameFoam, toRing_whisk]

/-- The integral foam `bentCap` goes to the one over `k`. -/
@[simp]
theorem toRing_bentCap : toRing k (bentCap ℤ L a b R l) = bentCap k L a b R l := by
  simp [bentCap, dotFoam, toRing_whisk]

/-- The integral foam `bentCup` goes to the one over `k`. -/
@[simp]
theorem toRing_bentCup : toRing k (bentCup ℤ L a b R l) = bentCup k L a b R l := by
  simp [bentCup, dotFoam, toRing_whisk]

end Generators

/-- **Categorified `gl_m` keeps its relations in foams over every commutative ring.** -/
theorem respectsRelations {m : ℕ} : RespectsRelations k n m := by
  have one_zero : ∀ p : Prop, [Decidable p] → toRing k (if p then 1 else 0 : FoamCell ℤ) =
      if p then 1 else 0 := fun p _ => by split_ifs <;> simp
  refine respectsRelations_of_bent (fun L A B R hA hB => ?_) (fun L A B R hA hB => ?_)
    fun L A B R hA hB => ?_
  · obtain ⟨ψ, φ, χ, H⟩ := exists_isBentInverse (k := ℤ) (L := L) (R := R) hA hB
    refine ⟨toRing k ψ, fun l => toRing k (φ l), fun l => toRing k (χ l), ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact toRing_mem_cells H.psi_mem
    · exact fun l hl => toRing_mem_cells (H.phi_mem l hl)
    · exact fun l hl => toRing_mem_cells (H.chi_mem l hl)
    · simpa using foamEq_toRing k H.sigma_psi
    · simpa using foamEq_toRing k H.psi_sigma
    · exact fun l hl => by simpa using foamEq_toRing k (H.psi_cap l hl)
    · exact fun l hl => by simpa using foamEq_toRing k (H.phi_sigma l hl)
    · exact fun l hl l' hl' => by simpa [one_zero] using foamEq_toRing k (H.phi_cap l hl l' hl')
    · exact fun l hl => by simpa using foamEq_toRing k (H.sigma_chi l hl)
    · exact fun l hl => by simpa using foamEq_toRing k (H.cup_psi l hl)
    · exact fun l hl l' hl' => by simpa [one_zero] using foamEq_toRing k (H.cup_chi l hl l' hl')
    · exact fun h => by simpa [toRing_smul] using foamEq_toRing k (H.phi_top h)
    · exact fun h => by simpa [toRing_smul] using foamEq_toRing k (H.chi_top h)
  · obtain ⟨φ, h₁, h₂, h₃, h₄⟩ := exists_capDuals (k := ℤ) (L := L) (R := R) hA hB
    refine ⟨fun l => toRing k (φ l), fun l hl => toRing_mem_cells (h₁ l hl), ?_, ?_, ?_⟩
    · simpa using foamEq_toRing k h₂
    · exact fun l hl l' hl' => by simpa [one_zero] using foamEq_toRing k (h₃ l hl l' hl')
    · simpa [toRing_smul] using foamEq_toRing k h₄
  · obtain ⟨χ, h₁, h₂, h₃, h₄⟩ := exists_cupDuals (k := ℤ) (L := L) (R := R) hA hB
    refine ⟨fun l => toRing k (χ l), fun l hl => toRing_mem_cells (h₁ l hl), ?_, ?_, ?_⟩
    · simpa using foamEq_toRing k h₂
    · exact fun l hl l' hl' => by simpa [one_zero] using foamEq_toRing k (h₃ l hl l' hl')
    · simpa [toRing_smul] using foamEq_toRing k h₄

end FurtherTheory.FoamBaseChange
