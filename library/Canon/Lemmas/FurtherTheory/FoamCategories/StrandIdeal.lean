/-
Relations between the polynomials in the dot of a 1-sheet.
-/
import Canon.Lemmas.FoamCategories.FoamCalculus.OneStrand
import Canon.Lemmas.FoamCategories.SymModel.NonDegenerate

/-!
# Polynomials in the dot of a `1`-sheet

The foams on a `1`-sheet that lies alone are the polynomials in its dot, and `foamRel` gives no
relation between them.  So if relations are added to `foamRel`, those between the polynomials are
the multiples of the added ones.

* `FurtherTheory.dotPolynomial`: the polynomial of a combination of dots.
* `FurtherTheory.dvd_dotPolynomial`: the relations on the sheet are multiples of the added ones.
-/

universe u

open FoamCat PresentedBicategory Polynomial

namespace FurtherTheory

variable {k : Type u}

/-- The polynomial of a combination of diagrams in which each layer stands for the variable. -/
noncomputable def dotPolynomial [CommRing k] : FoamCell k →ₐ[k] k[X] :=
  FreeAlgebra.lift k fun _ => X

/-- The polynomial of a dot is the variable. -/
theorem dotPolynomial_dot [CommRing k] (L R : List ℕ) :
    dotPolynomial (pieceCell k L (.dot 1 0) R) = X := by
  simp [dotPolynomial, pieceCell, FoamPiece.labels]

/-- A polynomial in the dot has this polynomial. -/
theorem dotPolynomial_aeval [CommRing k] (L R : List ℕ) (p : k[X]) :
    dotPolynomial (aeval (pieceCell k L (.dot 1 0) R) p) = p := by
  rw [← Polynomial.aeval_algHom_apply, dotPolynomial_dot, aeval_X_left_apply]

/-- Writing a web beside all layers does not change the polynomial. -/
theorem dotPolynomial_whisk [CommRing k] (u v : List WebStep) (m : FoamCell k) :
    dotPolynomial (whisk k u v m) = dotPolynomial m := by
  have h : dotPolynomial.comp (whisk k u v) = dotPolynomial := by
    apply FreeAlgebra.hom_ext
    funext l
    simp [dotPolynomial]
  exact DFunLike.congr_fun h m

/-- The foams on a `1`-sheet are the polynomials in its dot. -/
theorem aeval_dotPolynomial [CommRing k] {n : ℕ} {m : FoamCell k}
    (h : m ∈ foamCells k n (some [1]) [] []) :
    aeval (pieceCell k [] (.dot 1 0) []) (dotPolynomial m) = m := by
  have h' := mem_span_dots_of_mem_cells h
  clear h
  induction h' using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, rfl⟩ := hm
    simp only [map_pow, dotPolynomial_dot, aeval_X]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  | smul c a _ ha => rw [map_smul, map_smul, ha]

/-- **In `nFoam` there is no relation between the powers of the dot.** -/
theorem dotPolynomial_eq_zero [Field k] [CharZero k] {n : ℕ} (hn : 0 < n) {m : FoamCell k}
    (hm : m ∈ foamCells k n (some [1]) [] [])
    (h : m ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (foamRel k n) (some [1])
      [] []) : dotPolynomial m = 0 := by
  have : Infinite k := Infinite.of_injective _ Nat.cast_injective
  refine Polynomial.funext fun t => ?_
  by_contra hne
  let x : Fin n → k := fun i => t + (i : ℕ)
  have hx : Function.Injective x := fun i j e => Fin.ext (by simpa [x] using e)
  let s := SymModel.pathOf [[] ++ [({⟨0, hn⟩} : Finset (Fin n))] ++ []]
  have key : PresentedBicategory.stateOp (SymModel.foamLoc x) m (Finsupp.single s 1) =
      (dotPolynomial m).eval t • Finsupp.single s 1 := by
    conv_lhs => rw [← aeval_dotPolynomial hm, aeval_eq_sum_range]
    rw [map_sum, LinearMap.sum_apply, eval_eq_sum_range, Finset.sum_smul]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hd := SymModel.stateOp_dot x (L := []) (R := []) (CL := []) (CR := [])
      (S := ({⟨0, hn⟩} : Finset (Fin n))) (a := 1) rfl rfl 0
    rw [map_smul, LinearMap.smul_apply, SymModel.stateOp_pow_eq_smul x _ _ hd, smul_smul]
    simp [s, x, SymModel.elemOn_singleton]
  refine SymModel.notMem_ideal_foamRel hx (u := [])
    (c := SymModel.visible ([] ++ [({⟨0, hn⟩} : Finset (Fin n))] ++ []))
    (c' := SymModel.visible ([] ++ [({⟨0, hn⟩} : Finset (Fin n))] ++ []))
    (s := s) ⟨_, rfl, by simp [SymModel.Colours, SymModel.visible]⟩ ⟨rfl, rfl⟩ ?_ h
  rw [key]
  simpa using hne

/-- Every foam from the `1`-sheet leads to a web that is a straight strand. -/
theorem eq_zero_of_mem_cells_one [CommRing k] {n : ℕ} {y : List WebStep} (hy : y ≠ [])
    {m : FoamCell k} (hm : m ∈ foamCells k n (some [1]) [] y) : m = 0 := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, -⟩ := hm
    exact absurd (eq_nil_of_wordAct_one (n := n) (hd.wordAct_eq.symm.trans (wordAct_nil _))) hy
  | zero => rfl
  | add a b _ _ ha hb => rw [ha, hb, add_zero]
  | smul c a _ ha => rw [ha, smul_zero]

/-- **Relations added to `foamRel` give only their multiples.** If the polynomial of every added
relation on a `1`-sheet is a multiple of `P`, so is that of every consequence there. -/
theorem dvd_dotPolynomial [Field k] [CharZero k] {n : ℕ} (hn : 0 < n) {R : FoamRelations k}
    {P : k[X]} (hR : ∀ ρ ∈ R (some [1]) [] [], ρ ∈ foamRel k n (some [1]) [] [] ∨
      P ∣ dotPolynomial ρ) {m : FoamCell k}
    (hm : m ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod R (some [1]) [] []) :
    P ∣ dotPolynomial m := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨u, v, x', y', ρ, α, β, hρ, hρc, hα, hβ, rfl⟩ := hm
    rw [map_mul, map_mul, dotPolynomial_whisk]
    by_cases hx : u ++ x' ++ v = []
    swap
    · simp [eq_zero_of_mem_cells_one hx hα]
    simp only [List.append_eq_nil_iff] at hx
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hx
    refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _
    simp only [wordAct_nil] at hρ hρc
    by_cases hy : y' = []
    swap
    · simp [eq_zero_of_mem_cells_one hy hρc]
    subst hy
    rcases hρ with h | h
    · rcases hR ρ h with h | h
      · rw [dotPolynomial_eq_zero hn hρc (mem_ideal_of_mem h hρc)]
        exact dvd_zero _
      · exact h
    · obtain ⟨p, g, q, g', r, -, -, rfl⟩ := h
      simp [dotPolynomial]
  | zero => simp
  | add a b _ _ ha hb => simpa using dvd_add ha hb
  | smul c a _ ha => simpa [smul_eq_C_mul] using dvd_mul_of_dvd_right ha _

end FurtherTheory
