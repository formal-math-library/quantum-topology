/-
The degrees of sl2 foams that are made of membranes and dots.
-/
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.OpenLadders
import Canon.Lemmas.FoamCategories.Sl2.Webs.FoamMatrices
import Canon.Lemmas.FoamCategories.Sl2.Webs.FrameFoams

/-!
# Degrees of foams made of membranes and dots

The degree of a membrane labelled `1` is half the number of lines labelled `1` that reach its
brick, less one, and a membrane labelled `2` has the degree `0`.  These are the degrees of the
surfaces.  So combinations of composites have values of the degree of their closures, and a
homogeneous foam that is a combination of membranes and dots is one of the degree of the foam.

* `FoamCat.Sl2.IsMembrane.degree_eq`: **the degree of a membrane.**
* `FoamCat.Sl2.eq_of_coeff_compositeValue_ne_zero`: the degrees of values.
* `FoamCat.Sl2.degreeValues`, `FoamCat.Sl2.exists_mem_degreeValues`: **homogeneous foams.**
-/

open GlFoam GlFoam.Brick FoamBetween
open Finsupp (single)
open MvPolynomial (X)
open scoped Polynomial

noncomputable section

namespace FoamCat.Sl2

variable {H H' : ℤ × ℤ →₀ ℤ} {p : ℤ × ℤ} {c : ℤ}

/-- The lines labelled `1` at a brick are those with only one of the two pigments. -/
theorem thinDegree_eq_legCount (b : HeightFamily H 2) (p : ℤ × ℤ) :
    thinDegree H p = (legCount (b.1 0 - b.1 1) p / 2 : ℕ) - 1 := by
  rw [thinDegree, legCount]
  congr 3
  refine congrArg _ (Finset.filter_congr fun k _ => ?_)
  have hj : Odd (H (hexNeighbour p k) - H (hexNeighbour p (k - 1))) ↔
      Odd (jump H (hexLeg p k)) := by
    obtain ⟨i, j⟩ := p
    simp only [Int.odd_iff]
    fin_cases k <;> simp [jump, leftBrick, rightBrick, hexLeg, hexNeighbour,
      show j - 1 + 1 = j by ring, show i + 1 - 1 = i by ring] <;> omega
  have h₀ := b.2.2 0 (hexLeg p k)
  have h₁ := b.2.2 1 (hexLeg p k)
  have hs : jump H (hexLeg p k) = jump (b.1 0) (hexLeg p k) + jump (b.1 1) (hexLeg p k) := by
    rw [← jump_add]
    exact congrArg (jump · _) (b.2.1.symm.trans (Fin.sum_univ_two _))
  rw [hj, jump_sub, Int.odd_iff]
  generalize jump (b.1 0) (hexLeg p k) = x at *
  generalize jump (b.1 1) (hexLeg p k) = y at *
  generalize jump H (hexLeg p k) = z at *
  rcases Int.lt_trichotomy z 0 with h | rfl | h
  · rw [Int.sign_eq_neg_one_of_neg h] at h₀ h₁
    omega
  · rw [Int.sign_zero] at h₀ h₁
    omega
  · rw [Int.sign_eq_one_of_pos h] at h₀ h₁
    omega

/-- The Euler characteristic of the part labelled `1` of a membrane. -/
theorem neg_sum_stepEuler_eq {b : HeightFamily H 2} {a : HeightFamily H' 2}
    (hH' : H' = H + single p c) (hs : IsStep p b.1 a.1 ∨ IsStep p a.1 b.1) :
    -∑ x ∈ pigmentPairs 2, stepEuler p b.1 a.1 x.1 x.2 = if |c| = 1 then thinDegree H p else 0 := by
  have hp : b.1 0 p + b.1 1 p + c = a.1 0 p + a.1 1 p := by
    have h₁ := b.2.sum_apply p
    have h₂ := a.2.sum_apply p
    rw [Fin.sum_univ_two] at h₁ h₂
    rw [h₁, h₂, hH', Finsupp.add_apply, Finsupp.single_eq_same]
  rw [show pigmentPairs 2 = {(0, 1)} by decide, Finset.sum_singleton, stepEuler,
    thinDegree_eq_legCount b]
  have h : (∀ x, a.1 x p = b.1 x p ∨ a.1 x p = b.1 x p + 1) ∨
      ∀ x, b.1 x p = a.1 x p ∨ b.1 x p = a.1 x p + 1 :=
    hs.imp (fun h x => (h x).2) fun h x => (h x).2
  have hc' : |c| = 1 ↔ ¬(a.1 0 p = b.1 0 p ↔ a.1 1 p = b.1 1 p) := by
    rcases h with h | h
    · have h₀ := h 0
      have h₁ := h 1
      rcases abs_cases c with h | h <;> omega
    · have h₀ := h 0
      have h₁ := h 1
      rcases abs_cases c with h | h <;> omega
  by_cases h1 : |c| = 1
  · rw [if_pos h1, if_neg (hc'.1 h1)]
    ring
  · rw [if_neg h1, if_pos (not_not.1 fun h => h1 (hc'.2 h)), neg_zero]

/-- A height and the one raised at a brick have pairs of heights that differ by a step. -/
theorem isStep_floorFamily (H : ℤ × ℤ →₀ ℤ) (p : ℤ × ℤ) {k : ℕ} (hk : k ≤ 2) :
    IsStep p (floorFamily H 2) (floorFamily (H + single p (k : ℤ)) 2) := fun x => by
  have hx := x.2
  refine ⟨fun q hq => ?_, ?_⟩
  · simp [Finsupp.single_eq_of_ne hq]
  · simp only [floorFamily_apply, Finsupp.add_apply, Finsupp.single_eq_same]
    omega

/-- **The degree of a membrane** is that of its surface. -/
theorem IsMembrane.degree_eq {S : FoamBetween (web H) (web H')} (hS : IsMembrane S)
    (hb : IsBounded 2 H) (hb' : IsBounded 2 H') (hc : |c| = 1 ∨ |c| = 2)
    (hH' : H' = H + single p c) :
    S.toDecoratedFoam.degree 2 = if |c| = 1 then thinDegree H p else 0 := by
  have hf : ∀ {H : ℤ × ℤ →₀ ℤ} (b : HeightFamily H 2),
      IsFillable (Γ := web H) (familyColouring H b.1) := fun b =>
    (hasIntegralSplitting_web 2 _).isFillable b.2.isColouring
  have hk : ∀ {q : ℤ × ℤ} {d : ℤ}, single q d = single p c → d ≠ 0 → q = p ∧ d = c := fun h hd => by
    rcases (Finsupp.single_eq_single_iff _ _ _ _).1 h with h | h
    exacts [h, (hd h.1).elim]
  cases hS with
  | @raise q k hk' =>
    obtain ⟨rfl, rfl⟩ := hk (add_left_cancel hH') (by omega)
    have h2 : k ≤ 2 := by
      rw [Nat.abs_cast] at hc
      omega
    have hs := isStep_floorFamily H q h2
    exact (degree_brickRaise hk' 1 ⟨_, hb.isHeightFamily_floorFamily two_pos⟩
      ⟨_, hb'.isHeightFamily_floorFamily two_pos⟩ hs (hf _) (hf _)).trans (by
        rw [← neg_sum_stepEuler_eq (b := ⟨_, hb.isHeightFamily_floorFamily two_pos⟩)
          (a := ⟨_, hb'.isHeightFamily_floorFamily two_pos⟩) rfl (.inl hs)]
        simp)
  | @lower q k hk' =>
    obtain ⟨rfl, rfl⟩ := hk (add_left_cancel hH') (by omega)
    have h2 : k ≤ 2 := by
      rw [abs_neg, Nat.abs_cast] at hc
      omega
    have hs := isStep_floorFamily (H + single q (-(k : ℤ))) q h2
    rw [add_assoc, ← Finsupp.single_add, neg_add_cancel, Finsupp.single_zero, add_zero] at hs
    exact (degree_brickLower hk' 1 ⟨_, hb.isHeightFamily_floorFamily two_pos⟩
      ⟨_, hb'.isHeightFamily_floorFamily two_pos⟩ hs (hf _) (hf _)).trans (by
        rw [← neg_sum_stepEuler_eq (b := ⟨_, hb.isHeightFamily_floorFamily two_pos⟩)
          (a := ⟨_, hb'.isHeightFamily_floorFamily two_pos⟩) rfl (.inr hs)]
        simp)

/-! ### Composites -/

/-- A web with an edge labelled more than `2` has no colourings. -/
theorem isEmpty_colourings (hb : ¬IsBounded 2 H) : IsEmpty {γ // γ ∈ (web H).colourings 2} := by
  classical
  obtain ⟨s, hs⟩ := not_forall.1 hb
  obtain ⟨e, he⟩ := exists_segmentOf_eq (H := H) (s := s) fun h => hs (by simp [h])
  refine ⟨fun γ => hs ?_⟩
  have h : (γ.1 e).card = (jump H (segmentOf H e)).natAbs := (Finset.mem_filter.1 γ.2).2.1 e
  rw [← he, ← h]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 2)

/-- The row of a foam with a dot. -/
theorem dot_mem_rowPart {Γ : PlaneWeb} {d : ℤ} {x : {γ // γ ∈ Γ.colourings 2} → RatFunInt 2}
    (hx : x ∈ rowPart 2 Γ d) (e : Fin Γ.numEdges) :
    (fun γ => x γ * algebraMap _ (RatFunInt 2) (∑ i ∈ γ.1 e, (X i : MvPolynomial (Fin 2) ℤ))) ∈
      rowPart 2 Γ (d + 2) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, n, F, hp, hF, rfl, rfl⟩ := hx
    by_cases h : ∀ f, (F.decoration f).1 ≠ 0
    · obtain ⟨h₁, h₂⟩ := F.withTopDot_degree (N := 2) (Γ.thickness_pos e).ne' hF h
      refine Submodule.subset_span ⟨p, n, F.withTopDot e, hp, h₁, by rw [h₂]; ring,
        funext fun γ => ?_⟩
      rw [colourVector_withTopDot, mul_assoc]
    · convert zero_mem (rowPart 2 Γ _) using 1
      funext γ
      rw [colourVector_eq_zero_of_decoration F h]
      simp
  | zero =>
    convert zero_mem (rowPart 2 Γ (d + 2)) using 1
    exact funext fun γ => zero_mul _
  | add x y _ _ hx hy =>
    convert add_mem hx hy using 1
    exact funext fun γ => add_mul _ _ _
  | smul a x _ hx =>
    convert Submodule.smul_mem _ a hx using 1
    exact funext fun γ => by simp [mul_assoc]

/-- The row of a stack. -/
theorem row_stack {Γ Γ' : PlaneWeb} (A : FoamBetween PlaneWeb.empty Γ) (W : FoamBetween Γ Γ') :
    (fun γ : {γ // γ ∈ Γ'.colourings 2} => colourVector 2 (A.stack W) γ.1) =
      Matrix.vecMul (fun γ : {γ // γ ∈ Γ.colourings 2} => colourVector 2 A γ.1)
        (fun γ γ' => colourMatrix 2 W γ.1 γ'.1 : Matrix {γ // γ ∈ Γ.colourings 2}
          {γ // γ ∈ Γ'.colourings 2} (RatFunInt 2)) := by
  funext γ'
  rw [colourVector_stack]
  exact sum_labelling_eq_sum_colourings (N := 2) _ fun γ hγ => by
    rw [colourVector_eq_zero A fun h => hγ h.isColouring, zero_mul]

/-- The row of a foam with a membrane. -/
theorem IsMembrane.row_mem {S : FoamBetween (web H) (web H')} (hS : IsMembrane S)
    (hc : |c| = 1 ∨ |c| = 2) (hH' : H' = H + single p c) {A : FoamBetween PlaneWeb.empty (web H)}
    {d : ℤ} (hA : (fun γ : {γ // γ ∈ (web H).colourings 2} => colourVector 2 A γ.1) ∈
      rowPart 2 (web H) d) :
    (fun γ : {γ // γ ∈ (web H').colourings 2} => colourVector 2 (A.stack S) γ.1) ∈
      rowPart 2 (web H') (d + if |c| = 1 then thinDegree H p else 0) := by
  by_cases hb' : IsBounded 2 H'
  swap
  · have := isEmpty_colourings hb'
    convert zero_mem (rowPart 2 (web H') _)
  rw [row_stack]
  by_cases hb : IsBounded 2 H
  swap
  · have := isEmpty_colourings hb
    convert zero_mem (rowPart 2 (web H') _) using 1
    exact funext fun γ => Finset.sum_of_isEmpty _
  rw [← hS.degree_eq hb hb' hc hH']
  refine vecMul_mem_rowPart hA (colourMatrix_mem_matrixPart ?_)
  cases hS with
  | raise => exact (isHomogeneous_brick _ 1 (MvPolynomial.isHomogeneous_one _ _)).1
  | lower => exact (isHomogeneous_brick _ 1 (MvPolynomial.isHomogeneous_one _ _)).2

/-- The row of a composite has its degree. -/
theorem IsComposite.row_mem {R : Set (ℤ × ℤ)} {H₀ : ℤ × ℤ →₀ ℤ} {l : List Move}
    {T : Continuation H₀ H} {e d : ℤ} (h : IsComposite R l T e)
    {A : FoamBetween PlaneWeb.empty (web H₀)}
    (hA : (fun γ : {γ // γ ∈ (web H₀).colourings 2} => colourVector 2 A γ.1) ∈
      rowPart 2 (web H₀) d) :
    (fun γ : {γ // γ ∈ (web H).colourings 2} => colourVector 2 (T _ A) γ.1) ∈
      rowPart 2 (web H) (d + e) := by
  induction h with
  | nil => simpa using hA
  | membrane h hp hc hH' hS ih =>
    rw [← add_assoc]
    exact hS.row_mem hc hH' ih
  | dot h e hl hr ih =>
    rw [← add_assoc]
    simp only [colourVector_withTopDot]
    exact dot_mem_rowPart ih e

/-! ### Values -/

/-- The value at a variable and its negative of a symmetric polynomial of one degree. -/
theorem eq_of_coeff_oppositeValue_ne_zero {q : SymPoly 2 ℤ} {m : ℤ} (hq : IsSymDegree q m) {n : ℕ}
    (h : (oppositeValue q).coeff n ≠ 0) : 2 * (n : ℤ) = m := by
  have e : oppositeValue q = ∑ s ∈ q.1.support, Polynomial.C (q.1.coeff s) *
      ∏ i, (![Polynomial.X, -Polynomial.X] : Fin 2 → ℤ[X]) i ^ s i :=
    (MvPolynomial.aeval_def _ _).trans (MvPolynomial.eval₂_eq' _ _ _)
  rw [e, Polynomial.finsetSum_coeff] at h
  obtain ⟨s, hs, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hp : ∏ i, (![Polynomial.X, -Polynomial.X] : Fin 2 → ℤ[X]) i ^ s i =
      Polynomial.C ((-1) ^ s 1) * Polynomial.X ^ (s 0 + s 1) := by
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_pow, map_neg, map_one]
    rw [neg_pow, pow_add]
    ring
  rw [hp, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hn
  have hn' : n = s 0 + s 1 := by
    by_contra hne
    simp [hne] at hn
  rw [← hq s hs, hn', Finsupp.degree_eq_sum, Fin.sum_univ_two]

/-- The value of a closed foam that is cut along a web has the degree of the two parts. -/
theorem isSymDegree_value {Γ : PlaneWeb} {d : ℤ} {A : FoamBetween PlaneWeb.empty Γ}
    (hA : (fun γ : {γ // γ ∈ Γ.colourings 2} => colourVector 2 A γ.1) ∈ rowPart 2 Γ d)
    {B : FoamBetween Γ PlaneWeb.empty} (hB : B.toDecoratedFoam.IsHomogeneous) :
    IsSymDegree ((A.stack B).toDecoratedFoam.polynomialValue 2 ℤ)
      (d + B.toDecoratedFoam.degree 2) := by
  obtain ⟨r, hr, e⟩ := exists_dotProduct_eq_isSymDegree hA (colourCovector_mem_columnPart hB)
  convert hr
  refine algebraMap_symPoly_injective ?_
  rw [e, algebraMap_polynomialValue_int]
  exact (sum_colourings_colourVector_mul A B).symm

/-- **Combinations of composites of degree `d`** have values of the degree of their closures. -/
theorem eq_of_coeff_compositeValue_ne_zero {R : Set (ℤ × ℤ)} {d : ℤ}
    {F : FreeAlgebra (SymPoly 2 ℤ) Move}
    {f : FoamBetween PlaneWeb.empty (web H) → FoamBetween (web H') PlaneWeb.empty → ℤ[X]}
    (h : (F, f) ∈ compositeValues R H H' d) {A : FoamBetween PlaneWeb.empty (web H)}
    (hA : A.toDecoratedFoam.IsHomogeneous) {B : FoamBetween (web H') PlaneWeb.empty}
    (hB : B.toDecoratedFoam.IsHomogeneous) {n : ℕ} (hn : (f A B).coeff n ≠ 0) :
    2 * (n : ℤ) = A.toDecoratedFoam.degree 2 + d + B.toDecoratedFoam.degree 2 := by
  refine compositeValues_induction (P := fun _ f => (f A B).coeff n ≠ 0 → 2 * (n : ℤ) =
    A.toDecoratedFoam.degree 2 + d + B.toDecoratedFoam.degree 2) (fun l T e s k hT hs hd hn => ?_)
    (fun h => absurd rfl h) (fun F f F' f' h h' hn => ?_) (fun a F f h hn => ?_) h hn
  · rw [eq_of_coeff_oppositeValue_ne_zero ((IsSymDegree.of_isHomogeneous hs).mul
      (isSymDegree_value (hT.row_mem (colourVector_mem_rowPart hA)) hB)) hn, ← hd]
    ring
  · rw [Pi.add_apply, Pi.add_apply, Polynomial.coeff_add] at hn
    by_cases h0 : (f A B).coeff n = 0
    · exact h' fun h1 => hn (by rw [h0, h1, add_zero])
    · exact h h0
  · refine h fun h0 => hn ?_
    rw [Pi.smul_apply, Pi.smul_apply, Polynomial.coeff_smul, h0, smul_zero]

/-! ### Combinations of one degree -/

variable {m L : ℕ} {d : ℤ}

/-- Combinations of degree `d` of composites of membranes at inner bricks of the frame and of dots
in it, with the values of their closures. -/
def degreeValues (m L : ℕ) (H₀ H : ℤ × ℤ →₀ ℤ) (d : ℤ) :
    Submodule ℤ (FreeAlgebra (SymPoly 2 ℤ) Move ×
      (FoamBetween PlaneWeb.empty (web H₀) → FoamBetween (web H) PlaneWeb.empty → ℤ[X])) :=
  Submodule.span ℤ {x | ∃ (l : List Move) (T : Continuation H₀ H) (e : ℤ) (s : SymPoly 2 ℤ) (k : ℕ),
    IsComposite (ladderBricks m L) l T e ∧ IsInner m L l ∧ s.1.IsHomogeneous k ∧ e + 2 * k = d ∧
      x = (s • (l.map (FreeAlgebra.ι (SymPoly 2 ℤ))).prod, fun A B =>
        oppositeValue (s * ((T _ A).stack B).toDecoratedFoam.polynomialValue 2 ℤ))}

/-- They are combinations of composites of their degree. -/
theorem degreeValues_le : degreeValues m L H H' d ≤ compositeValues (ladderBricks m L) H H' d :=
  Submodule.span_mono fun _ ⟨l, T, e, s, k, hT, _, hs, hd, hx⟩ => ⟨l, T, e, s, k, hT, hs, hd, hx⟩

/-- All combinations are sums of combinations of one degree. -/
theorem frameValues_eq_iSup : frameValues m L H H' = ⨆ d, degreeValues m L H H' d :=
  le_antisymm (Submodule.span_le.2 fun _ ⟨l, T, e, s, k, hT, hl, hs, hx⟩ =>
    le_iSup (fun d => degreeValues m L H H' d) (e + 2 * k)
      (Submodule.subset_span ⟨l, T, e, s, k, hT, hl, hs, rfl, hx⟩))
    (iSup_le fun _ => Submodule.span_mono fun _ ⟨l, T, e, s, k, hT, hl, hs, _, hx⟩ =>
      ⟨l, T, e, s, k, hT, hl, hs, hx⟩)

/-- They are among all combinations. -/
theorem degreeValues_le_frameValues : degreeValues m L H H' d ≤ frameValues m L H H' :=
  (le_iSup (fun d => degreeValues m L H H' d) d).trans frameValues_eq_iSup.ge

/-- **Homogeneous foams** that are combinations of membranes and dots are combinations of their
degree. -/
theorem exists_mem_degreeValues {F : FreeAlgebra (SymPoly 2 ℤ) Move}
    {V : FoamBetween (web H) (web H')} (hV : V.toDecoratedFoam.IsHomogeneous) (h : (F, fun A B =>
      oppositeValue (((A.stack V).stack B).toDecoratedFoam.polynomialValue 2 ℤ)) ∈
        frameValues m L H H') : ∃ F' : FreeAlgebra (SymPoly 2 ℤ) Move, (F', fun A B =>
      oppositeValue (((A.stack V).stack B).toDecoratedFoam.polynomialValue 2 ℤ)) ∈
        degreeValues m L H H' (V.toDecoratedFoam.degree 2) := by
  rw [frameValues_eq_iSup, Submodule.mem_iSup_iff_exists_finsupp] at h
  obtain ⟨c, hc, hsum⟩ := h
  obtain ⟨K, _, θ, φ, hθ, hφθ, h0, hX⟩ := exists_opposite_variables
  obtain ⟨g, hg⟩ := exists_gauge 2
  have hφ : φ (X 0) ≠ φ (X 1) := fun h => zero_ne_one (injective_of_transcendental h0 hX h)
  obtain ⟨F', f, hF⟩ : ∃ F' f, c (V.toDecoratedFoam.degree 2) = (F', f) := ⟨_, _, rfl⟩
  have hf : (F', f) ∈ degreeValues m L H H' (V.toDecoratedFoam.degree 2) := hF ▸ hc _
  have hi : (F', f) ∈ ⨆ d, compositeValues (ladderBricks m L) H H' d :=
    le_iSup (fun d => compositeValues (ladderBricks m L) H H' d) _ (degreeValues_le hf)
  suffices hm : HasMatrix φ F' (familyMatrix φ g V) by
    obtain rfl := hm.value_eq hθ hφθ hφ hg hi
    exact ⟨F', hf⟩
  refine hasMatrix_of_value_eq hφθ hφ hg hi fun A B hA hB => ?_
  have hs : oppositeValue (((A.stack V).stack B).toDecoratedFoam.polynomialValue 2 ℤ) =
      ∑ e ∈ c.support, (c e).2 A B := by
    refine (congrFun (congrFun (congrArg Prod.snd hsum) A) B).symm.trans ?_
    rw [Finsupp.sum, Prod.snd_sum, Finset.sum_apply, Finset.sum_apply]
  have hc' : ∀ e n, ((c e).2 A B).coeff n ≠ 0 →
      2 * (n : ℤ) = A.toDecoratedFoam.degree 2 + e + B.toDecoratedFoam.degree 2 := fun e n hn =>
    eq_of_coeff_compositeValue_ne_zero (F := (c e).1) (degreeValues_le (hc e)) hA hB hn
  have hA' : (fun γ : {γ // γ ∈ (web H').colourings 2} => colourVector 2 (A.stack V) γ.1) ∈
      rowPart 2 (web H') (A.toDecoratedFoam.degree 2 + V.toDecoratedFoam.degree 2) := by
    rw [row_stack]
    exact vecMul_mem_rowPart (colourVector_mem_rowPart hA) (colourMatrix_mem_matrixPart hV)
  ext n
  by_cases hn : 2 * (n : ℤ) = A.toDecoratedFoam.degree 2 + V.toDecoratedFoam.degree 2 +
      B.toDecoratedFoam.degree 2
  · rw [hs, Polynomial.finsetSum_coeff, Finset.sum_eq_single (V.toDecoratedFoam.degree 2), hF]
    · refine fun e _ he => by_contra fun h => he ?_
      have := hc' e n h
      omega
    · intro h
      rw [Finsupp.notMem_support_iff.1 h]
      rfl
  · rw [not_not.1 fun h => hn (eq_of_coeff_oppositeValue_ne_zero (isSymDegree_value hA' hB) h)]
    exact not_not.1 fun h => hn (by simpa [hF] using hc' _ n (by rwa [hF]))

end FoamCat.Sl2
