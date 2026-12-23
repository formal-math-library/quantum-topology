/-
Pairings of combinations of foams through the colourings of a web, and bases from dual families.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.DualFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.GradedFamiliesAlgebra
import Canon.Lemmas.LinkPoly.FoamEvaluation.FoamWeightsSquare
import Canon.Lemmas.LinkPoly.FoamEvaluation.StateSpaceFinite
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackDegreeDecorated
import Canon.Lemmas.LinkPoly.FoamEvaluation.DegreeHomogeneous
import Canon.Lemmas.LinkPoly.FoamEvaluation.EulerSpecialChain

/-!
# Graded families of foams

Combinations of foams into a web are rows over the colourings of the web, combinations out of it
columns, and the pairing is the product of a row and a column.  Dual families of foams have as
many members as the web has colourings, so they span, and they give a homogeneous basis of the
state space.

* `GlFoam.colourRow`, `GlFoam.colourColumn`, `GlFoam.combinationMatrix`: the rows, columns and
  matrices.
* `GlFoam.foamPairing_colour`: the pairing through them.
* `GlFoam.isSymDegree_foamPairing`: the pairing adds degrees.
* `GlFoam.exists_row_comp`, `GlFoam.exists_column_comp`: composition with combinations of foams.
* `GlFoam.HasDualFamilies.hasHomogeneousBasis`: the basis.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

open FoamBetween

variable {N : ℕ} {Γ Γ' : PlaneWeb}

/-- A symmetric polynomial as a rational function. -/
noncomputable def symPolyMap (N : ℕ) :
    SymPoly N ℚ →+* FractionRing (MvPolynomial (Fin N) ℚ) :=
  (algebraMap (MvPolynomial (Fin N) ℚ) (FractionRing (MvPolynomial (Fin N) ℚ))).comp
    (MvPolynomial.symmetricSubalgebra (Fin N) ℚ).val.toRingHom

/-- Symmetric polynomials are rational functions. -/
theorem symPolyMap_injective (N : ℕ) : Function.Injective (symPolyMap N) :=
  (IsFractionRing.injective (MvPolynomial (Fin N) ℚ)
    (FractionRing (MvPolynomial (Fin N) ℚ))).comp Subtype.val_injective

/-- The colour vector of a combination of foams into a web, over its colourings. -/
noncomputable def colourRow (N : ℕ) (u : FoamBetween PlaneWeb.empty Γ →₀ SymPoly N ℚ)
    (γ : {γ // γ ∈ Γ.colourings N}) : FractionRing (MvPolynomial (Fin N) ℚ) :=
  u.sum fun F p => symPolyMap N p * ratFunMap N ℚ (colourVector N F γ.1)

/-- The colour covector of a combination of foams out of a web, over its colourings. -/
noncomputable def colourColumn (N : ℕ) (v : FoamBetween Γ PlaneWeb.empty →₀ SymPoly N ℚ)
    (γ : {γ // γ ∈ Γ.colourings N}) : FractionRing (MvPolynomial (Fin N) ℚ) :=
  v.sum fun G q => symPolyMap N q * ratFunMap N ℚ (colourCovector N G γ.1)

/-- The colour matrix of a combination of foams between two webs, over their colourings. -/
noncomputable def combinationMatrix (N : ℕ) (f : FoamBetween Γ Γ' →₀ SymPoly N ℚ) :
    Matrix {γ // γ ∈ Γ.colourings N} {γ // γ ∈ Γ'.colourings N}
      (FractionRing (MvPolynomial (Fin N) ℚ)) :=
  fun γ γ' => f.sum fun W p => symPolyMap N p * ratFunMap N ℚ (colourMatrix N W γ.1 γ'.1)

section Linear

variable (u u' : FoamBetween PlaneWeb.empty Γ →₀ SymPoly N ℚ)
  (v v' : FoamBetween Γ PlaneWeb.empty →₀ SymPoly N ℚ)
  (f f' : FoamBetween Γ Γ' →₀ SymPoly N ℚ)

/-- The row of zero. -/
theorem colourRow_zero : colourRow N (0 : FoamBetween PlaneWeb.empty Γ →₀ SymPoly N ℚ) = 0 :=
  funext fun _ => Finsupp.sum_zero_index

/-- The row of a sum. -/
theorem colourRow_add : colourRow N (u + u') = colourRow N u + colourRow N u' :=
  funext fun _ => Finsupp.sum_add_index' (fun _ => by simp)
    fun _ _ _ => by rw [map_add, add_mul]

/-- The row of a single foam. -/
theorem colourRow_single (F : FoamBetween PlaneWeb.empty Γ) (p : SymPoly N ℚ) :
    colourRow N (Finsupp.single F p) =
      fun γ => symPolyMap N p * ratFunMap N ℚ (colourVector N F γ.1) :=
  funext fun _ => Finsupp.sum_single_index (by simp)

/-- The column of zero. -/
theorem colourColumn_zero :
    colourColumn N (0 : FoamBetween Γ PlaneWeb.empty →₀ SymPoly N ℚ) = 0 :=
  funext fun _ => Finsupp.sum_zero_index

/-- The column of a sum. -/
theorem colourColumn_add : colourColumn N (v + v') = colourColumn N v + colourColumn N v' :=
  funext fun _ => Finsupp.sum_add_index' (fun _ => by simp)
    fun _ _ _ => by rw [map_add, add_mul]

/-- The column of a single foam. -/
theorem colourColumn_single (G : FoamBetween Γ PlaneWeb.empty) (p : SymPoly N ℚ) :
    colourColumn N (Finsupp.single G p) =
      fun γ => symPolyMap N p * ratFunMap N ℚ (colourCovector N G γ.1) :=
  funext fun _ => Finsupp.sum_single_index (by simp)

/-- The matrix of zero. -/
theorem combinationMatrix_zero :
    combinationMatrix N (0 : FoamBetween Γ Γ' →₀ SymPoly N ℚ) = 0 :=
  Matrix.ext fun _ _ => Finsupp.sum_zero_index

/-- The matrix of a sum. -/
theorem combinationMatrix_add :
    combinationMatrix N (f + f') = combinationMatrix N f + combinationMatrix N f' :=
  Matrix.ext fun _ _ => Finsupp.sum_add_index' (fun _ => by simp)
    fun _ _ _ => by rw [map_add, add_mul]

/-- The matrix of a single foam. -/
theorem combinationMatrix_single (W : FoamBetween Γ Γ') (p : SymPoly N ℚ) :
    combinationMatrix N (Finsupp.single W p) =
      fun γ γ' => symPolyMap N p * ratFunMap N ℚ (colourMatrix N W γ.1 γ'.1) :=
  funext fun _ => funext fun _ => Finsupp.sum_single_index (by simp)

end Linear

/-- A sum over labellings that lives on colourings. -/
theorem sum_labelling_eq_sum_colourings {M : Type*} [AddCommMonoid M]
    (a : (Fin Γ.numEdges → Finset (Fin N)) → M) (ha : ∀ γ, ¬ Γ.IsColouring γ → a γ = 0) :
    ∑ γ, a γ = ∑ γ : {γ // γ ∈ Γ.colourings N}, a γ.1 := by
  classical
  rw [← Finset.sum_subtype (Γ.colourings N) (fun _ => Iff.rfl) a]
  exact (Finset.sum_subset (Finset.subset_univ _) fun γ _ hγ =>
    ha γ fun h => hγ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)).symm

/-- The pairing of two single foams. -/
theorem symPolyMap_polynomialValue (F : FoamBetween PlaneWeb.empty Γ)
    (G : FoamBetween Γ PlaneWeb.empty) :
    symPolyMap N ((F.stack G).toDecoratedFoam.polynomialValue N ℚ) =
      ∑ γ : {γ // γ ∈ Γ.colourings N}, ratFunMap N ℚ (colourVector N F γ.1) *
        ratFunMap N ℚ (colourCovector N G γ.1) := by
  rw [show symPolyMap N ((F.stack G).toDecoratedFoam.polynomialValue N ℚ) = _ from
    algebraMap_polynomialValue N ℚ _ (isClosed_stack F G), evaluation_stack_eq_sum, map_sum,
    sum_labelling_eq_sum_colourings]
  · exact Finset.sum_congr rfl fun γ _ => map_mul _ _ _
  · intro γ hγ
    rw [colourVector_eq_zero F fun h => hγ h.isColouring, zero_mul, map_zero]

/-- The pairing of two singles. -/
theorem foamPairing_single_single (F : FoamBetween PlaneWeb.empty Γ)
    (G : FoamBetween Γ PlaneWeb.empty) (p q : SymPoly N ℚ) :
    foamPairing N ℚ Γ (Finsupp.single F p) (Finsupp.single G q) =
      p * (q * (F.stack G).toDecoratedFoam.polynomialValue N ℚ) := by
  simp [foamPairing]

/-- **The pairing through colourings.** -/
theorem foamPairing_colour (u : FoamBetween PlaneWeb.empty Γ →₀ SymPoly N ℚ)
    (v : FoamBetween Γ PlaneWeb.empty →₀ SymPoly N ℚ) :
    symPolyMap N (foamPairing N ℚ Γ u v) = colourRow N u ⬝ᵥ colourColumn N v := by
  induction u using Finsupp.induction_linear with
  | zero => simp [colourRow_zero]
  | add u u' hu hu' => rw [map_add, LinearMap.add_apply, map_add, hu, hu', colourRow_add,
      add_dotProduct]
  | single F p =>
    induction v using Finsupp.induction_linear with
    | zero => simp [colourColumn_zero]
    | add v v' hv hv' => rw [map_add, map_add, hv, hv', colourColumn_add, dotProduct_add]
    | single G q =>
      rw [foamPairing_single_single, map_mul, map_mul, symPolyMap_polynomialValue,
        colourRow_single, colourColumn_single]
      simp only [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun γ _ => by ring

/-- Induction on the combinations of one degree. -/
theorem foamSpanPart_induction {d : ℤ} {P : (FoamBetween Γ Γ' →₀ SymPoly N ℚ) → Prop}
    (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsingle : ∀ (p : SymPoly N ℚ) (n : ℕ) (F : FoamBetween Γ Γ'), p.1.IsHomogeneous n →
      F.toDecoratedFoam.IsHomogeneous → 2 * (n : ℤ) + F.toDecoratedFoam.degree N = d →
        P (Finsupp.single F p))
    {x : FoamBetween Γ Γ' →₀ SymPoly N ℚ} (hx : x ∈ foamSpanPart N Γ Γ' d) : P x := by
  suffices h : ∀ c : ℚ, P (c • x) by simpa using h 1
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, n, F, hp, hF, hd, rfl⟩ := hx
    intro c
    rw [Finsupp.smul_single]
    refine hsingle (c • p) n F ?_ hF hd
    exact (MvPolynomial.homogeneousSubmodule (Fin N) ℚ n).smul_mem c hp
  | zero => intro c; rw [smul_zero]; exact h0
  | add x y _ _ hx hy => intro c; rw [smul_add]; exact hadd _ _ (hx c) (hy c)
  | smul a x _ hx => intro c; rw [smul_smul]; exact hx _

/-- A single foam with a homogeneous coefficient lies in the part of its degree. -/
theorem single_mem_foamSpanPart {p : SymPoly N ℚ} {n : ℕ} {F : FoamBetween Γ Γ'}
    (hp : p.1.IsHomogeneous n) (hF : F.toDecoratedFoam.IsHomogeneous) :
    Finsupp.single F p ∈ foamSpanPart N Γ Γ' (2 * n + F.toDecoratedFoam.degree N) :=
  Submodule.subset_span ⟨p, n, F, hp, hF, rfl, rfl⟩

/-- A foam with a zero decoration has a zero colour vector. -/
theorem colourVector_eq_zero_of_decoration (F : FoamBetween PlaneWeb.empty Γ)
    (h : ¬ ∀ f, (F.decoration f).1 ≠ 0) : colourVector N F = 0 := by
  simp only [not_forall, not_not] at h
  obtain ⟨f, hf⟩ := h
  funext γ
  exact Finset.sum_eq_zero fun c _ => by rw [DecoratedFoam.numerator_eq_zero _ hf]; simp

/-- A foam with a zero decoration has a zero colour covector. -/
theorem colourCovector_eq_zero_of_decoration (G : FoamBetween Γ PlaneWeb.empty)
    (h : ¬ ∀ f, (G.decoration f).1 ≠ 0) : colourCovector N G = 0 := by
  simp only [not_forall, not_not] at h
  obtain ⟨f, hf⟩ := h
  funext γ
  exact Finset.sum_eq_zero fun c _ => by rw [DecoratedFoam.numerator_eq_zero _ hf]; simp

/-- A foam with a zero decoration has a zero colour matrix. -/
theorem colourMatrix_eq_zero_of_decoration (W : FoamBetween Γ Γ')
    (h : ¬ ∀ f, (W.decoration f).1 ≠ 0) : colourMatrix N W = 0 := by
  simp only [not_forall, not_not] at h
  obtain ⟨f, hf⟩ := h
  funext γ γ'
  exact Finset.sum_eq_zero fun c _ => by rw [DecoratedFoam.numerator_eq_zero _ hf]; simp

/-- The monomials of the value of a stack have the sum of the degrees of the parts. -/
theorem isSymDegree_polynomialValue (F : FoamBetween PlaneWeb.empty Γ)
    (G : FoamBetween Γ PlaneWeb.empty) (hF : F.toDecoratedFoam.IsHomogeneous)
    (hG : G.toDecoratedFoam.IsHomogeneous) :
    IsSymDegree ((F.stack G).toDecoratedFoam.polynomialValue N ℚ)
      (F.toDecoratedFoam.degree N + G.toDecoratedFoam.degree N) := by
  by_cases h : (∀ f, (F.decoration f).1 ≠ 0) ∧ ∀ f, (G.decoration f).1 ≠ 0
  · intro s hs
    rw [← FoamBetween.stack_decoratedDegree F G N h.1 h.2]
    exact DecoratedFoam.two_mul_degree_eq_of_mem_support _ (isClosed_stack F G)
      (F.stack_isHomogeneous G hF hG)
      (DecoratedFoam.algebraMap_integralValue _ N (isClosed_stack F G))
      ((MvPolynomial.support_map_subset (f := Int.castRingHom ℚ) _) hs)
  · have h0 : (F.stack G).toDecoratedFoam.polynomialValue N ℚ = 0 := by
      refine symPolyMap_injective N ?_
      rw [symPolyMap_polynomialValue, map_zero]
      refine Finset.sum_eq_zero fun γ _ => ?_
      rcases not_and_or.1 h with h | h
      · rw [colourVector_eq_zero_of_decoration F h]; simp
      · rw [colourCovector_eq_zero_of_decoration G h]; simp
    rw [h0]
    exact IsSymDegree.zero _

/-- **The pairing adds degrees.** -/
theorem isSymDegree_foamPairing {d e : ℤ}
    {u : FoamBetween PlaneWeb.empty Γ →₀ SymPoly N ℚ} (hu : u ∈ foamSpanPart N PlaneWeb.empty Γ d)
    {v : FoamBetween Γ PlaneWeb.empty →₀ SymPoly N ℚ} (hv : v ∈ foamSpanPart N Γ PlaneWeb.empty e) :
    IsSymDegree (foamPairing N ℚ Γ u v) (d + e) := by
  refine foamSpanPart_induction (P := fun u => IsSymDegree (foamPairing N ℚ Γ u v) (d + e))
    ?_ ?_ ?_ hu
  · simp only [map_zero, LinearMap.zero_apply]
    exact IsSymDegree.zero _
  · intro x y hx hy
    simp only [map_add, LinearMap.add_apply]
    exact hx.add hy
  intro p n F hp hF hd
  refine foamSpanPart_induction
    (P := fun v => IsSymDegree (foamPairing N ℚ Γ (Finsupp.single F p) v) (d + e)) ?_ ?_ ?_ hv
  · rw [map_zero]
    exact IsSymDegree.zero _
  · intro x y hx hy
    rw [map_add]
    exact hx.add hy
  intro q m G hq hG he
  rw [foamPairing_single_single, ← hd, ← he]
  have := (IsSymDegree.of_isHomogeneous hp).mul ((IsSymDegree.of_isHomogeneous hq).mul
    (isSymDegree_polynomialValue F G hF hG))
  convert this using 1
  ring

/-- A combination into a web followed by a combination of foams, as seen by the colourings. -/
theorem exists_row_comp {d s : ℤ} {u : FoamBetween PlaneWeb.empty Γ →₀ SymPoly N ℚ}
    (hu : u ∈ foamSpanPart N PlaneWeb.empty Γ d) {f : FoamBetween Γ Γ' →₀ SymPoly N ℚ}
    (hf : f ∈ foamSpanPart N Γ Γ' s) :
    ∃ w ∈ foamSpanPart N PlaneWeb.empty Γ' (d + s),
      colourRow N w = Matrix.vecMul (colourRow N u) (combinationMatrix N f) := by
  refine foamSpanPart_induction (P := fun u => ∃ w ∈ foamSpanPart N PlaneWeb.empty Γ' (d + s),
    colourRow N w = Matrix.vecMul (colourRow N u) (combinationMatrix N f)) ?_ ?_ ?_ hu
  · exact ⟨0, zero_mem _, by rw [colourRow_zero, colourRow_zero, Matrix.zero_vecMul]⟩
  · rintro x y ⟨a, ha, ea⟩ ⟨b, hb, eb⟩
    exact ⟨a + b, add_mem ha hb, by
      rw [colourRow_add, colourRow_add, Matrix.add_vecMul, ea, eb]⟩
  intro p n F hp hF hd
  refine foamSpanPart_induction (P := fun f => ∃ w ∈ foamSpanPart N PlaneWeb.empty Γ' (d + s),
    colourRow N w = Matrix.vecMul (colourRow N (Finsupp.single F p)) (combinationMatrix N f))
    ?_ ?_ ?_ hf
  · exact ⟨0, zero_mem _, by rw [colourRow_zero, combinationMatrix_zero, Matrix.vecMul_zero]⟩
  · rintro x y ⟨a, ha, ea⟩ ⟨b, hb, eb⟩
    exact ⟨a + b, add_mem ha hb, by
      rw [colourRow_add, combinationMatrix_add, Matrix.vecMul_add, ea, eb]⟩
  intro q m W hq hW hs
  by_cases h : (∀ f, (F.decoration f).1 ≠ 0) ∧ ∀ f, (W.decoration f).1 ≠ 0
  · refine ⟨Finsupp.single (F.stack W) (p * q), ?_, ?_⟩
    · refine Submodule.subset_span ⟨p * q, n + m, F.stack W, hp.mul hq,
        F.stack_isHomogeneous W hF hW, ?_, rfl⟩
      rw [FoamBetween.stack_decoratedDegree F W N h.1 h.2, Nat.cast_add, ← hd, ← hs]
      ring
    · rw [colourRow_single, colourRow_single, combinationMatrix_single]
      funext γ'
      simp only [Matrix.vecMul, dotProduct, colourVector_stack, map_mul]
      rw [map_sum, sum_labelling_eq_sum_colourings, Finset.mul_sum]
      · exact Finset.sum_congr rfl fun γ _ => by rw [map_mul]; ring
      · intro γ hγ
        rw [colourVector_eq_zero F fun h => hγ h.isColouring, zero_mul, map_zero]
  · refine ⟨0, zero_mem _, ?_⟩
    rw [colourRow_zero, colourRow_single, combinationMatrix_single]
    funext γ'
    refine (Finset.sum_eq_zero fun γ _ => ?_).symm
    rcases not_and_or.1 h with h | h
    · rw [colourVector_eq_zero_of_decoration F h]; simp
    · rw [colourMatrix_eq_zero_of_decoration W h]; simp

/-- A combination of foams followed by a combination out of a web, as seen by the colourings. -/
theorem exists_column_comp {d s : ℤ} {f : FoamBetween Γ Γ' →₀ SymPoly N ℚ}
    (hf : f ∈ foamSpanPart N Γ Γ' s) {v : FoamBetween Γ' PlaneWeb.empty →₀ SymPoly N ℚ}
    (hv : v ∈ foamSpanPart N Γ' PlaneWeb.empty d) :
    ∃ w ∈ foamSpanPart N Γ PlaneWeb.empty (s + d),
      colourColumn N w = Matrix.mulVec (combinationMatrix N f) (colourColumn N v) := by
  refine foamSpanPart_induction (P := fun v => ∃ w ∈ foamSpanPart N Γ PlaneWeb.empty (s + d),
    colourColumn N w = Matrix.mulVec (combinationMatrix N f) (colourColumn N v)) ?_ ?_ ?_ hv
  · exact ⟨0, zero_mem _, by rw [colourColumn_zero, colourColumn_zero, Matrix.mulVec_zero]⟩
  · rintro x y ⟨a, ha, ea⟩ ⟨b, hb, eb⟩
    exact ⟨a + b, add_mem ha hb, by
      rw [colourColumn_add, colourColumn_add, Matrix.mulVec_add, ea, eb]⟩
  intro p n G hp hG hd
  refine foamSpanPart_induction (P := fun f => ∃ w ∈ foamSpanPart N Γ PlaneWeb.empty (s + d),
    colourColumn N w = Matrix.mulVec (combinationMatrix N f) (colourColumn N (Finsupp.single G p)))
    ?_ ?_ ?_ hf
  · exact ⟨0, zero_mem _, by rw [colourColumn_zero, combinationMatrix_zero, Matrix.zero_mulVec]⟩
  · rintro x y ⟨a, ha, ea⟩ ⟨b, hb, eb⟩
    exact ⟨a + b, add_mem ha hb, by
      rw [colourColumn_add, combinationMatrix_add, Matrix.add_mulVec, ea, eb]⟩
  intro q m W hq hW hs
  by_cases h : (∀ f, (W.decoration f).1 ≠ 0) ∧ ∀ f, (G.decoration f).1 ≠ 0
  · refine ⟨Finsupp.single (W.stack G) (q * p), ?_, ?_⟩
    · refine Submodule.subset_span ⟨q * p, m + n, W.stack G, hq.mul hp,
        W.stack_isHomogeneous G hW hG, ?_, rfl⟩
      rw [FoamBetween.stack_decoratedDegree W G N h.1 h.2, Nat.cast_add, ← hd, ← hs]
      ring
    · rw [colourColumn_single, colourColumn_single, combinationMatrix_single]
      funext γ
      simp only [Matrix.mulVec, dotProduct, colourCovector_stack, map_mul]
      rw [map_sum, sum_labelling_eq_sum_colourings, Finset.mul_sum]
      · exact Finset.sum_congr rfl fun γ' _ => by rw [map_mul]; ring
      · intro γ' hγ
        rw [colourCovector_eq_zero G fun h => hγ h.isColouring, mul_zero, map_zero]
  · refine ⟨0, zero_mem _, ?_⟩
    rw [colourColumn_zero, colourColumn_single, combinationMatrix_single]
    funext γ
    refine (Finset.sum_eq_zero fun γ' _ => ?_).symm
    rcases not_and_or.1 h with h | h
    · rw [colourMatrix_eq_zero_of_decoration W h]; simp
    · rw [colourCovector_eq_zero_of_decoration G h]; simp

/-- Two sums of powers of `T` that agree have as many terms. -/
theorem card_eq_of_sum_T_eq {α β : Type*} {s : Finset α} {t : Finset β} {d : α → ℤ} {e : β → ℤ}
    (h : (∑ a ∈ s, LaurentPolynomial.T (d a) : LaurentPolynomial ℤ) =
      ∑ b ∈ t, LaurentPolynomial.T (e b)) : s.card = t.card := by
  have := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)) h
  simp [map_sum, LaurentPolynomial.eval₂_T] at this
  exact_mod_cast this

/-- Dual families have as many members as the web has colourings. -/
theorem card_colourings_eq {n : ℕ} {d : Fin n → ℤ}
    (h : Γ.moyEvaluation N = ∑ a, LaurentPolynomial.T (d a)) :
    Fintype.card {γ // γ ∈ Γ.colourings N} = n := by
  rw [Fintype.card_coe, card_eq_of_sum_T_eq h, Finset.card_univ, Fintype.card_fin]

/-- **A basis from dual families.** -/
theorem HasDualFamilies.hasHomogeneousBasis (h : HasDualFamilies N Γ) :
    HasHomogeneousBasis N Γ := by
  classical
  obtain ⟨n, d, u, v, hu, hv, hdet, hmoy⟩ := h
  set P : Matrix (Fin n) (Fin n) (SymPoly N ℚ) :=
    Matrix.of fun a b => foamPairing N ℚ Γ (u a) (v b) with hPdef
  have hP : ∀ a b, IsSymDegree (P a b) (d a - d b) := fun a b => by
    rw [sub_eq_add_neg]
    exact isSymDegree_foamPairing (hu a) (hv b)
  obtain ⟨Q, hPQ, hQ⟩ := exists_inverse_of_isSymDegree P d hP hdet
  let y : Fin n → (FoamBetween Γ PlaneWeb.empty →₀ SymPoly N ℚ) := fun i => ∑ b, Q b i • v b
  have hy : ∀ w i, foamPairing N ℚ Γ w (y i) = ∑ b, foamPairing N ℚ Γ w (v b) * Q b i :=
    fun w i => by
      rw [show y i = ∑ b, Q b i • v b from rfl, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
  have hdual : ∀ i j, foamPairing N ℚ Γ (u i) (y j) = if i = j then 1 else 0 := fun i j => by
    rw [hy, ← Matrix.one_apply, ← hPQ, Matrix.mul_apply]
    rfl
  set U : Matrix (Fin n) {γ // γ ∈ Γ.colourings N} (FractionRing (MvPolynomial (Fin N) ℚ)) :=
    Matrix.of fun i => colourRow N (u i)
  set Y : Matrix {γ // γ ∈ Γ.colourings N} (Fin n) (FractionRing (MvPolynomial (Fin N) ℚ)) :=
    Matrix.of fun γ i => colourColumn N (y i) γ
  have hUY : U * Y = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    refine (foamPairing_colour (u i) (y j)).symm.trans ?_
    rw [hdual]
    split_ifs <;> simp
  have hYU : Y * U = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivFinOfCardEq (card_colourings_eq hmoy)).symm).1
      hUY
  have hexp : ∀ w z, foamPairing N ℚ Γ w z =
      ∑ i, foamPairing N ℚ Γ w (y i) * foamPairing N ℚ Γ (u i) z := fun w z => by
    refine symPolyMap_injective N ?_
    rw [map_sum, foamPairing_colour]
    simp only [map_mul, foamPairing_colour]
    calc colourRow N w ⬝ᵥ colourColumn N z
        = Matrix.vecMul (colourRow N w) (Y * U) ⬝ᵥ colourColumn N z := by
          rw [hYU, Matrix.vecMul_one]
      _ = Matrix.vecMul (colourRow N w) Y ⬝ᵥ Matrix.mulVec U (colourColumn N z) := by
          rw [← Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
      _ = _ := rfl
  refine ⟨n, LinkPoly.UniversalConstruction.pairingBasis (foamPairing N ℚ Γ) u y hdual hexp, d,
    fun a => ?_, fun j x hx a hne => ?_, hmoy⟩
  · rw [LinkPoly.UniversalConstruction.pairingBasis_apply]
    refine foamSpanPart_induction
      (P := fun w => Submodule.Quotient.mk w ∈ StateSpace.part N ℚ Γ (d a)) ?_ ?_ ?_ (hu a)
    · rw [Submodule.Quotient.mk_zero]
      exact zero_mem _
    · intro w w' hw hw'
      rw [Submodule.Quotient.mk_add]
      exact add_mem hw hw'
    · intro p m F hp hF hd
      refine Submodule.subset_span ⟨p, m, F, hp, hF, hd, ?_⟩
      rw [StateSpace.foamClass, ← Submodule.Quotient.mk_smul, Finsupp.smul_single_one]
  · have hle : StateSpace.part N ℚ Γ j ≤ (foamSpanPart N PlaneWeb.empty Γ j).map
        ((LinearMap.ker (foamPairing N ℚ Γ)).mkQ.restrictScalars ℚ) := Submodule.span_le.2 <| by
      rintro _ ⟨p, m, F, hp, hF, hd, rfl⟩
      refine ⟨Finsupp.single F p, Submodule.subset_span ⟨p, m, F, hp, hF, hd, rfl⟩, ?_⟩
      rw [LinearMap.restrictScalars_apply, Submodule.mkQ_apply, StateSpace.foamClass,
        ← Submodule.Quotient.mk_smul, Finsupp.smul_single_one]
    obtain ⟨w, hw, rfl⟩ := hle hx
    have hrepr : (LinkPoly.UniversalConstruction.pairingBasis (foamPairing N ℚ Γ) u y hdual
        hexp).repr (Submodule.Quotient.mk w) a = foamPairing N ℚ Γ w (y a) := by
      simp [LinkPoly.UniversalConstruction.pairingBasis,
        LinkPoly.UniversalConstruction.coordinates]
    rw [LinearMap.restrictScalars_apply, Submodule.mkQ_apply, hrepr]
    refine IsSymDegree.constantCoeff_eq_zero (m := j - d a) ?_ (sub_ne_zero.2 (Ne.symm hne))
    rw [hy]
    refine IsSymDegree.sum _ _ fun b _ => ?_
    have := (isSymDegree_foamPairing hw (hv b)).mul (hQ b a)
    convert this using 1
    ring

end GlFoam
