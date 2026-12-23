/-
Webs whose colourings are split by integral homogeneous families of foams.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ColourSpecialise
import Canon.Lemmas.LinkPoly.FoamEvaluation.GradedFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.IntegralLattice

/-!
# Integral splittings

A web has an integral splitting when the identity on its colourings is a sum of colour covectors
times colour vectors of homogeneous combinations of foams with integral symmetric coefficients,
of opposite degrees.  Then every colouring can be filled, the covectors separate the lattice of
colour vectors, and that lattice holds every vector on the colourings that pairs integrally with
all foams out of the web.

* `GlFoam.rowPart`, `GlFoam.columnPart`, `GlFoam.matrixPart`: the homogeneous rows, columns and
  matrices over the colourings, with their products.
* `GlFoam.HasIntegralSplitting`: the property.
* `GlFoam.HasIntegralSplitting.covectorsSeparate`,
  `GlFoam.HasIntegralSplitting.mem_colourLattice`: the lattice is its own dual.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

open FoamBetween

variable {N : ℕ} {Γ Γ' : PlaneWeb}

/-- The span of the rows of colour vectors of foams into a web with homogeneous decorations,
times homogeneous symmetric polynomials, of one degree. -/
noncomputable def rowPart (N : ℕ) (Γ : PlaneWeb) (d : ℤ) :
    Submodule ℤ ({γ // γ ∈ Γ.colourings N} → RatFunInt N) :=
  Submodule.span ℤ {x | ∃ (p : SymPoly N ℤ) (n : ℕ) (F : FoamBetween PlaneWeb.empty Γ),
    p.1.IsHomogeneous n ∧ F.toDecoratedFoam.IsHomogeneous ∧
      2 * (n : ℤ) + F.toDecoratedFoam.degree N = d ∧
      x = fun γ =>
        algebraMap (SymPoly N ℤ) (RatFunInt N) p *
          colourVector N F γ.1}

/-- The span of the columns of colour covectors of foams out of a web with homogeneous
decorations, times homogeneous symmetric polynomials, of one degree. -/
noncomputable def columnPart (N : ℕ) (Γ : PlaneWeb) (d : ℤ) :
    Submodule ℤ ({γ // γ ∈ Γ.colourings N} → RatFunInt N) :=
  Submodule.span ℤ {x | ∃ (p : SymPoly N ℤ) (n : ℕ) (G : FoamBetween Γ PlaneWeb.empty),
    p.1.IsHomogeneous n ∧ G.toDecoratedFoam.IsHomogeneous ∧
      2 * (n : ℤ) + G.toDecoratedFoam.degree N = d ∧
      x = fun γ =>
        algebraMap (SymPoly N ℤ) (RatFunInt N) p *
          colourCovector N G γ.1}

/-- The span of the colour matrices of foams between two webs with homogeneous decorations, over
the colourings, times homogeneous symmetric polynomials, of one degree. -/
noncomputable def matrixPart (N : ℕ) (Γ Γ' : PlaneWeb) (d : ℤ) :
    Submodule ℤ (Matrix {γ // γ ∈ Γ.colourings N} {γ // γ ∈ Γ'.colourings N}
      (RatFunInt N)) :=
  Submodule.span ℤ {x | ∃ (p : SymPoly N ℤ) (n : ℕ) (W : FoamBetween Γ Γ'),
    p.1.IsHomogeneous n ∧ W.toDecoratedFoam.IsHomogeneous ∧
      2 * (n : ℤ) + W.toDecoratedFoam.degree N = d ∧
      x = fun γ γ' =>
        algebraMap (SymPoly N ℤ) (RatFunInt N) p *
          colourMatrix N W γ.1 γ'.1}

/-- The row of a foam with homogeneous decorations has the degree of the foam. -/
theorem colourVector_mem_rowPart {F : FoamBetween PlaneWeb.empty Γ}
    (hF : F.toDecoratedFoam.IsHomogeneous) :
    (fun γ => colourVector N F γ.1) ∈ rowPart N Γ (F.toDecoratedFoam.degree N) :=
  Submodule.subset_span ⟨1, 0, F, MvPolynomial.isHomogeneous_one _ _, hF, by simp, by simp⟩

/-- The column of a foam with homogeneous decorations has the degree of the foam. -/
theorem colourCovector_mem_columnPart {G : FoamBetween Γ PlaneWeb.empty}
    (hG : G.toDecoratedFoam.IsHomogeneous) :
    (fun γ => colourCovector N G γ.1) ∈ columnPart N Γ (G.toDecoratedFoam.degree N) :=
  Submodule.subset_span ⟨1, 0, G, MvPolynomial.isHomogeneous_one _ _, hG, by simp, by simp⟩

/-- The matrix of a foam with homogeneous decorations has the degree of the foam. -/
theorem colourMatrix_mem_matrixPart {W : FoamBetween Γ Γ'}
    (hW : W.toDecoratedFoam.IsHomogeneous) :
    (fun γ γ' => colourMatrix N W γ.1 γ'.1) ∈
      matrixPart N Γ Γ' (W.toDecoratedFoam.degree N) :=
  Submodule.subset_span ⟨1, 0, W, MvPolynomial.isHomogeneous_one _ _, hW, by simp,
    Matrix.ext fun γ γ' => by simp⟩

/-- A polynomial of one degree is zero or homogeneous. -/
theorem IsSymDegree.eq_zero_or_isHomogeneous {k : Type} [CommRing k] {q : SymPoly N k} {e : ℤ}
    (h : IsSymDegree q e) : q = 0 ∨ ∃ m : ℕ, 2 * (m : ℤ) = e ∧ q.1.IsHomogeneous m := by
  by_cases hq : q.1.support = ∅
  · exact Or.inl (Subtype.ext (MvPolynomial.support_eq_empty.1 hq))
  · obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.2 hq
    refine Or.inr ⟨s.degree, h s hs, fun t ht => ?_⟩
    have ht' := h t (MvPolynomial.mem_support_iff.2 ht)
    rw [Finsupp.weight_apply]
    simp only [Pi.one_apply, smul_eq_mul, mul_one]
    show t.degree = s.degree
    have := h s hs
    omega

/-- A multiple of a column by a polynomial of one degree. -/
theorem smul_mem_columnPart {q : SymPoly N ℤ} {e d : ℤ} (hq : IsSymDegree q e)
    {x : {γ // γ ∈ Γ.colourings N} → (RatFunInt N)} (hx : x ∈ columnPart N Γ d) :
    (algebraMap (SymPoly N ℤ) (RatFunInt N)) q • x ∈ columnPart N Γ (d + e) := by
  rcases hq.eq_zero_or_isHomogeneous with rfl | ⟨m, rfl, hqm⟩
  · rw [map_zero, zero_smul]
    exact zero_mem _
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, n, F, hp, hF, rfl, rfl⟩ := hx
    refine Submodule.subset_span ⟨q * p, m + n, F, hqm.mul hp, hF, by push_cast; ring,
      funext fun γ => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
  | zero => rw [smul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ a hx

/-- **A row times a matrix.** -/
theorem vecMul_mem_rowPart {d s : ℤ} {x : {γ // γ ∈ Γ.colourings N} → (RatFunInt N)}
    (hx : x ∈ rowPart N Γ d)
    {M : Matrix {γ // γ ∈ Γ.colourings N} {γ // γ ∈ Γ'.colourings N} (RatFunInt N)}
    (hM : M ∈ matrixPart N Γ Γ' s) : Matrix.vecMul x M ∈ rowPart N Γ' (d + s) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, n, F, hp, hF, rfl, rfl⟩ := hx
    induction hM using Submodule.span_induction with
    | mem M hM =>
      obtain ⟨q, m, W, hq, hW, rfl, rfl⟩ := hM
      by_cases h : (∀ f, (F.decoration f).1 ≠ 0) ∧ ∀ f, (W.decoration f).1 ≠ 0
      · refine Submodule.subset_span ⟨p * q, n + m, F.stack W, hp.mul hq,
          F.stack_isHomogeneous W hF hW, ?_, funext fun γ' => ?_⟩
        · rw [FoamBetween.stack_decoratedDegree F W N h.1 h.2]
          push_cast
          ring
        · simp only [Matrix.vecMul, dotProduct, colourVector_stack, map_mul]
          rw [sum_labelling_eq_sum_colourings (N := N), Finset.mul_sum]
          · exact Finset.sum_congr rfl fun γ _ => by ring
          · intro γ hγ
            rw [colourVector_eq_zero F fun h => hγ h.isColouring, zero_mul]
      · convert zero_mem (rowPart N Γ' _) using 1
        funext γ'
        refine Finset.sum_eq_zero fun γ _ => ?_
        rcases not_and_or.1 h with h | h
        · simp [colourVector_eq_zero_of_decoration F h]
        · simp [colourMatrix_eq_zero_of_decoration W h]
    | zero => rw [Matrix.vecMul_zero]; exact zero_mem _
    | add A B _ _ hA hB => rw [Matrix.vecMul_add]; exact add_mem hA hB
    | smul a A _ hA =>
      convert Submodule.smul_mem _ a hA using 1
      funext γ'
      simp [Matrix.vecMul, dotProduct, zsmul_eq_mul, Finset.mul_sum, mul_left_comm]
  | zero => rw [Matrix.zero_vecMul]; exact zero_mem _
  | add x y _ _ hx hy => rw [Matrix.add_vecMul]; exact add_mem hx hy
  | smul a x _ hx =>
    convert Submodule.smul_mem _ a hx using 1
    funext γ'
    simp [Matrix.vecMul, dotProduct, zsmul_eq_mul, Finset.mul_sum, mul_assoc]

/-- **A matrix times a column.** -/
theorem mulVec_mem_columnPart {d s : ℤ}
    {M : Matrix {γ // γ ∈ Γ.colourings N} {γ // γ ∈ Γ'.colourings N} (RatFunInt N)}
    (hM : M ∈ matrixPart N Γ Γ' s) {y : {γ // γ ∈ Γ'.colourings N} → (RatFunInt N)}
    (hy : y ∈ columnPart N Γ' d) : Matrix.mulVec M y ∈ columnPart N Γ (s + d) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨p, n, G, hp, hG, rfl, rfl⟩ := hy
    induction hM using Submodule.span_induction with
    | mem M hM =>
      obtain ⟨q, m, W, hq, hW, rfl, rfl⟩ := hM
      by_cases h : (∀ f, (W.decoration f).1 ≠ 0) ∧ ∀ f, (G.decoration f).1 ≠ 0
      · refine Submodule.subset_span ⟨q * p, m + n, W.stack G, hq.mul hp,
          W.stack_isHomogeneous G hW hG, ?_, funext fun γ => ?_⟩
        · rw [FoamBetween.stack_decoratedDegree W G N h.1 h.2]
          push_cast
          ring
        · simp only [Matrix.mulVec, dotProduct, colourCovector_stack, map_mul]
          rw [sum_labelling_eq_sum_colourings (N := N), Finset.mul_sum]
          · exact Finset.sum_congr rfl fun γ' _ => by ring
          · intro γ' hγ
            rw [colourCovector_eq_zero G fun h => hγ h.isColouring, mul_zero]
      · convert zero_mem (columnPart N Γ _) using 1
        funext γ
        refine Finset.sum_eq_zero fun γ' _ => ?_
        rcases not_and_or.1 h with h | h
        · simp [colourMatrix_eq_zero_of_decoration W h]
        · simp [colourCovector_eq_zero_of_decoration G h]
    | zero => rw [Matrix.zero_mulVec]; exact zero_mem _
    | add A B _ _ hA hB => rw [Matrix.add_mulVec]; exact add_mem hA hB
    | smul a A _ hA =>
      convert Submodule.smul_mem _ a hA using 1
      funext γ
      simp [Matrix.mulVec, dotProduct, zsmul_eq_mul, Finset.mul_sum, mul_assoc]
  | zero => rw [Matrix.mulVec_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [Matrix.mulVec_add]; exact add_mem hx hy
  | smul a x _ hx =>
    convert Submodule.smul_mem _ a hx using 1
    funext γ
    simp [Matrix.mulVec, dotProduct, zsmul_eq_mul, Finset.mul_sum, mul_left_comm]

/-- The product over the colourings of a vector and a covector. -/
theorem sum_colourings_colourVector_mul (F : FoamBetween PlaneWeb.empty Γ)
    (G : FoamBetween Γ PlaneWeb.empty) :
    ∑ γ : {γ // γ ∈ Γ.colourings N}, colourVector N F γ.1 * colourCovector N G γ.1 =
      colourVector N F ⬝ᵥ colourCovector N G :=
  (sum_labelling_eq_sum_colourings (fun γ => colourVector N F γ * colourCovector N G γ)
    fun γ hγ => by
    rw [colourVector_eq_zero F fun h => hγ h.isColouring, zero_mul]).symm

/-- **A row times a column** is an integral symmetric polynomial of the sum of the degrees. -/
theorem exists_dotProduct_eq_isSymDegree {d e : ℤ} {x y : {γ // γ ∈ Γ.colourings N} → (RatFunInt N)}
    (hx : x ∈ rowPart N Γ d) (hy : y ∈ columnPart N Γ e) :
    ∃ r : SymPoly N ℤ, IsSymDegree r (d + e) ∧ (algebraMap (SymPoly N ℤ) (RatFunInt N)) r = x ⬝ᵥ y
        := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, n, F, hp, hF, rfl, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨q, m, G, hq, hG, rfl, rfl⟩ := hy
      have hdeg : IsSymDegree ((F.stack G).toDecoratedFoam.polynomialValue N ℤ)
          (F.toDecoratedFoam.degree N + G.toDecoratedFoam.degree N) := fun s hs => by
        rw [← StateSpace.pairingWith_foamClass N ℤ] at hs
        exact StateSpace.two_mul_degree_eq_of_mem_support_pairing N ℤ F G hF hG hs
      refine ⟨p * (q * (F.stack G).toDecoratedFoam.polynomialValue N ℤ), ?_, ?_⟩
      · convert (IsSymDegree.of_isHomogeneous hp).mul
          ((IsSymDegree.of_isHomogeneous hq).mul hdeg) using 1
        ring
      · rw [map_mul, map_mul, algebraMap_polynomialValue_int, ← sum_colourings_colourVector_mul]
        simp only [dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun γ _ => by ring
    | zero => exact ⟨0, IsSymDegree.zero _, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨r, hr, er⟩ := ha
      obtain ⟨r', hr', er'⟩ := hb
      exact ⟨r + r', hr.add hr', by rw [map_add, er, er', dotProduct_add]⟩
    | smul a b _ hb =>
      obtain ⟨r, hr, er⟩ := hb
      refine ⟨a • r, ?_, by
        rw [map_zsmul, er]
        simp [dotProduct, zsmul_eq_mul, Finset.mul_sum, mul_left_comm]⟩
      intro s hs
      refine hr s (MvPolynomial.support_smul (a := a) ?_)
      simpa using hs
  | zero => exact ⟨0, IsSymDegree.zero _, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨r, hr, er⟩ := ha
    obtain ⟨r', hr', er'⟩ := hb
    exact ⟨r + r', hr.add hr', by rw [map_add, er, er', add_dotProduct]⟩
  | smul a b _ hb =>
    obtain ⟨r, hr, er⟩ := hb
    refine ⟨a • r, ?_, by
      rw [map_zsmul, er]
      simp [dotProduct, zsmul_eq_mul, Finset.mul_sum, mul_assoc]⟩
    intro s hs
    refine hr s (MvPolynomial.support_smul (a := a) ?_)
    simpa using hs

/-- **An integral splitting** of the colourings of a web: the identity is a product of homogeneous
columns and rows of opposite degrees. -/
def HasIntegralSplitting (N : ℕ) (Γ : PlaneWeb) : Prop :=
  ∃ (n : ℕ) (d : Fin n → ℤ)
    (C : Matrix {γ // γ ∈ Γ.colourings N} (Fin n) (RatFunInt N))
    (X : Matrix (Fin n) {γ // γ ∈ Γ.colourings N} (RatFunInt N)),
    (∀ a, (fun γ => C γ a) ∈ columnPart N Γ (-d a)) ∧ (∀ a, X a ∈ rowPart N Γ (d a)) ∧
      C * X = 1

namespace HasIntegralSplitting

/-- A splitting with any finite index. -/
theorem of_fintype {κ : Type*} [Fintype κ] (d : κ → ℤ)
    (C : Matrix {γ // γ ∈ Γ.colourings N} κ (RatFunInt N))
        (X : Matrix κ {γ // γ ∈ Γ.colourings N} (RatFunInt N))
    (hC : ∀ a, (fun γ => C γ a) ∈ columnPart N Γ (-d a)) (hX : ∀ a, X a ∈ rowPart N Γ (d a))
    (h : C * X = 1) : HasIntegralSplitting N Γ :=
  let e := (Fintype.equivFin κ).symm
  ⟨_, fun i => d (e i), C.submatrix id e, X.submatrix e id, fun i => hC (e i), fun i => hX (e i),
    by rw [Matrix.submatrix_mul_equiv, h, Matrix.submatrix_id_id]⟩

/-- A web without colourings has a splitting. -/
theorem of_isEmpty (h : ∀ γ, ¬ Γ.IsColouring (N := N) γ) : HasIntegralSplitting N Γ :=
  ⟨0, Fin.elim0, 0, 0, fun a => a.elim0, fun a => a.elim0,
    Matrix.ext fun γ => by classical exact (h γ.1 (Finset.mem_filter.1 γ.2).2).elim⟩

/-- Every colouring of a web with a splitting can be filled. -/
theorem isFillable (h : HasIntegralSplitting N Γ) {γ : Fin Γ.numEdges → Finset (Fin N)}
    (hγ : Γ.IsColouring γ) : IsFillable γ := by
  classical
  obtain ⟨n, d, C, X, -, hX, hCX⟩ := h
  by_contra hne
  let g : {γ // γ ∈ Γ.colourings N} := ⟨γ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ⟩⟩
  have h0 : ∀ {d' : ℤ} {x : {γ // γ ∈ Γ.colourings N} → (RatFunInt N)}, x ∈ rowPart N Γ d' → x g =
      0 := by
    intro d' x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, n, F, -, -, -, rfl⟩ := hx
      simp [g, colourVector_eq_zero F hne]
    | zero => rfl
    | add x y _ _ hx hy => rw [Pi.add_apply, hx, hy, add_zero]
    | smul a x _ hx => simp [hx]
  have h1 := congrFun (congrFun hCX g) g
  rw [Matrix.one_apply_eq, Matrix.mul_apply, Finset.sum_eq_zero fun a _ => by
    rw [h0 (hX a), mul_zero]] at h1
  exact zero_ne_one h1

/-- A lattice vector vanishes off the colourings. -/
theorem _root_.GlFoam.eq_zero_of_mem_colourLattice {x : ColourFunction N Γ}
    (hx : x ∈ colourLattice N Γ) {γ : Fin Γ.numEdges → Finset (Fin N)}
    (hγ : ¬ Γ.IsColouring γ) : x γ = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨F, rfl⟩ := hx
    exact colourVector_eq_zero F fun h => hγ h.isColouring
  | zero => rfl
  | add x y _ _ hx hy => rw [Pi.add_apply, hx, hy, add_zero]
  | smul a x _ hx => simp [hx]

/-- The products of a vector on the colourings with the columns of a splitting stay in a module
that holds its products with all covectors. -/
theorem _root_.GlFoam.dotProduct_mem_of_mem_columnPart {x : ColourFunction N Γ}
    (hx : ∀ γ, ¬ Γ.IsColouring γ → x γ = 0) (S : Submodule (SymPoly N ℤ) (RatFunInt N))
    (hS : ∀ G : FoamBetween Γ PlaneWeb.empty, x ⬝ᵥ colourCovector N G ∈ S)
    {d : ℤ} {y : {γ // γ ∈ Γ.colourings N} → (RatFunInt N)} (hy : y ∈ columnPart N Γ d) :
    (fun γ : {γ // γ ∈ Γ.colourings N} => x γ.1) ⬝ᵥ y ∈ S := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨p, n, G, -, -, -, rfl⟩ := hy
    convert S.smul_mem p (hS G) using 1
    rw [Algebra.smul_def]
    simp only [dotProduct]
    rw [sum_labelling_eq_sum_colourings (N := N) _ fun γ hγ => by rw [hx γ hγ, zero_mul],
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun γ _ => by ring
  | zero => rw [dotProduct_zero]; exact S.zero_mem
  | add a b _ _ ha hb => rw [dotProduct_add]; exact S.add_mem ha hb
  | smul a b _ hb =>
    convert zsmul_mem hb a using 1
    simp [dotProduct, zsmul_eq_mul, Finset.mul_sum, mul_left_comm]

/-- **The covectors separate.** -/
theorem covectorsSeparate (h : HasIntegralSplitting N Γ) : CovectorsSeparate N Γ := by
  classical
  obtain ⟨n, d, C, X, hC, -, hCX⟩ := h
  intro x hx hG
  have hoff := fun γ (hγ : ¬ Γ.IsColouring γ) => eq_zero_of_mem_colourLattice hx hγ
  have h0 : Matrix.vecMul (fun γ : {γ // γ ∈ Γ.colourings N} => x γ.1) C = 0 :=
    funext fun a => (Submodule.mem_bot _).1
      (dotProduct_mem_of_mem_columnPart hoff ⊥ (fun G => (Submodule.mem_bot _).2 (hG G)) (hC a))
  funext γ
  by_cases hγ : Γ.IsColouring γ
  · have h1 := congrArg (fun v => Matrix.vecMul v X) h0
    simp only [Matrix.zero_vecMul, Matrix.vecMul_vecMul, hCX, Matrix.vecMul_one] at h1
    exact congrFun h1 ⟨γ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ⟩⟩
  · exact hoff γ hγ

/-- A row is the restriction of a lattice vector. -/
theorem _root_.GlFoam.exists_mem_colourLattice_of_mem_rowPart {d : ℤ}
    {x : {γ // γ ∈ Γ.colourings N} → (RatFunInt N)} (hx : x ∈ rowPart N Γ d) :
    ∃ z ∈ colourLattice N Γ, (fun γ : {γ // γ ∈ Γ.colourings N} => z γ.1) = x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, n, F, -, -, -, rfl⟩ := hx
    exact ⟨p • colourVector N F,
      Submodule.smul_mem _ p (colourVector_mem_colourLattice F),
      funext fun γ => by rw [Pi.smul_apply, Algebra.smul_def]⟩
  | zero => exact ⟨0, zero_mem _, rfl⟩
  | add a b _ _ ha hb =>
    obtain ⟨z, hz, rfl⟩ := ha
    obtain ⟨z', hz', rfl⟩ := hb
    exact ⟨z + z', add_mem hz hz', rfl⟩
  | smul a b _ hb =>
    obtain ⟨z, hz, rfl⟩ := hb
    exact ⟨a • z, zsmul_mem hz a, rfl⟩

/-- **The lattice is its own dual**: a vector on the colourings that pairs integrally with every
foam out of the web lies in the lattice. -/
theorem mem_colourLattice (h : HasIntegralSplitting N Γ) {x : ColourFunction N Γ}
    (hoff : ∀ γ, ¬ Γ.IsColouring γ → x γ = 0)
    (hint : ∀ G : FoamBetween Γ PlaneWeb.empty,
      ∃ r : SymPoly N ℤ, (algebraMap (SymPoly N ℤ) (RatFunInt N)) r = x ⬝ᵥ colourCovector N
          G) :
    x ∈ colourLattice N Γ := by
  classical
  obtain ⟨n, d, C, X, hC, hX, hCX⟩ := h
  choose r hr using fun a => LinearMap.mem_range.1 (dotProduct_mem_of_mem_columnPart hoff
    (LinearMap.range (Algebra.linearMap (SymPoly N ℤ) (RatFunInt N)))
    (fun G => LinearMap.mem_range.2 ((hint G).imp fun _ hr => hr)) (hC a))
  choose z hz hzX using fun a => exists_mem_colourLattice_of_mem_rowPart (hX a)
  suffices e : x = ∑ a, r a • z a from
    e ▸ Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hz a)
  funext γ
  rw [Finset.sum_apply]
  by_cases hγ : Γ.IsColouring γ
  · let g : {γ // γ ∈ Γ.colourings N} := ⟨γ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ⟩⟩
    refine Eq.trans (b := Matrix.vecMul (fun γ : {γ // γ ∈ Γ.colourings N} => x γ.1) (C * X) g)
      (by rw [hCX, Matrix.vecMul_one]) ?_
    rw [← Matrix.vecMul_vecMul]
    show ∑ a, Matrix.vecMul (fun γ : {γ // γ ∈ Γ.colourings N} => x γ.1) C a * X a g = _
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Pi.smul_apply, Algebra.smul_def]
    exact congrArg₂ (· * ·) (hr a).symm (congrFun (hzX a) g).symm
  · rw [hoff γ hγ]
    exact (Finset.sum_eq_zero fun a _ => by
      rw [Pi.smul_apply, eq_zero_of_mem_colourLattice (hz a) hγ, smul_zero]).symm

end HasIntegralSplitting

end GlFoam
