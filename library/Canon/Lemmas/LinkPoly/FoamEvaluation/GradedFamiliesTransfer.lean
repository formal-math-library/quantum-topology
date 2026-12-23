/-
Moving dual families along combinations of foams.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.GradedFamilies
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Relations between webs by foams

A web is related to finitely many shifted webs when homogeneous combinations of foams both ways
have stacked colour matrices of trivial kernel and the MOY evaluations add up.  Dual families of
the shifted webs give dual families of the web, and dual families of the web and of some of the
shifted webs give dual families of the remaining one, repeated with several shifts.

* `GlFoam.HasFoamRelation`: the relation.
* `GlFoam.HasFoamRelation.of_foams`: a relation by single decorated foams.
* `GlFoam.HasFoamRelation.hasDualFamilies`: families from the shifted webs.
* `GlFoam.HasFoamRelation.hasDualFamilies_summand`: families for the remaining web.
* `GlFoam.HasFoamRelation.hasDualFamilies_iff`: a relation with one web.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

open FoamBetween

variable {N : ℕ}

/-- The web is related to the shifted webs by combinations of foams in both directions, of
opposite degrees, whose colour matrices have no common kernel, and the evaluations add up. -/
def HasFoamRelation (N : ℕ) (Γ : PlaneWeb) {ι : Type} [Fintype ι] (Γs : ι → PlaneWeb)
    (s : ι → ℤ) : Prop :=
  Γ.moyEvaluation N = ∑ l, LaurentPolynomial.T (s l) * (Γs l).moyEvaluation N ∧
    ∃ (f : ∀ l, FoamBetween (Γs l) Γ →₀ SymPoly N ℚ) (g : ∀ l, FoamBetween Γ (Γs l) →₀ SymPoly N ℚ),
      (∀ l, f l ∈ foamSpanPart N (Γs l) Γ (s l)) ∧ (∀ l, g l ∈ foamSpanPart N Γ (Γs l) (-s l)) ∧
      (∀ x, (∀ l, Matrix.mulVec (combinationMatrix N (f l)) x = 0) → x = 0) ∧
      ∀ x, (∀ l, Matrix.vecMul x (combinationMatrix N (g l)) = 0) → x = 0

variable {Γ : PlaneWeb} {ι : Type} [Fintype ι] {Γs : ι → PlaneWeb} {s : ι → ℤ}

/-- The stacked colourings of the shifted webs are as many as those of the web. -/
theorem card_sigma_colourings
    (h : Γ.moyEvaluation N = ∑ l, LaurentPolynomial.T (s l) * (Γs l).moyEvaluation N) :
    Fintype.card (Σ l, {γ // γ ∈ (Γs l).colourings N}) =
      Fintype.card {γ // γ ∈ Γ.colourings N} := by
  classical
  have key : (∑ a ∈ Finset.univ.sigma (fun l => (Γs l).colourings N),
      LaurentPolynomial.T (s a.1 + (Γs a.1).colouringDegree a.2) : LaurentPolynomial ℤ) =
        ∑ γ ∈ Γ.colourings N, LaurentPolynomial.T (Γ.colouringDegree γ) := by
    rw [Finset.sum_sigma]
    refine Eq.trans ?_ h.symm
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [PlaneWeb.moyEvaluation, Finset.mul_sum]
    simp only [LaurentPolynomial.T_add]
  have := card_eq_of_sum_T_eq key
  simpa [Finset.card_sigma, Fintype.card_sigma, Fintype.card_coe] using this

section Square

variable {F : Type*} [Field F] {m n : Type*} [Fintype m] [DecidableEq m]

/-- A square matrix without kernel on the left has a non-zero determinant. -/
theorem det_submatrix_ne_zero_of_vecMul (A : Matrix m n F) (e : m ≃ n)
    (h : ∀ x, Matrix.vecMul x A = 0 → x = 0) : (A.submatrix id e).det ≠ 0 := fun h0 => by
  obtain ⟨x, hx, hx'⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  refine hx (h x (funext fun j => ?_))
  have := congrFun hx' (e.symm j)
  simpa [Matrix.vecMul, dotProduct] using this

/-- A square matrix without kernel on the right has a non-zero determinant. -/
theorem det_submatrix_ne_zero_of_mulVec (B : Matrix n m F) (e : m ≃ n)
    (h : ∀ x, Matrix.mulVec B x = 0 → x = 0) : (B.submatrix e id).det ≠ 0 := fun h0 => by
  obtain ⟨x, hx, hx'⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  refine hx (h x (funext fun j => ?_))
  have := congrFun hx' (e.symm j)
  simpa [Matrix.mulVec, dotProduct] using this

/-- The determinant of a product through an index of the same size. -/
theorem det_mul_eq_mul_det [Fintype n] (A : Matrix m n F) (B : Matrix n m F) (e : m ≃ n) :
    (A * B).det = (A.submatrix id e).det * (B.submatrix e id).det := by
  rw [← Matrix.det_mul, Matrix.submatrix_mul_equiv]
  simp

/-- Through an index of the same size a product of non-zero determinant has an inverse in the
other order. -/
theorem mul_inv_mul_eq_one [Fintype n] [DecidableEq n] (A : Matrix m n F) (B : Matrix n m F)
    (h : (A * B).det ≠ 0) (hc : Fintype.card n = Fintype.card m) :
    B * (A * B)⁻¹ * A = 1 := by
  refine (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hc.symm)).1 ?_
  rw [← Matrix.mul_assoc]
  exact Matrix.mul_nonsing_inv _ h.isUnit

end Square

/-- The pairings of two families are the product of their colour rows and columns. -/
theorem map_pairing_eq_mul {α β : Type*} (u : α → (FoamBetween PlaneWeb.empty Γ →₀ SymPoly N ℚ))
    (v : β → (FoamBetween Γ PlaneWeb.empty →₀ SymPoly N ℚ)) :
    (Matrix.of fun a b => foamPairing N ℚ Γ (u a) (v b)).map (symPolyMap N) =
      (Matrix.of fun a => colourRow N (u a)) * Matrix.of fun γ b => colourColumn N (v b) γ :=
  Matrix.ext fun a b => foamPairing_colour (u a) (v b)

/-- The rows and the columns of dual families have no kernel. -/
theorem kernels_of_dual {n : ℕ} {d : Fin n → ℤ}
    {u : Fin n → (FoamBetween PlaneWeb.empty Γ →₀ SymPoly N ℚ)}
    {v : Fin n → (FoamBetween Γ PlaneWeb.empty →₀ SymPoly N ℚ)}
    (hmoy : Γ.moyEvaluation N = ∑ a, LaurentPolynomial.T (d a))
    (hdet : (Matrix.of fun a b => foamPairing N ℚ Γ (u a) (v b)).det ≠ 0) :
    (∀ x, Matrix.mulVec (Matrix.of fun a => colourRow N (u a)) x = 0 → x = 0) ∧
      ∀ x, Matrix.vecMul x (Matrix.of fun γ b => colourColumn N (v b) γ) = 0 → x = 0 := by
  classical
  set U := Matrix.of fun a => colourRow N (u a)
  set V := Matrix.of fun (γ : {γ // γ ∈ Γ.colourings N}) b => colourColumn N (v b) γ
  have h : (U * V).det ≠ 0 := by
    rw [← map_pairing_eq_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
      map_ne_zero_iff _ (symPolyMap_injective N)]
    exact hdet
  have h1 := mul_inv_mul_eq_one U V h (by rw [card_colourings_eq hmoy, Fintype.card_fin])
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [← Matrix.one_mulVec x, ← h1, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
  · rw [← Matrix.vecMul_one x, ← h1, Matrix.mul_assoc, ← Matrix.vecMul_vecMul, hx,
      Matrix.zero_vecMul]

/-- A relation by decorated foams: kernels may be checked on labellings, over the rational
functions with integer coefficients. -/
theorem HasFoamRelation.of_foams
    (hmoy : Γ.moyEvaluation N = ∑ l, LaurentPolynomial.T (s l) * (Γs l).moyEvaluation N)
    (f : ∀ l, FoamBetween (Γs l) Γ) (g : ∀ l, FoamBetween Γ (Γs l))
    (hf : ∀ l, (f l).toDecoratedFoam.IsHomogeneous) (hg : ∀ l, (g l).toDecoratedFoam.IsHomogeneous)
    (hfd : ∀ l, (f l).toDecoratedFoam.degree N = s l)
    (hgd : ∀ l, (g l).toDecoratedFoam.degree N = -s l)
    (hfk : ∀ x : (Fin Γ.numEdges → Finset (Fin N)) → FractionRing (MvPolynomial (Fin N) ℤ),
      (∀ γ', ¬ Γ.IsColouring γ' → x γ' = 0) →
      (∀ l γ, (Γs l).IsColouring γ → ∑ γ', colourMatrix N (f l) γ γ' * x γ' = 0) → x = 0)
    (hgk : ∀ x : (Fin Γ.numEdges → Finset (Fin N)) → FractionRing (MvPolynomial (Fin N) ℤ),
      (∀ γ, ¬ Γ.IsColouring γ → x γ = 0) →
      (∀ l γ', (Γs l).IsColouring γ' → ∑ γ, x γ * colourMatrix N (g l) γ γ' = 0) → x = 0) :
    HasFoamRelation N Γ Γs s := by
  classical
  have e := Fintype.equivOfCardEq (card_sigma_colourings hmoy).symm
  set φ := ratFunMap N ℚ
  let A : Matrix {γ // γ ∈ Γ.colourings N} (Σ l, {γ // γ ∈ (Γs l).colourings N})
      (FractionRing (MvPolynomial (Fin N) ℤ)) :=
    Matrix.of fun γ' p => colourMatrix N (g p.1) γ'.1 p.2.1
  let B : Matrix (Σ l, {γ // γ ∈ (Γs l).colourings N}) {γ // γ ∈ Γ.colourings N}
      (FractionRing (MvPolynomial (Fin N) ℤ)) :=
    Matrix.of fun p γ' => colourMatrix N (f p.1) p.2.1 γ'.1
  let ext0 : ({γ // γ ∈ Γ.colourings N} → FractionRing (MvPolynomial (Fin N) ℤ)) →
      (Fin Γ.numEdges → Finset (Fin N)) → FractionRing (MvPolynomial (Fin N) ℤ) :=
    fun x γ => if h : γ ∈ Γ.colourings N then x ⟨γ, h⟩ else 0
  have hext : ∀ x γ, ¬ Γ.IsColouring γ → ext0 x γ = 0 := fun x γ h =>
    dif_neg fun h' => h (Finset.mem_filter.1 h').2
  have hB : (B.submatrix e id).det ≠ 0 := by
    refine det_submatrix_ne_zero_of_mulVec B e fun x hx => funext fun γ => ?_
    have h0 := congrFun (hfk (ext0 x) (hext x) fun l γ hγ => ?_) γ.1
    · simpa [ext0] using h0
    rw [sum_labelling_eq_sum_colourings _ fun γ' h' => by rw [hext x γ' h', mul_zero]]
    refine Eq.trans (Finset.sum_congr rfl fun γ' _ => ?_)
      (congrFun hx ⟨l, γ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ⟩⟩)
    simp [B, ext0]
  have hA : (A.submatrix id e).det ≠ 0 := by
    refine det_submatrix_ne_zero_of_vecMul A e fun x hx => funext fun γ => ?_
    have h0 := congrFun (hgk (ext0 x) (hext x) fun l γ hγ => ?_) γ.1
    · simpa [ext0] using h0
    rw [sum_labelling_eq_sum_colourings _ fun γ' h' => by rw [hext x γ' h', zero_mul]]
    refine Eq.trans (Finset.sum_congr rfl fun γ' _ => ?_)
      (congrFun hx ⟨l, γ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ⟩⟩)
    simp [A, ext0]
  have hd1 : ∀ l, Finsupp.single (f l) (1 : SymPoly N ℚ) ∈ foamSpanPart N (Γs l) Γ (s l) := by
    intro l
    have := single_mem_foamSpanPart (N := N) (p := 1) (n := 0)
      (MvPolynomial.isHomogeneous_one _ _) (hf l)
    rwa [Nat.cast_zero, mul_zero, zero_add, hfd] at this
  have hd2 : ∀ l, Finsupp.single (g l) (1 : SymPoly N ℚ) ∈ foamSpanPart N Γ (Γs l) (-s l) := by
    intro l
    have := single_mem_foamSpanPart (N := N) (p := 1) (n := 0)
      (MvPolynomial.isHomogeneous_one _ _) (hg l)
    rwa [Nat.cast_zero, mul_zero, zero_add, hgd] at this
  refine ⟨hmoy, fun l => Finsupp.single (f l) 1, fun l => Finsupp.single (g l) 1, hd1, hd2,
    fun x hx => ?_, fun x hx => ?_⟩
  · by_contra hne
    refine hB (φ.injective ?_)
    rw [RingHom.map_det, map_zero, ← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨x, hne, funext fun p => ?_⟩
    refine Eq.trans ?_ (congrFun (hx (e p).1) (e p).2)
    simp [Matrix.mulVec, dotProduct, B, combinationMatrix_single, φ]
  · by_contra hne
    refine hA (φ.injective ?_)
    rw [RingHom.map_det, map_zero, ← Matrix.exists_vecMul_eq_zero_iff]
    refine ⟨x, hne, funext fun p => ?_⟩
    refine Eq.trans ?_ (congrFun (hx (e p).1) (e p).2)
    simp [Matrix.vecMul, dotProduct, A, combinationMatrix_single, φ]

/-- Reindexing a relation. -/
theorem HasFoamRelation.comp {κ : Type} [Fintype κ] (h : HasFoamRelation N Γ Γs s) (e : κ ≃ ι) :
    HasFoamRelation N Γ (fun k => Γs (e k)) (fun k => s (e k)) := by
  obtain ⟨hmoy, f, g, hfd, hgd, hfk, hgk⟩ := h
  refine ⟨?_, fun k => f (e k), fun k => g (e k), fun k => hfd _, fun k => hgd _,
    fun x hx => hfk x fun l => ?_, fun x hx => hgk x fun l => ?_⟩
  · rw [hmoy, ← e.sum_comp]
  · obtain ⟨k, rfl⟩ := e.surjective l
    exact hx k
  · obtain ⟨k, rfl⟩ := e.surjective l
    exact hx k

/-- **Transfer.**  Dual families of the shifted webs give dual families of the web. -/
theorem HasFoamRelation.hasDualFamilies (h : HasFoamRelation N Γ Γs s)
    (hs : ∀ l, HasDualFamilies N (Γs l)) : HasDualFamilies N Γ := by
  classical
  obtain ⟨hmoy, f, g, hfd, hgd, hfk, hgk⟩ := h
  choose n d u v hu hv hdet hmoys using hs
  choose w hw hwr using fun p : Σ l, Fin (n l) => exists_row_comp (hu p.1 p.2) (hfd p.1)
  choose z hz hzc using fun p : Σ l, Fin (n l) => exists_column_comp (hgd p.1) (hv p.1 p.2)
  have hsum : Γ.moyEvaluation N =
      ∑ p : Σ l, Fin (n l), LaurentPolynomial.T (s p.1 + d p.1 p.2) := by
    rw [hmoy, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hmoys, Finset.mul_sum]
    simp only [LaurentPolynomial.T_add]
  let e := (Fintype.equivFin (Σ l, Fin (n l))).symm
  set U := Matrix.of fun p => colourRow N (w p) with hU
  set V := Matrix.of fun (γ : {γ // γ ∈ Γ.colourings N}) p => colourColumn N (z p) γ with hV
  have hcard : Fintype.card (Σ l, Fin (n l)) = Fintype.card {γ // γ ∈ Γ.colourings N} := by
    rw [← card_sigma_colourings hmoy, Fintype.card_sigma, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun l _ => by rw [Fintype.card_fin, card_colourings_eq (hmoys l)]
  let e' := Fintype.equivOfCardEq hcard
  have hUk : ∀ x, Matrix.mulVec U x = 0 → x = 0 := fun x hx => by
    refine hfk x fun l => (kernels_of_dual (hmoys l) (hdet l)).1 _ (funext fun a => ?_)
    have hxa : colourRow N (w ⟨l, a⟩) ⬝ᵥ x = 0 := congrFun hx ⟨l, a⟩
    rw [hwr ⟨l, a⟩, ← Matrix.dotProduct_mulVec] at hxa
    exact hxa
  have hVk : ∀ x, Matrix.vecMul x V = 0 → x = 0 := fun x hx => by
    refine hgk x fun l => (kernels_of_dual (hmoys l) (hdet l)).2 _ (funext fun a => ?_)
    have hxa : x ⬝ᵥ colourColumn N (z ⟨l, a⟩) = 0 := congrFun hx ⟨l, a⟩
    rw [hzc ⟨l, a⟩, Matrix.dotProduct_mulVec] at hxa
    exact hxa
  have hUV : (U * V).det ≠ 0 := by
    rw [det_mul_eq_mul_det U V e']
    refine mul_ne_zero ?_ ?_
    · have h1 := det_submatrix_ne_zero_of_mulVec U e'.symm hUk
      rw [← Matrix.det_submatrix_equiv_self e' (U.submatrix e'.symm id)] at h1
      simp [Matrix.submatrix_submatrix, Function.comp_def] at h1
      exact h1
    · have h1 := det_submatrix_ne_zero_of_vecMul V e'.symm hVk
      rw [← Matrix.det_submatrix_equiv_self e' (V.submatrix id e'.symm)] at h1
      simp [Matrix.submatrix_submatrix, Function.comp_def] at h1
      exact h1
  refine ⟨_, fun i => s (e i).1 + d (e i).1 (e i).2, fun i => w (e i), fun i => z (e i),
    fun i => ?_, fun i => ?_, ?_, ?_⟩
  · simp only
    rw [show s (e i).1 + d (e i).1 (e i).2 = d (e i).1 (e i).2 + s (e i).1 from add_comm _ _]
    exact hw (e i)
  · simp only
    rw [show -(s (e i).1 + d (e i).1 (e i).2) = -s (e i).1 + -d (e i).1 (e i).2 from neg_add _ _]
    exact hz (e i)
  · intro h0
    have h1 : (Matrix.of fun p q => foamPairing N ℚ Γ (w p) (z q)).det = 0 := by
      rw [← Matrix.det_submatrix_equiv_self e]
      exact h0
    refine hUV ?_
    rw [hU, hV, ← map_pairing_eq_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h1, map_zero]
  · rw [hsum, ← e.sum_comp]

/-- The pairings of two homogeneous families of combinations at zero: the entries away from equal
degrees vanish. -/
theorem evalZero_pairing_eq_zero {d e : ℤ}
    {u : FoamBetween PlaneWeb.empty Γ →₀ SymPoly N ℚ} (hu : u ∈ foamSpanPart N PlaneWeb.empty Γ d)
    {v : FoamBetween Γ PlaneWeb.empty →₀ SymPoly N ℚ}
    (hv : v ∈ foamSpanPart N Γ PlaneWeb.empty e) (h : d + e ≠ 0) :
    evalZero N ℚ (foamPairing N ℚ Γ u v) = 0 :=
  (isSymDegree_foamPairing hu hv).constantCoeff_eq_zero h

/-- The middle of a product through dual families: the rows and columns over the colourings. -/
theorem column_inv_row_eq_one {n : ℕ} {d : Fin n → ℤ}
    {u : Fin n → (FoamBetween PlaneWeb.empty Γ →₀ SymPoly N ℚ)}
    {v : Fin n → (FoamBetween Γ PlaneWeb.empty →₀ SymPoly N ℚ)}
    {R : Matrix (Fin n) (Fin n) (SymPoly N ℚ)}
    (hmoy : Γ.moyEvaluation N = ∑ a, LaurentPolynomial.T (d a))
    (hR : (Matrix.of fun a b => foamPairing N ℚ Γ (u a) (v b)) * R = 1) :
    (Matrix.of fun γ b => colourColumn N (v b) γ) * R.map (symPolyMap N) *
      (Matrix.of fun a => colourRow N (u a)) = 1 := by
  classical
  refine (Matrix.mul_eq_one_comm_of_equiv
    (Fintype.equivFinOfCardEq (card_colourings_eq hmoy)).symm).1 ?_
  rw [← Matrix.mul_assoc, ← map_pairing_eq_mul, ← Matrix.map_mul, hR]
  simp

/-- **Summand.**  Dual families of the web and of the other shifted webs give dual families of
the web that is repeated. -/
theorem HasFoamRelation.hasDualFamilies_summand {κ : Type} [Fintype κ] [Nonempty κ]
    {Γ₀ : PlaneWeb} {t : κ → ℤ}
    (h : HasFoamRelation N Γ (Sum.elim (fun _ : κ => Γ₀) Γs) (Sum.elim t s))
    (hΓ : HasDualFamilies N Γ) (hs : ∀ l, HasDualFamilies N (Γs l)) : HasDualFamilies N Γ₀ := by
  classical
  obtain ⟨hmoy, f, g, hfd, hgd, hfk, hgk⟩ := h
  obtain ⟨n, d, u, v, hu, hv, hdet, hmoyΓ⟩ := hΓ
  choose nl dl ul vl hul hvl hdetl hmoyl using hs
  let f₀ : κ → (FoamBetween Γ₀ Γ →₀ SymPoly N ℚ) := fun k => f (Sum.inl k)
  let g₀ : κ → (FoamBetween Γ Γ₀ →₀ SymPoly N ℚ) := fun k => g (Sum.inl k)
  let f₁ : ∀ l, FoamBetween (Γs l) Γ →₀ SymPoly N ℚ := fun l => f (Sum.inr l)
  let g₁ : ∀ l, FoamBetween Γ (Γs l) →₀ SymPoly N ℚ := fun l => g (Sum.inr l)
  have hf₀ : ∀ k, f₀ k ∈ foamSpanPart N Γ₀ Γ (t k) := fun k => hfd (Sum.inl k)
  have hg₀ : ∀ k, g₀ k ∈ foamSpanPart N Γ Γ₀ (-t k) := fun k => hgd (Sum.inl k)
  have hf₁ : ∀ l, f₁ l ∈ foamSpanPart N (Γs l) Γ (s l) := fun l => hfd (Sum.inr l)
  have hg₁ : ∀ l, g₁ l ∈ foamSpanPart N Γ (Γs l) (-s l) := fun l => hgd (Sum.inr l)
  choose w hw hwr using fun p : Fin n × κ => exists_row_comp (hu p.1) (hg₀ p.2)
  choose z hz hzc using fun p : Fin n × κ => exists_column_comp (hf₀ p.2) (hv p.1)
  choose x hx hxr using fun l => fun a : Fin n => exists_row_comp (hu a) (hg₁ l)
  choose y hy hyc using fun l => fun b : Fin n => exists_column_comp (hf₁ l) (hv b)
  choose P hP hPdeg using fun l => exists_inverse_of_isSymDegree
    (Matrix.of fun a b => foamPairing N ℚ (Γs l) (ul l a) (vl l b)) (dl l)
    (fun a b => by rw [sub_eq_add_neg]; exact isSymDegree_foamPairing (hul l a) (hvl l b))
    (hdetl l)
  set Z : Matrix (Fin n × κ) (Fin n × κ) (SymPoly N ℚ) :=
    Matrix.of fun p q => foamPairing N ℚ Γ₀ (w p) (z q) with hZdef
  set X : ∀ l, Matrix (Fin n) (Fin (nl l)) (SymPoly N ℚ) := fun l =>
    Matrix.of fun a i => foamPairing N ℚ (Γs l) (x l a) (vl l i) with hXdef
  set Y : ∀ l, Matrix (Fin (nl l)) (Fin n) (SymPoly N ℚ) := fun l =>
    Matrix.of fun i b => foamPairing N ℚ (Γs l) (ul l i) (y l b) with hYdef
  set Q : Matrix (Fin n) (Fin n) (SymPoly N ℚ) :=
    (∑ k, Matrix.of fun a b => Z (a, k) (b, k)) + ∑ l, X l * P l * Y l with hQdef
  set U := Matrix.of fun a => colourRow N (u a) with hUdef
  set V := Matrix.of fun (γ : {γ // γ ∈ Γ.colourings N}) b => colourColumn N (v b) γ with hVdef
  set M : Matrix {γ // γ ∈ Γ.colourings N} {γ // γ ∈ Γ.colourings N}
      (FractionRing (MvPolynomial (Fin N) ℚ)) :=
    (∑ k, combinationMatrix N (g₀ k) * combinationMatrix N (f₀ k)) +
      ∑ l, combinationMatrix N (g₁ l) * combinationMatrix N (f₁ l) with hMdef
  have hQ : Q.map (symPolyMap N) = U * M * V := by
    rw [hMdef, Matrix.mul_add, Matrix.add_mul, hQdef, ← RingHom.mapMatrix_apply, map_add,
      map_sum, map_sum, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      ext a b
      show symPolyMap N (foamPairing N ℚ Γ₀ (w (a, k)) (z (b, k))) = _
      rw [foamPairing_colour, hwr, hzc, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
      rw [← Matrix.dotProduct_mulVec, Matrix.mul_assoc U]
      rfl
    · refine Finset.sum_congr rfl fun l _ => ?_
      have hcore := column_inv_row_eq_one (hmoyl l) (hP l)
      have hXm : (X l).map (symPolyMap N) =
          U * combinationMatrix N (g₁ l) *
            Matrix.of fun γ b => colourColumn N (vl l b) γ := by
        rw [hXdef, map_pairing_eq_mul, Matrix.mul_assoc]
        ext a i
        show colourRow N (x l a) ⬝ᵥ colourColumn N (vl l i) = _
        rw [hxr, ← Matrix.dotProduct_mulVec]
        rfl
      have hYm : (Y l).map (symPolyMap N) =
          (Matrix.of fun a => colourRow N (ul l a)) * combinationMatrix N (f₁ l) * V := by
        rw [hYdef, map_pairing_eq_mul]
        ext i b
        show colourRow N (ul l i) ⬝ᵥ colourColumn N (y l b) = _
        rw [hyc, Matrix.dotProduct_mulVec]
        rfl
      rw [RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_mul, hXm, hYm]
      rw [show U * combinationMatrix N (g₁ l) *
          (Matrix.of fun γ b => colourColumn N (vl l b) γ) * (P l).map (symPolyMap N) *
          ((Matrix.of fun a => colourRow N (ul l a)) * combinationMatrix N (f₁ l) * V) =
        U * combinationMatrix N (g₁ l) *
          ((Matrix.of fun γ b => colourColumn N (vl l b) γ) * (P l).map (symPolyMap N) *
            (Matrix.of fun a => colourRow N (ul l a))) * (combinationMatrix N (f₁ l) * V)
        from by simp only [Matrix.mul_assoc], hcore, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
  let e := Fintype.equivOfCardEq (card_sigma_colourings hmoy).symm
  have hM : M.det ≠ 0 := by
    have hMT : M = (Matrix.of fun γ
        (p : Σ q, {γ // γ ∈ (Sum.elim (fun _ : κ => Γ₀) Γs q).colourings N}) =>
          combinationMatrix N (g p.1) γ p.2) *
        Matrix.of fun (p : Σ q, {γ // γ ∈ (Sum.elim (fun _ : κ => Γ₀) Γs q).colourings N}) γ =>
          combinationMatrix N (f p.1) p.2 γ := by
      ext γ γ'
      rw [hMdef, Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply, Matrix.mul_apply,
        Fintype.sum_sigma, Fintype.sum_sum_type]
      simp only [Matrix.mul_apply, Matrix.of_apply, f₀, g₀, f₁, g₁]
      rfl
    rw [hMT, det_mul_eq_mul_det _ _ e]
    refine mul_ne_zero (det_submatrix_ne_zero_of_vecMul _ _ fun c hc => hgk c fun q => ?_)
      (det_submatrix_ne_zero_of_mulVec _ _ fun c hc => hfk c fun q => ?_)
    · exact funext fun γ => congrFun hc ⟨q, γ⟩
    · exact funext fun γ => congrFun hc ⟨q, γ⟩
  have hQdet : Q.det ≠ 0 := by
    intro h0
    have h1 : (U * M * V).det = 0 := by
      rw [← hQ, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
    have hUV : (U * V).det ≠ 0 := by
      rw [hUdef, hVdef, ← map_pairing_eq_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
        map_ne_zero_iff _ (symPolyMap_injective N)]
      exact hdet
    let e' := (Fintype.equivFinOfCardEq (card_colourings_eq hmoyΓ)).symm
    rw [det_mul_eq_mul_det _ _ e', mul_ne_zero_iff] at hUV
    rw [det_mul_eq_mul_det (U * M) V e',
      show (U * M).submatrix id e' = U.submatrix id e' * M.submatrix e' e' from
        (Matrix.submatrix_mul_equiv U M id e' e').symm, Matrix.det_mul,
      Matrix.det_submatrix_equiv_self] at h1
    exact mul_ne_zero (mul_ne_zero hUV.1 hM) hUV.2 h1
  have hQdeg : ∀ a b, IsSymDegree (Q a b) (d a - d b) := fun a b => by
    rw [hQdef, Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply]
    refine (IsSymDegree.sum _ _ fun k _ => ?_).add (IsSymDegree.sum _ _ fun l _ => ?_)
    · rw [show d a - d b = d a + -t k + (t k + -d b) by ring]
      exact isSymDegree_foamPairing (hw (a, k)) (hz (b, k))
    · rw [Matrix.mul_apply]
      refine IsSymDegree.sum _ _ fun j _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine IsSymDegree.sum _ _ fun i _ => ?_
      rw [show d a - d b = d a + -s l + -dl l i + (dl l i - dl l j) +
        (dl l j + (s l + -d b)) by ring]
      exact ((isSymDegree_foamPairing (hx l a) (hvl l i)).mul (hPdeg l i j)).mul
        (isSymDegree_foamPairing (hul l j) (hy l b))
  set ε : SymPoly N ℚ →+* ℚ := (evalZero N ℚ).toRingHom
  have hQ0 : (Q.map ε).det ≠ 0 := by
    have h0 : IsSymDegree Q.det 0 := by simpa using isSymDegree_det Q d d hQdeg
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    intro hc
    refine hQdet ?_
    rw [h0.eq_algebraMap, show MvPolynomial.constantCoeff Q.det.1 = 0 from hc, map_zero]
  obtain ⟨r, F, G, hS, hfac⟩ := exists_minor_factor (Z.map ε)
  obtain ⟨σ, hσ⟩ := exists_perm_of_det_ne_zero _ hS
  set D : Fin r → ℤ := fun i => d (G i).1 - t (G i).2 with hDdef
  have hdegZ : ∀ p q, Z.map ε p q ≠ 0 → d p.1 - t p.2 = d q.1 - t q.2 := fun p q hne => by
    by_contra hne'
    refine hne (evalZero_pairing_eq_zero (hw p) (hz q) fun h0 => hne' ?_)
    omega
  have hdetS : (Matrix.of fun i j => foamPairing N ℚ Γ₀ (w (F (σ i))) (z (G j))).det ≠ 0 := by
    intro h0
    have h1 := congrArg ε h0
    rw [RingHom.map_det, map_zero, show ε.mapMatrix (Matrix.of fun i j =>
      foamPairing N ℚ Γ₀ (w (F (σ i))) (z (G j))) = ((Z.map ε).submatrix F G).submatrix σ id
      from rfl, Matrix.det_permute] at h1
    rcases mul_eq_zero.1 h1 with h1 | h1
    · exact Int.cast_ne_zero.2 (Units.ne_zero _) h1
    · exact hS h1
  have hr : r ≤ Fintype.card {γ // γ ∈ Γ₀.colourings N} := by
    refine le_of_eq_of_le (Fintype.card_fin r).symm (card_le_of_det_mul_ne_zero
      (Matrix.of fun i => colourRow N (w (F (σ i))))
      (Matrix.of fun γ j => colourColumn N (z (G j)) γ) ?_)
    rw [← map_pairing_eq_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
      map_ne_zero_iff _ (symPolyMap_injective N)]
    exact hdetS
  set S := (Z.map ε).submatrix F G
  let Xh : Matrix (Fin n) ((κ × Fin r) ⊕ Σ l, Fin (nl l)) ℚ :=
    Matrix.of fun a => Sum.elim (fun p => Z.map ε (a, p.1) (G p.2)) fun p => ε (X p.1 a p.2)
  let Yh : Matrix ((κ × Fin r) ⊕ Σ l, Fin (nl l)) (Fin n) ℚ :=
    Matrix.of fun q b => Sum.elim (fun p => (S⁻¹ * (Z.map ε).submatrix F id) p.2 (b, p.1))
      (fun p => ε ((P p.1 * Y p.1) p.2 b)) q
  have hprod : Xh * Yh = Q.map ε := by
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sigma,
      Matrix.map_apply, hQdef, Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply, map_add,
      map_sum, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      refine Eq.trans ?_ (congrFun (congrFun hfac (a, k)) (b, k)).symm
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      rfl
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.mul_assoc, Matrix.mul_apply, map_sum]
      exact Finset.sum_congr rfl fun i _ => (map_mul ε _ _).symm
  set D' : (κ × Fin r) ⊕ (Σ l, Fin (nl l)) → ℤ :=
    Sum.elim (fun p => t p.1 + D p.2) fun p => s p.1 + dl p.1 p.2
  have hXh : ∀ a q, Xh a q ≠ 0 → d a = D' q := by
    rintro a (⟨k, i⟩ | ⟨l, i⟩) hne
    · have := hdegZ _ _ hne
      simp only [D', D, Sum.elim_inl] at this ⊢
      omega
    · by_contra hne'
      refine hne (evalZero_pairing_eq_zero (hx l a) (hvl l i) fun h0 => hne' ?_)
      simp only [D', Sum.elim_inr] at ⊢
      omega
  have hn : n = Fintype.card κ * Fintype.card {γ // γ ∈ Γ₀.colourings N} + ∑ l, nl l := by
    rw [← card_colourings_eq hmoyΓ, ← card_sigma_colourings hmoy, Fintype.card_sigma,
      Fintype.sum_sum_type]
    refine congrArg₂ _ ?_ (Finset.sum_congr rfl fun l _ => card_colourings_eq (hmoyl l))
    refine (Finset.sum_congr rfl fun k _ =>
      (rfl : _ = Fintype.card {γ // γ ∈ Γ₀.colourings N})).trans ?_
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hT := sum_T_eq_of_det_mul Xh Yh d D' hXh (by rw [hprod]; exact hQ0) (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin]
    conv_rhs => rw [hn]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hr) _)
  refine ⟨r, D, fun i => w (F (σ i)), fun i => z (G i), fun i => ?_, fun i => ?_, hdetS, ?_⟩
  · have := hdegZ _ _ (hσ i)
    convert hw (F (σ i)) using 2
    simp only [D]
    omega
  · convert hz (G i) using 2
    simp only [D]
    omega
  · rw [← hmoyΓ, hmoy, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_sigma] at hT
    simp only [D', Sum.elim_inl, Sum.elim_inr, LaurentPolynomial.T_add, ← Finset.mul_sum,
      ← Finset.sum_mul, hmoyl] at hT
    refine (mul_left_cancel₀ ?_ (add_right_cancel hT)).symm
    intro h0
    have h1 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)) h0
    simp [map_sum, LaurentPolynomial.eval₂_T] at h1

/-- A relation with one web. -/
theorem HasFoamRelation.hasDualFamilies_iff {Γ' : PlaneWeb} {t : ℤ}
    (h : HasFoamRelation N Γ (fun _ : Unit => Γ') fun _ => t) :
    HasDualFamilies N Γ ↔ HasDualFamilies N Γ' := by
  refine ⟨fun hΓ => ?_, fun h' => h.hasDualFamilies fun _ => h'⟩
  have h' := h.comp (Equiv.sumEmpty Unit Empty)
  refine HasFoamRelation.hasDualFamilies_summand (ι := Empty) (κ := Unit)
    (Γs := Empty.elim) (s := Empty.elim) (t := fun _ => t) ?_ hΓ fun l => l.elim
  convert h' using 1 <;> funext x <;> rcases x with x | x <;> first | rfl | exact x.elim

end GlFoam
