/-
Endomorphisms of degree zero that commute with dots.
-/
import Canon.Lemmas.FloerLinks.ClassCyclic.Classes
import Canon.Lemmas.FloerLinks.Window.OutsideLinear
import Canon.Lemmas.LinkPoly.FoamEvaluation.LatticeCriterion
import Canon.Lemmas.LinkPoly.FoamEvaluation.IntegralSplittingResolution

/-!
# Endomorphisms that commute with dots

Over the rational functions the dots of a web tell its colourings apart, so a linear endomorphism
of the state space that commutes with them is a diagonal.  In degree zero its entries are integers,
and if the lattice is cyclic on classes it takes one value on each class.  So when the classes
connect the colourings it is an integer.

## Main results

* `FloerLinks.Sweep.exists_diagonal`: an endomorphism that commutes with dots is a diagonal.
* `FloerLinks.Sweep.exists_int_eq_of_diagonal`: a diagonal of degree zero is an integer.
* `FloerLinks.Sweep.exists_int_eq_smul`: in degree zero it is an integer.
* `FloerLinks.Sweep.exists_int_eq_smul_resolution`: the same at a resolution, by dots on pieces.
-/

open GlFoam GlFoam.FoamBetween LinkPoly.FoamEvaluation FloerLinks.ClassCyclic
  FloerLinks.Window FoamCat MvPolynomial

noncomputable section

namespace FloerLinks.Sweep

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {Γ : PlaneWeb}

/-- The segments tell the colourings of the web apart. -/
def SeparatesColourings (N : ℕ) (S : Set (Fin Γ.numEdges)) : Prop :=
  ∀ γ γ' : Fin Γ.numEdges → Finset (Fin N), Γ.IsColouring γ → Γ.IsColouring γ' →
    (∀ e ∈ S, γ e = γ' e) → γ = γ'

/-- All segments tell the colourings apart. -/
theorem separatesColourings_univ : SeparatesColourings (Γ := Γ) N Set.univ :=
  fun _ _ _ _ h => funext fun e => h e trivial

/-- Different sets of pigments have different sums of variables. -/
theorem sum_X_injective {n : ℕ} :
    Function.Injective fun s : Finset (Fin n) => (∑ i ∈ s, X i : MvPolynomial (Fin n) ℤ) := by
  intro s t h
  ext x
  have h' := congrArg (MvPolynomial.eval fun i => if i = x then (1 : ℤ) else 0) h
  simp only [map_sum, eval_X, Finset.sum_ite_eq'] at h'
  by_cases hs : x ∈ s <;> by_cases ht : x ∈ t <;> simp_all

/-- The class of a lattice vector goes back to the vector. -/
theorem equiv_symm_classOfVector (h : CovectorsSeparate N Γ) (x : colourLattice N Γ) :
    h.equiv.symm (classOfVector N Γ x) = x :=
  h.equiv.symm_apply_apply x

/-- **A linear endomorphism of a web with a splitting acts by a matrix on the colourings.** -/
theorem exists_blockMatrix (h : HasIntegralSplitting N Γ)
    (f : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ) :
    ∃ B : Matrix {γ // γ ∈ Γ.colourings N} {γ // γ ∈ Γ.colourings N} (RatFunInt N),
      ∀ x : colourLattice N Γ,
        (fun γ : {γ // γ ∈ Γ.colourings N} =>
          (h.covectorsSeparate.equiv.symm (f (classOfVector N Γ x))).1 γ.1) =
            Matrix.vecMul (fun γ : {γ // γ ∈ Γ.colourings N} => x.1 γ.1) B := by
  classical
  obtain ⟨n, d, C, X, hC, hX, hCX⟩ := id h
  choose z hz hzX using fun a => exists_mem_colourLattice_of_mem_rowPart (hX a)
  refine ⟨C * Matrix.of (fun a γ =>
    (h.covectorsSeparate.equiv.symm (f (classOfVector N Γ ⟨z a, hz a⟩))).1 γ.1), fun x => ?_⟩
  have hx : ∀ a, ∃ r : SymPoly N ℤ, algebraMap (SymPoly N ℤ) (RatFunInt N) r =
      Matrix.vecMul (fun γ : {γ // γ ∈ Γ.colourings N} => x.1 γ.1) C a := fun a =>
    LinearMap.mem_range.1 (dotProduct_mem_of_mem_columnPart
      (fun _ hγ => eq_zero_of_mem_colourLattice x.2 hγ)
      (LinearMap.range (Algebra.linearMap (SymPoly N ℤ) (RatFunInt N)))
      (fun G => LinearMap.mem_range.2 ⟨_, pairingWith_classOfVector x G⟩) (hC a))
  choose r hr using hx
  have ex : x = ∑ a, r a • (⟨z a, hz a⟩ : colourLattice N Γ) := by
    refine Subtype.ext (funext fun γ => ?_)
    simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply]
    by_cases hγ : Γ.IsColouring γ
    · let g : {γ // γ ∈ Γ.colourings N} := ⟨γ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ⟩⟩
      refine Eq.trans (b := Matrix.vecMul
        (fun γ : {γ // γ ∈ Γ.colourings N} => x.1 γ.1) (C * X) g)
        (by rw [hCX, Matrix.vecMul_one]) ?_
      rw [← Matrix.vecMul_vecMul]
      show ∑ a, Matrix.vecMul (fun γ : {γ // γ ∈ Γ.colourings N} => x.1 γ.1) C a * X a g = _
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Algebra.smul_def]
      exact congrArg₂ (· * ·) (hr a).symm (congrFun (hzX a) g).symm
    · rw [eq_zero_of_mem_colourLattice x.2 hγ]
      exact (Finset.sum_eq_zero fun a _ => by
        rw [eq_zero_of_mem_colourLattice (hz a) hγ, smul_zero]).symm
  rw [← Matrix.vecMul_vecMul]
  funext γ
  conv_lhs => rw [ex]
  simp only [map_sum, map_smul, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, SetLike.val_smul,
    Pi.smul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Algebra.smul_def, hr]
  rfl

/-- **A linear endomorphism that commutes with dots that tell the colourings apart is a
diagonal.** -/
theorem exists_diagonal (h : HasIntegralSplitting N Γ) {S : Set (Fin Γ.numEdges)}
    (hS : SeparatesColourings N S) {f : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ}
    (hdot : ∀ e ∈ S, f.comp (dotMap h.covectorsSeparate e) =
      (dotMap h.covectorsSeparate e).comp f) :
    ∃ g : ColourFunction N Γ, ∀ x : colourLattice N Γ,
      (h.covectorsSeparate.equiv.symm (f (classOfVector N Γ x))).1 =
        Matrix.vecMul x.1 (Matrix.diagonal g) := by
  classical
  obtain ⟨B, hB⟩ := exists_blockMatrix h f
  obtain ⟨n, d, C, X, -, hX, hCX⟩ := id h
  set val : Fin Γ.numEdges → {γ // γ ∈ Γ.colourings N} → RatFunInt N := fun e γ =>
    algebraMap _ _ (∑ i ∈ γ.1 e, (MvPolynomial.X i : MvPolynomial (Fin N) ℤ))
  have hcomm : ∀ e ∈ S, B * Matrix.diagonal (val e) = Matrix.diagonal (val e) * B := by
    intro e he
    have hrow : ∀ a, Matrix.vecMul (X a) (B * Matrix.diagonal (val e)) =
        Matrix.vecMul (X a) (Matrix.diagonal (val e) * B) := by
      intro a
      obtain ⟨z, hz, hzX⟩ := exists_mem_colourLattice_of_mem_rowPart (hX a)
      obtain ⟨y, hy⟩ := h.covectorsSeparate.equiv.surjective (f (classOfVector N Γ ⟨z, hz⟩))
      have key := congrArg h.covectorsSeparate.equiv.symm
        (LinearMap.congr_fun (hdot e he) (classOfVector N Γ ⟨z, hz⟩))
      simp only [LinearMap.comp_apply, dotMap, StateSpace.matrixMap_classOfVector] at key
      rw [show f (classOfVector N Γ ⟨z, hz⟩) = classOfVector N Γ y from hy.symm,
        StateSpace.matrixMap_classOfVector, equiv_symm_classOfVector] at key
      have e₂ := hB ⟨Matrix.vecMul z (dotDiagonal N e),
        (carriesLattice_dotDiagonal e).vecMul_mem hz⟩
      rw [key] at e₂
      have e₁ := hB ⟨z, hz⟩
      rw [show f (classOfVector N Γ ⟨z, hz⟩) = classOfVector N Γ y from hy.symm,
        equiv_symm_classOfVector] at e₁
      have ed : ∀ w : ColourFunction N Γ,
          (fun γ : {γ // γ ∈ Γ.colourings N} => Matrix.vecMul w (dotDiagonal N e) γ.1) =
            Matrix.vecMul (fun γ : {γ // γ ∈ Γ.colourings N} => w γ.1)
              (Matrix.diagonal (val e)) := fun w => by
        funext γ
        rw [Matrix.vecMul_diagonal, dotDiagonal, Matrix.vecMul_diagonal]
      rw [ed, ed, e₁] at e₂
      rw [← hzX, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
      exact e₂
    have hmul : X * (B * Matrix.diagonal (val e)) = X * (Matrix.diagonal (val e) * B) :=
      funext hrow
    have := congrArg (C * ·) hmul
    simpa only [← Matrix.mul_assoc, hCX, Matrix.one_mul] using this
  have hoffdiag : ∀ γ γ', γ ≠ γ' → B γ γ' = 0 := by
    intro γ γ' hne
    obtain ⟨e, he, hd⟩ : ∃ e ∈ S, γ.1 e ≠ γ'.1 e := by
      by_contra hall
      push Not at hall
      exact hne (Subtype.ext (hS _ _ (Finset.mem_filter.1 γ.2).2 (Finset.mem_filter.1 γ'.2).2
        hall))
    have hent := congrFun (congrFun (hcomm e he) γ) γ'
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm] at hent
    by_contra hb
    exact hd (sum_X_injective (IsFractionRing.injective (MvPolynomial (Fin N) ℤ) (RatFunInt N)
      (mul_right_cancel₀ hb hent))).symm
  refine ⟨fun γ => if hγ : γ ∈ Γ.colourings N then B ⟨γ, hγ⟩ ⟨γ, hγ⟩ else 0, fun x =>
    funext fun γ => ?_⟩
  rw [Matrix.vecMul_diagonal]
  by_cases hγ : γ ∈ Γ.colourings N
  · rw [dif_pos hγ]
    exact (congrFun (hB x) ⟨γ, hγ⟩).trans (Finset.sum_eq_single _
      (fun γ' _ hne => by simp [hoffdiag γ' ⟨γ, hγ⟩ hne]) (by simp))
  · have hc : ¬ Γ.IsColouring γ := fun hc => hγ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
    rw [dif_neg hγ, mul_zero]
    exact eq_zero_of_mem_colourLattice (SetLike.coe_mem _) hc

/-- Integers that differ by a multiple of `x_a - x_b` among the regular functions are equal. -/
theorem int_eq_of_congruent {a b : Fin N} (hab : a ≠ b) {z z' : ℤ}
    (h : ((z : RatFunInt N) - z') * (diagonal ℤ a b)⁻¹ ∈ regularAlong (R := ℤ) a b) : z = z' := by
  obtain ⟨A, B, hB, e⟩ := h hab
  have hp : ((z - z' : ℤ) : MvPolynomial (Fin N) ℤ) * B = (X a - X b) * A := by
    apply IsFractionRing.injective (MvPolynomial (Fin N) ℤ) (RatFunInt N)
    rw [map_mul, map_mul, ← e, map_intCast, Int.cast_sub]
    have := diagonal_ne_zero (R := ℤ) hab
    show _ = diagonal ℤ a b * _
    field_simp
  obtain ⟨c, hc⟩ := ((prime_diagonal hab).dvd_mul.1 ⟨A, hp⟩).resolve_right hB
  have h0 := congrArg (MvPolynomial.eval fun _ => (0 : ℤ)) hc
  simp at h0
  omega

open Classical in
/-- **A diagonal of degree zero that carries the lattice is one integer** on the colourings, when
the lattice is cyclic on classes and the classes connect the colourings. -/
theorem exists_int_eq_of_diagonal (h : HasIntegralSplitting N Γ) (hc : IsClassCyclic N Γ)
    (hk : HasConnectedClasses N Γ) {g : ColourFunction N Γ}
    (hg : CarriesLattice (Matrix.diagonal g))
    (hM : PairsInDegree (colourBlock (Matrix.diagonal g)) 0) :
    ∃ z : ℤ, ∀ γ, Γ.IsColouring γ → g γ = z := by
  have hint : ∀ γ, Γ.IsColouring γ → ∃ z : ℤ, g γ = z := fun γ hγ => by
    rw [colourBlock, Matrix.submatrix_diagonal _ _ Subtype.val_injective] at hM
    exact hM.exists_int_diagonal h ⟨γ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ⟩⟩
  have hcarry : ∀ a b : Fin N, CarriesSpan (regularRing a b) (Matrix.diagonal g) := fun a b F =>
    mem_colourSpan_of_mem_colourLattice (hg F)
  have hconst : ∀ γ γ', Γ.IsColouring γ → Γ.IsColouring γ' → g γ = g γ' := fun γ γ' hγ hγ' => by
    refine hk.eq (f := g) (fun a b hab δ δ' hδ hδ' hs => ?_) hγ hγ'
    have hmem := hc.mem_classAlgebra hab hδ (hcarry a b)
    have hcong := (classAlgebra_congruent hab hmem ⟨δ, hδ, fun e x _ _ => Iff.rfl⟩
      ⟨δ', hδ', hs⟩).2
    obtain ⟨z, hz⟩ := hint δ hδ
    obtain ⟨z', hz'⟩ := hint δ' hδ'
    simp only [hz, hz'] at hcong
    rw [hz, hz', int_eq_of_congruent hab hcong]
  by_cases hne : ∃ γ₀, Γ.IsColouring (N := N) γ₀
  · obtain ⟨γ₀, hγ₀⟩ := hne
    obtain ⟨z, hz⟩ := hint γ₀ hγ₀
    exact ⟨z, fun γ hγ => (hconst γ γ₀ hγ hγ₀).trans hz⟩
  · exact ⟨0, fun γ hγ => absurd ⟨γ, hγ⟩ hne⟩

/-- **An endomorphism of degree zero that commutes with dots is an integer**, when the lattice is
cyclic on classes and the classes connect the colourings. -/
theorem exists_int_eq_smul (h : HasIntegralSplitting N Γ) (hc : IsClassCyclic N Γ)
    (hk : HasConnectedClasses N Γ) {S : Set (Fin Γ.numEdges)}
    (hS : SeparatesColourings N S) {f : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ}
    (hdot : ∀ e ∈ S, f.comp (dotMap h.covectorsSeparate e) =
      (dotMap h.covectorsSeparate e).comp f)
    (hdeg : ∀ j, ∀ x ∈ StateSpace.part N ℤ Γ j, f x ∈ StateSpace.part N ℤ Γ j) :
    ∃ z : ℤ, f = z • LinearMap.id := by
  classical
  obtain ⟨g, hg⟩ := exists_diagonal h hS hdot
  have hf : ∀ F : FoamBetween PlaneWeb.empty Γ,
      ∃ y : colourLattice N Γ, y.1 = Matrix.vecMul (colourVector N F) (Matrix.diagonal g) ∧
        classOfVector N Γ y = f (StateSpace.foamClass N ℤ F) := fun F => by
    refine ⟨h.covectorsSeparate.equiv.symm (f (StateSpace.foamClass N ℤ F)), ?_,
      h.covectorsSeparate.equiv.apply_symm_apply _⟩
    rw [← classOfVector_colourVector]
    exact hg _
  have hM : PairsInDegree (colourBlock (Matrix.diagonal g)) 0 := by
    refine pairsInDegree_colourBlock fun F G hF hG => ?_
    obtain ⟨y, hy, hy'⟩ := hf F
    refine ⟨StateSpace.pairingWith N ℤ G (f (StateSpace.foamClass N ℤ F)), ?_, fun s hs => ?_⟩
    · rw [← hy', pairingWith_classOfVector, hy]
    · rw [StateSpace.two_mul_degree_eq_of_mem_part N ℤ (hdeg (F.toDecoratedFoam.degree N) _
        (Submodule.subset_span
        ⟨1, 0, F, MvPolynomial.isHomogeneous_one _ _, hF, by simp, one_smul _ _⟩)) G hG
        (MvPolynomial.mem_support_iff.1 hs)]
      ring
  obtain ⟨z, hz⟩ := exists_int_eq_of_diagonal h hc hk (fun F => by
    obtain ⟨y, hy, -⟩ := hf F
    rw [← hy]
    exact y.2) hM
  refine ⟨z, Submodule.linearMap_qext _ (Finsupp.lhom_ext fun F p => ?_)⟩
  have hFp : Submodule.Quotient.mk (Finsupp.single F p) = p • StateSpace.foamClass N ℤ F := by
    rw [StateSpace.foamClass, ← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul,
      mul_one]
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, hFp, map_smul]
  congr 1
  obtain ⟨y, hy, hy'⟩ := hf F
  rw [← hy', LinearMap.smul_apply, LinearMap.id_apply, ← classOfVector_colourVector, ← map_zsmul]
  congr 1
  refine Subtype.ext (funext fun γ => ?_)
  rw [hy, Matrix.vecMul_diagonal]
  by_cases hγ : Γ.IsColouring γ
  · simp [hz γ hγ, zsmul_eq_mul, mul_comm]
  · simp [colourVector_eq_zero F fun hF => hγ hF.isColouring]

open Classical in
/-- **At a resolution**, with the dots on the pieces. -/
theorem exists_int_eq_smul_resolution {D : DrawnDiagram} {r : D.State}
    (hc : IsClassCyclic N (D.resolution r)) (hk : HasConnectedClasses N (D.resolution r))
    {S : Set D.Piece} (hS : SeparatesColourings (Γ := D.resolution r) N (D.pieceAt r ⁻¹' S))
    {f : StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ] StateSpace N ℤ (D.resolution r)}
    (hdot : ∀ x ∈ S, f.comp (pieceDot N D r x) = (pieceDot N D r x).comp f)
    (hdeg : ∀ j, ∀ x ∈ StateSpace.part N ℤ (D.resolution r) j,
      f x ∈ StateSpace.part N ℤ (D.resolution r) j) :
    ∃ z : ℤ, f = z • LinearMap.id := by
  refine exists_int_eq_smul (D.hasIntegralSplitting_resolution N r) hc hk hS (fun i hi => ?_) hdeg
  have hi' := hdot _ hi
  have key : pieceDot N D r (D.pieceAt r i) =
      dotMap (D.hasIntegralSplitting_resolution N r).covectorsSeparate i := by
    refine Finset.sum_eq_single_of_mem i ?_ fun j hj hne =>
      absurd (D.pieceAt_injective r ?_) hne
    · exact (@Finset.mem_filter _ _ (_) _ _).2 ⟨Finset.mem_univ i, rfl⟩
    · exact ((@Finset.mem_filter _ _ (_) _ _).1 hj).2
  rwa [key] at hi'

end FloerLinks.Sweep
