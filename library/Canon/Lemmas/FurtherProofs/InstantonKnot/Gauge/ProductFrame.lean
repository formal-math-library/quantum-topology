/-
The product of two Riemannian manifolds in frames that need not be continuous.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Products

The product of two Riemannian manifolds has the frames of both.  Its gauges are the pairs of gauges.

## Main definitions

* `FurtherProofs.InstantonKnot.productFrame`: the frames.
* `FurtherProofs.InstantonKnot.MetricFrame.prod`: the product.

## Main results

* `FurtherProofs.InstantonKnot.frameDeriv_productFrame_castAdd`,
  `FurtherProofs.InstantonKnot.frameDeriv_productFrame_natAdd`: the derivatives along the frames.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {m n : ℕ}

/-- The frames of both factors. -/
def productFrame (e : Fin m → (x : M) → TangentSpace I x)
    (e' : Fin n → (y : N) → TangentSpace I' y) :
    Fin (m + n) → (p : M × N) → TangentSpace (I.prod I') p :=
  Fin.append (α := (p : M × N) → TangentSpace (I.prod I') p)
    (fun i p => ((e i p.1 : E), (0 : E'))) fun j p => ((0 : E), (e' j p.2 : E'))

theorem productFrame_castAdd (e : Fin m → (x : M) → TangentSpace I x)
    (e' : Fin n → (y : N) → TangentSpace I' y) (i : Fin m) (p : M × N) :
    productFrame e e' (Fin.castAdd n i) p = ((e i p.1 : E), (0 : E')) :=
  congrFun (Fin.append_left (α := (p : M × N) → TangentSpace (I.prod I') p) _ _ i) p

theorem productFrame_natAdd (e : Fin m → (x : M) → TangentSpace I x)
    (e' : Fin n → (y : N) → TangentSpace I' y) (j : Fin n) (p : M × N) :
    productFrame e e' (Fin.natAdd m j) p = ((0 : E), (e' j p.2 : E')) :=
  congrFun (Fin.append_right (α := (p : M × N) → TangentSpace (I.prod I') p) _ _ j) p

/-- The rotations of both factors. -/
def productTurn (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (m + n)) (Fin (m + n)) ℝ :=
  (Matrix.fromBlocks A 0 0 B).reindex finSumFinEquiv finSumFinEquiv

section Turn

variable (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin n) (Fin n) ℝ)

@[simp]
theorem productTurn_castAdd_castAdd (i j : Fin m) :
    productTurn A B (Fin.castAdd n i) (Fin.castAdd n j) = A i j := by
  simp [productTurn]

@[simp]
theorem productTurn_castAdd_natAdd (i : Fin m) (j : Fin n) :
    productTurn A B (Fin.castAdd n i) (Fin.natAdd m j) = 0 := by
  simp [productTurn]

@[simp]
theorem productTurn_natAdd_castAdd (i : Fin n) (j : Fin m) :
    productTurn A B (Fin.natAdd m i) (Fin.castAdd n j) = 0 := by
  simp [productTurn]

@[simp]
theorem productTurn_natAdd_natAdd (i j : Fin n) :
    productTurn A B (Fin.natAdd m i) (Fin.natAdd m j) = B i j := by
  simp [productTurn]

variable {A B}

/-- They are a rotation. -/
theorem productTurn_mem (hA : A ∈ Matrix.specialOrthogonalGroup (Fin m) ℝ)
    (hB : B ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    productTurn A B ∈ Matrix.specialOrthogonalGroup (Fin (m + n)) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff] at hA hB ⊢
  refine ⟨(Matrix.mem_orthogonalGroup_iff _ _).2 ?_, ?_⟩
  · have h1 : A * A.transpose = 1 := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).1 hA.1
    have h2 : B * B.transpose = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 hB.1
    show productTurn A B * (productTurn A B).transpose = 1
    rw [productTurn, Matrix.reindex_apply, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    simp [h1, h2]
  · rw [productTurn, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, hA.2, hB.2, one_mul]

end Turn

variable {e : Fin m → (x : M) → TangentSpace I x} {e' : Fin n → (y : N) → TangentSpace I' y}
  {U : Set M} {U' : Set N}

/-- Linear combinations of the frames. -/
theorem sum_smul_productFrame (c : Fin (m + n) → ℝ) (p : M × N) :
    ∑ i, c i • productFrame e e' i p = (((∑ i, c (Fin.castAdd n i) • e i p.1 : E),
      (∑ j, c (Fin.natAdd m j) • e' j p.2 : E')) : E × E') := by
  rw [Fin.sum_univ_add]
  have h1 (i : Fin m) : c (Fin.castAdd n i) • productFrame e e' (Fin.castAdd n i) p =
      ((c (Fin.castAdd n i) • e i p.1 : E), (0 : E')) := by
    rw [productFrame_castAdd]
    exact Prod.ext rfl (smul_zero _)
  have h2 (j : Fin n) : c (Fin.natAdd m j) • productFrame e e' (Fin.natAdd m j) p =
      ((0 : E), (c (Fin.natAdd m j) • e' j p.2 : E')) := by
    rw [productFrame_natAdd]
    exact Prod.ext (smul_zero _) rfl
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_congr rfl fun j _ => h2 j]
  refine Prod.ext ?_ ?_
  · exact (congrArg₂ (· + ·) (Prod.fst_sum (s := Finset.univ) (f := fun i : Fin m =>
      (((c (Fin.castAdd n i) • e i p.1 : E), (0 : E')) : E × E')))
      (Prod.fst_sum (s := Finset.univ) (f := fun j : Fin n =>
        (((0 : E), (c (Fin.natAdd m j) • e' j p.2 : E')) : E × E')))).trans (by simp)
  · exact (congrArg₂ (· + ·) (Prod.snd_sum (s := Finset.univ) (f := fun i : Fin m =>
      (((c (Fin.castAdd n i) • e i p.1 : E), (0 : E')) : E × E')))
      (Prod.snd_sum (s := Finset.univ) (f := fun j : Fin n =>
        (((0 : E), (c (Fin.natAdd m j) • e' j p.2 : E')) : E × E')))).trans (by simp)

section Deriv

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {u : M × N → V} {p : M × N}

/-- The derivatives of a function on the product in the directions of the first factor. -/
theorem frameDeriv_productFrame_castAdd (hu : MDifferentiableAt (I.prod I') 𝓘(ℝ, V) u p)
    (i : Fin m) : frameDeriv (productFrame e e') (Fin.castAdd n i) u p =
      frameDeriv e i (fun x => u (x, p.2)) p.1 := by
  rw [frameDeriv, mfderiv_prod_eq_add_apply hu, productFrame_castAdd]
  have h : mfderiv I' 𝓘(ℝ, V) (fun y => u (p.1, y)) p.2 (0 : E') = 0 :=
    map_zero (mfderiv I' 𝓘(ℝ, V) (fun y => u (p.1, y)) p.2)
  exact (congrArg (_ + ·) h).trans (add_zero _)

/-- The derivatives of a function on the product in the directions of the second factor. -/
theorem frameDeriv_productFrame_natAdd (hu : MDifferentiableAt (I.prod I') 𝓘(ℝ, V) u p)
    (j : Fin n) : frameDeriv (productFrame e e') (Fin.natAdd m j) u p =
      frameDeriv e' j (fun y => u (p.1, y)) p.2 := by
  rw [frameDeriv, mfderiv_prod_eq_add_apply hu, productFrame_natAdd]
  have h : mfderiv I 𝓘(ℝ, V) (fun x => u (x, p.2)) p.1 (0 : E) = 0 :=
    map_zero (mfderiv I 𝓘(ℝ, V) (fun x => u (x, p.2)) p.1)
  exact (congrArg (· + _) h).trans (zero_add _)

end Deriv

variable [IsManifold I ∞ M] [IsManifold I' ∞ N]

/-- The frame of the product is smooth where those of the factors are. -/
theorem isLocalFrameOn_productFrame (he : IsLocalFrameOn I E ∞ e U)
    (he' : IsLocalFrameOn I' E' ∞ e' U') :
    IsLocalFrameOn (I.prod I') (E × E') ∞ (productFrame e e') (U ×ˢ U') where
  linearIndependent {p} hp := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h := (sum_smul_productFrame c p).symm.trans hc
    exact Fin.addCases (Fintype.linearIndependent_iff.1 (he.linearIndependent hp.1) _
      (congrArg Prod.fst h)) (Fintype.linearIndependent_iff.1 (he'.linearIndependent hp.2) _
        (congrArg Prod.snd h))
  generating {p} hp := by
    rintro ⟨v, w⟩ -
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
      (he.generating hp.1 (Submodule.mem_top (x := (v : TangentSpace I p.1))))
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
      (he'.generating hp.2 (Submodule.mem_top (x := (w : TangentSpace I' p.2))))
    refine (Submodule.mem_span_range_iff_exists_fun ℝ).2
      ⟨Fin.append c d, (sum_smul_productFrame _ p).trans ?_⟩
    simp only [Fin.append_left, Fin.append_right]
    exact Prod.ext hc hd
  contMDiffOn i := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [productFrame_castAdd]
      exact contMDiff_equivTangentBundleProd_symm.comp_contMDiffOn
        (((he.contMDiffOn i).comp contMDiff_fst.contMDiffOn fun _ hp => hp.1).prodMk
          ((Bundle.contMDiff_zeroSection ℝ (TangentSpace I' (M := N))).comp
            contMDiff_snd).contMDiffOn)
    · simp only [productFrame_natAdd]
      exact contMDiff_equivTangentBundleProd_symm.comp_contMDiffOn
        (((Bundle.contMDiff_zeroSection ℝ (TangentSpace I (M := M))).comp
          contMDiff_fst).contMDiffOn.prodMk
            ((he'.contMDiffOn j).comp contMDiff_snd.contMDiffOn fun _ hp => hp.2))

namespace MetricFrame

/-- **The product** of two Riemannian manifolds. -/
def prod (T : MetricFrame I M m) (T' : MetricFrame I' N n) :
    MetricFrame (I.prod I') (M × N) (m + n) where
  frame := productFrame T.frame T'.frame
  Index := T.Index × T'.Index
  countable_index := by
    have := T.countable_index
    have := T'.countable_index
    infer_instance
  source k := T.source k.1 ×ˢ T'.source k.2
  isOpen_source k := (T.isOpen_source k.1).prod (T'.isOpen_source k.2)
  exists_mem_source p := ⟨(T.index p.1, T'.index p.2), T.mem_source_index p.1,
    T'.mem_source_index p.2⟩
  turn k p := productTurn (T.turn k.1 p.1) (T'.turn k.2 p.2)
  turn_mem k p := productTurn_mem (T.turn_mem k.1 p.1) (T'.turn_mem k.2 p.2)
  measurable_turn k i j := by
    have h1 : @Measurable (M × N) M (borel _) (borel _) Prod.fst :=
      @Continuous.borel_measurable _ _ _ _ _ continuous_fst
    have h2 : @Measurable (M × N) N (borel _) (borel _) Prod.snd :=
      @Continuous.borel_measurable _ _ _ _ _ continuous_snd
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [productTurn_castAdd_castAdd]
      exact @Measurable.comp _ _ _ (borel _) (borel _) _ _ _ (T.measurable_turn k.1 i j) h1
    · simp only [productTurn_castAdd_natAdd]
      exact @measurable_const _ _ _ (borel _) _
    · simp only [productTurn_natAdd_castAdd]
      exact @measurable_const _ _ _ (borel _) _
    · simp only [productTurn_natAdd_natAdd]
      exact @Measurable.comp _ _ _ (borel _) (borel _) _ _ _ (T'.measurable_turn k.2 i j) h2
  isLocalFrameOn k := by
    refine (isLocalFrameOn_productFrame (T.isLocalFrameOn k.1) (T'.isLocalFrameOn k.2)).congr
      fun i p _ => ?_
    rw [sum_smul_productFrame]
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [productTurn_castAdd_castAdd, productTurn_castAdd_natAdd, productFrame_castAdd]
      refine Prod.ext rfl ?_
      show (0 : E') = ∑ j, (0 : ℝ) • (T'.frame j p.2 : E')
      exact (Finset.sum_eq_zero fun j _ => zero_smul ℝ (T'.frame j p.2 : E')).symm
    · simp only [productTurn_natAdd_castAdd, productTurn_natAdd_natAdd, productFrame_natAdd]
      refine Prod.ext ?_ rfl
      show (0 : E) = ∑ i, (0 : ℝ) • (T.frame i p.1 : E)
      exact (Finset.sum_eq_zero fun i _ => zero_smul ℝ (T.frame i p.1 : E)).symm

end MetricFrame

end FurtherProofs.InstantonKnot
