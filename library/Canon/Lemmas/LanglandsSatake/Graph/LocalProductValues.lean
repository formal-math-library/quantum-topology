/-
The values of the lattice and the action on the slices of the graph ambient.
-/
import Canon.LanglandsSatake.GraphComposition
import Canon.Lemmas.LanglandsSatake.Graph.Graft
import Canon.Lemmas.LanglandsSatake.Graph.LocalProduct
import Canon.Lemmas.LanglandsSatake.Graph.LoopValues

/-!
# The values of the lattice and the action on slices

Let `D` be slice data over `R` whose rows of non-negative slots and of the image of zero span the
point `u` of `Spec R` in the lattice ambient.  If `C` keeps the non-negative slots, its point has
lattice `u`, for every such `C`; and it carries the subspace of the rows of `M` to that of the
rows of `M * C * X` and of `Y`, the translate of that subspace by `C` grafted on the data.

## Main results

* `LanglandsSatake.isPointOf_graphAct_factor`: the action on one factor.
* `LanglandsSatake.SliceData.point_graphLattice`: the lattice of a slice is `u`.
* `LanglandsSatake.SliceData.graphAct_point`: the action of a slice on a point.
-/

noncomputable section

universe u v

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement
open scoped Matrix

namespace LanglandsSatake

section Kernel

variable {A : Type u} [CommRing A] {ι κ : Type u} [Fintype ι] [Fintype κ]

/-- Reordering the rows does not change the kernel. -/
theorem ker_mulVecLin_submatrix_equiv {n : Type*} {m : Type*} (P : Matrix n ι A) (e : m ≃ n) :
    LinearMap.ker (P.submatrix e id).mulVecLin = LinearMap.ker P.mulVecLin := by
  ext v
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  refine ⟨fun hv => funext fun x => ?_, fun hv => funext fun x => congrFun hv (e x)⟩
  obtain ⟨x, rfl⟩ := e.surjective x
  exact congrFun hv x

/-- The image of a subspace under the relation with rows `[1 X; 0 Y]`. -/
theorem relationImage_ker_fromBlocks [DecidableEq ι] {m n : Type*} [Fintype n]
    (X : Matrix ι κ A) (Y : Matrix n κ A) (V : Matrix m ι A) :
    relationImage (LinearMap.ker (Matrix.fromBlocks 1 X 0 Y).mulVecLin)
        (LinearMap.ker V.mulVecLin) =
      LinearMap.ker (Matrix.fromRows (V * X) Y).mulVecLin := by
  ext η
  rw [mem_relationImage]
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.fromBlocks_mulVec,
    Matrix.fromRows_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec, zero_add, Sum.elim_comp_inl,
    Sum.elim_comp_inr, ← Matrix.mulVec_mulVec, ← Sum.elim_zero_zero, Sum.elim_eq_iff]
  constructor
  · rintro ⟨ζ, hζ, h1, h2⟩
    have : X *ᵥ η = -ζ := eq_neg_of_add_eq_zero_right h1
    exact ⟨by rw [this, Matrix.mulVec_neg, hζ, neg_zero], h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨-(X *ᵥ η), by rw [Matrix.mulVec_neg, h1, neg_zero], neg_add_cancel _, h2⟩

/-- The kernel of grafted rows. -/
theorem ker_blockMatrix_mul [DecidableEq ι] {d b : ℕ} (M : Matrix (Fin d) ι A) (X : Matrix ι κ A)
    (Y : Matrix (Fin b) κ A) :
    LinearMap.ker (Grassmannian.blockMatrix M b * Matrix.fromRows X Y).mulVecLin =
      LinearMap.ker (Matrix.fromRows (M * X) Y).mulVecLin := by
  rw [Grassmannian.blockMatrix, ← Matrix.submatrix_id_id (Matrix.fromRows X Y),
    ← Matrix.submatrix_mul _ _ _ id id Function.bijective_id, ker_mulVecLin_submatrix_equiv,
    Matrix.fromBlocks_mul_fromRows, Matrix.zero_mul, Matrix.zero_mul, Matrix.one_mul, add_zero,
    zero_add]

/-- Base change of the kernel of a matrix with a right inverse, rows in any finite type. -/
theorem extendSubmodule_ker_fintype {n : Type v} [Fintype n] [DecidableEq n] {P : Matrix n ι A}
    {T : Matrix ι n A} (h : P * T = 1) (B : Type u) [CommRing B] [Algebra A B] :
    Grassmannian.extendSubmodule B (LinearMap.ker P.mulVecLin) =
      LinearMap.ker (P.map (algebraMap A B)).mulVecLin := by
  let e := (Fintype.equivFin n).symm
  have he : P.submatrix e id * T.submatrix id e = 1 := by
    rw [← Matrix.submatrix_mul _ _ e id e Function.bijective_id, h, Matrix.submatrix_one_equiv]
  rw [← ker_mulVecLin_submatrix_equiv P e, Grassmannian.extendSubmodule_ker he,
    ← Matrix.submatrix_map, ker_mulVecLin_submatrix_equiv]

variable {k : Type u} [CommRing k] [Algebra k A]

/-- The point of a matrix has its kernel as equations. -/
theorem isPointOf_chartPoint (d : Fin (Fintype.card ι + 1)) (M : Matrix (Fin d) ι A)
    (J : Fin d → ι) (h : IsUnit (M.submatrix id J).det) :
    IsPointOf (Grassmannian.chartPoint (k := k) M J h ≫ latticeFactorι k ι d)
      (LinearMap.ker M.mulVecLin) :=
  ⟨d, ⟨Grassmannian.chartPoint M J h, Grassmannian.point_toBase _ _ _ _⟩,
    pointsEquiv_chartPoint M J h _, rfl⟩

end Kernel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)

/-- The slots of non-negative degree. -/
abbrev NonnegSlot (a : ℕ) (j : Fin ρ.count) : Type u :=
  {p : ρ.Slots j a // a ≤ p.down.2.1}

/-- The rows of the unit vectors of the non-negative slots. -/
def originRows (a : ℕ) (j : Fin ρ.count) (A : Type u) [CommRing A] :
    Matrix (NonnegSlot ρ a j) (ρ.Slots j a) A :=
  (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) A).submatrix Subtype.val id

theorem originRows_mul_transpose (a : ℕ) (j : Fin ρ.count) (A : Type u) [CommRing A] :
    originRows ρ a j A * (originRows ρ a j A)ᵀ = 1 := by
  ext p q
  simp [originRows, Matrix.mul_apply, Matrix.one_apply, Subtype.ext_iff]

theorem map_originRows (a : ℕ) (j : Fin ρ.count) {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) : (originRows ρ a j A).map φ = originRows ρ a j B := by
  ext p q
  simp [originRows, Matrix.one_apply, apply_ite φ]

/-- The window of the trivial lattice is cut out by the unit vectors of its slots. -/
theorem orth_window_one (a : ℕ) (j : Fin ρ.count) :
    Grassmannian.orth (ρ.window a (1 : LoopGroup k H k) j) =
      LinearMap.ker (originRows ρ a j k).mulVecLin := by
  have hw : ρ.window a (1 : LoopGroup k H k) j =
      Submodule.span k (Set.range fun p : NonnegSlot ρ a j => Pi.single p.1 (1 : k)) := by
    have h1 : ρ.matrix (1 : LoopGroup k H k) j = 1 :=
      HopfAlgebra.map_comatrix_convOne (ρ.isComatrix j)
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨⟨b, i⟩, rfl⟩
      by_cases hi : a + i < 2 * a
      · refine Submodule.subset_span ⟨⟨⟨b, ⟨a + i, hi⟩⟩, Nat.le_add_right a i⟩, funext fun q => ?_⟩
        obtain ⟨c, s⟩ := q
        beta_reduce
        by_cases hc : c = b
        · subst hc
          by_cases hs : s = (⟨a + i, hi⟩ : Fin (2 * a))
          · subst hs
            simp [h1]
          · rw [Pi.single_eq_of_ne (fun e => hs (by simpa using e))]
            have hne : ((s : ℕ) : ℤ) - a - i ≠ 0 := fun e => hs (Fin.ext (by simp only; omega))
            simp [h1, HahnSeries.coeff_one, hne]
        · rw [Pi.single_eq_of_ne (fun e => hc (by simp at e; exact e.1))]
          simp [h1, Matrix.one_apply_ne hc]
      · refine (congrArg (· ∈ _) (funext fun q => ?_)).mpr (zero_mem _)
        obtain ⟨c, s⟩ := q
        have hne : ((s : ℕ) : ℤ) - a - i ≠ 0 := by have := s.2; omega
        by_cases hc : c = b
        · subst hc
          simp [h1, HahnSeries.coeff_one, hne]
        · simp [h1, Matrix.one_apply_ne hc]
    · rintro _ ⟨⟨⟨b, s⟩, hs⟩, rfl⟩
      change a ≤ (s : ℕ) at hs
      refine Submodule.subset_span ⟨(b, (s : ℕ) - a), funext fun q => ?_⟩
      obtain ⟨c, t⟩ := q
      beta_reduce
      by_cases hc : c = b
      · subst hc
        by_cases ht : t = s
        · subst ht
          have e : ((t : ℕ) : ℤ) - a - ((t - a : ℕ) : ℕ) = 0 := by omega
          simp [h1, e]
        · rw [Pi.single_eq_of_ne (fun e => ht (by simpa using e))]
          have hne : ((t : ℕ) : ℤ) - a - ((s - a : ℕ) : ℕ) ≠ 0 :=
            fun e => ht (Fin.ext (by omega))
          simp [h1, HahnSeries.coeff_one, hne]
      · rw [Pi.single_eq_of_ne (fun e => hc (by simp at e; exact e.1))]
        simp [h1, Matrix.one_apply_ne hc]
  let e := Fintype.equivFin (NonnegSlot ρ a j)
  rw [← ker_mulVecLin_submatrix_equiv _ e.symm, ker_mulVecLin_eq_orth, hw]
  congr 2
  ext v
  refine ⟨fun ⟨p, hp⟩ => ⟨e p, ?_⟩, fun ⟨i, hi⟩ => ⟨e.symm i, ?_⟩⟩
  · rw [← hp]
    funext q
    simp [Matrix.row, originRows, Matrix.one_apply, Pi.single_apply, eq_comm]
  · rw [← hi]
    funext q
    simp [Matrix.row, originRows, Matrix.one_apply, Pi.single_apply, eq_comm]

/-- The equations of the constant map to the trivial lattice, at any affine point. -/
theorem isPointOf_originMap {Z : Over (Spec (CommRingCat.of k))} {A : Type u} [CommRing A]
    [Algebra k A] (x : Spec (CommRingCat.of A) ⟶ Z.left)
    (hx : x ≫ Z.hom = Spec.map (CommRingCat.ofHom (algebraMap k A))) (a : ℕ) (j : Fin ρ.count) :
    IsPointOf ((x ≫ (originMap ρ Z a).left) ≫ ρ.ambientFactor a k j)
      (LinearMap.ker (originRows ρ a j A).mulVecLin) := by
  have key := (isPointOf_subspacePoint (k := k) (ρ.window a (1 : LoopGroup k H k) j)
    (ρ.finrank_window_lt a 1 j)).map A
  rw [orth_window_one, extendSubmodule_ker_fintype (originRows_mul_transpose ρ a j k),
    map_originRows] at key
  have e : (x ≫ (originMap ρ Z a).left) ≫ ρ.ambientFactor a k j =
      Spec.map (CommRingCat.ofHom (algebraMap k A)) ≫
        (MatrixRealisation.subspacePoint (k := k) (ρ.window a (1 : LoopGroup k H k) j)
          (ρ.finrank_window_lt a 1 j)).left := by
    rw [Category.assoc, ← hx]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (x ≫ ·) ?_
    rw [← loopPoint_factor ρ a 1 j]
    exact Category.assoc _ _ _
  exact e ▸ key

/-- The action on one factor is the image under the relation. -/
theorem isPointOf_graphAct_factor {a b : ℕ} {A : Type u} [CommRing A] [Algebra k A]
    (x : Spec (CommRingCat.of A) ⟶ (graphAmbient ρ a b ⨯ ρ.latticeAmbient a k).left)
    (j : Fin ρ.count) {N : Submodule A (ρ.Slots j a ⊕ ρ.Slots j b → A)}
    {V : Submodule A (ρ.Slots j a → A)}
    (hN : IsPointOf ((x ≫ (prod.fst : graphAmbient ρ a b ⨯ ρ.latticeAmbient a k ⟶ _).left) ≫
      graphAmbientFactor ρ a b j) N)
    (hV : IsPointOf ((x ≫ (prod.snd : graphAmbient ρ a b ⨯ ρ.latticeAmbient a k ⟶ _).left) ≫
      ρ.ambientFactor a k j) V) :
    IsPointOf ((x ≫ (graphAct ρ a b).left) ≫ ρ.ambientFactor b k j) (relationImage N V) := by
  let f : graphAmbient ρ a b ⟶ graphFactor k (ρ.Slots j a) (ρ.Slots j b) := Pi.π _ j
  let g : ρ.latticeAmbient a k ⟶ latticeFactor k (ρ.Slots j a) := Pi.π _ j
  let y := x ≫ (prod.map f g).left
  have h1 : IsPointOf (y ≫ (prod.fst ≫ graphFactorι k (ρ.Slots j a) (ρ.Slots j b)).left) N := by
    rw [Category.assoc, ← Over.comp_left, prod.map_fst_assoc, Over.comp_left, ← Category.assoc]
    exact hN
  have h2 : IsPointOf (y ≫ (prod.snd : _ ⟶ latticeFactor k (ρ.Slots j a)).left) V := by
    rw [Category.assoc, ← Over.comp_left, prod.map_snd, Over.comp_left, ← Category.assoc]
    exact hV
  have key := isPointOf_imageHom h1 h2
  convert key using 1
  rw [Category.assoc, Category.assoc]
  refine congrArg (x ≫ ·) ?_
  exact congrArg Over.Hom.left (Pi.lift_π _ j)

namespace SliceData

variable {ρ} {a b : ℕ} {R : Type u} [CommRing R] (D : SliceData ρ a b R)
  {S : Type u} [CommRing S] [Algebra R S] [Algebra k S]
  (C : ∀ j, Matrix (ρ.Slots j a) (ρ.Slots j a) S) (hC : ∀ j, IsUnit (C j).det)

/-- The equations of a factor of the point of a slice. -/
theorem isPointOf_point (j : Fin ρ.count) :
    IsPointOf (D.point C hC ≫ graphAmbientFactor ρ a b j)
      (LinearMap.ker (D.blocks C j).mulVecLin) := by
  rw [show D.point C hC ≫ graphAmbientFactor ρ a b j = _ from
      graphMatrixPoint_factor ρ a b (D.rows C) D.firstColumns D.secondColumns
        D.inl_mem_range_firstColumns (D.isUnit_det_firstMinor C)
        (D.isUnit_det_secondMinor C hC) j,
    ← ker_mulVecLin_submatrix_equiv _ (D.rowEquiv j)]
  exact isPointOf_chartPoint (D.dim j) (D.rows C j) _ _

/-- The image of a subspace under the point of a slice, on one factor. -/
theorem isPointOf_graphAct {m : Type*} (x : Spec (CommRingCat.of S) ⟶
      (graphAmbient ρ a b ⨯ ρ.latticeAmbient a k).left)
    (hx : x ≫ (prod.fst : graphAmbient ρ a b ⨯ ρ.latticeAmbient a k ⟶ _).left = D.point C hC)
    (j : Fin ρ.count) (V : Matrix m (ρ.Slots j a) S)
    (hV : IsPointOf ((x ≫ (prod.snd : graphAmbient ρ a b ⨯ ρ.latticeAmbient a k ⟶ _).left) ≫
      ρ.ambientFactor a k j) (LinearMap.ker V.mulVecLin)) :
    IsPointOf ((x ≫ (graphAct ρ a b).left) ≫ ρ.ambientFactor b k j)
      (LinearMap.ker (Matrix.fromRows (V * (C j * (D.image j).map (algebraMap R S)))
        ((D.upper j).map (algebraMap R S))).mulVecLin) := by
  have key := isPointOf_graphAct_factor ρ x j (hx ▸ D.isPointOf_point C hC j) hV
  rwa [blocks, relationImage_ker_fromBlocks] at key

variable [Algebra k R] [IsScalarTower k R S]
  (hneg : ∀ j p q, a ≤ (p : ρ.Slots j a).down.2.1 → ¬ a ≤ (q : ρ.Slots j a).down.2.1 →
    C j p q = 0)
  (hpos : ∀ j, IsUnit ((C j).submatrix (Subtype.val : NonnegSlot ρ a j → _) Subtype.val).det)
  (u : Spec (CommRingCat.of R) ⟶ (ρ.latticeAmbient b k).left)
  (huhom : u ≫ (ρ.latticeAmbient b k).hom = Spec.map (CommRingCat.ofHom (algebraMap k R)))
  (hu : ∀ j, IsPointOf (u ≫ ρ.ambientFactor b k j) (LinearMap.ker (Matrix.fromRows
    ((D.image j).submatrix (Subtype.val : NonnegSlot ρ a j → _) id) (D.upper j)).mulVecLin))

omit [Algebra k R] [IsScalarTower k R S] in
/-- The rows of non-negative slots and of the image of zero have a right inverse. -/
theorem exists_rightInverse_nonneg (j : Fin ρ.count) :
    ∃ T : Matrix (ρ.Slots j b) (NonnegSlot ρ a j ⊕ Fin (D.rank j)) R,
      Matrix.fromRows ((D.image j).submatrix (Subtype.val : NonnegSlot ρ a j → _) id)
        (D.upper j) * T = 1 := by
  let σ : NonnegSlot ρ a j ⊕ Fin (D.rank j) → ρ.Slots j a ⊕ Fin (D.rank j) :=
    Sum.map Subtype.val id
  have hσ : Function.Injective σ :=
    Sum.map_injective.2 ⟨Subtype.val_injective, Function.injective_id⟩
  let M := (Matrix.fromRows (D.image j) (D.upper j)).submatrix id (D.columns j)
  refine ⟨(1 : Matrix (ρ.Slots j b) (ρ.Slots j b) R).submatrix id (D.columns j) *
    M⁻¹.submatrix id σ, ?_⟩
  have e : Matrix.fromRows ((D.image j).submatrix (Subtype.val : NonnegSlot ρ a j → _) id)
      (D.upper j) * (1 : Matrix (ρ.Slots j b) (ρ.Slots j b) R).submatrix id (D.columns j) =
        M.submatrix σ id := by
    ext (x | x) y <;> simp [M, σ, Matrix.mul_apply, Matrix.one_apply]
  rw [← Matrix.mul_assoc, e, ← Matrix.submatrix_mul _ _ σ id σ Function.bijective_id,
    Matrix.mul_nonsing_inv _ (D.isUnit_columns j), Matrix.submatrix_one _ hσ]

include hneg hpos huhom hu in
/-- **The lattice of a slice is the point of the data.** -/
theorem point_graphLattice :
    D.point C hC ≫ (graphLattice ρ a b).left =
      Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ u := by
  refine ρ.ambient_hom_ext b ?_ fun j => ?_
  · rw [Category.assoc, Over.w, point_hom, Category.assoc, huhom, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  obtain ⟨T, hT⟩ := D.exists_rightInverse_nonneg j
  have hright := (hu j).map S
  rw [extendSubmodule_ker_fintype hT] at hright
  let x := D.point C hC ≫ (prod.lift (𝟙 _) (originMap ρ _ a) :
    graphAmbient ρ a b ⟶ graphAmbient ρ a b ⨯ ρ.latticeAmbient a k).left
  have hfst : x ≫ (prod.fst : graphAmbient ρ a b ⨯ ρ.latticeAmbient a k ⟶ _).left =
      D.point C hC := by
    rw [Category.assoc, ← Over.comp_left, prod.lift_fst]
    exact Category.comp_id _
  have hsnd : IsPointOf ((x ≫ (prod.snd : graphAmbient ρ a b ⨯ ρ.latticeAmbient a k ⟶ _).left) ≫
      ρ.ambientFactor a k j) (LinearMap.ker (originRows ρ a j S).mulVecLin) := by
    rw [Category.assoc (D.point C hC), ← Over.comp_left, prod.lift_snd]
    exact isPointOf_originMap ρ (D.point C hC) (D.point_hom C hC) a j
  have hleft := D.isPointOf_graphAct C hC x hfst j (originRows ρ a j S) hsnd
  have hfac : originRows ρ a j S * C j =
      (C j).submatrix (Subtype.val : NonnegSlot ρ a j → _) Subtype.val * originRows ρ a j S := by
    ext p q
    by_cases hq : a ≤ q.down.2.1
    · rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (⟨q, hq⟩ : NonnegSlot ρ a j)]
      · simp [originRows, Matrix.one_apply]
      · intro r _ hr
        simp [originRows, show r.1 ≠ q from fun h => hr (Subtype.ext h)]
      · simp
    · rw [Matrix.mul_apply, Matrix.mul_apply,
        Finset.sum_eq_zero fun r _ => ?_, Finset.sum_eq_zero fun r _ => ?_]
      · simp [originRows, show r.1 ≠ q from fun h => hq (h ▸ r.2)]
      · by_cases hr : r = p.1
        · subst hr
          rw [hneg j p.1 q p.2 hq, mul_zero]
        · simp [originRows, Ne.symm hr]
  have hker : LinearMap.ker (Matrix.fromRows (originRows ρ a j S *
        (C j * (D.image j).map (algebraMap R S))) ((D.upper j).map (algebraMap R S))).mulVecLin =
      LinearMap.ker ((Matrix.fromRows ((D.image j).submatrix
        (Subtype.val : NonnegSlot ρ a j → _) id) (D.upper j)).map (algebraMap R S)).mulVecLin := by
    rw [← Matrix.mul_assoc, hfac, Matrix.mul_assoc, Matrix.fromRows_map]
    have hE : originRows ρ a j S * (D.image j).map (algebraMap R S) =
        ((D.image j).submatrix (Subtype.val : NonnegSlot ρ a j → _) id).map (algebraMap R S) := by
      ext p q
      simp [originRows, Matrix.mul_apply, Matrix.one_apply]
    rw [hE]
    set Q := ((D.image j).submatrix (Subtype.val : NonnegSlot ρ a j → _) id).map (algebraMap R S)
    have hinj : Function.Injective
        ((C j).submatrix (Subtype.val : NonnegSlot ρ a j → _) Subtype.val).mulVec :=
      Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 (hpos j))
    ext η
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.fromRows_mulVec,
      ← Sum.elim_zero_zero, Sum.elim_eq_iff, ← Matrix.mulVec_mulVec]
    refine and_congr_left fun _ => ⟨fun h => hinj (by rw [h, Matrix.mulVec_zero]), fun h => ?_⟩
    rw [h, Matrix.mulVec_zero]
  rw [hker] at hleft
  refine Eq.trans ?_ ((hleft.unique hright).trans (Category.assoc _ _ _).symm)
  exact congrArg (· ≫ ρ.ambientFactor b k j) (Category.assoc _ _ _).symm

omit [Algebra k R] [IsScalarTower k R S] in
/-- **The action of a slice**: the rows of `M` go to those of `M * C * X` and of `Y`. -/
theorem graphAct_point {d : ρ.AmbientDim a} (M : ∀ j, Matrix (Fin (d j)) (ρ.Slots j a) S)
    (J : ∀ j, Fin (d j) → ρ.Slots j a) (h : ∀ j, IsUnit ((M j).submatrix id (J j)).det)
    (x : Spec (CommRingCat.of S) ⟶ (graphAmbient ρ a b ⨯ ρ.latticeAmbient a k).left)
    (hx : x ≫ (prod.fst : graphAmbient ρ a b ⨯ ρ.latticeAmbient a k ⟶ _).left = D.point C hC)
    (hV : x ≫ (prod.snd : graphAmbient ρ a b ⨯ ρ.latticeAmbient a k ⟶ _).left =
      ρ.ambientPoint a M J h)
    (J' : ∀ j, Fin ((d j).1 + D.rank j) → ρ.Slots j b)
    (h' : ∀ j, IsUnit ((Grassmannian.blockMatrix (M j * C j) (D.rank j) *
      (Matrix.fromRows (D.image j) (D.upper j)).map (algebraMap R S)).submatrix id (J' j)).det) :
    x ≫ (graphAct ρ a b).left =
      ρ.ambientPoint b (d := fun j => ⟨(d j).1 + D.rank j, graft_dim_lt (D.rank_le j) (d j)⟩)
        (fun j => Grassmannian.blockMatrix (M j * C j) (D.rank j) *
          (Matrix.fromRows (D.image j) (D.upper j)).map (algebraMap R S)) J' h' := by
  refine ρ.ambient_hom_ext b ?_ fun j => ?_
  · rw [Category.assoc, Over.w (graphAct ρ a b), MatrixRealisation.ambientPoint_hom,
      ← Over.w (prod.snd : graphAmbient ρ a b ⨯ ρ.latticeAmbient a k ⟶ _), ← Category.assoc, hV,
      MatrixRealisation.ambientPoint_hom]
  have hV' : IsPointOf ((x ≫ (prod.snd : graphAmbient ρ a b ⨯ ρ.latticeAmbient a k ⟶ _).left) ≫
      ρ.ambientFactor a k j) (LinearMap.ker (M j).mulVecLin) := by
    rw [hV, MatrixRealisation.ambientPoint_factor]
    exact isPointOf_chartPoint (d j) (M j) _ _
  have hleft := D.isPointOf_graphAct C hC x hx j (M j) hV'
  rw [MatrixRealisation.ambientPoint_factor]
  refine hleft.unique ?_
  have e := ker_blockMatrix_mul (M j * C j) ((D.image j).map (algebraMap R S))
    ((D.upper j).map (algebraMap R S))
  rw [← Matrix.fromRows_map, Matrix.mul_assoc] at e
  rw [← e]
  exact isPointOf_chartPoint ⟨(d j).1 + D.rank j, graft_dim_lt (D.rank_le j) (d j)⟩ _ _ _

end SliceData

end LanglandsSatake

end
