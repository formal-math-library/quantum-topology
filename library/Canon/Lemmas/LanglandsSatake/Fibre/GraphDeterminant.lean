import Canon.Lemmas.LanglandsSatake.Fibre.FramePairing
import Canon.Lemmas.LanglandsSatake.Fibre.MinorFrames
import Canon.Lemmas.LanglandsSatake.Fibre.SplitDeterminant
import Canon.Lemmas.LanglandsSatake.Graph.LocalProductValues
import Canon.Lemmas.LanglandsSatake.GraphComposition.Laws

/-!
# The determinant class of the action of graphs

Near a point a family of graphs from the windows of level `a` to those of level `b` is spanned by
the rows of a matrix `[1 X; 0 Y]`, and the image of the lattice spanned by the rows of `M` by those
of `[M X; Y]`.  Another such matrix changes the latter by a triangular matrix whose determinant is
that of the change of `M` times a factor that depends on the graphs only.  So for graphs `g` and
lattices `v` the class of the determinant line of `g ∘ v` is that of `v` plus that of `g ∘ Λ₀`.

## Main definitions

* `LanglandsSatake.IsGraphMatrixOn`: a family of graphs is given by a graph matrix on an open.

## Main results

* `LanglandsSatake.exists_graphMatrix_near`: such matrices exist near every point.
* `LanglandsSatake.GraphMatrix.exists_image_eq_mul`: the change of the image matrices.
* `LanglandsSatake.chernClass_pulledDeterminantLine_graphAct`,
  `LanglandsSatake.chernClass_pulledDeterminantLine_graphAct_prod`: the classes add.
-/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace ClassicalLanglands
  DerivedGeometry LanglandsStatement Grassmannian
open scoped Matrix

namespace LanglandsSatake

section Change

variable {A : Type u} [CommRing A] {ι κ : Type u} [Fintype ι] [Fintype κ] [DecidableEq ι]
  {n : Type v} [Fintype n] [DecidableEq n] {r : Type w} [Fintype r] [DecidableEq r]

/-- **Two graph matrices of one graph** have images that differ by a triangular matrix, whose last
block does not depend on the subspace. -/
theorem GraphMatrix.exists_image_eq_mul (G G' : GraphMatrix A ι κ n r)
    (h : LinearMap.ker G.matrix.mulVecLin = LinearMap.ker G'.matrix.mulVecLin) :
    ∃ (Z : Matrix ι r A) (gY : Matrix r r A), ∀ {d : ℕ} (g : Matrix (Fin d) (Fin d) A)
      (L : Matrix (Fin d) ι A),
        G'.image (g * L) = Matrix.fromBlocks g (g * L * Z) 0 gY * G.image L := by
  classical
  let R : Matrix (ι ⊕ κ) n A := Matrix.fromRows 0 G.rightInv
  let t : Matrix n n A := G'.matrix * R
  have hR : G.matrix * R = 1 := G.matrix_mul_eq_one
  have hM : G'.matrix = t * G.matrix := by
    refine Matrix.toLin'.injective (LinearMap.ext fun x => ?_)
    have hx : x - R *ᵥ (G.matrix *ᵥ x) ∈ LinearMap.ker G.matrix.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hR,
        Matrix.one_mulVec, sub_self]
    rw [h, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, sub_eq_zero,
      Matrix.mulVec_mulVec] at hx
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
    exact hx
  have hsrc : G'.source = t * G.source := by
    ext i x
    simpa [GraphMatrix.matrix, Matrix.mul_apply] using congrFun (congrFun hM i) (Sum.inl x)
  have htgt : G'.target = t * G.target := by
    ext i x
    simpa [GraphMatrix.matrix, Matrix.mul_apply] using congrFun (congrFun hM i) (Sum.inr x)
  have hsplit : G.target = G.source * (G.leftInv * G.target) +
      G.complement * (G.rest * G.target) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.add_mul, G.add_eq_one, Matrix.one_mul]
  refine ⟨G'.leftInv * t * G.complement, G'.rest * t * G.complement, fun {d} g L => ?_⟩
  have e₁ : G'.leftInv * G'.target = G.leftInv * G.target +
      G'.leftInv * t * G.complement * (G.rest * G.target) := by
    conv_lhs => rw [htgt, hsplit, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc t,
      ← hsrc, ← Matrix.mul_assoc G'.leftInv, G'.leftInv_mul_source, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  have e₂ : G'.rest * G'.target = G'.rest * t * G.complement * (G.rest * G.target) := by
    conv_lhs => rw [htgt, hsplit, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc t,
      ← hsrc, ← Matrix.mul_assoc G'.rest, G'.rest_mul_source, Matrix.zero_mul, zero_add]
    simp only [Matrix.mul_assoc]
  rw [GraphMatrix.image, GraphMatrix.image, Matrix.fromBlocks_mul_fromRows, e₁, e₂,
    Matrix.zero_mul, zero_add]
  simp only [Matrix.mul_add, Matrix.mul_assoc]

/-- The image of a subspace with the rows numbered. -/
def numberedImage {m b : ℕ} (G : GraphMatrix A ι κ n (Fin b)) (L : Matrix (Fin m) ι A) :
    Matrix (Fin (m + b)) κ A :=
  (G.image L).submatrix finSumFinEquiv.symm id

variable {m b : ℕ}

/-- The numbered image has the kernel of the image. -/
theorem ker_numberedImage (G : GraphMatrix A ι κ n (Fin b)) (L : Matrix (Fin m) ι A) :
    LinearMap.ker (numberedImage G L).mulVecLin = LinearMap.ker (G.image L).mulVecLin :=
  ker_mulVecLin_submatrix_equiv _ _

/-- The numbered image commutes with base change. -/
theorem map_numberedImage (G : GraphMatrix A ι κ n (Fin b)) (L : Matrix (Fin m) ι A)
    {B : Type u} [CommRing B] (φ : A →+* B) :
    (numberedImage G L).map φ = numberedImage (G.map φ) (L.map φ) := by
  rw [numberedImage, numberedImage, GraphMatrix.map_image, Matrix.submatrix_map]

/-- The numbered image has a right inverse when `L` has one. -/
theorem exists_numberedImage_mul_eq_one (G : GraphMatrix A ι κ n (Fin b))
    {L : Matrix (Fin m) ι A} {L' : Matrix ι (Fin m) A} (hL : L * L' = 1) :
    ∃ T : Matrix κ (Fin (m + b)) A, numberedImage G L * T = 1 := by
  obtain ⟨T, hT⟩ := G.exists_image_mul_eq_one hL
  refine ⟨T.submatrix id finSumFinEquiv.symm, ?_⟩
  rw [numberedImage, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, hT,
    Matrix.submatrix_one_equiv]

end Change

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {j : Fin ρ.count} {a b : ℕ} {X : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra MatrixRealisation.isOpenImmersion_factorInjection

/-- A family of graphs is on `U` given in the factor `j` by the graph matrix `G`. -/
def IsGraphMatrixOn (g : X ⟶ graphAmbient ρ a b) {U : X.left.Opens} (hU : IsAffineOpen U)
    {n : ℕ} (G : GraphMatrix Γ(X.left, U) (ρ.Slots j a) (ρ.Slots j b) (Fin n)
      (Fin (n - Fintype.card (ρ.Slots j a)))) : Prop :=
  IsPointOf (A := Γ(X.left, U))
    (hU.fromSpec ≫ (g ≫ graphProj ρ a b j ≫
      graphFactorι k (ρ.Slots j a) (ρ.Slots j b)).left)
    (LinearMap.ker G.matrix.mulVecLin)

/-- A point of a factor on an affine open gives one on a basic open, through any localisation. -/
theorem isPointOf_basicOpen {κ : Type u} [Fintype κ] {f : X ⟶ latticeFactor k κ}
    {U : X.left.Opens} (hU : IsAffineOpen U) (s : Γ(X.left, U))
    {N : Submodule (Localization.Away s) (κ → Localization.Away s)}
    (h : IsPointOf (Spec.map (CommRingCat.ofHom
      (algebraMap Γ(X.left, U) (Localization.Away s))) ≫ hU.fromSpec ≫ f.left) N) :
    ∃ φ : Localization.Away s →ₐ[k] Γ(X.left, X.left.basicOpen s),
      φ.toRingHom.comp (algebraMap Γ(X.left, U) (Localization.Away s)) =
          restrictFun (X.left.basicOpen_le s) ∧
        ∃ N' : Submodule Γ(X.left, X.left.basicOpen s) (κ → Γ(X.left, X.left.basicOpen s)),
          IsPointOf ((hU.basicOpen s).fromSpec ≫ f.left) N' ∧
          ∀ {n : Type} [Fintype n] [DecidableEq n] (P : Matrix n κ (Localization.Away s))
            (T : Matrix κ n (Localization.Away s)), P * T = 1 →
              N = LinearMap.ker P.mulVecLin → N' = LinearMap.ker (P.map φ).mulVecLin := by
  let r : Γ(X.left, U) →ₐ[k] Γ(X.left, X.left.basicOpen s) :=
    restrictSections X (X.left.basicOpen_le s)
  have hs : IsUnit (r.toRingHom s) := RingedSpace.isUnit_res_basicOpen _ s
  let φ : Localization.Away s →ₐ[k] Γ(X.left, X.left.basicOpen s) :=
    { IsLocalization.Away.lift s (g := r.toRingHom) hs with
      commutes' := fun c => by
        show IsLocalization.Away.lift s hs (algebraMap k (Localization.Away s) c) = _
        rw [IsScalarTower.algebraMap_apply k Γ(X.left, U) (Localization.Away s),
          IsLocalization.Away.lift_eq]
        exact r.commutes c }
  have hφ : φ.toRingHom.comp (algebraMap Γ(X.left, U) (Localization.Away s)) = r.toRingHom :=
    RingHom.ext fun x => IsLocalization.Away.lift_eq s hs x
  refine ⟨φ, hφ, ?_⟩
  let _ : Algebra (Localization.Away s) Γ(X.left, X.left.basicOpen s) := φ.toRingHom.toAlgebra
  have : IsScalarTower k (Localization.Away s) Γ(X.left, X.left.basicOpen s) :=
    IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  refine ⟨extendSubmodule Γ(X.left, X.left.basicOpen s) N, ?_, fun P T hT hN => ?_⟩
  · have h' := h.map Γ(X.left, X.left.basicOpen s)
    rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
      show (algebraMap (Localization.Away s) Γ(X.left, X.left.basicOpen s)).comp
        (algebraMap Γ(X.left, U) (Localization.Away s)) = r.toRingHom from hφ] at h'
    rw [← hU.map_fromSpec (hU.basicOpen s) (homOfLE (X.left.basicOpen_le s)).op, Category.assoc]
    exact h'
  · rw [hN, extendSubmodule_ker_fintype hT]
    rfl

/-- **Near every point a family of graphs is given by a graph matrix.** -/
theorem exists_graphMatrix_near (g : X ⟶ graphAmbient ρ a b) (j : Fin ρ.count)
    {W : X.left.Opens} {x : X.left} (hx : x ∈ W) :
    ∃ (U : X.left.Opens) (hU : IsAffineOpen U) (_ : x ∈ U) (_ : U ≤ W) (n : ℕ)
      (G : GraphMatrix Γ(X.left, U) (ρ.Slots j a) (ρ.Slots j b) (Fin n)
        (Fin (n - Fintype.card (ρ.Slots j a)))), IsGraphMatrixOn g hU G := by
  classical
  let f : X ⟶ graphFactor k (ρ.Slots j a) (ρ.Slots j b) := g ≫ graphProj ρ a b j
  obtain ⟨U, hU, hxU, hUW⟩ := Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens (x := x) hx
  obtain ⟨y, hy⟩ : x ∈ Set.range hU.fromSpec := hU.range_fromSpec.ge hxU
  obtain ⟨s, hs, d, M, J, hJ, -, hM⟩ := exists_away_isPointOf (k := k)
    (hU.fromSpec ≫ (f ≫ graphFactorι k _ _).left)
    ((Category.assoc _ _ _).trans ((congrArg (hU.fromSpec ≫ ·)
      (Over.w (f ≫ graphFactorι k _ _))).trans (fromSpec_comp_hom X hU))) y
  obtain ⟨φ, -, N, hN, -⟩ := isPointOf_basicOpen hU s hM
  have hxV : x ∈ X.left.basicOpen s := by
    rw [← hy, ← Scheme.Hom.mem_preimage, hU.fromSpec_preimage_basicOpen]
    exact hs
  have hV := hU.basicOpen s
  obtain ⟨q, hq⟩ : x ∈ Set.range hV.fromSpec := hV.range_fromSpec.ge hxV
  obtain ⟨w, hw⟩ := exists_isPointOf_ker (k := k)
    (show (1 : Matrix (ρ.Slots j a) (ρ.Slots j a) Γ(X.left, X.left.basicOpen s)) * 1 = 1 from
      Matrix.one_mul 1)
  have hN' : IsPointOf ((hV.fromSpec ≫ f.left) ≫
      (graphFactorι k (ρ.Slots j a) (ρ.Slots j b)).left) N := by
    rwa [Category.assoc, ← Over.comp_left]
  obtain ⟨n, e, hloc⟩ := exists_away_matrices hN' hw
  obtain ⟨t, ht, G, -, -, -, hG, -⟩ := hloc q
  obtain ⟨φ', -, N', hN'', hker⟩ := isPointOf_basicOpen (f := f ≫ graphFactorι k _ _) hV t
    (hN.map (Localization.Away t))
  refine ⟨X.left.basicOpen t, hV.basicOpen t, ?_, (X.left.basicOpen_le t).trans
    ((X.left.basicOpen_le s).trans hUW), n, G.map φ'.toRingHom, ?_⟩
  · rw [← hq, ← Scheme.Hom.mem_preimage, hV.fromSpec_preimage_basicOpen]
    exact ht
  · rw [IsGraphMatrixOn, GraphMatrix.map_matrix]
    have hk := hker G.matrix _ G.matrix_mul_eq_one hG
    subst hk
    rw [← Category.assoc g]
    exact hN''

/-- Graph matrices restrict to smaller affine opens. -/
theorem IsGraphMatrixOn.map {g : X ⟶ graphAmbient ρ a b} {U : X.left.Opens} {hU : IsAffineOpen U}
    {n : ℕ} {G : GraphMatrix Γ(X.left, U) (ρ.Slots j a) (ρ.Slots j b) (Fin n)
      (Fin (n - Fintype.card (ρ.Slots j a)))} (hG : IsGraphMatrixOn g hU G) {T : X.left.Opens}
    (hT : IsAffineOpen T) (h : T ≤ U) : IsGraphMatrixOn g hT (G.map (restrictFun h)) := by
  let _ : Algebra Γ(X.left, U) Γ(X.left, T) := (restrictFun h).toAlgebra
  have : IsScalarTower k Γ(X.left, U) Γ(X.left, T) :=
    IsScalarTower.of_algebraMap_eq fun c => ((restrictSections X h).commutes c).symm
  have h' := IsPointOf.map hG Γ(X.left, T)
  rw [extendSubmodule_ker_fintype G.matrix_mul_eq_one] at h'
  rw [IsGraphMatrixOn, GraphMatrix.map_matrix]
  rw [← hU.map_fromSpec hT (homOfLE h).op, Category.assoc]
  exact h'

/-- The image of a lattice of level `a` under graphs to those of level `b`, with a unit minor. -/
theorem isMatrixOn_numberedImage {g : X ⟶ graphAmbient ρ a b} {v : X ⟶ ρ.latticeAmbient a k}
    {U : X.left.Opens} {hU : IsAffineOpen U} {n m : ℕ}
    {G : GraphMatrix Γ(X.left, U) (ρ.Slots j a) (ρ.Slots j b) (Fin n)
      (Fin (n - Fintype.card (ρ.Slots j a)))} (hG : IsGraphMatrixOn g hU G)
    {M : Matrix (Fin m) (ρ.Slots j a) Γ(X.left, U)}
    (hv : IsPointOf (A := Γ(X.left, U)) (hU.fromSpec ≫ v.left ≫ ρ.factorProjection j a)
      (LinearMap.ker M.mulVecLin))
    {J : Fin (m + (n - Fintype.card (ρ.Slots j a))) → ρ.Slots j b}
    (hJ : IsUnit ((numberedImage G M).submatrix id J).det) [Nontrivial Γ(X.left, U)] :
    ∃ h : m + (n - Fintype.card (ρ.Slots j a)) < Fintype.card (ρ.Slots j b) + 1,
      IsMatrixOn (prod.lift g v ≫ graphAct ρ a b) hU ⟨_, h⟩ (numberedImage G M) := by
  have hlt : m + (n - Fintype.card (ρ.Slots j a)) < Fintype.card (ρ.Slots j b) + 1 := by
    refine Nat.lt_succ_of_le ?_
    by_contra hcon
    obtain ⟨i, i', hii, hne⟩ := Function.not_injective_iff.1 fun hinj : Function.Injective J => by
      have := Fintype.card_le_of_injective J hinj
      rw [Fintype.card_fin] at this
      exact hcon this
    rw [Matrix.det_zero_of_column_eq hne fun l => by simp [hii]] at hJ
    exact not_isUnit_zero hJ
  refine ⟨hlt, isMatrixOn_of_isPointOf hJ ?_⟩
  rw [ker_numberedImage, ← GraphMatrix.relationImage_ker]
  have hv' : IsPointOf (A := Γ(X.left, U)) (hU.fromSpec ≫ (v ≫ latticeProj ρ a j).left)
      (LinearMap.ker M.mulVecLin) := hv
  have hN : IsPointOf (A := Γ(X.left, U)) (hU.fromSpec ≫ ((g ≫ graphProj ρ a b j) ≫
      graphFactorι k (ρ.Slots j a) (ρ.Slots j b)).left) (LinearMap.ker G.matrix.mulVecLin) := by
    rw [Category.assoc]
    exact hG
  have h := isPointOf_lift_imageHom hN hv'
  rw [← prod.lift_map_assoc, ← graphAct_proj] at h
  exact h

variable (ρ) in
/-- The rows of the trivial lattice, numbered. -/
def numberedOrigin (a : ℕ) (j : Fin ρ.count) (A : Type u) [CommRing A] :
    Matrix (Fin (Fintype.card (NonnegSlot ρ a j))) (ρ.Slots j a) A :=
  (originRows ρ a j A).submatrix (Fintype.equivFin _).symm id

/-- The trivial lattice is the point of its rows. -/
theorem isPointOf_originMap_numbered {U : X.left.Opens} (hU : IsAffineOpen U) :
    IsPointOf (A := Γ(X.left, U))
      (hU.fromSpec ≫ (originMap ρ X a).left ≫ ρ.factorProjection j a)
      (LinearMap.ker (numberedOrigin ρ a j Γ(X.left, U)).mulVecLin) := by
  rw [numberedOrigin, ker_mulVecLin_submatrix_equiv, ← Category.assoc]
  exact isPointOf_originMap ρ hU.fromSpec (fromSpec_comp_hom X hU) a j

variable [CharZero k]

/-- **The classes of the action add:** the class of `g ∘ v` is that of `v` plus that of
`g ∘ Λ₀`. -/
theorem chernClass_pulledDeterminantLine_graphAct (j : Fin ρ.count)
    (g : X ⟶ graphAmbient ρ a b) (v : X ⟶ ρ.latticeAmbient a k) :
    chernClass X (pulledDeterminantLine j (prod.lift g v ≫ graphAct ρ a b))
        (hasFrames_pulledDeterminantLine j _) =
      chernClass X (pulledDeterminantLine j v) (hasFrames_pulledDeterminantLine j v) +
        chernClass X (pulledDeterminantLine j (prod.lift g (originMap ρ X a) ≫ graphAct ρ a b))
          (hasFrames_pulledDeterminantLine j _) := by
  classical
  let e₀ := Fintype.card (NonnegSlot ρ a j)
  have near : ∀ x : X.left, ∃ (U : X.left.Opens) (hU : IsAffineOpen U) (_ : x ∈ U) (n : ℕ)
      (G : GraphMatrix Γ(X.left, U) (ρ.Slots j a) (ρ.Slots j b) (Fin n)
        (Fin (n - Fintype.card (ρ.Slots j a))))
      (d : Fin (Fintype.card (ρ.Slots j a) + 1))
      (M : Matrix (Fin d) (ρ.Slots j a) Γ(X.left, U))
      (h : (d : ℕ) + (n - Fintype.card (ρ.Slots j a)) < Fintype.card (ρ.Slots j b) + 1)
      (h₀ : e₀ + (n - Fintype.card (ρ.Slots j a)) < Fintype.card (ρ.Slots j b) + 1),
      IsGraphMatrixOn g hU G ∧ IsMatrixOn v hU d M ∧
        IsMatrixOn (prod.lift g v ≫ graphAct ρ a b) hU ⟨_, h⟩ (numberedImage G M) ∧
        IsMatrixOn (prod.lift g (originMap ρ X a) ≫ graphAct ρ a b) hU ⟨_, h₀⟩
          (numberedImage G (numberedOrigin ρ a j Γ(X.left, U))) := by
    intro x
    obtain ⟨U, hU, hxU, -, d, M, hM⟩ := exists_chartPoint_near j v (W := ⊤) (x := x) trivial
    obtain ⟨U', hU', hxU', hle, n, G, hG⟩ := exists_graphMatrix_near g j hxU
    have hM' := hM.map hU' hle
    obtain ⟨J₁, hJ₁, -⟩ := id hM'
    obtain ⟨S, hS⟩ := Grassmannian.exists_rightInverse hJ₁
    obtain ⟨T, hT⟩ := exists_numberedImage_mul_eq_one G hS
    obtain ⟨T₀, hT₀⟩ := exists_numberedImage_mul_eq_one G
      (L := numberedOrigin ρ a j Γ(X.left, U'))
      (L' := (originRows ρ a j Γ(X.left, U'))ᵀ.submatrix id (Fintype.equivFin _).symm) (by
        rw [numberedOrigin, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
          originRows_mul_transpose, Matrix.submatrix_one_equiv])
    obtain ⟨y, hy⟩ : x ∈ Set.range hU'.fromSpec := hU'.range_fromSpec.ge hxU'
    obtain ⟨J, hJ⟩ := Grassmannian.exists_minor_notMem hT y.asIdeal y.isPrime.ne_top
    obtain ⟨J₀, hJ₀⟩ := Grassmannian.exists_minor_notMem hT₀ y.asIdeal y.isPrime.ne_top
    let m := ((numberedImage G (M.map (restrictFun hle))).submatrix id J).det *
      ((numberedImage G (numberedOrigin ρ a j Γ(X.left, U'))).submatrix id J₀).det
    have hTU : X.left.basicOpen m ≤ U' := X.left.basicOpen_le m
    have hV : IsAffineOpen (X.left.basicOpen m) := hU'.basicOpen m
    have hxV : x ∈ X.left.basicOpen m := by
      rw [← hy, ← Scheme.Hom.mem_preimage, hU'.fromSpec_preimage_basicOpen]
      exact fun h => (y.isPrime.mem_or_mem h).elim hJ hJ₀
    have : Nontrivial Γ(X.left, X.left.basicOpen m) := by
      obtain ⟨z, -⟩ : x ∈ Set.range hV.fromSpec := hV.range_fromSpec.ge hxV
      exact z.nontrivial
    have hM'' := hM'.map hV hTU
    have hG' := hG.map hV hTU
    have hmap : numberedOrigin ρ a j Γ(X.left, X.left.basicOpen m) =
        (numberedOrigin ρ a j Γ(X.left, U')).map (restrictFun hTU) := by
      rw [numberedOrigin, numberedOrigin, ← Matrix.submatrix_map, map_originRows]
    have hu : IsUnit (restrictFun hTU m) := RingedSpace.isUnit_res_basicOpen _ m
    rw [map_mul] at hu
    obtain ⟨h, h₃⟩ := isMatrixOn_numberedImage hG' hM''.isPointOf (J := J) (by
      rw [← map_numberedImage, Matrix.submatrix_map, ← RingHom.mapMatrix_apply,
        ← RingHom.map_det]
      exact isUnit_of_mul_isUnit_left hu)
    obtain ⟨h₀, h₄⟩ := isMatrixOn_numberedImage hG'
      (isPointOf_originMap_numbered (ρ := ρ) (a := a) (j := j) hV) (J := J₀) (by
      rw [hmap, ← map_numberedImage, Matrix.submatrix_map, ← RingHom.mapMatrix_apply,
        ← RingHom.map_det]
      exact isUnit_of_mul_isUnit_right hu)
    exact ⟨_, hV, hxV, _, _, _, _, h, h₀, hG', hM'', h₃, h₄⟩
  choose U hU hxU n G d M hlt hlt₀ hG h₁ h₃ h₄ using near
  choose e he hec using fun x => exists_frame_chartPoint (h₁ x)
  choose e' he' he'c using fun x => exists_frame_chartPoint (h₄ x)
  choose e'' he'' he''c using fun x => exists_frame_chartPoint (h₃ x)
  refine chernClass_eq_add_of_frames (U := U)
    (eq_top_iff.2 fun x _ => Opens.mem_iSup.2 ⟨x, hxU x⟩)
    (e := fun x => show Γ(pulledDeterminantLine j v, U x) from e x)
    (e' := fun x => show Γ(pulledDeterminantLine j _, U x) from e' x)
    (e'' := fun x => show Γ(pulledDeterminantLine j _, U x) from e'' x) he he' ?_ he'' _ _ _
  intro x x' T hT hT' hTaff u w hu hw
  obtain hsub | hnt := subsingleton_or_nontrivial Γ(X.left, T)
  · have : Subsingleton Γ(pulledDeterminantLine j (prod.lift g v ≫ graphAct ρ a b), T) :=
      Module.subsingleton Γ(X.left, T) _
    exact Subsingleton.elim _ _
  have key : ∀ {n' : ℕ} (G' : GraphMatrix Γ(X.left, U x') (ρ.Slots j a) (ρ.Slots j b) (Fin n')
      (Fin (n' - Fintype.card (ρ.Slots j a)))), IsGraphMatrixOn g (hU x') G' →
    ∀ {d' : Fin (Fintype.card (ρ.Slots j a) + 1)}
      (M' : Matrix (Fin d') (ρ.Slots j a) Γ(X.left, U x')), IsMatrixOn v (hU x') d' M' →
    ∀ (h' : (d' : ℕ) + (n' - Fintype.card (ρ.Slots j a)) < Fintype.card (ρ.Slots j b) + 1)
      (h₀' : e₀ + (n' - Fintype.card (ρ.Slots j a)) < Fintype.card (ρ.Slots j b) + 1)
      (c : cocycleSections (fun q => v.left ⁻¹ᵁ ρ.ambientChart j a q)
        (preimageCocycle v.left (ρ.determinantCocycle j a)) (U x'))
      (c' : cocycleSections (fun q => (prod.lift g (originMap ρ X a) ≫ graphAct ρ a b).left ⁻¹ᵁ
        ρ.ambientChart j b q) (preimageCocycle (prod.lift g (originMap ρ X a) ≫
          graphAct ρ a b).left (ρ.determinantCocycle j b)) (U x'))
      (c'' : cocycleSections (fun q => (prod.lift g v ≫ graphAct ρ a b).left ⁻¹ᵁ
        ρ.ambientChart j b q) (preimageCocycle (prod.lift g v ≫
          graphAct ρ a b).left (ρ.determinantCocycle j b)) (U x')),
      (∀ J, c.1 ⟨⟨d'⟩, J⟩ = restrictFun inf_le_left (M'.submatrix id J).det) →
      (∀ J, c'.1 ⟨⟨⟨_, h₀'⟩⟩, J⟩ = restrictFun inf_le_left
        ((numberedImage G' (numberedOrigin ρ a j Γ(X.left, U x'))).submatrix id J).det) →
      (∀ J, c''.1 ⟨⟨⟨_, h'⟩⟩, J⟩ = restrictFun inf_le_left
        ((numberedImage G' M').submatrix id J).det) →
      (pulledDeterminantLine j v).presheaf.map (homOfLE hT').op
          (show Γ(pulledDeterminantLine j v, U x') from c) =
        u • (pulledDeterminantLine j v).presheaf.map (homOfLE hT).op
          (show Γ(pulledDeterminantLine j v, U x) from e x) →
      (pulledDeterminantLine j (prod.lift g (originMap ρ X a) ≫ graphAct ρ a b)).presheaf.map
          (homOfLE hT').op (show Γ(pulledDeterminantLine j _, U x') from c') =
        w • (pulledDeterminantLine j (prod.lift g (originMap ρ X a) ≫
          graphAct ρ a b)).presheaf.map (homOfLE hT).op
            (show Γ(pulledDeterminantLine j _, U x) from e' x) →
      (pulledDeterminantLine j (prod.lift g v ≫ graphAct ρ a b)).presheaf.map (homOfLE hT').op
          (show Γ(pulledDeterminantLine j _, U x') from c'') =
        (u * w) • (pulledDeterminantLine j (prod.lift g v ≫ graphAct ρ a b)).presheaf.map
          (homOfLE hT).op (show Γ(pulledDeterminantLine j _, U x) from e'' x) := by
    intro n' G' hG' d' M' hM' h' h₀' c c' c'' hc hc' hc'' hcu hcw
    have hGT := (hG x).map hTaff hT
    have hGT' := hG'.map hTaff hT'
    have hker := IsPointOf.submodule_unique hGT hGT'
    obtain rfl : n x = n' := by
      refine isLocallyPresented_unique
        (isLocallyPresented_ker ((G x).map (restrictFun hT)).matrix_mul_eq_one) ?_
      rw [hker]
      exact isLocallyPresented_ker (G'.map (restrictFun hT')).matrix_mul_eq_one
    obtain ⟨hd, gM, -, hM₁⟩ :=
      exists_mul_eq_of_chartPoint_eq ((h₁ x).map hTaff hT) (hM'.map hTaff hT')
    subst hd
    obtain ⟨Z, gY, hZ⟩ := GraphMatrix.exists_image_eq_mul _ _ hker
    have hrow : ∀ {m : ℕ} (gL : Matrix (Fin m) (Fin m) Γ(X.left, T))
        {L : Matrix (Fin m) (ρ.Slots j a) Γ(X.left, U x)}
        {L' : Matrix (Fin m) (ρ.Slots j a) Γ(X.left, U x')},
        L'.map (restrictFun hT') = gL * L.map (restrictFun hT) → ∀ J,
        restrictFun hT' ((numberedImage G' L').submatrix id J).det =
          gL.det * gY.det * restrictFun hT ((numberedImage (G x) L).submatrix id J).det := by
      intro m gL L L' hL J
      rw [RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
        ← Matrix.submatrix_map, ← Matrix.submatrix_map, map_numberedImage, map_numberedImage, hL,
        numberedImage, numberedImage, hZ,
        Matrix.submatrix_mul _ _ _ finSumFinEquiv.symm id finSumFinEquiv.symm.bijective,
        Matrix.submatrix_mul _ _ id id J Function.bijective_id, Matrix.submatrix_id_id,
        Matrix.det_mul, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁]
    have horig : ∀ {V : X.left.Opens} (hV : T ≤ V),
        (numberedOrigin ρ a j Γ(X.left, V)).map (restrictFun hV) =
          numberedOrigin ρ a j Γ(X.left, T) := fun hV => by
      rw [numberedOrigin, numberedOrigin, ← Matrix.submatrix_map, map_originRows]
    have hw' := map_eq_smul_of_minors (h₄ x) (he'c x) hc' hT hT' gY.det fun J => by
      rw [hrow (1 : Matrix (Fin e₀) (Fin e₀) Γ(X.left, T))
        (by rw [horig, horig, Matrix.one_mul]) J, Matrix.det_one, one_mul]
    have hu' := map_eq_smul_of_minors (h₁ x) (hec x) hc hT hT' gM.det fun J => by
      rw [RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
        ← Matrix.submatrix_map, ← Matrix.submatrix_map, hM₁,
        Matrix.submatrix_mul _ _ id id J Function.bijective_id, Matrix.submatrix_id_id,
        Matrix.det_mul]
    obtain rfl : gM.det = u := ((he x) T hT).1 (hu'.symm.trans hcu)
    obtain rfl : gY.det = w := ((he' x) T hT).1 (hw'.symm.trans hcw)
    exact map_eq_smul_of_minors (h₃ x) (he''c x) hc'' hT hT' _ (hrow gM hM₁)
  exact key (G x') (hG x') (M x') (h₁ x') (hlt x') (hlt₀ x') (e x') (e' x') (e'' x') (hec x')
    (he'c x') (he''c x') hu hw

/-- **On graphs and lattices the class of the action** is that of the lattice plus that of the
lattice of the graph. -/
theorem chernClass_pulledDeterminantLine_graphAct_prod (j : Fin ρ.count) :
    chernClass (graphAmbient ρ a b ⨯ ρ.latticeAmbient a k)
        (pulledDeterminantLine j (graphAct ρ a b))
        (hasFrames_pulledDeterminantLine j _) =
      chernClass (graphAmbient ρ a b ⨯ ρ.latticeAmbient a k)
          (pulledDeterminantLine j (prod.snd : _ ⟶ ρ.latticeAmbient a k))
          (hasFrames_pulledDeterminantLine j _) +
        chernClass (graphAmbient ρ a b ⨯ ρ.latticeAmbient a k)
          (pulledDeterminantLine j (prod.fst ≫ graphLattice ρ a b))
          (hasFrames_pulledDeterminantLine j _) := by
  have e₁ : prod.lift prod.fst prod.snd ≫ graphAct ρ a b = graphAct ρ a b := by
    rw [prod.lift_fst_snd, Category.id_comp]
  have e₂ : prod.lift prod.fst (originMap ρ (graphAmbient ρ a b ⨯ ρ.latticeAmbient a k) a) ≫
      graphAct ρ a b = prod.fst ≫ graphLattice ρ a b := by
    rw [graphLattice, ← Category.assoc, prod.comp_lift, comp_originMap, Category.comp_id]
  have h := chernClass_pulledDeterminantLine_graphAct j
    (prod.fst : graphAmbient ρ a b ⨯ ρ.latticeAmbient a k ⟶ _) prod.snd
  simp only [e₁, e₂] at h
  exact h

end LanglandsSatake

end
