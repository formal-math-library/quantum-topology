/-
Matrices on the generators of the closures as maps of the bimodules of the resolutions.
-/
import Canon.Khovanov.ArcAlgebra.TangleComplex
import Canon.Lemmas.Khovanov.ArcAlgebra.ArcCube

/-!
# Matrices as maps of complexes of bimodules

The generators of the cubes of all closures of a tangle code, one cube for each pair of
matchings, are the standard bases of the bimodules of all resolutions.  A matrix on these
generators that commutes with both actions and keeps the shifted degree gives maps between the
objects of the complexes of two codes, and products of such matrices give composites.

## Main definitions and results

* `KhovanovArc.CubeGen`, `KhovanovArc.cubeGenEquiv`, `KhovanovArc.block`.
* `KhovanovArc.cubeLabel`, `KhovanovArc.cubeLevel`: the degree and the homological degree in
  the complex.
* `KhovanovArc.IsBimoduleMatrix`, `KhovanovArc.layer`, `KhovanovArc.layerHom`: the maps of
  objects.
* `KhovanovArc.layerHom_comp`, `KhovanovArc.layerHom_one`, `KhovanovArc.layerHom_add`.
-/

open CategoryTheory Limits TangleB RightGradedModuleCat KhovanovB

namespace KhovanovArc

variable {m n : ℕ}

/-- The generators of the cubes of all closures of a code. -/
abbrev CubeGen (D : PD (2 * n) (2 * m)) : Type :=
  Σ p : Matching n × Matching m, (arcCube D p.1 p.2).Gen

/-- A basis vector of a resolution as a generator of the cubes of closures. -/
def cubeGen (D : PD (2 * n) (2 * m)) (s : D.State) (v : Generator D s) : CubeGen D :=
  ⟨v.1, s, v.2⟩

/-- The generators of the cubes are the basis vectors of all resolutions. -/
def cubeGenEquiv (D : PD (2 * n) (2 * m)) : (Σ s : D.State, Generator D s) ≃ CubeGen D where
  toFun v := cubeGen D v.1 v.2
  invFun g := ⟨g.2.1, g.1, g.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {D D' D'' : PD (2 * n) (2 * m)}

/-- The part of a matrix between two resolutions. -/
def block (M : Matrix (CubeGen D) (CubeGen D') ℤ) (s : D.State) (t : D'.State) :
    Matrix (Generator D s) (Generator D' t) ℤ :=
  M.submatrix (cubeGen D s) (cubeGen D' t)

/-- Parts of a product. -/
theorem block_mul (M : Matrix (CubeGen D) (CubeGen D') ℤ) (N : Matrix (CubeGen D') (CubeGen D'') ℤ)
    (s : D.State) (u : D''.State) : block (M * N) s u = ∑ t, block M s t * block N t u := by
  ext v w
  simp only [Matrix.sum_apply, Matrix.mul_apply, block, Matrix.submatrix_apply]
  rw [← (cubeGenEquiv D').sum_comp, Fintype.sum_sigma]
  rfl

/-- The degree of a generator in the complex with internal shift `e`. -/
def cubeLabel (e : ℤ) (g : CubeGen D) : ℤ :=
  (n : ℤ) - CubeDegree.qDegree g.2 + e

/-- The homological degree of a generator in the complex shifted by `x`. -/
def cubeLevel (x : ℤ) (g : CubeGen D) : ℤ :=
  CubeDegree.height g.2 - x

/-- The height of the generators of the resolution at a set is its size. -/
theorem height_cubeGen (L : Finset D.Crossing) (v : Generator D (resolutionAt D L)) :
    CubeDegree.height (cubeGen D _ v).2 = L.card := by
  simp [CubeDegree.height, cubeGen, resolutionAt]

/-- The degree in the complex is the shifted degree of the basis vector. -/
theorem cubeLabel_cubeGen (e : ℤ) (L : Finset D.Crossing)
    (v : Generator D (resolutionAt D L)) :
    cubeLabel e (cubeGen D _ v) = v.degree + (e - L.card) := by
  have hq : CubeDegree.qDegree (cubeGen D _ v).2 =
      (∑ C, if v.2 C then (-1 : ℤ) else 1) + L.card := by
    rw [CubeDegree.qDegree, height_cubeGen]
    rfl
  have hsum : (∑ C, if v.2 C then (-1 : ℤ) else 1) =
      ((Finset.univ.filter fun C => v.2 C = false).card : ℤ) -
        (Finset.univ.filter fun C => v.2 C = true).card := by
    rw [Finset.sum_ite]
    simp only [Finset.sum_const, Int.nsmul_eq_mul, mul_neg, mul_one, Bool.not_eq_true]
    ring
  rw [cubeLabel, hq, hsum, Generator.degree]
  ring

/-- A matrix on the generators that keeps the degree with shifts `e`, `e'` and commutes with
both actions. -/
structure IsBimoduleMatrix (e e' : ℤ) (M : Matrix (CubeGen D) (CubeGen D') ℤ) : Prop where
  label : ∀ g g', M g g' ≠ 0 → cubeLabel e g = cubeLabel e' g'
  left : ∀ (s : D.State) (t : D'.State) (x : ArcAlgebra m) (v : Generator D s → ℤ),
    Matrix.vecMul (leftMul D s x v) (block M s t) =
      leftMul D' t x (Matrix.vecMul v (block M s t))
  right : ∀ (s : D.State) (t : D'.State) (v : Generator D s → ℤ) (y : ArcAlgebra n),
    Matrix.vecMul (rightMul D s v y) (block M s t) =
      rightMul D' t (Matrix.vecMul v (block M s t)) y

variable {e e' e'' : ℤ}

/-- The identity is a bimodule matrix. -/
theorem isBimoduleMatrix_one : IsBimoduleMatrix e e (1 : Matrix (CubeGen D) (CubeGen D) ℤ) := by
  have hblock : ∀ s t : D.State, block (1 : Matrix (CubeGen D) (CubeGen D) ℤ) s t =
      if h : s = t then h ▸ (1 : Matrix (Generator D s) (Generator D s) ℤ) else 0 := by
    intro s t
    split_ifs with h
    · subst h
      ext v w
      have hinj : Function.Injective (cubeGen D s) := fun v w h => by
        have := (cubeGenEquiv D).injective (a₁ := ⟨s, v⟩) (a₂ := ⟨s, w⟩) h
        simpa using this
      simp only [block, Matrix.submatrix_apply, Matrix.one_apply, hinj.eq_iff]
    · ext v w
      simp only [block, Matrix.submatrix_apply, Matrix.zero_apply]
      exact Matrix.one_apply_ne fun e' => h (congrArg (fun g : CubeGen D => g.2.1) e')
  refine ⟨fun g g' hne => ?_, fun s t x v => ?_, fun s t v y => ?_⟩
  · rw [show g = g' from by_contra fun h => hne (Matrix.one_apply_ne h)]
  · rw [hblock]
    split_ifs with h
    · subst h
      simp
    · simp
  · rw [hblock]
    split_ifs with h
    · subst h
      simp
    · simp only [Matrix.vecMul_zero]
      exact (LinearMap.map_zero₂ (rightMul D t) y).symm

/-- Sums of bimodule matrices are bimodule matrices. -/
theorem IsBimoduleMatrix.add {M N : Matrix (CubeGen D) (CubeGen D') ℤ}
    (hM : IsBimoduleMatrix e e' M) (hN : IsBimoduleMatrix e e' N) :
    IsBimoduleMatrix e e' (M + N) := by
  have hblock : ∀ s t, block (M + N) s t = block M s t + block N s t := fun _ _ => rfl
  refine ⟨fun g g' hne => ?_, fun s t x v => ?_, fun s t v y => ?_⟩
  · by_cases h : M g g' = 0
    · exact hN.label g g' (by simpa [h] using hne)
    · exact hM.label g g' h
  · rw [hblock, Matrix.vecMul_add, Matrix.vecMul_add, hM.left, hN.left, map_add]
  · rw [hblock, Matrix.vecMul_add, Matrix.vecMul_add, hM.right, hN.right]
    exact (LinearMap.map_add₂ (rightMul D' t) _ _ y).symm

/-- Products of bimodule matrices are bimodule matrices. -/
theorem IsBimoduleMatrix.mul {M : Matrix (CubeGen D) (CubeGen D') ℤ}
    {N : Matrix (CubeGen D') (CubeGen D'') ℤ} (hM : IsBimoduleMatrix e e' M)
    (hN : IsBimoduleMatrix e' e'' N) : IsBimoduleMatrix e e'' (M * N) := by
  refine ⟨fun g g'' hne => ?_, fun s u x v => ?_, fun s u v y => ?_⟩
  · rw [Matrix.mul_apply] at hne
    obtain ⟨g', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact (hM.label g g' (left_ne_zero_of_mul h)).trans (hN.label g' g'' (right_ne_zero_of_mul h))
  · simp only [block_mul, Matrix.vecMul_sum, ← Matrix.vecMul_vecMul, hM.left, hN.left, map_sum]
  · simp only [block_mul, Matrix.vecMul_sum, ← Matrix.vecMul_vecMul, hM.right, hN.right,
      map_sum]
    exact (LinearMap.sum_apply _ _ y).symm

variable {M : Matrix (CubeGen D) (CubeGen D') ℤ}

/-- The map between the bimodules of two resolutions given by a bimodule matrix. -/
def blockHom (hM : IsBimoduleMatrix e e' M) (L : Finset D.Crossing) (L' : Finset D'.Crossing) :
    (tangleCube D e).obj L ⟶ (tangleCube D' e').obj L' :=
  ⟨(Matrix.vecMulLinear (block M (resolutionAt D L) (resolutionAt D' L'))).toAddMonoidHom,
    fun x v => hM.left _ _ x v, fun y v => hM.right _ _ v y.unop,
    fun z v hv w hw => by
      obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
      have h := hM.label _ _ (right_ne_zero_of_mul hu)
      rw [cubeLabel_cubeGen, cubeLabel_cubeGen, hv u (left_ne_zero_of_mul hu)] at h
      omega⟩

/-- The value of a block map. -/
theorem blockHom_apply (hM : IsBimoduleMatrix e e' M) (L : Finset D.Crossing)
    (L' : Finset D'.Crossing) (v : Generator D (resolutionAt D L) → ℤ) :
    (blockHom hM L L').1 v =
      Matrix.vecMul v (block M (resolutionAt D L) (resolutionAt D' L')) :=
  rfl

/-- Evaluation of morphisms at an element, as a homomorphism. -/
def evalHom {A B : Type} [Ring A] [Ring B] {𝒜 : ℤ → Submodule ℤ A} {ℬ : ℤ → Submodule ℤ B}
    {G G' : GradedBimodule 𝒜 ℬ ℤ} (v : G.carrier) : (G ⟶ G') →+ G'.carrier where
  toFun f := f.1 v
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The sum of the bimodules of the resolutions with `k` crossings resolved by `1`: the object
of the complex before the shift. -/
noncomputable abbrev layer (D : PD (2 * n) (2 * m)) (e k : ℤ) :
    GradedBimodule (ArcAlgebra.grading m) (ArcAlgebra.grading n) ℤ :=
  ⨁ fun L : {L : Finset D.Crossing // (L.card : ℤ) = k} => (tangleCube D e).obj L.1

/-- The map between layers of two cubes given by a bimodule matrix. -/
noncomputable def layerHom (hM : IsBimoduleMatrix e e' M) (k k' : ℤ) :
    layer D e k ⟶ layer D' e' k' :=
  biproduct.matrix fun L L' => blockHom hM L.1 L'.1

/-- The components of the map between layers. -/
theorem layerHom_component (hM : IsBimoduleMatrix e e' M) {k k' : ℤ}
    (L : {L : Finset D.Crossing // (L.card : ℤ) = k})
    (L' : {L : Finset D'.Crossing // (L.card : ℤ) = k'}) :
    biproduct.ι (fun L : {L : Finset D.Crossing // (L.card : ℤ) = k} =>
        (tangleCube D e).obj L.1) L ≫ layerHom hM k k' ≫ biproduct.π _ L' =
      blockHom hM L.1 L'.1 := by
  rw [layerHom, biproduct.matrix_π, biproduct.ι_desc]

/-- Resolutions at different sets differ. -/
theorem resolutionAt_injective : Function.Injective (resolutionAt D) := fun L L' h =>
  Finset.ext fun k => by simpa [resolutionAt] using congrFun h k

/-- Every resolution is the resolution at its set of 1-resolutions. -/
theorem resolutionAt_filter (s : D.State) :
    resolutionAt D (Finset.univ.filter fun k => s k = true) = s :=
  funext fun k => by simp [resolutionAt]

/-- A product of bimodule matrices gives the composite, when the first factor lands in the
middle layer. -/
theorem layerHom_comp {N : Matrix (CubeGen D') (CubeGen D'') ℤ}
    (hM : IsBimoduleMatrix e e' M) (hN : IsBimoduleMatrix e' e'' N) {k k' k'' : ℤ}
    (hk : ∀ g g', M g g' ≠ 0 → CubeDegree.height g.2 = k → CubeDegree.height g'.2 = k') :
    layerHom hM k k' ≫ layerHom hN k' k'' = layerHom (hM.mul hN) k k'' := by
  refine biproduct.hom_ext' _ _ fun L => biproduct.hom_ext _ _ fun L'' => ?_
  simp only [Category.assoc]
  rw [layerHom_component (hM.mul hN), layerHom, layerHom, biproduct.ι_matrix_assoc,
    biproduct.matrix_π, biproduct.lift_desc]
  refine GradedBimodule.hom_ext fun (v : Generator D (resolutionAt D L.1) → ℤ) => ?_
  refine (map_sum (evalHom (G := (tangleCube D e).obj L.1) (G' := (tangleCube D'' e'').obj L''.1)
    v) _ _).trans ?_
  show ∑ L', Matrix.vecMul (Matrix.vecMul v (block M _ _)) (block N _ _) =
    Matrix.vecMul v (block (M * N) _ _)
  simp only [Matrix.vecMul_vecMul, ← Matrix.vecMul_sum, block_mul]
  congr 1
  refine Fintype.sum_of_injective
    (fun L' : {L : Finset D'.Crossing // (L.card : ℤ) = k'} => resolutionAt D' L'.1)
    (fun _ _ h => Subtype.ext (resolutionAt_injective h)) _ _ (fun t ht => ?_) fun _ => rfl
  suffices block M (resolutionAt D L.1) t = 0 by rw [this, Matrix.zero_mul]
  obtain ⟨T, rfl⟩ : ∃ T, resolutionAt D' T = t := ⟨_, resolutionAt_filter t⟩
  ext v w
  by_contra hne
  refine ht ⟨⟨T, ?_⟩, rfl⟩
  have h := hk _ _ hne ((height_cubeGen _ _).trans L.2)
  exact (height_cubeGen _ _).symm.trans h

/-- Sums of bimodule matrices give sums of maps. -/
theorem layerHom_add {N : Matrix (CubeGen D) (CubeGen D') ℤ}
    (hM : IsBimoduleMatrix e e' M) (hN : IsBimoduleMatrix e e' N) (k k' : ℤ) :
    layerHom (hM.add hN) k k' = layerHom hM k k' + layerHom hN k k' := by
  refine biproduct.hom_ext' _ _ fun L => biproduct.hom_ext _ _ fun L' => ?_
  simp only [Category.assoc, Preadditive.add_comp, Preadditive.comp_add, layerHom_component]
  exact GradedBimodule.hom_ext fun v => Matrix.vecMul_add _ _ v

/-- The identity matrix gives the identity. -/
theorem layerHom_one (k : ℤ) :
    layerHom (isBimoduleMatrix_one (D := D) (e := e)) k k = 𝟙 _ := by
  refine biproduct.hom_ext' _ _ fun L => biproduct.hom_ext _ _ fun L' => ?_
  rw [Category.assoc, layerHom_component, Category.comp_id, biproduct.ι_π]
  refine GradedBimodule.hom_ext fun v => ?_
  split_ifs with h
  · subst h
    have h1 : block (1 : Matrix (CubeGen D) (CubeGen D) ℤ) (resolutionAt D L.1)
        (resolutionAt D L.1) = 1 := by
      ext v w
      have hinj : Function.Injective (cubeGen D (resolutionAt D L.1)) := fun v w h => by
        have := (cubeGenEquiv D).injective (a₁ := ⟨_, v⟩) (a₂ := ⟨_, w⟩) h
        simpa using this
      simp only [block, Matrix.submatrix_apply, Matrix.one_apply, hinj.eq_iff]
    exact (congrArg (Matrix.vecMul v) h1).trans (Matrix.vecMul_one v)
  · have h1 : block (1 : Matrix (CubeGen D) (CubeGen D) ℤ) (resolutionAt D L.1)
        (resolutionAt D L'.1) = 0 := by
      ext v w
      exact Matrix.one_apply_ne fun e' =>
        h (Subtype.ext (resolutionAt_injective (congrArg (fun g : CubeGen D => g.2.1) e')))
    exact (congrArg (Matrix.vecMul v) h1).trans (Matrix.vecMul_zero v)

end KhovanovArc
