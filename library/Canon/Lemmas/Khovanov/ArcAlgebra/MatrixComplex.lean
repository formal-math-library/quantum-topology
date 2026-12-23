/-
Homotopy equivalences of tangle complexes from homotopy equivalences of matrices.
-/
import Canon.Lemmas.Homology.MatchingHomotopy
import Canon.Lemmas.Khovanov.ArcAlgebra.MatrixHom
import Canon.Lemmas.Khovanov.ArcAlgebra.SaddleEdgeCoeff

/-!
# The complex of a tangle code as a matrix

The differential of the complex of bimodules of a tangle code is given by the incidence matrices
of the cubes of all its closures.  So a homotopy equivalence of these matrices whose four maps are
bimodule matrices gives a homotopy equivalence of complexes of bimodules.

## Main definitions and results

* `KhovanovArc.cubeDiff`: the incidence matrices of all closures in one matrix.
* `KhovanovArc.isBimoduleMatrix_cubeDiff`, `KhovanovArc.tangleComplex_d`.
* `KhovanovArc.complexMatrix`, `KhovanovArc.nonempty_homotopyEquiv_of_matrix`.
-/

open CategoryTheory Limits TangleB RightGradedModuleCat KhovanovB Homology

namespace KhovanovArc

variable {m n : ℕ} {D D' : PD (2 * n) (2 * m)} {e e' : ℤ}

/-- The incidence matrices of the cubes of all closures, as one matrix. -/
def cubeDiff (D : PD (2 * n) (2 * m)) : Matrix (CubeGen D) (CubeGen D) ℤ :=
  Matrix.blockDiagonal' fun p : Matching n × Matching m => (arcCube D p.1 p.2).mat

/-- An edge of the cubes is a signed saddle. -/
theorem block_cubeDiff_update (s : D.State) {k : D.Crossing} (hk : s k = false) :
    block (cubeDiff D) s (Function.update s k true) =
      CubeCommutes.edgeSign s k •
        Matrix.of (saddleCoeff D s (Function.update s k true) k) := by
  refine Matrix.ext fun v w => ?_
  obtain ⟨p, ℓ⟩ := v
  obtain ⟨p', ℓ'⟩ := w
  show cubeDiff D ⟨p, ⟨s, ℓ⟩⟩ ⟨p', ⟨Function.update s k true, ℓ'⟩⟩ =
    CubeCommutes.edgeSign s k * saddleCoeff D s (Function.update s k true) k ⟨p, ℓ⟩ ⟨p', ℓ'⟩
  by_cases hp : p = p'
  · subst hp
    obtain ⟨a, c⟩ := p
    rw [cubeDiff, Matrix.blockDiagonal'_apply_eq]
    show CubeCommutes.cubeIncidence (arcCube D a c).circ (arcCube D a c).p (arcCube D a c).q
      CubeCommutes.mulCoeff CubeCommutes.comulCoeff _ _ = _
    rw [CubeCommutes.cubeIncidence_eq, Finset.sum_eq_single k]
    · rw [CubeCommutes.edgeEntry, if_pos ⟨hk, rfl⟩]
      refine congrArg _ ?_
      simp only [saddleCoeff]
      exact (saddleSurfaceCoeff_eq_edgeCoeff D s hk a c ℓ ℓ').symm
    · intro k' _ hne
      rw [CubeCommutes.edgeEntry, if_neg, mul_zero]
      rintro ⟨hk', h⟩
      have h' : Function.update s k true k' = Function.update s k' true k' := congrFun h k'
      rw [Function.update_self, Function.update_of_ne hne] at h'
      exact Bool.noConfusion (hk'.symm.trans h')
    · exact fun h => absurd (Finset.mem_univ k) h
  · rw [cubeDiff, Matrix.blockDiagonal'_apply_ne _ _ _ hp]
    obtain ⟨a, c⟩ := p
    obtain ⟨a', c'⟩ := p'
    simp only [saddleCoeff, dif_neg fun h : a' = a ∧ c' = c => hp (by rw [h.1, h.2]), mul_zero]

/-- The cubes have no entries off their edges. -/
theorem block_cubeDiff_eq_zero {s t : D.State}
    (h : ∀ k, s k = false → t ≠ Function.update s k true) : block (cubeDiff D) s t = 0 := by
  ext ⟨p, ℓ⟩ ⟨p', ℓ'⟩
  show cubeDiff D ⟨p, ⟨s, ℓ⟩⟩ ⟨p', ⟨t, ℓ'⟩⟩ = 0
  by_cases hp : p = p'
  · subst hp
    rw [cubeDiff, Matrix.blockDiagonal'_apply_eq]
    show CubeCommutes.cubeIncidence (arcCube D p.1 p.2).circ (arcCube D p.1 p.2).p
      (arcCube D p.1 p.2).q CubeCommutes.mulCoeff CubeCommutes.comulCoeff _ _ = 0
    rw [CubeCommutes.cubeIncidence_eq]
    exact Finset.sum_eq_zero fun k _ => by
      rw [CubeCommutes.edgeEntry, if_neg fun hkt => h k hkt.1 hkt.2, mul_zero]
  · exact Matrix.blockDiagonal'_apply_ne _ _ _ hp

/-- The differential keeps the degree and raises the height. -/
theorem cubeDiff_supported : Supported (cubeDiff D) fun g g' =>
    CubeDegree.qDegree g.2 = CubeDegree.qDegree g'.2 ∧
      CubeDegree.height g'.2 = CubeDegree.height g.2 + 1 := by
  rintro ⟨p, x⟩ ⟨p', y⟩ hne
  obtain rfl : p = p' := by_contra fun h => hne (Matrix.blockDiagonal'_apply_ne _ _ _ h)
  rw [cubeDiff, Matrix.blockDiagonal'_apply_eq] at hne
  exact (arcCube D p.1 p.2).mat_supported x y hne

/-- The differential is a bimodule matrix. -/
theorem isBimoduleMatrix_cubeDiff : IsBimoduleMatrix e e (cubeDiff D) := by
  refine ⟨fun g g' hne => ?_, fun s t x v => ?_, fun s t v y => ?_⟩
  · rw [cubeLabel, cubeLabel, (cubeDiff_supported g g' hne).1]
  all_goals by_cases h : ∃ k, s k = false ∧ t = Function.update s k true
  · obtain ⟨k, hk, rfl⟩ := h
    rw [block_cubeDiff_update s hk, Matrix.vecMul_smul, Matrix.vecMul_smul, map_zsmul]
    exact congrArg (CubeCommutes.edgeSign s k • ·) (saddleMap_leftMul D s hk x v)
  · rw [block_cubeDiff_eq_zero fun k hk e' => h ⟨k, hk, e'⟩]
    simp
  · obtain ⟨k, hk, rfl⟩ := h
    rw [block_cubeDiff_update s hk, Matrix.vecMul_smul, Matrix.vecMul_smul]
    refine (congrArg (CubeCommutes.edgeSign s k • ·) (saddleMap_rightMul D s hk v y)).trans ?_
    exact (LinearMap.map_smul₂ (rightMul D _) _ _ y).symm
  · rw [block_cubeDiff_eq_zero fun k hk e' => h ⟨k, hk, e'⟩]
    simp only [Matrix.vecMul_zero]
    exact (LinearMap.map_zero₂ (rightMul D t) y).symm

/-- Integer multiples of bimodule matrices are bimodule matrices. -/
theorem IsBimoduleMatrix.smul {M : Matrix (CubeGen D) (CubeGen D') ℤ}
    (hM : IsBimoduleMatrix e e' M) (r : ℤ) : IsBimoduleMatrix e e' (r • M) := by
  have hblock : ∀ s t, block (r • M) s t = r • block M s t := fun _ _ => rfl
  refine ⟨fun g g' hne => hM.label g g' fun h => hne (by simp [h]), fun s t x v => ?_,
    fun s t v y => ?_⟩
  · rw [hblock, Matrix.vecMul_smul, Matrix.vecMul_smul, hM.left, map_zsmul]
  · rw [hblock, Matrix.vecMul_smul, Matrix.vecMul_smul, hM.right]
    exact (LinearMap.map_smul₂ (rightMul D' t) _ _ y).symm

/-- Integer multiples give multiples of maps. -/
theorem layerHom_smul {M : Matrix (CubeGen D) (CubeGen D') ℤ}
    (hM : IsBimoduleMatrix e e' M) (r : ℤ) (k k' : ℤ) :
    layerHom (hM.smul r) k k' = r • layerHom hM k k' := by
  refine biproduct.hom_ext' _ _ fun L => biproduct.hom_ext _ _ fun L' => ?_
  rw [Category.assoc, layerHom_component, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
    Category.assoc, layerHom_component]
  exact GradedBimodule.hom_ext fun (v : Generator D (resolutionAt D L.1) → ℤ) =>
    Matrix.vecMul_smul v r (block M (resolutionAt D L.1) (resolutionAt D' L'.1))

/-- The sign of an edge of the cube is the cube's sign at a set. -/
theorem edgeSign_resolutionAt (L : Finset D.Crossing) (k : D.Crossing) :
    CubeCommutes.edgeSign (resolutionAt D L) k = cubeSign D L k := by
  unfold CubeCommutes.edgeSign cubeSign resolutionAt
  congr 1
  refine congrArg Finset.card (Finset.ext fun j => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
  exact and_comm

/-- The differential of the flattened cube is the map of the incidence matrices. -/
theorem totalComplex_d (D : PD (2 * n) (2 * m)) (e : ℤ) {i j : ℤ} (h : i + 1 = j) :
    (tangleCube D e).totalComplex.d i j =
      layerHom (isBimoduleMatrix_cubeDiff (D := D) (e := e)) i j := by
  subst h
  refine (CochainComplex.of_d (fun i : ℤ => layer D e i)
    (fun i => biproduct.desc fun L => ∑ a : {a : D.Crossing // a ∉ L.1},
      (tangleCube D e).map L.1 a.1 a.2 ≫
        biproduct.ι (fun L : {L : Finset D.Crossing // (L.card : ℤ) = i + 1} =>
          (tangleCube D e).obj L.1)
          ⟨insert a.1 L.1, SkewCube.natCast_card_insert a.2 L.2⟩) i).trans ?_
  refine biproduct.hom_ext' _ _ fun L => biproduct.hom_ext _ _ fun L' => ?_
  simp only [Category.assoc]
  rw [layerHom_component, biproduct.ι_desc_assoc, Preadditive.sum_comp]
  refine GradedBimodule.hom_ext fun (v : Generator D (resolutionAt D L.1) → ℤ) => ?_
  by_cases hex : ∃ a : {a : D.Crossing // a ∉ L.1}, insert a.1 L.1 = L'.1
  · obtain ⟨a, ha⟩ := hex
    obtain rfl : L' = ⟨insert a.1 L.1, SkewCube.natCast_card_insert a.2 L.2⟩ :=
      Subtype.ext ha.symm
    rw [Finset.sum_eq_single a]
    · rw [Category.assoc, biproduct.ι_π_self, Category.comp_id, blockHom_apply]
      have hb : block (cubeDiff D) (resolutionAt D L.1) (resolutionAt D (insert a.1 L.1)) =
          cubeSign D L.1 a.1 •
            Matrix.of (saddleCoeff D (resolutionAt D L.1) (resolutionAt D (insert a.1 L.1))
              a.1) := by
        rw [resolutionAt_insert, block_cubeDiff_update _ (resolutionAt_eq_false D a.2),
          edgeSign_resolutionAt]
      refine Eq.trans ?_ (congrArg (Matrix.vecMul v) hb).symm
      exact (map_zsmul (evalHom (G := (tangleCube D e).obj L.1)
        (G' := (tangleCube D e).obj (insert a.1 L.1)) v) _ _).trans
          (Matrix.vecMul_smul v _ _).symm
    · intro b _ hb
      rw [Category.assoc, biproduct.ι_π_ne, comp_zero]
      intro h'
      have h'' : insert b.1 L.1 = insert a.1 L.1 := congrArg Subtype.val h'
      refine hb (Subtype.ext ?_)
      have := (Finset.ext_iff.1 h'' b.1).1 (Finset.mem_insert_self _ _)
      rcases Finset.mem_insert.1 this with h3 | h3
      · exact h3
      · exact absurd h3 b.2
    · exact fun h => absurd (Finset.mem_univ a) h
  · rw [Finset.sum_eq_zero fun b _ => ?_]
    · rw [blockHom_apply]
      refine Eq.trans ?_ (congrArg (Matrix.vecMul v) (block_cubeDiff_eq_zero ?_)).symm
      · exact (Matrix.vecMul_zero v).symm
      intro k hk heq
      rw [← resolutionAt_insert] at heq
      exact hex ⟨⟨k, of_decide_eq_false hk⟩, (resolutionAt_injective heq).symm⟩
    · rw [Category.assoc, biproduct.ι_π_ne, comp_zero]
      exact fun h' => hex ⟨b, congrArg Subtype.val h'⟩

/-- The internal shift of the complex of an oriented code. -/
abbrev shiftDegree (o : D.Orientation) : ℤ :=
  2 * (D.xCount o : ℤ) - D.yCount o

/-- The differential of the complex of an oriented code as a matrix. -/
def complexMatrix (o : D.Orientation) : Matrix (CubeGen D) (CubeGen D) ℤ :=
  ((D.xCount o : ℤ).negOnePow : ℤ) • cubeDiff D

/-- The differential of the complex is a bimodule matrix. -/
theorem isBimoduleMatrix_complexMatrix (o : D.Orientation) :
    IsBimoduleMatrix (shiftDegree o) (shiftDegree o) (complexMatrix o) :=
  isBimoduleMatrix_cubeDiff.smul _

variable {o : D.Orientation} {o' : D'.Orientation} {M : Matrix (CubeGen D) (CubeGen D') ℤ}

/-- The map between objects of the complexes of two codes given by a bimodule matrix. -/
noncomputable def degreeHom (hM : IsBimoduleMatrix (shiftDegree o) (shiftDegree o') M) (i j : ℤ) :
    (tangleComplex D o).X i ⟶ (tangleComplex D' o').X j :=
  layerHom hM (i + D.xCount o) (j + D'.xCount o')

/-- Composites of the maps of two matrices, the first landing in the middle degree. -/
theorem degreeHom_comp {D'' : PD (2 * n) (2 * m)} {o'' : D''.Orientation}
    {N : Matrix (CubeGen D') (CubeGen D'') ℤ}
    (hM : IsBimoduleMatrix (shiftDegree o) (shiftDegree o') M)
    (hN : IsBimoduleMatrix (shiftDegree o') (shiftDegree o'') N) {i j k : ℤ}
    (hij : ∀ g g', M g g' ≠ 0 → cubeLevel (D.xCount o) g = i →
      cubeLevel (D'.xCount o') g' = j) :
    degreeHom hM i j ≫ degreeHom hN j k = degreeHom (hM.mul hN) i k :=
  layerHom_comp hM hN fun g g' hne h => by
    have := hij g g' hne (by rw [cubeLevel, h]; ring)
    simp only [cubeLevel] at this
    omega

/-- Sums of matrices give sums of maps. -/
theorem degreeHom_add {N : Matrix (CubeGen D) (CubeGen D') ℤ}
    (hM : IsBimoduleMatrix (shiftDegree o) (shiftDegree o') M)
    (hN : IsBimoduleMatrix (shiftDegree o) (shiftDegree o') N) (i j : ℤ) :
    degreeHom (hM.add hN) i j = degreeHom hM i j + degreeHom hN i j :=
  layerHom_add hM hN _ _

/-- The identity matrix gives the identity. -/
theorem degreeHom_one (o : D.Orientation) (i : ℤ) :
    degreeHom (o := o) (o' := o) isBimoduleMatrix_one i i = 𝟙 ((tangleComplex D o).X i) :=
  layerHom_one _

/-- The differential of the complex is the map of its matrix. -/
theorem tangleComplex_d (o : D.Orientation) {i j : ℤ} (h : i + 1 = j) :
    (tangleComplex D o).d i j = degreeHom (isBimoduleMatrix_complexMatrix o) i j := by
  refine Eq.trans ?_ (layerHom_smul isBimoduleMatrix_cubeDiff _ _ _).symm
  exact (Units.smul_def _ _).trans (congrArg (((D.xCount o : ℤ).negOnePow : ℤ) • ·)
    (totalComplex_d D (shiftDegree o)
      (show i + (D.xCount o : ℤ) + 1 = j + D.xCount o by omega)))

/-- The differential raises the homological degree by one. -/
theorem complexMatrix_level {g g' : CubeGen D} (o : D.Orientation)
    (h : complexMatrix o g g' ≠ 0) :
    cubeLevel (D.xCount o) g' = cubeLevel (D.xCount o) g + 1 := by
  have h1 : cubeDiff D g g' ≠ 0 := fun h0 => h (by simp [complexMatrix, h0])
  rw [cubeLevel, cubeLevel, (cubeDiff_supported g g' h1).2]
  ring

/-- A chain map from a bimodule matrix. -/
noncomputable def matrixChainMap (hM : IsBimoduleMatrix (shiftDegree o) (shiftDegree o') M)
    (hlev : ∀ g g', M g g' ≠ 0 → cubeLevel (D'.xCount o') g' = cubeLevel (D.xCount o) g)
    (hcomm : complexMatrix o * M = M * complexMatrix o') :
    tangleComplex D o ⟶ tangleComplex D' o' where
  f i := degreeHom hM i i
  comm' i j hij := by
    have hij' : i + 1 = j := hij
    rw [tangleComplex_d o hij', tangleComplex_d o' hij',
      degreeHom_comp hM _ fun g g' hne h => (hlev g g' hne).trans h,
      degreeHom_comp _ hM fun g g' hne h => by rw [complexMatrix_level o hne, h, hij']]
    simp only [hcomm]

/-- The homotopy of a matrix equation: `f * g + (A * h + h * A) = 1` gives a homotopy from the
composite of the chain maps of `f` and `g` to the identity. -/
theorem nonempty_homotopy_of_matrix {f : Matrix (CubeGen D) (CubeGen D') ℤ}
    {g : Matrix (CubeGen D') (CubeGen D) ℤ} {h : Matrix (CubeGen D) (CubeGen D) ℤ}
    (hf : IsBimoduleMatrix (shiftDegree o) (shiftDegree o') f)
    (hg : IsBimoduleMatrix (shiftDegree o') (shiftDegree o) g)
    (hh : IsBimoduleMatrix (shiftDegree o) (shiftDegree o) h)
    (hflev : ∀ x y, f x y ≠ 0 → cubeLevel (D'.xCount o') y = cubeLevel (D.xCount o) x)
    (hglev : ∀ x y, g x y ≠ 0 → cubeLevel (D.xCount o) y = cubeLevel (D'.xCount o') x)
    (hhlev : ∀ x y, h x y ≠ 0 → cubeLevel (D.xCount o) y + 1 = cubeLevel (D.xCount o) x)
    (hfc : complexMatrix o * f = f * complexMatrix o')
    (hgc : complexMatrix o' * g = g * complexMatrix o)
    (heq : f * g + (complexMatrix o * h + h * complexMatrix o) = 1) :
    Nonempty (Homotopy (matrixChainMap hf hflev hfc ≫ matrixChainMap hg hglev hgc)
      (𝟙 (tangleComplex D o))) := by
  let η : ∀ i j, (ComplexShape.up ℤ).Rel j i →
      ((tangleComplex D o).X i ⟶ (tangleComplex D o).X j) :=
    fun i j _ => degreeHom hh i j
  have key : 𝟙 (tangleComplex D o) - matrixChainMap hf hflev hfc ≫ matrixChainMap hg hglev hgc =
      Homotopy.nullHomotopicMap' η := by
    ext1 i
    have r₂ : (ComplexShape.up ℤ).Rel (i - 1) i := sub_add_cancel i 1
    have r₁ : (ComplexShape.up ℤ).Rel i (i + 1) := rfl
    rw [Homotopy.nullHomotopicMap'_f r₂ r₁, HomologicalComplex.sub_f_apply,
      HomologicalComplex.id_f, HomologicalComplex.comp_f, sub_eq_iff_eq_add',
      tangleComplex_d o r₁, tangleComplex_d o r₂]
    show _ = degreeHom hf i i ≫ degreeHom hg i i + (degreeHom _ _ _ ≫ degreeHom hh _ _ +
      degreeHom hh _ _ ≫ degreeHom _ _ _)
    rw [degreeHom_comp hf hg fun x y hne hx => (hflev x y hne).trans hx,
      degreeHom_comp _ hh fun x y hne hx => by rw [complexMatrix_level o hne, hx],
      degreeHom_comp hh _ fun x y hne hx => by
        have := hhlev x y hne
        omega,
      ← degreeHom_add, ← degreeHom_add, ← degreeHom_one o i]
    simp only [heq]
  exact ⟨((Homotopy.equivSubZero).symm ((Homotopy.ofEq key).trans
    (Homotopy.nullHomotopy' η))).symm⟩

/-- **Homotopy equivalences from matrices.**  A homotopy equivalence of the matrices of two
complexes whose four maps are bimodule matrices gives a homotopy equivalence of complexes of
bimodules. -/
theorem nonempty_homotopyEquiv_of_matrix
    (E : LabelledHtpyEquiv (complexMatrix o) (complexMatrix o') (cubeLabel (shiftDegree o))
      (cubeLabel (shiftDegree o')) (cubeLevel (D.xCount o)) (cubeLevel (D'.xCount o')))
    (hhom : IsBimoduleMatrix (shiftDegree o) (shiftDegree o') E.hom)
    (hinv : IsBimoduleMatrix (shiftDegree o') (shiftDegree o) E.inv)
    (hhtpy : IsBimoduleMatrix (shiftDegree o) (shiftDegree o) E.htpy)
    (hhtpy' : IsBimoduleMatrix (shiftDegree o') (shiftDegree o') E.htpy') :
    Nonempty (HomotopyEquiv (tangleComplex D o) (tangleComplex D' o')) := by
  have hl₁ : ∀ x y, E.hom x y ≠ 0 →
      cubeLevel (D'.xCount o') y = cubeLevel (D.xCount o) x := fun x y h => (E.hom_supp x y h).2
  have hl₂ : ∀ x y, E.inv x y ≠ 0 →
      cubeLevel (D.xCount o) y = cubeLevel (D'.xCount o') x := fun x y h => (E.inv_supp x y h).2
  obtain ⟨H₁⟩ := nonempty_homotopy_of_matrix hhom hinv hhtpy hl₁ hl₂
    (fun x y h => (E.htpy_supp x y h).2) E.hom_comm E.inv_comm E.hom_inv
  obtain ⟨H₂⟩ := nonempty_homotopy_of_matrix hinv hhom hhtpy' hl₂ hl₁
    (fun x y h => (E.htpy'_supp x y h).2) E.inv_comm E.hom_comm E.inv_hom
  exact ⟨{ hom := matrixChainMap hhom hl₁ E.hom_comm
           inv := matrixChainMap hinv hl₂ E.inv_comm
           homotopyHomInvId := H₁
           homotopyInvHomId := H₂ }⟩

end KhovanovArc
