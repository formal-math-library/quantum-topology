import Canon.Lemmas.AlgebraicGeometry.Grassmannian.ExtendChart
import Canon.Lemmas.LanglandsSatake.CocycleLineFrames
import Canon.Lemmas.LanglandsSatake.DeterminantLinePoint
import Canon.Lemmas.LanglandsSatake.Fibre.FramePairing
import Canon.Lemmas.LanglandsSatake.Fibre.MinorFrames
import Canon.Lemmas.LanglandsStatement.Satake.SubspaceLine

/-!
# The determinant class under block maps

A block map of ambients adds `b` fixed lines to every subspace and places it in the slots of the
target by a matrix `G`. On a chart it takes the matrix `M` to `[M 0; 0 1] * G`, whose minors
change with a change of basis of `M` as those of `M` do, so the line of the subspaces of the
target pulls back to that of the source. The inclusion of a level in the next is a block map.

## Main results

* `LanglandsSatake.chernClass_pulledDeterminantLine_of_isBlockMap`: the classes agree.
* `LanglandsSatake.chernClass_pulledDeterminantLine_ambientInclusion`: the case of two levels.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace ClassicalLanglands DerivedGeometry
  LanglandsStatement
open scoped Matrix

namespace LanglandsSatake

section Matrices

variable {R : Type u} [CommRing R] {ι κ : Type u} {d b : ℕ}

/-- A map of scalars takes a block matrix to the block matrix of the image. -/
theorem blockMatrix_map {S : Type u} [CommRing S] (φ : R →+* S) (M : Matrix (Fin d) ι R) :
    (Grassmannian.blockMatrix M b).map φ = Grassmannian.blockMatrix (M.map φ) b := by
  rw [Grassmannian.blockMatrix, Grassmannian.blockMatrix, ← Matrix.submatrix_map,
    Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero φ), Matrix.map_zero _ (map_zero φ),
    Matrix.map_one _ (map_zero φ) (map_one φ)]

/-- A change of basis of `M` multiplies the minors of the block matrix by its determinant. -/
theorem det_blockMatrix_mul [Fintype ι] (g : Matrix (Fin d) (Fin d) R) (M : Matrix (Fin d) ι R)
    (G : Matrix (ι ⊕ Fin b) κ R) (J : Fin (d + b) → κ) :
    ((Grassmannian.blockMatrix (g * M) b * G).submatrix id J).det =
      g.det * ((Grassmannian.blockMatrix M b * G).submatrix id J).det := by
  have h : Grassmannian.blockMatrix (g * M) b =
      (Matrix.fromBlocks g 0 0 (1 : Matrix (Fin b) (Fin b) R)).submatrix finSumFinEquiv.symm
        finSumFinEquiv.symm * Grassmannian.blockMatrix M b := by
    rw [Grassmannian.blockMatrix, Grassmannian.blockMatrix,
      ← Matrix.submatrix_mul _ _ _ _ _ finSumFinEquiv.symm.bijective, Matrix.fromBlocks_multiply]
    simp
  rw [h, Matrix.mul_assoc, Matrix.submatrix_mul _ _ id id J Function.bijective_id,
    Matrix.submatrix_id_id, Matrix.det_mul, Matrix.det_submatrix_equiv_self,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

end Matrices

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (j : Fin ρ.count) (N : ℕ) {H' : Type u} [CommRing H'] [HopfAlgebra k H']
  {ρ' : MatrixRealisation k H'} {j' : Fin ρ'.count} {N' b : ℕ}
  {G : Matrix (ρ.Slots j N ⊕ Fin b) (ρ'.Slots j' N') k}
  {hd : ∀ d : Fin (Fintype.card (ρ.Slots j N) + 1), d.1 + b < Fintype.card (ρ'.Slots j' N') + 1}

attribute [local instance] sectionsAlgebra MatrixRealisation.isOpenImmersion_factorInjection

variable (G hd) in
/-- A block map: on the `j`-th factor it adds `b` rows to a subspace and places them by `G`. -/
def IsBlockMap (hG : ∃ D : Matrix (ρ'.Slots j' N') (ρ.Slots j N ⊕ Fin b) k, G * D = 1)
    (i : ρ.latticeAmbient N k ⟶ ρ'.latticeAmbient N' k) : Prop :=
  ∃ φ : (latticeFactor k (ρ.Slots j N)).left ⟶ (latticeFactor k (ρ'.Slots j' N')).left,
    i.left ≫ ρ'.ambientFactor N' k j' = ρ.ambientFactor N k j ≫ φ ∧
      ∀ d : Fin (Fintype.card (ρ.Slots j N) + 1), latticeFactorι k (ρ.Slots j N) d ≫ φ =
        (Grassmannian.extend k (ρ.Slots j N) d.1 b ≫
          Grassmannian.substitution (d.1 + b) (RingHom.id k) G hG) ≫
        latticeFactorι k (ρ'.Slots j' N') ⟨d.1 + b, hd d⟩

variable {hG : ∃ D : Matrix (ρ'.Slots j' N') (ρ.Slots j N ⊕ Fin b) k, G * D = 1}
  {i : ρ.latticeAmbient N k ⟶ ρ'.latticeAmbient N' k}

variable {ρ j N} in
/-- Where a morphism is the point of `M`, followed by a block map it is the point of the block
matrix of `M` placed by `G`. -/
theorem IsMatrixOn.comp_blockMap (hi : IsBlockMap ρ j N G hd hG i)
    {X : Over (Spec (CommRingCat.of k))}
    {f : X ⟶ ρ.latticeAmbient N k} {U : X.left.Opens} {hU : IsAffineOpen U}
    {d : Fin (Fintype.card (ρ.Slots j N) + 1)} {M : Matrix (Fin d) (ρ.Slots j N) Γ(X.left, U)}
    (hM : IsMatrixOn f hU d M) (J' : Fin (d + b) → ρ'.Slots j' N')
    (hJ' : IsUnit ((Grassmannian.blockMatrix M b * G.map (algebraMap k Γ(X.left, U))).submatrix
      id J').det) :
    IsMatrixOn (f ≫ i) hU ⟨d + b, hd d⟩
      (Grassmannian.blockMatrix M b * G.map (algebraMap k Γ(X.left, U))) := by
  obtain ⟨J, h, hq⟩ := hM
  obtain ⟨φ, hφ, hι⟩ := hi
  have hblock : IsUnit ((Grassmannian.blockMatrix M b).submatrix id
      (Sum.map J id ∘ finSumFinEquiv.symm)).det := by
    rw [Grassmannian.det_blockMatrix_submatrix]; exact h
  refine ⟨J', hJ', ?_⟩
  show hU.fromSpec ≫ (f.left ≫ i.left) ≫ ρ'.ambientFactor N' k j' =
    _ ≫ latticeFactorι k (ρ'.Slots j' N') _
  rw [Category.assoc, hφ]
  show hU.fromSpec ≫ f.left ≫ ρ.factorProjection j N ≫ φ = _
  rw [← Category.assoc f.left, ← Category.assoc, hq, Category.assoc]
  show Grassmannian.chartPoint M J h ≫ latticeFactorι k (ρ.Slots j N) d ≫ φ = _
  rw [hι, ← Category.assoc, ← Category.assoc, Grassmannian.chartPoint_extend M J h _ hblock,
    Grassmannian.chartPoint_substitution (RingHom.comp_id _) G hG _ _ hblock J' hJ']

variable {ρ j N} in
/-- Where the frames of the minors of a morphism differ by `u`, those of its composite with a
block map do. -/
theorem map_eq_smul_comp_blockMap {X : Over (Spec (CommRingCat.of k))}
    {f : X ⟶ ρ.latticeAmbient N k} {g : X ⟶ ρ'.latticeAmbient N' k}
    {U U' T : X.left.Opens} {hU : IsAffineOpen U}
    {hU' : IsAffineOpen U'} (hT : T ≤ U) (hT' : T ≤ U') (hTaff : IsAffineOpen T)
    {d d' : Fin (Fintype.card (ρ.Slots j N) + 1)} {M : Matrix (Fin d) (ρ.Slots j N) Γ(X.left, U)}
    {M' : Matrix (Fin d') (ρ.Slots j N) Γ(X.left, U')} (hM : IsMatrixOn f hU d M)
    (hM' : IsMatrixOn f hU' d' M')
    (hgM : IsMatrixOn g hU ⟨d + b, hd d⟩
      (Grassmannian.blockMatrix M b * G.map (algebraMap k Γ(X.left, U))))
    {e : cocycleSections (fun a => f.left ⁻¹ᵁ ρ.ambientChart j N a)
      (preimageCocycle f.left (ρ.determinantCocycle j N)) U}
    (he : IsFrame (pulledDeterminantLine j f) (show Γ(pulledDeterminantLine j f, U) from e))
    (hec : ∀ J, e.1 ⟨⟨d⟩, J⟩ = restrictFun inf_le_left (M.submatrix id J).det)
    {e₁ : cocycleSections (fun a => f.left ⁻¹ᵁ ρ.ambientChart j N a)
      (preimageCocycle f.left (ρ.determinantCocycle j N)) U'}
    (hec₁ : ∀ J, e₁.1 ⟨⟨d'⟩, J⟩ = restrictFun inf_le_left (M'.submatrix id J).det)
    {e' : cocycleSections (fun a => g.left ⁻¹ᵁ ρ'.ambientChart j' N' a)
      (preimageCocycle g.left (ρ'.determinantCocycle j' N')) U}
    (he'c : ∀ J, e'.1 ⟨⟨⟨d + b, hd d⟩⟩, J⟩ = restrictFun inf_le_left
      ((Grassmannian.blockMatrix M b * G.map (algebraMap k Γ(X.left, U))).submatrix id J).det)
    {e'₁ : cocycleSections (fun a => g.left ⁻¹ᵁ ρ'.ambientChart j' N' a)
      (preimageCocycle g.left (ρ'.determinantCocycle j' N')) U'}
    (he'c₁ : ∀ J, e'₁.1 ⟨⟨⟨d' + b, hd d'⟩⟩, J⟩ = restrictFun inf_le_left
      ((Grassmannian.blockMatrix M' b * G.map (algebraMap k Γ(X.left, U'))).submatrix id J).det)
    (u : Γ(X.left, T))
    (hu : (pulledDeterminantLine j f).presheaf.map (homOfLE hT').op
        (show Γ(pulledDeterminantLine j f, U') from e₁) =
      u • (pulledDeterminantLine j f).presheaf.map (homOfLE hT).op
        (show Γ(pulledDeterminantLine j f, U) from e)) :
    (pulledDeterminantLine j' g).presheaf.map (homOfLE hT').op
        (show Γ(pulledDeterminantLine j' g, U') from e'₁) =
      u • (pulledDeterminantLine j' g).presheaf.map (homOfLE hT).op
        (show Γ(pulledDeterminantLine j' g, U) from e') := by
  obtain hsub | hnt := subsingleton_or_nontrivial Γ(X.left, T)
  · have : Subsingleton Γ(pulledDeterminantLine j' g, T) := Module.subsingleton Γ(X.left, T) _
    exact Subsingleton.elim _ _
  obtain ⟨hdd, a, -, hg⟩ := exists_mul_eq_of_chartPoint_eq (hM.map hTaff hT) (hM'.map hTaff hT')
  subst hdd
  have key : ∀ {V : X.left.Opens} (hV : T ≤ V) {n : ℕ} {ι : Type u}
      (A : Matrix (Fin n) ι Γ(X.left, V)) (J : Fin n → ι),
      restrictFun hV (A.submatrix id J).det = ((A.map (restrictFun hV)).submatrix id J).det := by
    intro V hV n ι A J
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.submatrix_map]
  have hu' := map_eq_smul_of_minors hM hec hec₁ hT hT' a.det fun J => by
    rw [key, key, hg, Matrix.submatrix_mul _ _ id id J Function.bijective_id,
      Matrix.submatrix_id_id, Matrix.det_mul]
  obtain rfl : a.det = u := (he T hT).1 (hu'.symm.trans hu)
  have hmap : ∀ (V : X.left.Opens) (hV : T ≤ V),
      (G.map (algebraMap k Γ(X.left, V))).map (restrictFun hV) =
        G.map (algebraMap k Γ(X.left, T)) := fun V hV => by
    rw [Matrix.map_map]
    exact congrArg G.map (funext fun c => (restrictSections X hV).commutes c)
  refine map_eq_smul_of_minors hgM he'c he'c₁ hT hT' _ fun J => ?_
  rw [key, key, Matrix.map_mul, Matrix.map_mul, blockMatrix_map, blockMatrix_map, hmap, hmap, hg,
    det_blockMatrix_mul]

variable [CharZero k]

/-- **The determinant class pulls back along a block map to the determinant class.** -/
theorem chernClass_pulledDeterminantLine_of_isBlockMap (hi : IsBlockMap ρ j N G hd hG i)
    (hunit : ∀ {R : Type u} [CommRing R] [Algebra k R] (d : Fin (Fintype.card (ρ.Slots j N) + 1))
      (M : Matrix (Fin d) (ρ.Slots j N) R) (J : Fin d → ρ.Slots j N),
      IsUnit (M.submatrix id J).det → ∃ J', IsUnit
        ((Grassmannian.blockMatrix M b * G.map (algebraMap k R)).submatrix id J').det) :
    chernClass (ρ.latticeAmbient N k) (pulledDeterminantLine j' i)
        (hasFrames_pulledDeterminantLine j' _) =
      ρ.determinantClass j N := by
  classical
  let X := ρ.latticeAmbient N k
  let U : ρ.ChartIndex j N → X.left.Opens := ρ.ambientChart j N
  let o : ∀ a b, Γ(X.left, U a ⊓ U b) := fun _ _ => 1
  let one : Γ(cocycleLine U o, ⊤) :=
    (⟨fun _ => 1, fun a b T hV ha hb => by simp [o]⟩ : cocycleSections U o ⊤)
  have hone : IsFrame (X := X) (cocycleLine U o) one :=
    isFrame_of_isUnit_components (ρ.iSup_ambientChart j N) (fun _ => rfl)
      (fun a b c T _ _ _ => by simp [o]) _ fun _ => isUnit_one
  have hL' : HasFrames (cocycleLine U o) := fun _ => ⟨⊤, trivial, _, hone⟩
  have hzero : chernClass X (cocycleLine U o) hL' = 0 :=
    (add_eq_left (a := chernClass X (cocycleLine U o) hL')).1
      (chernClass_cocycleLine_mul (g := o) (ρ.iSup_ambientChart j N) (fun _ => rfl)
        (fun a b c T _ _ _ => by simp [o]) (fun _ => rfl) (fun a b c T _ _ _ => by simp [o])
        (fun a b => one_mul _) hL' hL' hL').symm
  choose W hW hxW _ d M hM using fun x : X.left =>
    exists_chartPoint_near j (𝟙 X) (W := ⊤) (x := x) trivial
  choose e he hec using fun x => exists_frame_chartPoint (hM x)
  have hM' : ∀ x, IsMatrixOn i (hW x) ⟨d x + b, hd (d x)⟩
      (Grassmannian.blockMatrix (M x) b * G.map (algebraMap k Γ(X.left, W x))) := fun x => by
    obtain ⟨J, hJ, -⟩ := hM x
    obtain ⟨J', hJ'⟩ := hunit (d x) (M x) J hJ
    simpa only [Category.id_comp] using (hM x).comp_blockMap hi J' hJ'
  choose e'' he'' he''c using fun x => exists_frame_chartPoint (hM' x)
  have h : chernClass X (pulledDeterminantLine j' i) (hasFrames_pulledDeterminantLine j' i) =
      chernClass X (pulledDeterminantLine j (𝟙 X)) (hasFrames_pulledDeterminantLine j _) +
        chernClass X (cocycleLine U o) hL' := by
    refine chernClass_eq_add_of_frames (U := W)
      (eq_top_iff.2 fun x _ => Opens.mem_iSup.2 ⟨x, hxW x⟩)
      (e := fun x => show Γ(pulledDeterminantLine j (𝟙 X), W x) from e x)
      (e' := fun x => (cocycleLine U o).presheaf.map (homOfLE le_top).op one)
      (e'' := fun x => show Γ(pulledDeterminantLine j' i, W x) from e'' x)
      he (fun x => hone.map le_top) ?_ he'' _ _ _
    intro x x' T hT hT' hTaff u v hu hv
    have hv1 : v = 1 := by
      refine (hone T le_top).1 ?_
      dsimp only at hv
      rw [map_map_sections, map_map_sections] at hv
      show v • (cocycleLine U o).presheaf.map _ _ = (1 : Γ(X.left, T)) • _
      rw [one_smul]
      exact hv.symm
    rw [hv1, mul_one]
    exact map_eq_smul_comp_blockMap hT hT' hTaff (hM x) (hM x') (hM' x) (he x) (hec x) (hec x')
      (he''c x) (he''c x') u hu
  rw [hzero, add_zero] at h
  rw [ρ.determinantClass_eq]
  exact h

/-- **The determinant class of level `N + 1` pulls back to that of level `N`.** -/
theorem chernClass_pulledDeterminantLine_ambientInclusion :
    chernClass (ρ.latticeAmbient N k) (pulledDeterminantLine j (ρ.ambientInclusion N k))
        (hasFrames_pulledDeterminantLine j _) =
      ρ.determinantClass j N := by
  refine chernClass_pulledDeterminantLine_of_isBlockMap ρ j N (ρ' := ρ) (j' := j)
    (hd := ρ.add_size_lt N j) (hG := ρ.slotMatrix_rightInverse j N k)
    ⟨(ρ.factorInclusion j N k).left, ρ.ambientInclusion_factor N k j,
      fun d => ρ.latticeFactorι_factorInclusion N k j d⟩ fun {R} _ _ d M J h =>
    ⟨succColumns ρ N J, ?_⟩
  have hslot : (ρ.slotMatrix j N k).map (algebraMap k R) = ρ.slotMatrix j N R := by
    ext x y
    simp [MatrixRealisation.slotMatrix, apply_ite (algebraMap k R)]
  rw [hslot, det_succColumns]
  exact h

end LanglandsSatake

end
