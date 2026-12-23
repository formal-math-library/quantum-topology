import Canon.Lemmas.LanglandsSatake.Fibre.FramePairing
import Canon.Lemmas.LanglandsSatake.Fibre.MinorFrames
import Canon.Lemmas.LanglandsSatake.GraphComposition.FactorPoints

/-!
# The determinant class of a sum of windows

Let a morphism to a lattice ambient be, in one factor, the sum of two others placed by a matrix
`G` with a right inverse: on points, the rows of `[M₁ 0; 0 M₂] G`.  Its minors change by the
product of the two changes of basis, so the determinant line pulled back pairs frames of the two
pulled lines to frames, and its class is the sum of their classes.  At coprime roots this makes
the class of the determinant line a derivation for the fusion of two lattices.

## Main definitions

* `LanglandsSatake.blockRows`: the matrix `[M₁ 0; 0 M₂]` with rows numbered.
* `LanglandsSatake.IsSplitMap`: the hypothesis on the values.

## Main results

* `LanglandsSatake.isSplitMap_of_isPointOf`: it holds when the equations are those of the sum.
* `LanglandsSatake.chernClass_pulledDeterminantLine_split`: the classes add.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace ClassicalLanglands DerivedGeometry
  LanglandsStatement
open scoped Matrix

namespace LanglandsSatake

section Matrices

variable {R : Type*} [CommRing R] {ι ι' κ : Type*} {m n : ℕ}

/-- The block matrix of two matrices, its rows numbered. -/
def blockRows (M₁ : Matrix (Fin m) ι R) (M₂ : Matrix (Fin n) ι' R) :
    Matrix (Fin (m + n)) (ι ⊕ ι') R :=
  (Matrix.fromBlocks M₁ 0 0 M₂).submatrix finSumFinEquiv.symm id

/-- Changes of basis in the two blocks are one change of basis. -/
theorem blockRows_mul [Fintype ι] [Fintype ι'] (g : Matrix (Fin m) (Fin m) R)
    (g' : Matrix (Fin n) (Fin n) R) (M₁ : Matrix (Fin m) ι R) (M₂ : Matrix (Fin n) ι' R) :
    blockRows (g * M₁) (g' * M₂) =
      (Matrix.fromBlocks g 0 0 g').submatrix finSumFinEquiv.symm finSumFinEquiv.symm *
        blockRows M₁ M₂ := by
  rw [blockRows, blockRows, ← Matrix.submatrix_mul _ _ _ _ _ finSumFinEquiv.symm.bijective,
    Matrix.fromBlocks_multiply]
  simp

/-- The minors change by the product of the determinants. -/
theorem det_blockRows_mul [Fintype ι] [Fintype ι'] (g : Matrix (Fin m) (Fin m) R)
    (g' : Matrix (Fin n) (Fin n) R) (M₁ : Matrix (Fin m) ι R) (M₂ : Matrix (Fin n) ι' R)
    (G : Matrix (ι ⊕ ι') κ R) (J : Fin (m + n) → κ) :
    ((blockRows (g * M₁) (g' * M₂) * G).submatrix id J).det =
      g.det * g'.det * ((blockRows M₁ M₂ * G).submatrix id J).det := by
  rw [blockRows_mul, Matrix.mul_assoc, Matrix.submatrix_mul _ _ id id J Function.bijective_id,
    Matrix.submatrix_id_id, Matrix.det_mul, Matrix.det_submatrix_equiv_self,
    Matrix.det_fromBlocks_zero₂₁]

/-- Block matrices of matrices with right inverses have right inverses. -/
theorem exists_rightInverse_blockRows [Fintype ι] [Fintype ι'] [Fintype κ] [DecidableEq ι]
    [DecidableEq ι'] {M₁ : Matrix (Fin m) ι R} {M₂ : Matrix (Fin n) ι' R}
    (h₁ : ∃ S : Matrix ι (Fin m) R, M₁ * S = 1) (h₂ : ∃ S : Matrix ι' (Fin n) R, M₂ * S = 1)
    {G : Matrix (ι ⊕ ι') κ R} (hG : ∃ D : Matrix κ (ι ⊕ ι') R, G * D = 1) :
    ∃ S : Matrix κ (Fin (m + n)) R, blockRows M₁ M₂ * G * S = 1 := by
  obtain ⟨S₁, h₁⟩ := h₁
  obtain ⟨S₂, h₂⟩ := h₂
  obtain ⟨D, hD⟩ := hG
  refine ⟨D * (Matrix.fromBlocks S₁ 0 0 S₂).submatrix id finSumFinEquiv.symm, ?_⟩
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc G, hD, Matrix.one_mul, blockRows,
    ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.fromBlocks_multiply]
  simp [h₁, h₂]

/-- Restriction of scalars commutes with taking blocks. -/
theorem map_blockRows {S : Type*} [CommRing S] (φ : R →+* S) (M₁ : Matrix (Fin m) ι R)
    (M₂ : Matrix (Fin n) ι' R) :
    (blockRows M₁ M₂).map φ = blockRows (M₁.map φ) (M₂.map φ) := by
  rw [blockRows, blockRows, ← Matrix.submatrix_map, Matrix.fromBlocks_map, Matrix.map_zero _
    (map_zero φ), Matrix.map_zero _ (map_zero φ)]

/-- The kernel of the placed blocks. -/
theorem mem_ker_blockRows [Fintype ι] [Fintype ι'] [Fintype κ] {M₁ : Matrix (Fin m) ι R}
    {M₂ : Matrix (Fin n) ι' R} {G : Matrix (ι ⊕ ι') κ R} {v : κ → R} :
    v ∈ LinearMap.ker (blockRows M₁ M₂ * G).mulVecLin ↔
      (G *ᵥ v) ∘ Sum.inl ∈ LinearMap.ker M₁.mulVecLin ∧
        (G *ᵥ v) ∘ Sum.inr ∈ LinearMap.ker M₂.mulVecLin := by
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, blockRows]
  have h : (Matrix.fromBlocks M₁ 0 0 M₂).submatrix finSumFinEquiv.symm id *ᵥ (G *ᵥ v) =
      (Matrix.fromBlocks M₁ 0 0 M₂ *ᵥ (G *ᵥ v)) ∘ finSumFinEquiv.symm := rfl
  rw [h, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, zero_add]
  simp only [funext_iff, Function.comp_apply, Pi.zero_apply]
  refine ⟨fun hv => ⟨fun i => ?_, fun i => ?_⟩, fun hv i => ?_⟩
  · simpa using hv (finSumFinEquiv (Sum.inl i))
  · simpa using hv (finSumFinEquiv (Sum.inr i))
  · rcases finSumFinEquiv.symm i with i | i
    exacts [hv.1 i, hv.2 i]

end Matrices

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {j : Fin ρ.count} {a c b : ℕ} {X : Over (Spec (CommRingCat.of k))}
  {s : X ⟶ ρ.latticeAmbient a k} {r : X ⟶ ρ.latticeAmbient c k} {f : X ⟶ ρ.latticeAmbient b k}

attribute [local instance] sectionsAlgebra MatrixRealisation.isOpenImmersion_factorInjection

/-- In the factor `j` the morphism `f` is the sum of `s` and `r` placed by `G`: where `s` and `r`
are the points of `M₁` and `M₂`, it is the point of `[M₁ 0; 0 M₂] G`. -/
def IsSplitMap (j : Fin ρ.count) (s : X ⟶ ρ.latticeAmbient a k) (r : X ⟶ ρ.latticeAmbient c k)
    (f : X ⟶ ρ.latticeAmbient b k) (G : Matrix (ρ.Slots j a ⊕ ρ.Slots j c) (ρ.Slots j b) k) :
    Prop :=
  ∀ (U : X.left.Opens) (hU : IsAffineOpen U), Nontrivial Γ(X.left, U) →
    ∀ (d₁ : Fin (Fintype.card (ρ.Slots j a) + 1))
    (M₁ : Matrix (Fin d₁) (ρ.Slots j a) Γ(X.left, U))
    (d₂ : Fin (Fintype.card (ρ.Slots j c) + 1))
    (M₂ : Matrix (Fin d₂) (ρ.Slots j c) Γ(X.left, U)),
    IsMatrixOn s hU d₁ M₁ → IsMatrixOn r hU d₂ M₂ →
      ∀ J, IsUnit ((blockRows M₁ M₂ * G.map (algebraMap k Γ(X.left, U))).submatrix id J).det →
        ∃ h : (d₁ : ℕ) + d₂ < Fintype.card (ρ.Slots j b) + 1,
          IsMatrixOn f hU ⟨(d₁ : ℕ) + d₂, h⟩ (blockRows M₁ M₂ * G.map (algebraMap k Γ(X.left, U)))

/-- The point of a matrix has its kernel as equations. -/
theorem IsMatrixOn.isPointOf {U : X.left.Opens} {hU : IsAffineOpen U}
    {d : Fin (Fintype.card (ρ.Slots j a) + 1)} {M : Matrix (Fin d) (ρ.Slots j a) Γ(X.left, U)}
    (hM : IsMatrixOn s hU d M) :
    IsPointOf (A := Γ(X.left, U)) (hU.fromSpec ≫ s.left ≫ ρ.factorProjection j a)
      (LinearMap.ker M.mulVecLin) := by
  obtain ⟨J, h, hq⟩ := hM
  exact ⟨d, ⟨_, Grassmannian.point_toBase M _ one_pos _⟩, pointsEquiv_chartPoint M J h _, hq⟩

/-- A matrix with an invertible minor whose kernel is the equations of a point gives that point. -/
theorem isMatrixOn_of_isPointOf {U : X.left.Opens} {hU : IsAffineOpen U}
    {d : Fin (Fintype.card (ρ.Slots j a) + 1)} {M : Matrix (Fin d) (ρ.Slots j a) Γ(X.left, U)}
    {J : Fin d → ρ.Slots j a} (hJ : IsUnit (M.submatrix id J).det)
    (hM : IsPointOf (A := Γ(X.left, U)) (hU.fromSpec ≫ s.left ≫ ρ.factorProjection j a)
      (LinearMap.ker M.mulVecLin)) : IsMatrixOn s hU d M :=
  ⟨J, hJ, hM.unique
    ⟨d, ⟨_, Grassmannian.point_toBase M _ one_pos _⟩, pointsEquiv_chartPoint M J hJ _, rfl⟩⟩

/-- A morphism whose equations are those of the sum is split. -/
theorem isSplitMap_of_isPointOf (G : Matrix (ρ.Slots j a ⊕ ρ.Slots j c) (ρ.Slots j b) k)
    (hf : ∀ (A : Type u) [CommRing A] [Algebra k A] (x : Spec (CommRingCat.of A) ⟶ X.left)
      (V : Submodule A (ρ.Slots j a → A)) (W : Submodule A (ρ.Slots j c → A)),
      x ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k A)) →
      IsPointOf (x ≫ s.left ≫ ρ.factorProjection j a) V →
      IsPointOf (x ≫ r.left ≫ ρ.factorProjection j c) W →
      ∃ Z : Submodule A (ρ.Slots j b → A),
        IsPointOf (x ≫ f.left ≫ ρ.factorProjection j b) Z ∧
          ∀ v, v ∈ Z ↔ (G.map (algebraMap k A) *ᵥ v) ∘ Sum.inl ∈ V ∧
            (G.map (algebraMap k A) *ᵥ v) ∘ Sum.inr ∈ W) :
    IsSplitMap j s r f G := by
  intro U hU hnt d₁ M₁ d₂ M₂ h₁ h₂ J hJ
  obtain ⟨Z, hZ, hmem⟩ := hf Γ(X.left, U) hU.fromSpec _ _ (fromSpec_comp_hom X hU) h₁.isPointOf
    h₂.isPointOf
  let P := blockRows M₁ M₂ * G.map (algebraMap k Γ(X.left, U))
  have hker : Z = LinearMap.ker P.mulVecLin := Submodule.ext fun v =>
    (hmem v).trans mem_ker_blockRows.symm
  have hlt : (d₁ : ℕ) + d₂ < Fintype.card (ρ.Slots j b) + 1 := by
    refine Nat.lt_succ_of_le ?_
    by_contra hcon
    obtain ⟨i, i', hii, hne⟩ := Function.not_injective_iff.1 fun hinj : Function.Injective J => by
      have := Fintype.card_le_of_injective J hinj
      rw [Fintype.card_fin] at this
      exact hcon this
    rw [Matrix.det_zero_of_column_eq hne fun l => by simp [hii]] at hJ
    exact not_isUnit_zero hJ
  subst hker
  exact ⟨hlt, isMatrixOn_of_isPointOf (d := ⟨(d₁ : ℕ) + d₂, hlt⟩) (M := P) (J := J) hJ hZ⟩

/-- **The frames pair to frames:** where the frames of `s` and of `r` differ by `u` and `v`, those
of `f` differ by `u * v`. -/
theorem map_eq_mul_smul_of_split (G : Matrix (ρ.Slots j a ⊕ ρ.Slots j c) (ρ.Slots j b) k)
    {U U' T : X.left.Opens} (hT : T ≤ U) (hT' : T ≤ U') (hTaff : IsAffineOpen T)
    {hU : IsAffineOpen U} {hU' : IsAffineOpen U'}
    {d₁ d₁' : Fin (Fintype.card (ρ.Slots j a) + 1)}
    {M₁ : Matrix (Fin d₁) (ρ.Slots j a) Γ(X.left, U)}
    {M₁' : Matrix (Fin d₁') (ρ.Slots j a) Γ(X.left, U')}
    (h₁ : IsMatrixOn s hU d₁ M₁) (h₁' : IsMatrixOn s hU' d₁' M₁')
    {d₂ d₂' : Fin (Fintype.card (ρ.Slots j c) + 1)}
    {M₂ : Matrix (Fin d₂) (ρ.Slots j c) Γ(X.left, U)}
    {M₂' : Matrix (Fin d₂') (ρ.Slots j c) Γ(X.left, U')}
    (h₂ : IsMatrixOn r hU d₂ M₂) (h₂' : IsMatrixOn r hU' d₂' M₂')
    {h : (d₁ : ℕ) + d₂ < Fintype.card (ρ.Slots j b) + 1}
    (h₃ : IsMatrixOn f hU ⟨(d₁ : ℕ) + d₂, h⟩
      (blockRows M₁ M₂ * G.map (algebraMap k Γ(X.left, U))))
    {h' : (d₁' : ℕ) + d₂' < Fintype.card (ρ.Slots j b) + 1}
    {e : cocycleSections (fun a' => s.left ⁻¹ᵁ ρ.ambientChart j a a')
      (preimageCocycle s.left (ρ.determinantCocycle j a)) U}
    (he : IsFrame (pulledDeterminantLine j s) (show Γ(pulledDeterminantLine j s, U) from e))
    (hec : ∀ J, e.1 ⟨⟨d₁⟩, J⟩ = restrictFun inf_le_left (M₁.submatrix id J).det)
    {e₁ : cocycleSections (fun a' => s.left ⁻¹ᵁ ρ.ambientChart j a a')
      (preimageCocycle s.left (ρ.determinantCocycle j a)) U'}
    (hec₁ : ∀ J, e₁.1 ⟨⟨d₁'⟩, J⟩ = restrictFun inf_le_left (M₁'.submatrix id J).det)
    {e' : cocycleSections (fun a' => r.left ⁻¹ᵁ ρ.ambientChart j c a')
      (preimageCocycle r.left (ρ.determinantCocycle j c)) U}
    (he' : IsFrame (pulledDeterminantLine j r) (show Γ(pulledDeterminantLine j r, U) from e'))
    (he'c : ∀ J, e'.1 ⟨⟨d₂⟩, J⟩ = restrictFun inf_le_left (M₂.submatrix id J).det)
    {e'₁ : cocycleSections (fun a' => r.left ⁻¹ᵁ ρ.ambientChart j c a')
      (preimageCocycle r.left (ρ.determinantCocycle j c)) U'}
    (he'c₁ : ∀ J, e'₁.1 ⟨⟨d₂'⟩, J⟩ = restrictFun inf_le_left (M₂'.submatrix id J).det)
    {e'' : cocycleSections (fun a' => f.left ⁻¹ᵁ ρ.ambientChart j b a')
      (preimageCocycle f.left (ρ.determinantCocycle j b)) U}
    (he''c : ∀ J, e''.1 ⟨⟨⟨(d₁ : ℕ) + d₂, h⟩⟩, J⟩ = restrictFun inf_le_left
      ((blockRows M₁ M₂ * G.map (algebraMap k Γ(X.left, U))).submatrix id J).det)
    {e''₁ : cocycleSections (fun a' => f.left ⁻¹ᵁ ρ.ambientChart j b a')
      (preimageCocycle f.left (ρ.determinantCocycle j b)) U'}
    (he''c₁ : ∀ J, e''₁.1 ⟨⟨⟨(d₁' : ℕ) + d₂', h'⟩⟩, J⟩ = restrictFun inf_le_left
      ((blockRows M₁' M₂' * G.map (algebraMap k Γ(X.left, U'))).submatrix id J).det)
    (u v : Γ(X.left, T))
    (hu : (pulledDeterminantLine j s).presheaf.map (homOfLE hT').op
        (show Γ(pulledDeterminantLine j s, U') from e₁) =
      u • (pulledDeterminantLine j s).presheaf.map (homOfLE hT).op
        (show Γ(pulledDeterminantLine j s, U) from e))
    (hv : (pulledDeterminantLine j r).presheaf.map (homOfLE hT').op
        (show Γ(pulledDeterminantLine j r, U') from e'₁) =
      v • (pulledDeterminantLine j r).presheaf.map (homOfLE hT).op
        (show Γ(pulledDeterminantLine j r, U) from e')) :
    (pulledDeterminantLine j f).presheaf.map (homOfLE hT').op
        (show Γ(pulledDeterminantLine j f, U') from e''₁) =
      (u * v) • (pulledDeterminantLine j f).presheaf.map (homOfLE hT).op
        (show Γ(pulledDeterminantLine j f, U) from e'') := by
  obtain hsub | hnt := subsingleton_or_nontrivial Γ(X.left, T)
  · have : Subsingleton Γ(pulledDeterminantLine j f, T) := Module.subsingleton Γ(X.left, T) _
    exact Subsingleton.elim _ _
  obtain ⟨hd₁, g, hg, hM₁⟩ :=
    exists_mul_eq_of_chartPoint_eq (h₁.map hTaff hT) (h₁'.map hTaff hT')
  obtain ⟨hd₂, g', hg', hM₂⟩ :=
    exists_mul_eq_of_chartPoint_eq (h₂.map hTaff hT) (h₂'.map hTaff hT')
  subst hd₁ hd₂
  have key : ∀ {n : ℕ} {ι : Type u} (g : Matrix (Fin n) (Fin n) Γ(X.left, T))
      {A : Matrix (Fin n) ι Γ(X.left, U)} {B : Matrix (Fin n) ι Γ(X.left, U')},
      B.map (restrictFun hT') = g * A.map (restrictFun hT) → ∀ J,
        restrictFun hT' (B.submatrix id J).det =
          g.det * restrictFun hT (A.submatrix id J).det := by
    intro n ι g A B hAB J
    rw [RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
      ← Matrix.submatrix_map, ← Matrix.submatrix_map, hAB,
      Matrix.submatrix_mul _ _ id id J Function.bijective_id, Matrix.submatrix_id_id,
      Matrix.det_mul]
  have hu' := map_eq_smul_of_minors h₁ hec hec₁ hT hT' g.det (key g hM₁)
  have hv' := map_eq_smul_of_minors h₂ he'c he'c₁ hT hT' g'.det (key g' hM₂)
  obtain rfl : g.det = u := (he T hT).1 (hu'.symm.trans hu)
  obtain rfl : g'.det = v := (he' T hT).1 (hv'.symm.trans hv)
  refine map_eq_smul_of_minors h₃ he''c he''c₁ hT hT' _ fun J => ?_
  have hmap : ∀ (V : X.left.Opens) (hV : T ≤ V),
      (G.map (algebraMap k Γ(X.left, V))).map (restrictFun hV) =
        G.map (algebraMap k Γ(X.left, T)) := fun V hV => by
    rw [Matrix.map_map]
    exact congrArg G.map (funext fun c => (restrictSections X hV).commutes c)
  rw [RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
    ← Matrix.submatrix_map, ← Matrix.submatrix_map, Matrix.map_mul, Matrix.map_mul, map_blockRows,
    map_blockRows, hmap, hmap, hM₁, hM₂, det_blockRows_mul]

variable (j) [CharZero k]

/-- **The classes of the pulled determinant lines add.** -/
theorem chernClass_pulledDeterminantLine_split
    (G : Matrix (ρ.Slots j a ⊕ ρ.Slots j c) (ρ.Slots j b) k)
    (hG : ∃ D : Matrix (ρ.Slots j b) (ρ.Slots j a ⊕ ρ.Slots j c) k, G * D = 1)
    (hf : IsSplitMap j s r f G) :
    chernClass X (pulledDeterminantLine j f) (hasFrames_pulledDeterminantLine j f) =
      chernClass X (pulledDeterminantLine j s) (hasFrames_pulledDeterminantLine j s) +
        chernClass X (pulledDeterminantLine j r) (hasFrames_pulledDeterminantLine j r) := by
  classical
  have near : ∀ x : X.left, ∃ (U : X.left.Opens) (hU : IsAffineOpen U) (_ : x ∈ U)
      (d₁ : Fin (Fintype.card (ρ.Slots j a) + 1))
      (M₁ : Matrix (Fin d₁) (ρ.Slots j a) Γ(X.left, U))
      (d₂ : Fin (Fintype.card (ρ.Slots j c) + 1))
      (M₂ : Matrix (Fin d₂) (ρ.Slots j c) Γ(X.left, U))
      (h : (d₁ : ℕ) + d₂ < Fintype.card (ρ.Slots j b) + 1),
      IsMatrixOn s hU d₁ M₁ ∧ IsMatrixOn r hU d₂ M₂ ∧
        IsMatrixOn f hU ⟨(d₁ : ℕ) + d₂, h⟩
          (blockRows M₁ M₂ * G.map (algebraMap k Γ(X.left, U))) := by
    intro x
    obtain ⟨U, hU, hxU, -, d₁, M₁, h₁⟩ := exists_chartPoint_near j s (W := ⊤) (x := x) trivial
    obtain ⟨U', hU', hxU', hle, d₂, M₂, h₂⟩ := exists_chartPoint_near j r (W := U) (x := x) hxU
    have h₁' := h₁.map hU' hle
    obtain ⟨J₁, hJ₁, -⟩ := id h₁'
    obtain ⟨J₂, hJ₂, -⟩ := id h₂
    obtain ⟨D, hD⟩ := hG
    obtain ⟨S, hS⟩ := exists_rightInverse_blockRows (Grassmannian.exists_rightInverse hJ₁)
      (Grassmannian.exists_rightInverse hJ₂) (G := G.map (algebraMap k Γ(X.left, U')))
      ⟨D.map (algebraMap k Γ(X.left, U')), by
        rw [← Matrix.map_mul, hD, Matrix.map_one _ (map_zero _) (map_one _)]⟩
    obtain ⟨y, hy⟩ : x ∈ Set.range hU'.fromSpec := hU'.range_fromSpec.ge hxU'
    obtain ⟨J, hJ⟩ := Grassmannian.exists_minor_notMem hS y.asIdeal y.isPrime.ne_top
    let m := ((blockRows (M₁.map (restrictFun hle)) M₂ *
      G.map (algebraMap k Γ(X.left, U'))).submatrix id J).det
    have hTU : X.left.basicOpen m ≤ U' := X.left.basicOpen_le m
    have hT : IsAffineOpen (X.left.basicOpen m) := hU'.basicOpen m
    have hxT : x ∈ X.left.basicOpen m := by
      rw [← hy, ← Scheme.Hom.mem_preimage, hU'.fromSpec_preimage_basicOpen]
      exact hJ
    have h₁'' := h₁'.map hT hTU
    have h₂' := h₂.map hT hTU
    have hmap : (blockRows ((M₁.map (restrictFun hle)).map (restrictFun hTU))
        (M₂.map (restrictFun hTU)) * G.map (algebraMap k Γ(X.left, X.left.basicOpen m))) =
        (blockRows (M₁.map (restrictFun hle)) M₂ * G.map (algebraMap k Γ(X.left, U'))).map
          (restrictFun hTU) := by
      rw [Matrix.map_mul, map_blockRows, Matrix.map_map]
      exact congrArg (_ * ·)
        (congrArg G.map (funext fun c => ((restrictSections X hTU).commutes c).symm))
    have : Nontrivial Γ(X.left, X.left.basicOpen m) := by
      obtain ⟨z, -⟩ : x ∈ Set.range hT.fromSpec := hT.range_fromSpec.ge hxT
      exact ⟨0, 1, fun h01 => z.isPrime.ne_top (Ideal.eq_top_iff_one _ |>.2
        (h01 ▸ z.asIdeal.zero_mem))⟩
    obtain ⟨h, h₃⟩ := hf _ hT this _ _ _ _ h₁'' h₂' J (by
      rw [hmap, Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact RingedSpace.isUnit_res_basicOpen _ m)
    exact ⟨_, hT, hxT, _, _, _, _, h, h₁'', h₂', h₃⟩
  choose U hU hxU d₁ M₁ d₂ M₂ hlt h₁ h₂ h₃ using near
  choose e he hecomp using fun x => exists_frame_chartPoint (h₁ x)
  choose e' he' he'comp using fun x => exists_frame_chartPoint (h₂ x)
  choose e'' he'' he''comp using fun x => exists_frame_chartPoint (h₃ x)
  refine chernClass_eq_add_of_frames (U := U)
    (eq_top_iff.2 fun x _ => Opens.mem_iSup.2 ⟨x, hxU x⟩)
    (e := fun x => show Γ(pulledDeterminantLine j s, U x) from e x)
    (e' := fun x => show Γ(pulledDeterminantLine j r, U x) from e' x)
    (e'' := fun x => show Γ(pulledDeterminantLine j f, U x) from e'' x) he he' ?_ he'' _ _ _
  exact fun x x' T hT hT' hTaff u v hu hv => map_eq_mul_smul_of_split G hT hT' hTaff
    (h₁ x) (h₁ x') (h₂ x) (h₂ x') (h₃ x) (he x) (hecomp x) (hecomp x') (he' x) (he'comp x)
    (he'comp x') (he''comp x) (he''comp x') u v hu hv

end LanglandsSatake

end
