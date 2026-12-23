import Canon.Lemmas.LanglandsSatake.Fibre.CoprimeGraph
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyChartData
import Canon.Lemmas.LanglandsSatake.Fibre.RootSplitFamily

/-!
# The family of pairs where its two roots are coprime

Over an invertible parameter `s` the graphs of lattices at `0` and jets at `s`, with a second
lattice, are a closed part of the graphs of the family.  Its map to `q` is the inclusion, and its
map to pairs is the translation of the second lattice by the jet, an isomorphism, followed by the
inclusion of the first lattice and the sum of the two lattices in the windows at the two roots.

## Main definitions

* `LanglandsSatake.coprimeTorsor`: `((M, η), V, s) ↦` (the graph, `V`, `s`).
* `LanglandsSatake.coprimeInclusion`: `(M, V, s) ↦ (M in the level B, M ⊕ V, s)`.

## Main results

* `LanglandsSatake.coprimeTorsor_familyQ`, `LanglandsSatake.coprimeTorsor_familyRootPair`.
* `LanglandsSatake.isClosedImmersion_coprimeTorsor`,
  `LanglandsSatake.isClosedImmersion_coprimeInclusion`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement Grassmannian Polynomial
open scoped Matrix

namespace LanglandsSatake

attribute [local simp] prod.lift_fst prod.lift_snd prod.lift_fst_assoc prod.lift_snd_assoc

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {R : Type u} [CommRing R] [Algebra k R] {N a B : ℕ} (hB : N + a = B) {s : R} (hs : IsUnit s)
  {r q : R[X]} (hq : IsRootMultiplier N a s r q)

/-- **The part of the graphs of the family at coprime roots**, with a second lattice. -/
def coprimeTorsor :
    ((ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)) ⨯ ρ.latticeAmbient a k) ⨯
        baseOver k R ⟶ (graphAmbient ρ a B ⨯ ρ.latticeAmbient a k) ⨯ baseOver k R :=
  insertFactor _ (rootGraph ρ hB hs hq)

/-- It is closed. -/
theorem isClosedImmersion_coprimeTorsor : IsClosedImmersion (coprimeTorsor ρ hB hs hq).left := by
  rw [coprimeTorsor, insertFactor_eq_parameterProdMap]
  exact property_parameterProdMap (rootGraph_snd ρ hB hs hq) (Category.id_comp _)
    @IsClosedImmersion (fun a b (_ : IsClosedImmersion a) (_ : IsClosedImmersion b) =>
      IsClosedImmersion.comp a b) (isClosedImmersion_rootGraph ρ hB hs hq)
    (inferInstanceAs (IsClosedImmersion (𝟙 _)))

/-- The parameter is kept. -/
theorem coprimeTorsor_snd : coprimeTorsor ρ hB hs hq ≫ prod.snd = prod.snd :=
  prod.lift_snd _ _

/-- **`q` on the coprime part** is the inclusion of the first lattice. -/
theorem coprimeTorsor_familyQ [Nontrivial R] :
    coprimeTorsor ρ hB hs hq ≫
        familyQ ρ B ((Polynomial.X - Polynomial.C s) ^ a : R[X])
          ((monic_X_sub_C s).pow a) (natDegree_rootPow s a) =
      prod.map (prod.map prod.fst (𝟙 _)) (𝟙 _) ≫ familyInclusionProd ρ hB
        (Polynomial.X ^ N : R[X]) ((Polynomial.X - Polynomial.C s) ^ a) (monic_X_pow N)
        (natDegree_X_pow N) ((monic_X_sub_C s).pow a) (natDegree_rootPow s a) := by
  have e : (prod.map (prod.map prod.fst (𝟙 _)) (𝟙 _) :
      ((ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)) ⨯ ρ.latticeAmbient a k) ⨯
        baseOver k R ⟶ _) = parameterProdMap (prod.map prod.fst (𝟙 _)) (𝟙 _) := by
    refine Limits.prod.hom_ext (Limits.prod.hom_ext ?_ ?_) ?_ <;> simp [parameterProdMap]
  rw [coprimeTorsor, e, familyQ, familyInclusionProd, insertFactor_eq_parameterProdMap,
    insertFactor_eq_parameterProdMap, insertFactor_eq_parameterProdMap,
    parameterProdMap_comp (rootGraph_snd ρ hB hs hq) (Category.id_comp _),
    parameterProdMap_comp (by rw [prod.map_snd, Category.comp_id]) (Category.id_comp _),
    rootGraph_familyLattice]

variable (r q) in
/-- **The pairs at coprime roots**: the included first lattice, and the sum of the two. -/
def coprimeInclusion [Nontrivial R] :
    (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ⨯ baseOver k R ⟶
      (ρ.latticeAmbient B k ⨯ ρ.latticeAmbient B k) ⨯ baseOver k R :=
  prod.lift (prod.lift (prod.map prod.fst (𝟙 _) ≫ familyInclusion ρ hB (Polynomial.X ^ N : R[X])
      ((Polynomial.X - Polynomial.C s) ^ a) (monic_X_pow N) (natDegree_X_pow N)
      ((monic_X_sub_C s).pow a) (natDegree_rootPow s a) ≫ prod.fst)
    (familySumAmbient ρ (slotRootSplit ρ N a B s r q)
      (fun j => (exists_inverse_slotRootSplit ρ hs hq hB j).imp fun _ e => e.1) ≫ prod.fst))
    prod.snd

/-- The pairs at coprime roots, written out; rewriting by this keeps composites syntactic. -/
private theorem coprimeInclusion_eq [Nontrivial R] :
    coprimeInclusion ρ hB hs r q hq =
      prod.lift (prod.lift (prod.map prod.fst (𝟙 _) ≫ familyInclusion ρ hB
          (Polynomial.X ^ N : R[X]) ((Polynomial.X - Polynomial.C s) ^ a) (monic_X_pow N)
          (natDegree_X_pow N) ((monic_X_sub_C s).pow a) (natDegree_rootPow s a) ≫ prod.fst)
        (familySumAmbient ρ (slotRootSplit ρ N a B s r q)
          (fun j => (exists_inverse_slotRootSplit ρ hs hq hB j).imp fun _ e => e.1) ≫ prod.fst))
        prod.snd := by
  rw [coprimeInclusion]

/-- The pairs at coprime roots are closed in those of the family. -/
theorem isClosedImmersion_coprimeInclusion [Nontrivial R] :
    IsClosedImmersion (coprimeInclusion ρ hB hs r q hq).left := by
  let π : (ρ.latticeAmbient B k ⨯ ρ.latticeAmbient B k) ⨯ baseOver k R ⟶
      ρ.latticeAmbient B k ⨯ baseOver k R := prod.map prod.snd (𝟙 _)
  have e : coprimeInclusion ρ hB hs r q hq ≫ π = familySumAmbient ρ (slotRootSplit ρ N a B s r q)
      (fun j => (exists_inverse_slotRootSplit ρ hs hq hB j).imp fun _ e => e.1) := by
    refine Limits.prod.hom_ext ?_ ?_
    · simp [coprimeInclusion, π]
    · simp [coprimeInclusion, π, familySumAmbient_snd]
  have : IsClosedImmersion ((coprimeInclusion ρ hB hs r q hq).left ≫ π.left) := by
    rw [← Over.comp_left, e]
    exact isClosedImmersion_familySumAmbient ρ _ _
  have hsep : IsSeparated (((ρ.latticeAmbient B k ⨯ ρ.latticeAmbient B k) ⨯ baseOver k R).hom) := by
    have := isClosedUnderFiniteProducts_overObj (S := Spec (CommRingCat.of k)) @IsSeparated
    have hA : IsSeparated (ρ.latticeAmbient B k).hom :=
      haveI := ρ.isProper_latticeAmbient B k; inferInstance
    exact ObjectProperty.prop_prod (MorphismProperty.overObj @IsSeparated) _ _
      (ObjectProperty.prop_prod (MorphismProperty.overObj @IsSeparated) _ _ hA hA)
      (inferInstanceAs (IsSeparated (Spec.map _)))
  have : IsSeparated π.left := by
    have : IsSeparated (π.left ≫ (ρ.latticeAmbient B k ⨯ baseOver k R).hom) := by
      rw [Over.w π]
      exact hsep
    exact IsSeparated.of_comp π.left (ρ.latticeAmbient B k ⨯ baseOver k R).hom
  exact IsClosedImmersion.of_comp _ π.left

/-- **The map to pairs on the coprime part** is the translation by the jet followed by the pairs
at coprime roots. -/
theorem coprimeTorsor_familyRootPair [Nontrivial R] :
    coprimeTorsor ρ hB hs hq ≫
        familyRootPair ρ s B ((Polynomial.X - Polynomial.C s) ^ a : R[X])
          ((monic_X_sub_C s).pow a) (natDegree_rootPow s a) =
      prod.map (shearHom (Z := ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)) prod.snd
          (fun j => ρ.jetMatrix j a) fun j => ρ.jetMatrix_rightInverse j a) (𝟙 _) ≫
        prod.map (prod.map prod.fst (𝟙 _)) (𝟙 _) ≫ coprimeInclusion ρ hB hs r q hq := by
  let m : ((ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)) ⨯ ρ.latticeAmbient a k) ⨯
      baseOver k R ⟶ (ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)) ⨯ baseOver k R :=
    prod.lift (prod.fst ≫ prod.fst) prod.snd
  have hm : coprimeTorsor ρ hB hs hq ≫ prod.lift (prod.fst ≫ prod.fst) prod.snd =
      m ≫ rootGraph ρ hB hs hq := by
    refine Limits.prod.hom_ext ?_ ?_
    · simp [coprimeTorsor, insertFactor, m]
    · simp [coprimeTorsor, insertFactor, m, rootGraph_snd]
  refine Limits.prod.hom_ext (Limits.prod.hom_ext ?_ ?_) ?_
  · have e₁ : pairShift ρ s B ≫ prod.lift (prod.fst ≫ prod.fst) prod.snd =
        (prod.lift (prod.fst ≫ prod.fst) prod.snd :
          (graphAmbient ρ a B ⨯ ρ.latticeAmbient a k) ⨯ baseOver k R ⟶ _) := by
      refine Limits.prod.hom_ext ?_ ?_ <;> simp [pairShift]
    rw [coprimeInclusion_eq]
    simp only [familyRootPair, familyPair, Category.assoc, prod.lift_fst]
    rw [reassoc_of% e₁, reassoc_of% hm, reassoc_of% rootGraph_familyLattice ρ hB hs hq]
    simp [m, shearHom]
    refine congrArg (· ≫ _) (Limits.prod.hom_ext ?_ ?_) <;> simp
  swap
  · rw [coprimeInclusion_eq]
    simp [familyRootPair, familyPair, pairShift, coprimeTorsor, insertFactor, shearHom]
  refine latticeAmbient_hom_ext ρ fun j => ?_
  refine over_hom_ext_of_points (fun A x => ∃ (_ : Algebra k A) (M : Submodule A (ρ.Slots j N → A))
    (V : Submodule A (ρ.Slots j a → A)),
      IsPointOf (x ≫ (m ≫ prod.fst ≫ prod.fst ≫ latticeProj ρ N j).left) M ∧
        IsPointOf (x ≫ (prod.fst ≫ prod.snd ≫ latticeProj ρ a j).left) V)
    (fun y => exists_nhd_isPointOf _ _ y) ?_
  rintro A x ⟨i, M, V, hM, hV⟩
  have hb : x ≫ _ = Spec.map (CommRingCat.ofHom (algebraMap k A)) :=
    (comp_left_comp_hom _ x).symm.trans hV.comp_hom
  obtain ⟨iR, iT, hxs⟩ := exists_algebra_of_point (k := k) (K := R) (m ≫ prod.snd) hb
  obtain ⟨iJ, iT', hxj⟩ := exists_algebra_of_point (k := k) (K := JetAlgebra k H (2 * a))
    (prod.fst ≫ prod.fst ≫ prod.snd) hb
  let φ : JetAlgebra k H (2 * a) →ₐ[k] A := IsScalarTower.toAlgHom k _ A
  have hxj' : x ≫ (m ≫ prod.fst ≫ prod.snd).left =
      Spec.map (CommRingCat.ofHom φ.toRingHom) := by
    rw [prod.lift_fst_assoc, Category.assoc]
    exact hxj
  have hw := isPointOf_rootShift ρ a s j (x := x)
    (g := (prod.map prod.snd (𝟙 _) : ((ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)) ⨯
      ρ.latticeAmbient a k) ⨯ baseOver k R ⟶ ρ.latticeAmbient a k ⨯ baseOver k R))
    (by rw [prod.map_snd, Category.comp_id]; simpa only [m, prod.lift_snd] using hxs)
    (V := V) (by rw [prod.map_fst_assoc]; exact hV)
  have act := isPointOf_rootGraph_act ρ hB hs hq φ (g := m) (x := x) hxs hxj' j hM
    (v := prod.map prod.snd (𝟙 _) ≫ rootShift ρ a s ≫ prod.fst)
    (by simpa only [Category.assoc] using hw)
  have hcancel : (V.comap (slotTranslation ρ a (algebraMap R A (-s)) j).mulVecLin).comap
      (slotTranslation ρ a (algebraMap R A s) j).mulVecLin = V := by
    rw [← Submodule.comap_comp, ← Matrix.mulVecLin_mul, map_neg,
      show slotTranslation ρ a (-algebraMap R A s) j * slotTranslation ρ a (algebraMap R A s) j =
          1 by simpa using slotTranslation_mul_neg ρ (N := a) (-algebraMap R A s) j,
      Matrix.mulVecLin_one, Submodule.comap_id]
  rw [hcancel] at act
  have eL : (coprimeTorsor ρ hB hs hq ≫
      familyRootPair ρ s B ((Polynomial.X - Polynomial.C s) ^ a : R[X])
        ((monic_X_sub_C s).pow a) (natDegree_rootPow s a)) ≫ prod.fst ≫ prod.snd ≫
          latticeProj ρ B j =
      prod.lift (m ≫ rootGraph ρ hB hs hq ≫ prod.fst)
        (prod.map prod.snd (𝟙 _) ≫ rootShift ρ a s ≫ prod.fst) ≫ graphAct ρ a B ≫
          latticeProj ρ B j := by
    have h₂ : coprimeTorsor ρ hB hs hq ≫ prod.map prod.snd (𝟙 _) = prod.map prod.snd (𝟙 _) := by
      refine Limits.prod.hom_ext ?_ ?_ <;> simp [coprimeTorsor, insertFactor]
    have h₁ : coprimeTorsor ρ hB hs hq ≫ prod.fst ≫ prod.fst =
        m ≫ rootGraph ρ hB hs hq ≫ prod.fst := by
      simp [coprimeTorsor, insertFactor, m]
    simp only [familyRootPair, familyPair, pairShift, Category.assoc, prod.lift_fst_assoc,
      prod.lift_snd_assoc, prod.comp_lift_assoc, h₁, reassoc_of% h₂]
  let τ := prod.map (shearHom (Z := ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)) prod.snd
    (fun j => ρ.jetMatrix j a) fun j => ρ.jetMatrix_rightInverse j a) (𝟙 (baseOver k R))
  let g := τ ≫ prod.map (prod.map prod.fst (𝟙 _)) (𝟙 _)
  have eR : (τ ≫ prod.map (prod.map prod.fst (𝟙 _)) (𝟙 _) ≫
      coprimeInclusion ρ hB hs r q hq) ≫ prod.fst ≫ prod.snd ≫ latticeProj ρ B j =
        g ≫ familySumAmbient ρ (slotRootSplit ρ N a B s r q)
          (fun j => (exists_inverse_slotRootSplit ρ hs hq hB j).imp fun _ e => e.1) ≫ prod.fst ≫
            latticeProj ρ B j := by
    rw [coprimeInclusion_eq]
    simp only [g, Category.assoc, prod.lift_fst_assoc, prod.lift_snd_assoc]
  rw [← eL] at act
  simp only [Category.assoc] at act eR ⊢
  rw [eR]
  refine act.unique (isPointOf_familySumAmbient ρ (slotRootSplit ρ N a B s r q) _ j ?_ ?_ ?_)
  · simpa [g, τ, m, shearHom] using hxs
  · simpa [g, τ, m, shearHom] using hM
  · have h := isPointOf_latticeShear ρ (K := JetAlgebra k H (2 * a))
      (prod.fst ≫ prod.fst ≫ prod.snd) (prod.fst ≫ prod.snd) (fun j => ρ.jetMatrix j a)
      (fun j => ρ.jetMatrix_rightInverse j a) j hxj
      (V := V) (by rw [Category.assoc]; exact hV)
    have e : g ≫ prod.fst ≫ prod.snd ≫ latticeProj ρ a j =
        latticeShear ρ (K := JetAlgebra k H (2 * a)) (prod.fst ≫ prod.fst ≫ prod.snd)
          (prod.fst ≫ prod.snd) (fun j => ρ.jetMatrix j a)
          (fun j => ρ.jetMatrix_rightInverse j a) ≫ latticeProj ρ a j := by
      simp only [g, τ, shearHom, Category.assoc, prod.map_fst_assoc, prod.map_snd_assoc,
        Category.id_comp, prod.lift_snd_assoc, latticeShear, prod.comp_lift_assoc]
      rfl
    rw [e]
    exact h

end LanglandsSatake

end
