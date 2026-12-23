import Canon.LanglandsSatake.GraphComposition
import Canon.Lemmas.LanglandsSatake.Fibre.ProductMaps
import Canon.Lemmas.LanglandsSatake.Fibre.SumHom
import Canon.Lemmas.LanglandsSatake.GraphMinors

/-!
# Adding a subspace to the target of a graph

Let `P` be an invertible matrix from `K^κ` to `K^μ × K^ν` and `Q` one from `K^ι` to itself.  A
graph from `K^ι` to `K^μ` and a subspace of `K^ν` give a graph from `K^ι` to `K^κ`: the direct sum
in these coordinates.  This is a closed immersion of schemes, as a relation is a graph exactly
when its direct sum with a subspace of the target is one, and the image of a subspace under the
sum is the sum of the image with the added subspace.

## Main definitions

* `LanglandsSatake.graphSum`: the morphism.

## Main results

* `LanglandsSatake.isClosedImmersion_graphSum`, `LanglandsSatake.graphSum_ι`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement Grassmannian
open scoped Matrix

namespace LanglandsSatake

variable {K : Type u} [CommRing K] {ι μ ν κ : Type u} [Fintype ι] [Fintype μ] [Fintype ν]
  [Fintype κ] [DecidableEq ι] [DecidableEq μ] [DecidableEq ν] [DecidableEq κ]

section Matrix

variable {A : Type u} [CommRing A] (Q : Matrix ι ι A) (P : Matrix (μ ⊕ ν) κ A)

/-- The coordinates of the graph: `Q` on the source and `P` on the target. -/
def graphSumMatrix : Matrix ((ι ⊕ μ) ⊕ ν) (ι ⊕ κ) A :=
  (Matrix.fromBlocks Q 0 0 P).submatrix (Equiv.sumAssoc ι μ ν) id

omit [Fintype μ] [Fintype ν] [DecidableEq ι] [DecidableEq μ] [DecidableEq ν] [DecidableEq κ] in
/-- The coordinates of a pair. -/
theorem graphSumMatrix_mulVec (α : ι → A) (γ : κ → A) :
    graphSumMatrix Q P *ᵥ Sum.elim α γ =
      Sum.elim (Sum.elim (Q *ᵥ α) ((P *ᵥ γ) ∘ Sum.inl)) ((P *ᵥ γ) ∘ Sum.inr) := by
  funext i
  have h : Matrix.fromBlocks Q 0 0 P *ᵥ Sum.elim α γ = Sum.elim (Q *ᵥ α) (P *ᵥ γ) := by
    simp [Matrix.fromBlocks_mulVec]
  refine Eq.trans (congrFun h (Equiv.sumAssoc ι μ ν i)) ?_
  rcases i with (i | i) | i <;> rfl

variable {Q P} {E : Matrix ι ι A} {D : Matrix κ (μ ⊕ ν) A}

/-- The coordinates of the graph are invertible. -/
theorem graphSumMatrix_inverse (hQE : Q * E = 1) (hEQ : E * Q = 1) (hPD : P * D = 1)
    (hDP : D * P = 1) :
    ∃ D' : Matrix (ι ⊕ κ) ((ι ⊕ μ) ⊕ ν) A,
      graphSumMatrix Q P * D' = 1 ∧ D' * graphSumMatrix Q P = 1 := by
  refine ⟨(Matrix.fromBlocks E 0 0 D).submatrix id (Equiv.sumAssoc ι μ ν), ?_, ?_⟩
  · rw [graphSumMatrix, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.fromBlocks_multiply, hQE, hPD]
    simp [Matrix.fromBlocks_one]
  · rw [graphSumMatrix, ← Matrix.submatrix_mul _ _ id (Equiv.sumAssoc ι μ ν) id
      (Equiv.bijective _), Matrix.fromBlocks_multiply, hEQ, hDP]
    simp [Matrix.fromBlocks_one]

omit [DecidableEq κ] [Fintype μ] [Fintype ν] [DecidableEq μ] [DecidableEq ν] in
/-- The image of a subspace under the sum is the sum of the image with the added subspace. -/
theorem relationImage_graphSum (hQE : Q * E = 1) (NΓ : Submodule A (ι ⊕ μ → A))
    (NX : Submodule A (ν → A)) (V : Submodule A (ι → A)) :
    relationImage (splitEquations (graphSumMatrix Q P) NΓ NX) (V.comap Q.mulVecLin) =
      splitEquations P (relationImage NΓ V) NX := by
  ext η
  simp only [mem_relationImage, mem_splitEquations, graphSumMatrix_mulVec, Sum.elim_comp_inl,
    Sum.elim_comp_inr, Submodule.mem_comap, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨ζ, hζ, h₁, h₂⟩
    exact ⟨⟨_, hζ, h₁⟩, h₂⟩
  · rintro ⟨⟨ζ, hζ, h₁⟩, h₂⟩
    have e : Q *ᵥ (E *ᵥ ζ) = ζ := by rw [Matrix.mulVec_mulVec, hQE, Matrix.one_mulVec]
    exact ⟨E *ᵥ ζ, by rwa [e], by rwa [e], h₂⟩

/-- The two conditions on the equations of a graph: no form on the first space alone vanishes on
it, and every form on the first space extends. -/
def IsGraphEquations (N : Submodule A (ι ⊕ κ → A)) : Prop :=
  (∀ α : ι → A, Sum.elim α 0 ∈ N → α = 0) ∧ ∀ α : ι → A, ∃ γ, Sum.elim α γ ∈ N

omit [DecidableEq κ] in
/-- A relation is a graph exactly when its sum with a subspace of the target is one. -/
theorem isGraphEquations_graphSum (hQE : Q * E = 1) (hEQ : E * Q = 1) (hPD : P * D = 1)
    (NΓ : Submodule A (ι ⊕ μ → A)) (NX : Submodule A (ν → A)) :
    IsGraphEquations (splitEquations (graphSumMatrix Q P) NΓ NX) ↔ IsGraphEquations NΓ := by
  simp only [IsGraphEquations, mem_splitEquations, graphSumMatrix_mulVec, Sum.elim_comp_inl,
    Sum.elim_comp_inr]
  have eQ : ∀ α, Q *ᵥ (E *ᵥ α) = α := fun α => by
    rw [Matrix.mulVec_mulVec, hQE, Matrix.one_mulVec]
  have eP : ∀ w, P *ᵥ (D *ᵥ w) = w := fun w => by
    rw [Matrix.mulVec_mulVec, hPD, Matrix.one_mulVec]
  have einj : ∀ α, Q *ᵥ α = 0 → α = 0 := fun α h => by
    have := congrArg (E *ᵥ ·) h
    simpa [Matrix.mulVec_mulVec, hEQ] using this
  constructor
  · rintro ⟨hinj, hsurj⟩
    refine ⟨fun α hα => ?_, fun α => ?_⟩
    · have := hinj (E *ᵥ α) ⟨by simpa [eQ] using hα, by simp⟩
      rw [← eQ α, this, Matrix.mulVec_zero]
    · obtain ⟨γ, h, -⟩ := hsurj (E *ᵥ α)
      exact ⟨_, by simpa [eQ] using h⟩
  · rintro ⟨hinj, hsurj⟩
    refine ⟨fun α hα => einj α (hinj _ (by simpa using hα.1)), fun α => ?_⟩
    obtain ⟨γ, h⟩ := hsurj (Q *ᵥ α)
    exact ⟨D *ᵥ Sum.elim γ 0, by simpa [eP] using h, by simp [eP]⟩

end Matrix

omit [DecidableEq μ] [DecidableEq ν] [DecidableEq κ] [Fintype μ] [Fintype ν] in
/-- Over a field a point lies among the graphs exactly when its equations are those of a graph. -/
theorem mem_graphOpens_iff_isGraphEquations {F : Type u} [Field F] [Algebra K F]
    {z : Spec (CommRingCat.of F) ⟶ (latticeFactor K (ι ⊕ κ)).left}
    {N : Submodule F (ι ⊕ κ → F)} (hz : IsPointOf z N) (p : PrimeSpectrum F) :
    z p ∈ graphOpens K ι κ ↔ IsGraphEquations N := by
  classical
  obtain ⟨d, φ, rfl, rfl⟩ := hz
  have hback : ∀ g ∉ p.asIdeal, Nonempty (Localization.Away g →ₐ[F] F) := fun g hg =>
    ⟨(IsLocalization.atUnits F (Submonoid.powers g) (S := Localization.Away g) (by
      rintro _ ⟨m, rfl⟩
      have : g ≠ 0 := fun h => hg (h ▸ p.asIdeal.zero_mem)
      exact (Ne.isUnit this).pow m)).symm.toAlgHom⟩
  constructor
  · intro hp
    obtain ⟨g, hg, G, hG⟩ := exists_away_graphMatrix φ
      (fun x => Subsingleton.elim p x ▸ hp) p
    obtain ⟨β⟩ := hback g hg
    have e := extendSubmodule_algHom β G.matrix_mul_eq_one hG
    rw [extendSubmodule_self, show G.matrix.map β = (G.map β.toRingHom).matrix from
      (G.map_matrix β.toRingHom).symm] at e
    set G' := G.map β.toRingHom
    simp only [IsGraphEquations, e, LinearMap.mem_ker, Matrix.mulVecLin_apply, GraphMatrix.matrix,
      Matrix.fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    refine ⟨fun α hα => ?_, fun α => ⟨-(G'.rightInv *ᵥ (G'.source *ᵥ α)), ?_⟩⟩
    · rw [Matrix.mulVec_zero, add_zero] at hα
      have := congrArg (G'.leftInv *ᵥ ·) hα
      simpa [Matrix.mulVec_mulVec, G'.leftInv_mul_source] using this
    · rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, G'.target_mul_rightInv, Matrix.one_mulVec,
        add_neg_cancel]
  · rintro ⟨hinj, hsurj⟩
    obtain ⟨g, hg, M₀, hM₀⟩ := (pointsEquiv K (ι ⊕ κ) d F φ).2 p
    obtain ⟨J, hJ⟩ := hM₀.exists_isUnit_minor
    obtain ⟨S₀, hS₀⟩ := exists_rightInverse hJ
    obtain ⟨β⟩ := hback g hg
    have e := extendSubmodule_algHom β hS₀ hM₀.eq_ker
    rw [extendSubmodule_self] at e
    set M := M₀.map β
    have hS : M * S₀.map β = 1 := by
      rw [← Matrix.map_mul, hS₀, Matrix.map_one _ (map_zero β) (map_one β)]
    have hker : ∀ {α γ}, Sum.elim α γ ∈ (pointsEquiv K (ι ⊕ κ) d F φ).1 ↔
        M *ᵥ Sum.elim α γ = 0 := fun {α γ} => by rw [e, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    have hli : LinearIndependent F M.row := Matrix.vecMul_injective_iff.1 fun c c' hcc => by
      have := congrArg (· ᵥ* S₀.map β) hcc
      simpa [Matrix.vecMul_vecMul, hS] using this
    have hspan : ∀ v, v ∈ Submodule.span F (Set.range M.row) ↔ ∃ c, c ᵥ* M = v := fun v => by
      rw [← range_vecMulLinear]
      rfl
    have hleft : ∃ L : Matrix ι (Fin d) F, L * M.toCols₁ = 1 := by
      have hinj' : LinearMap.ker M.toCols₁.mulVecLin = ⊥ := by
        refine LinearMap.ker_eq_bot'.2 fun α hα => hinj _ (hker.2 ?_)
        rw [← Matrix.fromCols_toCols M, Matrix.fromCols_mulVec, Sum.elim_comp_inl,
          Sum.elim_comp_inr, Matrix.mulVec_zero, add_zero]
        exact hα
      obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective _ hinj'
      refine ⟨LinearMap.toMatrix' L, ?_⟩
      rw [← LinearMap.toMatrix'_id, ← hL, LinearMap.toMatrix'_comp, ← Matrix.toLin'_apply',
        LinearMap.toMatrix'_toLin']
    obtain ⟨J₂, hJ₂⟩ := exists_minor_inr hli fun v hv h0 => by
      obtain ⟨c, rfl⟩ := (hspan v).1 hv
      suffices h : (c ᵥ* M) ∘ Sum.inl = 0 by
        rw [← Sum.elim_comp_inl_inr (c ᵥ* M), h, h0, Sum.elim_zero_zero]
      refine funext fun i => ?_
      obtain ⟨γ, hγ⟩ := hsurj (Pi.single i 1)
      have h1 : (c ᵥ* M) ⬝ᵥ Sum.elim (Pi.single i 1) γ = 0 := by
        rw [← Matrix.dotProduct_mulVec, hker.1 hγ, dotProduct_zero]
      rw [← Sum.elim_comp_inl_inr (c ᵥ* M), h0, sumElim_dotProduct_sumElim, zero_dotProduct,
        add_zero, dotProduct_single_one] at h1
      exact h1
    obtain ⟨J₁, hsub, hJ₁⟩ := exists_minor_inl hli fun f => by
      obtain ⟨L, hL⟩ := hleft
      refine ⟨_, (hspan _).2 ⟨f ᵥ* L, rfl⟩, ?_⟩
      rw [← Matrix.fromCols_toCols M, Matrix.vecMul_fromCols, Sum.elim_comp_inl,
        Matrix.vecMul_vecMul, hL, Matrix.vecMul_one]
    obtain ⟨G, hG⟩ := GraphMatrix.exists_of_minors M (J₂ := J₂) hJ₂ (J₁ := J₁)
      (fun i => hsub i) hJ₁
    exact IsPointOf.mem_graphOpens G ⟨d, φ, by rw [hG, e], rfl⟩ p

variable (Q : Matrix ι ι K) (P : Matrix (μ ⊕ ν) κ K)
  (hQ : ∃ E : Matrix ι ι K, Q * E = 1 ∧ E * Q = 1)
  (hP : ∃ D : Matrix κ (μ ⊕ ν) K, P * D = 1 ∧ D * P = 1)

omit [Fintype ν] [DecidableEq μ] [DecidableEq ν] [DecidableEq ι] [DecidableEq κ] [Fintype μ]
  [Fintype ι] [Fintype κ] in
/-- Changing scalars commutes with the coordinates of the graph. -/
theorem graphSumMatrix_map {A : Type u} [CommRing A] (f : K →+* A) :
    (graphSumMatrix Q P).map f = graphSumMatrix (Q.map f) (P.map f) := by
  rw [graphSumMatrix, graphSumMatrix, ← Matrix.submatrix_map, Matrix.fromBlocks_map,
    Matrix.map_zero _ (map_zero f), Matrix.map_zero _ (map_zero f)]

/-- The direct sum in the coordinates of the graph, on all subspaces. -/
def graphSumTotal : latticeFactor K (ι ⊕ μ) ⨯ latticeFactor K ν ⟶ latticeFactor K (ι ⊕ κ) :=
  splitHom (graphSumMatrix Q P)
    (graphSumMatrix_inverse hQ.choose_spec.1 hQ.choose_spec.2 hP.choose_spec.1 hP.choose_spec.2)

/-- The sum of two points is a graph exactly when the first is one. -/
theorem preimage_graphSumTotal (y : (latticeFactor K (ι ⊕ μ) ⨯ latticeFactor K ν).left) :
    (graphSumTotal Q P hQ hP).left y ∈ graphOpens K ι κ ↔
      (prod.fst : latticeFactor K (ι ⊕ μ) ⨯ latticeFactor K ν ⟶ _).left y ∈ graphOpens K ι μ := by
  obtain ⟨A, x, -, ⟨q, rfl⟩, i, N₁, N₂, h₁, h₂⟩ :=
    exists_nhd_isPointOf (prod.fst : latticeFactor K (ι ⊕ μ) ⨯ latticeFactor K ν ⟶ _)
      (prod.snd : latticeFactor K (ι ⊕ μ) ⨯ latticeFactor K ν ⟶ _) y
  let q' : PrimeSpectrum A := q
  let F := q'.asIdeal.ResidueField
  let s : Spec (CommRingCat.of F) ⟶ Spec A := Spec.map (CommRingCat.ofHom (algebraMap A F))
  obtain ⟨p⟩ := (inferInstance : Nonempty (PrimeSpectrum F))
  have hp : s p = q := by
    refine PrimeSpectrum.ext ?_
    change Ideal.comap (algebraMap A F) p.asIdeal = q'.asIdeal
    rw [(Ideal.eq_bot_or_top p.asIdeal).resolve_right p.2.ne_top, ← RingHom.ker_eq_comap_bot,
      Ideal.ker_algebraMap_residueField]
  have h₁' := h₁.map F
  have h₂' := h₂.map F
  rw [← Category.assoc] at h₁' h₂'
  have hout := isPointOf_splitHom (graphSumMatrix Q P)
    (graphSumMatrix_inverse hQ.choose_spec.1 hQ.choose_spec.2 hP.choose_spec.1 hP.choose_spec.2)
    h₁' h₂'
  rw [graphSumMatrix_map] at hout
  have hm : ∀ {m n : Type u} [Fintype n] [DecidableEq m] (X : Matrix m n K) (Y : Matrix n m K),
      X * Y = 1 → X.map (algebraMap K F) * Y.map (algebraMap K F) = 1 := fun X Y h => by
    rw [← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _)]
  have key := (mem_graphOpens_iff_isGraphEquations hout p).trans
    ((isGraphEquations_graphSum (hm _ _ hQ.choose_spec.1) (hm _ _ hQ.choose_spec.2)
      (hm _ _ hP.choose_spec.1) _ _).trans (mem_graphOpens_iff_isGraphEquations h₁' p).symm)
  have e : ∀ {Y : Scheme.{u}} (h : (latticeFactor K (ι ⊕ μ) ⨯ latticeFactor K ν).left ⟶ Y),
      ((s ≫ x) ≫ h) p = h (x q) := fun h => congrArg (fun w => h (x w)) hp
  rw [e, e] at key
  exact key

/-- The morphism that takes a graph and a subspace to their direct sum. -/
def graphSum : graphFactor K ι μ ⨯ latticeFactor K ν ⟶ graphFactor K ι κ :=
  liftGraphFactor (prod.map (graphFactorι K ι μ) (𝟙 _) ≫ graphSumTotal Q P hQ hP) fun x => by
    refine (preimage_graphSumTotal Q P hQ hP _).2 ?_
    change (prod.map (graphFactorι K ι μ) (𝟙 (latticeFactor K ν)) ≫ prod.fst).left x ∈ _
    rw [prod.map_fst]
    exact (Scheme.Opens.range_ι _).le ⟨_, rfl⟩

/-- The sum in the Grassmannians. -/
@[reassoc]
theorem graphSum_ι : graphSum Q P hQ hP ≫ graphFactorι K ι κ =
    prod.map (graphFactorι K ι μ) (𝟙 _) ≫ graphSumTotal Q P hQ hP :=
  liftGraphFactor_comp _ _

/-- The value of the sum at a point. -/
theorem isPointOf_graphSum {A : Type u} [CommRing A] [Algebra K A]
    {x : Spec (CommRingCat.of A) ⟶ (graphFactor K ι μ ⨯ latticeFactor K ν).left}
    {N₁ : Submodule A (ι ⊕ μ → A)} {N₂ : Submodule A (ν → A)}
    (h₁ : IsPointOf (x ≫ (prod.fst ≫ graphFactorι K ι μ).left) N₁)
    (h₂ : IsPointOf (x ≫ (prod.snd : _ ⟶ latticeFactor K ν).left) N₂) :
    IsPointOf (x ≫ (graphSum Q P hQ hP ≫ graphFactorι K ι κ).left)
      (splitEquations (graphSumMatrix (Q.map (algebraMap K A)) (P.map (algebraMap K A)))
        N₁ N₂) := by
  rw [graphSum_ι, Over.comp_left, ← Category.assoc, ← graphSumMatrix_map]
  refine isPointOf_splitHom _ _ ?_ ?_
  · rwa [Category.assoc, ← Over.comp_left, prod.map_fst]
  · rwa [Category.assoc, ← Over.comp_left, prod.map_snd, Category.comp_id]

/-- **Adding a subspace is a closed immersion.** -/
theorem isClosedImmersion_graphSum : IsClosedImmersion (graphSum Q P hQ hP).left := by
  have := isOpenImmersion_graphFactorι K ι κ
  have := isOpenImmersion_graphFactorι K ι μ
  let i := prod.map (graphFactorι K ι μ) (𝟙 (latticeFactor K ν))
  have hsq := (IsPullback.of_prod_fst_with_id (graphFactorι K ι μ) (latticeFactor K ν)).map
    (Over.forget _)
  have hi : IsOpenImmersion i.left :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hsq
      (isOpenImmersion_graphFactorι K ι μ)
  have hW : (graphSumTotal Q P hQ hP).left ⁻¹ᵁ (graphFactorι K ι κ).left.opensRange =
      i.left.opensRange := by
    refine TopologicalSpace.Opens.ext (Set.ext fun y => ?_)
    refine (Iff.of_eq (congrArg (_ ∈ ·) (Scheme.Opens.range_ι (graphOpens K ι κ)))).trans
      ((preimage_graphSumTotal Q P hQ hP y).trans ?_)
    constructor
    · intro hy
      obtain ⟨w, hw⟩ : (prod.fst : latticeFactor K (ι ⊕ μ) ⨯ latticeFactor K ν ⟶ _).left y ∈
          Set.range (graphFactorι K ι μ).left := (Scheme.Opens.range_ι _).ge hy
      obtain ⟨o, -, ho⟩ := Scheme.exists_preimage_of_isPullback hsq w y hw
      exact ⟨o, ho⟩
    · rintro ⟨o, rfl⟩
      change (prod.map (graphFactorι K ι μ) (𝟙 (latticeFactor K ν)) ≫ prod.fst).left o ∈ _
      rw [prod.map_fst]
      exact (Scheme.Opens.range_ι _).le ⟨_, rfl⟩
  have h := IsOpenImmersion.isPullback (graphSum Q P hQ hP).left i.left
    (graphFactorι K ι κ).left (graphSumTotal Q P hQ hP).left
    (congrArg Over.Hom.left (graphSum_ι Q P hQ hP)).symm hW
  exact MorphismProperty.of_isPullback h.flip (isClosedImmersion_splitHom _ _)

end LanglandsSatake
