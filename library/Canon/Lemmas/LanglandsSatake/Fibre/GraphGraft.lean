import Canon.Lemmas.LanglandsSatake.Fibre.FamilyAct
import Canon.Lemmas.LanglandsSatake.Fibre.SumAmbient

/-!
# Grafting graphs in families

Over `Spec R` let `G` be rows `X`, `Y` with a right inverse from the slots of a source to those of
a target and `T` an invertible matrix on the source.  The graph of `C` from the source to itself
goes to the span of `[T C X; 0 Y]`, and a subspace of the doubled source is a graph exactly when
its image is one.  So grafting is a closed immersion of the graphs over `Spec R`.

## Main definitions

* `LanglandsSatake.graftRows`, `LanglandsSatake.familyGraft`: the rows and the map.

## Main results

* `LanglandsSatake.isPointOf_familyGraft`: its values.
* `LanglandsSatake.isClosedImmersion_familyGraft`: it is a closed immersion.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement Grassmannian
open scoped Matrix

namespace LanglandsSatake

section Rows

variable {A : Type u} [CommRing A] {ι κ : Type u} [Fintype ι] [Fintype κ] [DecidableEq ι]
  {r : Type} (T : Matrix ι ι A) (G : Matrix (ι ⊕ r) κ A)

/-- The rows `[T 0; 0 X]` and `[0 Y]`, for `X`, `Y` the blocks of `G`. -/
def graftRows : Matrix ((ι ⊕ ι) ⊕ r) (ι ⊕ κ) A :=
  Matrix.fromRows (Matrix.fromBlocks T 0 0 G.toRows₁) (Matrix.fromCols 0 G.toRows₂)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem graftRows_map {B : Type u} [CommRing B] (φ : A →+* B) :
    (graftRows T G).map φ = graftRows (T.map φ) (G.map φ) := by
  ext ((i | i) | i) (j | j) <;> simp [graftRows]

variable [Fintype r] [DecidableEq r] {T G}

omit [Fintype r] in
/-- They have a right inverse. -/
theorem exists_rightInverse_graftRows (hT : ∃ E : Matrix ι ι A, T * E = 1)
    (hG : ∃ D : Matrix κ (ι ⊕ r) A, G * D = 1) :
    ∃ D : Matrix (ι ⊕ κ) ((ι ⊕ ι) ⊕ r) A, graftRows T G * D = 1 := by
  obtain ⟨E, hE⟩ := hT
  obtain ⟨D, hD⟩ := hG
  refine ⟨Matrix.fromCols (Matrix.fromBlocks E 0 0 D.toCols₁) (Matrix.fromRows 0 D.toCols₂), ?_⟩
  rw [← Matrix.fromCols_toCols D, ← Matrix.fromRows_toRows G, Matrix.fromRows_mul_fromCols,
    ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj] at hD
  obtain ⟨h11, h12, h21, h22⟩ := hD
  rw [graftRows, Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_mul_fromRows, Matrix.fromCols_mul_fromRows, ← Matrix.fromBlocks_one,
    Matrix.fromBlocks_inj]
  refine ⟨by simp [hE, h11], by ext (i | i) j <;> simp [h12],
    by ext i (j | j) <;> simp [Matrix.fromCols_mul_fromBlocks, h21], by simp [h22]⟩

omit [Fintype r] [DecidableEq r] [DecidableEq ι] in
/-- Membership in the image. -/
theorem mem_matrixImage_graftRows {N : Submodule A (ι ⊕ ι → A)} {α : ι → A} {γ : κ → A} :
    Sum.elim α γ ∈ matrixImage (graftRows T G) N ↔
      Sum.elim (T *ᵥ α) (G.toRows₁ *ᵥ γ) ∈ N ∧ G.toRows₂ *ᵥ γ = 0 := by
  simp [mem_matrixImage, graftRows, Matrix.fromBlocks_mulVec, Matrix.fromCols_mulVec]

omit [Fintype r] [DecidableEq r] in
/-- The image of the graph of a matrix. -/
theorem matrixImage_graftRows_graph (C : Matrix ι ι A) :
    matrixImage (graftRows T G)
        (LinearMap.ker (Matrix.fromCols (1 : Matrix ι ι A) C).mulVecLin) =
      LinearMap.ker (Matrix.fromBlocks T (C * G.toRows₁) 0 G.toRows₂).mulVecLin := by
  ext x
  rw [← Sum.elim_comp_inl_inr x, mem_matrixImage_graftRows]
  simp [LinearMap.mem_ker, Matrix.fromCols_mulVec, Matrix.fromBlocks_mulVec,
    ← Matrix.mulVec_mulVec, ← Sum.elim_zero_zero, Sum.elim_eq_iff]

/-- **A subspace is a graph exactly when its image is.** -/
theorem isGraphEquations_matrixImage_graftRows (hT : ∃ E : Matrix ι ι A, T * E = 1)
    (hG : ∃ D : Matrix κ (ι ⊕ r) A, G * D = 1) (N : Submodule A (ι ⊕ ι → A)) :
    IsGraphEquations (matrixImage (graftRows T G) N) ↔ IsGraphEquations N := by
  obtain ⟨E, hE⟩ := hT
  obtain ⟨D, hD⟩ := hG
  have hE' : E * T = 1 := mul_eq_one_comm.1 hE
  have hTE : ∀ α, T *ᵥ (E *ᵥ α) = α := fun α => by
    rw [Matrix.mulVec_mulVec, hE, Matrix.one_mulVec]
  have hTinj : ∀ α, T *ᵥ α = 0 → α = 0 := fun α h => by
    have := congrArg (E *ᵥ ·) h
    simpa [Matrix.mulVec_mulVec, hE'] using this
  simp only [IsGraphEquations, mem_matrixImage_graftRows, Matrix.mulVec_zero, and_true]
  constructor
  · rintro ⟨hinj, hsurj⟩
    refine ⟨fun α hα => ?_, fun α => ?_⟩
    · have := hinj (E *ᵥ α) (by rwa [hTE])
      rw [← hTE α, this, Matrix.mulVec_zero]
    · obtain ⟨γ, h, -⟩ := hsurj (E *ᵥ α)
      exact ⟨_, by rwa [hTE] at h⟩
  · rintro ⟨hinj, hsurj⟩
    refine ⟨fun α hα => hTinj α (hinj _ hα), fun α => ?_⟩
    obtain ⟨δ, hδ⟩ := hsurj (T *ᵥ α)
    have h := congrArg (· *ᵥ Sum.elim δ 0) hD
    simp only [← Matrix.mulVec_mulVec, Matrix.one_mulVec] at h
    rw [← Matrix.fromRows_toRows G, Matrix.fromRows_mulVec, Sum.elim_eq_iff] at h
    exact ⟨D *ᵥ Sum.elim δ 0, by rw [h.1]; exact hδ, h.2⟩

end Rows

section Factor

variable {k : Type u} [CommRing k] {R : Type u} [CommRing R] [Algebra k R] {ι κ : Type u}
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {r : Type} [Fintype r] [DecidableEq r]
  (T : Matrix ι ι R) (hT : ∃ E : Matrix ι ι R, T * E = 1) (G : Matrix (ι ⊕ r) κ R)
  (hG : ∃ D : Matrix κ (ι ⊕ r) R, G * D = 1)

/-- Grafting on all subspaces of the doubled source. -/
def graftTotal : latticeFactor k (ι ⊕ ι) ⨯ baseOver k R ⟶ latticeFactor k (ι ⊕ κ) ⨯ baseOver k R :=
  matrixImageHom (graftRows T G) (exists_rightInverse_graftRows hT hG)

omit [DecidableEq κ] in
/-- Grafting is a closed immersion of all subspaces. -/
theorem isClosedImmersion_graftTotal : IsClosedImmersion (graftTotal (k := k) T hT G hG).left := by
  have : Mono (graftTotal (k := k) T hT G hG) := mono_matrixImageHom (k := k) (graftRows T G) (exists_rightInverse_graftRows hT hG)
  have : Mono (graftTotal (k := k) T hT G hG).left := Over.mono_left_of_mono _
  have hp : ∀ (ν : Type u) [Fintype ν],
      IsProper (prod.snd : latticeFactor k ν ⨯ baseOver k R ⟶ _).left := fun ν _ => by
    have : IsProper (latticeFactor k ν).hom :=
      isProper_sigmaDesc _ _ fun d => Grassmannian.isProper_toBase k _ d
    rw [← Over.prodLeftIsoPullback_hom_snd]
    infer_instance
  have := hp (ι ⊕ ι)
  have := hp (ι ⊕ κ)
  have hprop : IsProper (graftTotal (k := k) T hT G hG).left := by
    have : IsProper ((graftTotal (k := k) T hT G hG).left ≫
        (prod.snd : latticeFactor k (ι ⊕ κ) ⨯ baseOver k R ⟶ _).left) := by
      rw [← Over.comp_left, graftTotal, matrixImageHom_snd]
      infer_instance
    exact IsProper.of_comp _ (prod.snd : latticeFactor k (ι ⊕ κ) ⨯ baseOver k R ⟶ _).left
  exact (IsClosedImmersion.iff_isProper_and_mono _).2 ⟨hprop, inferInstance⟩

omit [DecidableEq κ] in
/-- The image of a point is a graph exactly when the point is one. -/
theorem preimage_graftTotal (y : (latticeFactor k (ι ⊕ ι) ⨯ baseOver k R).left) :
    (graftTotal T hT G hG ≫ prod.fst).left y ∈ graphOpens k ι κ ↔
      (prod.fst : latticeFactor k (ι ⊕ ι) ⨯ baseOver k R ⟶ _).left y ∈ graphOpens k ι ι := by
  obtain ⟨A, x, -, ⟨q, rfl⟩, i, N, -, h, -⟩ :=
    exists_nhd_isPointOf (prod.fst : latticeFactor k (ι ⊕ ι) ⨯ baseOver k R ⟶ _)
      (prod.fst : latticeFactor k (ι ⊕ ι) ⨯ baseOver k R ⟶ _) y
  let q' : PrimeSpectrum A := q
  let F := q'.asIdeal.ResidueField
  let s : Spec (CommRingCat.of F) ⟶ Spec A := Spec.map (CommRingCat.ofHom (algebraMap A F))
  obtain ⟨p⟩ := (inferInstance : Nonempty (PrimeSpectrum F))
  have hp : s p = q := by
    refine PrimeSpectrum.ext ?_
    change Ideal.comap (algebraMap A F) p.asIdeal = q'.asIdeal
    rw [(Ideal.eq_bot_or_top p.asIdeal).resolve_right p.2.ne_top, ← RingHom.ker_eq_comap_bot,
      Ideal.ker_algebraMap_residueField]
  let z := s ≫ x
  have h' : IsPointOf (z ≫ (prod.fst : latticeFactor k (ι ⊕ ι) ⨯ baseOver k R ⟶ _).left)
      (extendSubmodule F N) := by
    have := h.map F
    rwa [← Category.assoc] at this
  -- the parameter of the point
  let φ : CommRingCat.of R ⟶ CommRingCat.of F :=
    Spec.preimage (z ≫ (prod.snd : latticeFactor k (ι ⊕ ι) ⨯ baseOver k R ⟶ _).left)
  let : Algebra R F := φ.hom.toAlgebra
  have hφ : z ≫ (prod.snd : latticeFactor k (ι ⊕ ι) ⨯ baseOver k R ⟶ _).left =
      Spec.map (CommRingCat.ofHom (algebraMap R F)) := (Spec.map_preimage _).symm
  have : IsScalarTower k R F := IsScalarTower.of_algebraMap_eq' <|
    congrArg CommRingCat.Hom.hom (Spec.map_injective (a₁ := CommRingCat.ofHom (algebraMap k F))
      (a₂ := CommRingCat.ofHom (algebraMap k R) ≫ CommRingCat.ofHom (algebraMap R F)) (by
        rw [Spec.map_comp, ← hφ]
        exact h'.comp_hom.symm.trans ((comp_left_comp_hom _ z).trans
          (comp_left_comp_hom
            (prod.snd : latticeFactor k (ι ⊕ ι) ⨯ baseOver k R ⟶ _) z).symm)))
  have hout := isPointOf_matrixImageHom (graftRows T G) (exists_rightInverse_graftRows hT hG) hφ h'
  rw [graftRows_map] at hout
  have hm : ∀ {m n : Type u} [Fintype n] [DecidableEq m] (X : Matrix m n R) (Y : Matrix n m R),
      X * Y = 1 → X.map (algebraMap R F) * Y.map (algebraMap R F) = 1 := fun X Y h => by
    rw [← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _)]
  have key := (mem_graphOpens_iff_isGraphEquations hout p).trans
    ((isGraphEquations_matrixImage_graftRows ⟨_, hm _ _ hT.choose_spec⟩
      ⟨hG.choose.map (algebraMap R F), by
        rw [← Matrix.map_mul, hG.choose_spec, Matrix.map_one _ (map_zero _) (map_one _)]⟩ _).trans
      (mem_graphOpens_iff_isGraphEquations h' p).symm)
  have e : ∀ {Y : Scheme.{u}} (g : (latticeFactor k (ι ⊕ ι) ⨯ baseOver k R).left ⟶ Y),
      (z ≫ g) p = g (x q) := fun g => congrArg (fun w => g (x w)) hp
  rw [e, e] at key
  exact key

omit [DecidableEq κ] in
/-- Graphs go to graphs. -/
theorem graftTotal_mem_graphOpens (x : (graphFactor k ι ι ⨯ baseOver k R).left) :
    (prod.map (graphFactorι k ι ι) (𝟙 _) ≫ graftTotal T hT G hG ≫ prod.fst).left x ∈
      graphOpens k ι κ := by
  refine (preimage_graftTotal T hT G hG
    ((prod.map (graphFactorι k ι ι) (𝟙 (baseOver k R))).left x)).2 ?_
  change (prod.map (graphFactorι k ι ι) (𝟙 (baseOver k R)) ≫ prod.fst).left x ∈ _
  rw [prod.map_fst]
  exact (Scheme.Opens.range_ι _).le ⟨_, rfl⟩

/-- **Grafting of graphs over the parameter.** -/
def graphGraftFactor : graphFactor k ι ι ⨯ baseOver k R ⟶ graphFactor k ι κ ⨯ baseOver k R :=
  prod.lift
    (liftGraphFactor (prod.map (graphFactorι k ι ι) (𝟙 _) ≫ graftTotal T hT G hG ≫ prod.fst)
      (graftTotal_mem_graphOpens T hT G hG))
    prod.snd

omit [DecidableEq κ] in
/-- The parameter is kept. -/
theorem graphGraftFactor_snd : graphGraftFactor (k := k) T hT G hG ≫ prod.snd = prod.snd :=
  prod.lift_snd _ _

omit [DecidableEq κ] in
/-- Grafting of graphs in the Grassmannians. -/
theorem graphGraftFactor_ι :
    graphGraftFactor T hT G hG ≫ prod.map (graphFactorι k ι κ) (𝟙 _) =
      prod.map (graphFactorι k ι ι) (𝟙 _) ≫ graftTotal T hT G hG := by
  refine Limits.prod.hom_ext ?_ ?_
  · rw [Category.assoc, prod.map_fst, graphGraftFactor, prod.lift_fst_assoc, liftGraphFactor_comp,
      Category.assoc]
  · rw [Category.assoc, prod.map_snd, Category.comp_id, graphGraftFactor_snd, Category.assoc,
      graftTotal, matrixImageHom_snd, prod.map_snd, Category.comp_id]

omit [DecidableEq κ] in
/-- **Grafting of graphs is a closed immersion.** -/
theorem isClosedImmersion_graphGraftFactor :
    IsClosedImmersion (graphGraftFactor (k := k) T hT G hG).left := by
  let i := prod.map (graphFactorι k ι ι) (𝟙 (baseOver k R))
  let i' := prod.map (graphFactorι k ι κ) (𝟙 (baseOver k R))
  have hsq : ∀ ν : Type u, ∀ [Fintype ν],
      IsPullback (prod.fst : graphFactor k ι ν ⨯ baseOver k R ⟶ _).left
        (prod.map (graphFactorι k ι ν) (𝟙 (baseOver k R))).left (graphFactorι k ι ν).left
        (prod.fst : latticeFactor k (ι ⊕ ν) ⨯ baseOver k R ⟶ _).left := fun ν _ =>
    (IsPullback.of_prod_fst_with_id (graphFactorι k ι ν) (baseOver k R)).map (Over.forget _)
  have hopen : ∀ ν : Type u, ∀ [Fintype ν],
      IsOpenImmersion (prod.map (graphFactorι k ι ν) (𝟙 (baseOver k R))).left := fun ν _ =>
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (hsq ν)
      (isOpenImmersion_graphFactorι k ι ν)
  have hrange : ∀ (ν : Type u) [Fintype ν] (y : (latticeFactor k (ι ⊕ ν) ⨯ baseOver k R).left),
      y ∈ Set.range (prod.map (graphFactorι k ι ν) (𝟙 (baseOver k R))).left ↔
        (prod.fst : latticeFactor k (ι ⊕ ν) ⨯ baseOver k R ⟶ _).left y ∈ graphOpens k ι ν := by
    intro ν _ y
    constructor
    · rintro ⟨o, rfl⟩
      change (prod.map (graphFactorι k ι ν) (𝟙 (baseOver k R)) ≫ prod.fst).left o ∈ _
      rw [prod.map_fst]
      exact (Scheme.Opens.range_ι _).le ⟨_, rfl⟩
    · intro hy
      obtain ⟨w, hw⟩ : (prod.fst : latticeFactor k (ι ⊕ ν) ⨯ baseOver k R ⟶ _).left y ∈
          Set.range (graphFactorι k ι ν).left := (Scheme.Opens.range_ι _).ge hy
      obtain ⟨o, -, ho⟩ := Scheme.exists_preimage_of_isPullback (hsq ν) w y hw
      exact ⟨o, ho⟩
  have : IsOpenImmersion i.left := hopen ι
  have : IsOpenImmersion i'.left := hopen κ
  have hW : (graftTotal T hT G hG).left ⁻¹ᵁ i'.left.opensRange = i.left.opensRange := by
    refine TopologicalSpace.Opens.ext (Set.ext fun y => ?_)
    refine (hrange κ _).trans (Iff.trans ?_ (hrange ι y).symm)
    exact preimage_graftTotal T hT G hG y
  have h := IsOpenImmersion.isPullback (graphGraftFactor T hT G hG).left i.left
    i'.left (graftTotal T hT G hG).left
    (congrArg Over.Hom.left (graphGraftFactor_ι T hT G hG)).symm hW
  exact MorphismProperty.of_isPullback h.flip (isClosedImmersion_graftTotal T hT G hG)

variable {A : Type u} [CommRing A] [Algebra k A] [Algebra R A] [IsScalarTower k R A]

omit [DecidableEq κ] in
/-- The value of grafting. -/
theorem isPointOf_graphGraftFactor
    {x : Spec (CommRingCat.of A) ⟶ (graphFactor k ι ι ⨯ baseOver k R).left}
    (hx : x ≫ (prod.snd : _ ⟶ baseOver k R).left = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    {N : Submodule A (ι ⊕ ι → A)}
    (hN : IsPointOf (x ≫ (prod.fst ≫ graphFactorι k ι ι).left) N) :
    IsPointOf (x ≫ (graphGraftFactor T hT G hG ≫ prod.fst ≫ graphFactorι k ι κ).left)
      (matrixImage (graftRows (T.map (algebraMap R A)) (G.map (algebraMap R A))) N) := by
  have e : graphGraftFactor T hT G hG ≫ prod.fst ≫ graphFactorι k ι κ =
      prod.map (graphFactorι k ι ι) (𝟙 _) ≫ graftTotal T hT G hG ≫ prod.fst := by
    rw [← Category.assoc (prod.map _ _), ← graphGraftFactor_ι, Category.assoc, prod.map_fst]
  rw [e, Over.comp_left, ← Category.assoc, ← graftRows_map]
  refine isPointOf_matrixImageHom _ _ ?_ ?_
  · rw [Category.assoc, ← Over.comp_left, prod.map_snd, Category.comp_id, hx]
  · rwa [Category.assoc, ← Over.comp_left, prod.map_fst]

end Factor

section Categories

variable {C : Type*} [Category* C]

/-- A map of factors over a parameter, after a map to the first factor. -/
private def graftPart {P F F' R : C} [HasBinaryProduct P R] [HasBinaryProduct F R]
    [HasBinaryProduct F' R] (p : P ⟶ F) (γ : F ⨯ R ⟶ F' ⨯ R) : P ⨯ R ⟶ F' :=
  prod.map p (𝟙 R) ≫ γ ≫ prod.fst

/-- It does not depend on the proofs that the products exist. -/
private theorem comp_eq_graftPart {P F F' R : C} [HasBinaryProduct P R] [HasBinaryProduct F R]
    [HasBinaryProduct F' R] {h₁ : HasBinaryProduct P R} {h₂ : HasBinaryProduct F R}
    {h₃ h₄ : HasBinaryProduct F' R} (p : P ⟶ F) (γ : F ⨯ R ⟶ F' ⨯ R) :
    @CategoryStruct.comp C _ (@Limits.prod C _ P R h₁) (@Limits.prod C _ F R h₂) F'
        (@prod.map C _ P R F R h₁ h₂ p (𝟙 R))
        (@CategoryStruct.comp C _ (@Limits.prod C _ F R h₂) (@Limits.prod C _ F' R h₃) F' γ
          (@prod.fst C _ F' R h₄)) = graftPart p γ :=
  rfl

/-- The factors of a map into a product over a parameter, the product being under another name. -/
private theorem lift_proj_of_eq {J : Type*} {Y : J → C} [HasProduct Y] {A P R : C} {g : A ⟶ R}
    (hP : P = ∏ᶜ Y) {p : ∀ j, P ⟶ Y j} (hp : ∀ j, HEq (p j) (Pi.π Y j))
    {h h' : HasBinaryProduct P R} {φ : A ⟶ @Limits.prod _ _ P R h} {l : A ⟶ P}
    (hφ : φ = prod.lift l g) {f : ∀ j, A ⟶ Y j} (hl : HEq l (Pi.lift f)) (j : J)
    {e q : A ⟶ Y j} (he : f j = e) (hq : q = e) : φ ≫ @prod.fst _ _ P R h' ≫ p j = q := by
  subst hP hφ hq he
  obtain rfl := eq_of_heq hl
  rw [eq_of_heq (hp j), prod.lift_fst_assoc, Pi.lift_π]

end Categories

section Product

variable {S : Scheme.{u}} {J : Type} [Finite J] {X Y : J → Over S} {R : Over S}

/-- Factorwise closed immersions over a parameter give one of the products. -/
theorem isClosedImmersion_pi_over (f : ∀ j, X j ⨯ R ⟶ Y j ⨯ R)
    (hsnd : ∀ j, f j ≫ prod.snd = prod.snd) (hf : ∀ j, IsClosedImmersion (f j).left)
    (hX : ∀ j, IsSeparated (X j).hom) (hY : ∀ j, IsSeparated (Y j).hom)
    (hR : IsSeparated R.hom) :
    IsClosedImmersion (prod.lift
      (Pi.lift fun j => prod.map (Pi.π X j) (𝟙 R) ≫ f j ≫ prod.fst) prod.snd :
        ∏ᶜ X ⨯ R ⟶ ∏ᶜ Y ⨯ R).left := by
  have := isClosedUnderFiniteProducts_overObj (S := S) @IsSeparated.{u}
  have hsep : ∀ (Z : J → Over S), (∀ j, IsSeparated (Z j).hom) → IsSeparated (∏ᶜ Z).hom :=
    fun Z hZ => ObjectProperty.prop_product (P := MorphismProperty.overObj @IsSeparated) hZ
  have hprod : ∀ {A B : Over S}, IsSeparated A.hom → IsSeparated B.hom →
      IsSeparated (A ⨯ B).hom := fun {A B} hA hB => by
    rw [← Over.w (prod.snd : A ⨯ B ⟶ B), ← Over.prodLeftIsoPullback_hom_snd]
    infer_instance
  have hmor : ∀ {A B : Over S} (g : A ⟶ B), IsSeparated A.hom → IsSeparated g.left :=
    fun {A B} g hA => by
      have : IsSeparated (g.left ≫ B.hom) := by rwa [Over.w]
      exact IsSeparated.of_comp g.left B.hom
  let Δ : ∀ Z : J → Over S, (∏ᶜ Z ⨯ R ⟶ (∏ᶜ fun j => Z j ⨯ R) ⨯ R) := fun Z =>
    prod.lift (Pi.lift fun j => prod.map (Pi.π Z j) (𝟙 R)) prod.snd
  set g : ∏ᶜ X ⨯ R ⟶ ∏ᶜ Y ⨯ R :=
    prod.lift (Pi.lift fun j => prod.map (Pi.π X j) (𝟙 R) ≫ f j ≫ prod.fst) prod.snd
  have hΔ : IsClosedImmersion (Δ X).left := by
    let ret : (∏ᶜ fun j => X j ⨯ R) ⨯ R ⟶ ∏ᶜ X ⨯ R :=
      prod.lift (prod.fst ≫ Limits.Pi.map fun _ => prod.fst) prod.snd
    have h : Δ X ≫ ret = 𝟙 _ := by
      refine Limits.prod.hom_ext (Pi.hom_ext _ _ fun j => ?_) ?_
      · simp [Δ, ret, prod.lift_fst, prod.lift_fst_assoc]
      · simp [Δ, ret, prod.lift_snd]
    have : IsSeparated ret.left := hmor ret (hprod (hsep _ fun j => hprod (hX j) hR) hR)
    have : IsClosedImmersion ((Δ X).left ≫ ret.left) := by
      rw [← Over.comp_left, h]
      exact inferInstanceAs (IsClosedImmersion (𝟙 (∏ᶜ X ⨯ R).left))
    exact IsClosedImmersion.of_comp (Δ X).left ret.left
  have e : g ≫ Δ Y = Δ X ≫ prod.map (Limits.Pi.map f) (𝟙 R) := by
    refine Limits.prod.hom_ext (Pi.hom_ext _ _ fun j => ?_) ?_
    · refine Limits.prod.hom_ext ?_ ?_
      · simp [g, Δ, prod.lift_fst, prod.lift_snd]
      · simp [g, Δ, prod.lift_fst, prod.lift_snd, hsnd j]
    · simp [g, Δ, prod.lift_snd]
  have hmap : IsClosedImmersion (prod.map (Limits.Pi.map f) (𝟙 R)).left :=
    prop_prod_map (closedImmersionOver S) (prop_pi_map (closedImmersionOver S) f hf)
      ((closedImmersionOver S).id_mem R)
  have : IsClosedImmersion (g.left ≫ (Δ Y).left) := by
    rw [← Over.comp_left, e, Over.comp_left]
    infer_instance
  have : IsSeparated (Δ Y).left := hmor _ (hprod (hsep _ hY) hR)
  exact IsClosedImmersion.of_comp g.left (Δ Y).left

/-- The same for products under other names. -/
private theorem isClosedImmersion_of_eq (f : ∀ j, X j ⨯ R ⟶ Y j ⨯ R)
    (hsnd : ∀ j, f j ≫ prod.snd = prod.snd) (hf : ∀ j, IsClosedImmersion (f j).left)
    (hX : ∀ j, IsSeparated (X j).hom) (hY : ∀ j, IsSeparated (Y j).hom)
    (hR : IsSeparated R.hom) {P Q : Over S} (hP : P = ∏ᶜ X) {p : ∀ j, P ⟶ X j}
    (hp : ∀ j, HEq (p j) (Pi.π X j)) (hQ : Q = ∏ᶜ Y) {φ : P ⨯ R ⟶ Q ⨯ R} {l : P ⨯ R ⟶ Q}
    (hφ : φ = prod.lift l prod.snd) {g : ∀ j, P ⨯ R ⟶ Y j} (hl : HEq l (Pi.lift g))
    (hg : ∀ j, g j = graftPart (p j) (f j)) : IsClosedImmersion φ.left := by
  subst hP hQ hφ
  obtain rfl : p = Pi.π X := funext fun j => eq_of_heq (hp j)
  obtain rfl := eq_of_heq hl
  obtain rfl := funext hg
  exact isClosedImmersion_pi_over f hsnd hf hX hY hR

end Product

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {a b : ℕ} {R : Type u} [CommRing R] [Algebra k R] {r : Fin ρ.count → Type}
  [∀ j, Fintype (r j)] [∀ j, DecidableEq (r j)]
  (T : ∀ j, Matrix (ρ.Slots j a) (ρ.Slots j a) R)
  (hT : ∀ j, ∃ E : Matrix (ρ.Slots j a) (ρ.Slots j a) R, T j * E = 1)
  (G : ∀ j, Matrix (ρ.Slots j a ⊕ r j) (ρ.Slots j b) R)
  (hG : ∀ j, ∃ D : Matrix (ρ.Slots j b) (ρ.Slots j a ⊕ r j) R, G j * D = 1)

/-- **Grafting of graphs in the ambient varieties**, over the parameter. -/
def familyGraft : graphAmbient ρ a a ⨯ baseOver k R ⟶ graphAmbient ρ a b ⨯ baseOver k R :=
  prod.lift (Pi.lift fun j => prod.map (graphProj ρ a a j) (𝟙 _) ≫
    graphGraftFactor (T j) (hT j) (G j) (hG j) ≫ prod.fst) prod.snd

/-- The parameter is kept. -/
theorem familyGraft_snd : familyGraft ρ T hT G hG ≫ prod.snd = prod.snd :=
  prod.lift_snd _ _

/-- The factors of grafting. -/
theorem familyGraft_proj (j : Fin ρ.count) :
    familyGraft ρ T hT G hG ≫ prod.fst ≫ graphProj ρ a b j =
      prod.map (graphProj ρ a a j) (𝟙 _) ≫ graphGraftFactor (T j) (hT j) (G j) (hG j) ≫ prod.fst :=
  lift_proj_of_eq (P := graphAmbient ρ a b) rfl (p := graphProj ρ a b) (fun _ => HEq.rfl)
    (φ := familyGraft ρ T hT G hG) rfl HEq.rfl j (comp_eq_graftPart _ _)
    (comp_eq_graftPart _ _)

/-- The values of grafting. -/
theorem isPointOf_familyGraft {A : Type u} [CommRing A] [Algebra k A] [Algebra R A]
    [IsScalarTower k R A] {x : Spec (CommRingCat.of A) ⟶ (graphAmbient ρ a a ⨯ baseOver k R).left}
    (hx : x ≫ (prod.snd : _ ⟶ baseOver k R).left = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (j : Fin ρ.count) {N : Submodule A (ρ.Slots j a ⊕ ρ.Slots j a → A)}
    (hN : IsPointOf (x ≫ (prod.fst ≫ graphProj ρ a a j ≫
      graphFactorι k (ρ.Slots j a) (ρ.Slots j a)).left) N) :
    IsPointOf (x ≫ (familyGraft ρ T hT G hG ≫ prod.fst ≫ graphProj ρ a b j ≫
        graphFactorι k (ρ.Slots j a) (ρ.Slots j b)).left)
      (matrixImage (graftRows ((T j).map (algebraMap R A)) ((G j).map (algebraMap R A))) N) := by
  have e : familyGraft ρ T hT G hG ≫ prod.fst ≫ graphProj ρ a b j ≫
      graphFactorι k (ρ.Slots j a) (ρ.Slots j b) = prod.map (graphProj ρ a a j) (𝟙 _) ≫
        graphGraftFactor (T j) (hT j) (G j) (hG j) ≫ prod.fst ≫ graphFactorι k _ _ := by
    have := congrArg (· ≫ graphFactorι k (ρ.Slots j a) (ρ.Slots j b))
      (familyGraft_proj ρ T hT G hG j)
    simpa only [Category.assoc] using this
  rw [e, Over.comp_left, ← Category.assoc]
  refine isPointOf_graphGraftFactor _ _ _ _ ?_ ?_
  · rw [Category.assoc, ← Over.comp_left, prod.map_snd, Category.comp_id, hx]
  · rwa [Category.assoc, ← Over.comp_left, prod.map_fst_assoc]

/-- **Grafting of graphs is a closed immersion over the parameter.** -/
theorem isClosedImmersion_familyGraft : IsClosedImmersion (familyGraft ρ T hT G hG).left := by
  have hsep : ∀ (ι κ : Type u) [Fintype ι] [Fintype κ], IsSeparated (graphFactor k ι κ).hom :=
    fun ι κ _ _ => by
      have : IsProper (latticeFactor k (ι ⊕ κ)).hom :=
        isProper_sigmaDesc _ _ fun d => Grassmannian.isProper_toBase k _ d
      exact inferInstanceAs (IsSeparated ((graphOpens k ι κ).ι ≫ (latticeFactor k (ι ⊕ κ)).hom))
  exact isClosedImmersion_of_eq (fun j => graphGraftFactor (T j) (hT j) (G j) (hG j))
    (fun j => graphGraftFactor_snd _ _ _ _) (fun j => isClosedImmersion_graphGraftFactor _ _ _ _)
    (fun j => hsep _ _) (fun j => hsep _ _) (inferInstanceAs (IsSeparated (Spec.map _)))
    (P := graphAmbient ρ a a) rfl (p := graphProj ρ a a) (fun _ => HEq.rfl)
    (Q := graphAmbient ρ a b) rfl (φ := familyGraft ρ T hT G hG) rfl HEq.rfl
    fun _ => comp_eq_graftPart _ _

end LanglandsSatake

end
