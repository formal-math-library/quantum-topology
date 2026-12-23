import Canon.Lemmas.FurtherTheory.NerveCodiscreteHom
import Canon.Lemmas.HigherCat.CodiscreteNerve
import Canon.Lemmas.HigherCat.ComponentCategory
import Canon.Lemmas.HigherCat.RelativeComposites
import Canon.Lemmas.HigherCat.VertexPowerSegal
import Canon.Lemmas.HigherFusion.Condensation.Proofs.BimoduleArrow
import Canon.Lemmas.HigherFusion.Condensation.Proofs.FunctorPaths

/-!
# Strings of bimodules with the same short edges

In a locally condensation complete category the bimodules form a Segal space. So two strings of two
bimodules with the same short edges are joined by a path, which may be chosen constant at the three
objects. Hence they induce the same map on the arrows from the first object to the last.

## Main results

* `HigherFusion.Condensation.exists_paths_of_edges_eq`: the path between the two strings.
* `HigherFusion.Condensation.postcomp_eq_of_edges_eq`: a string is determined by its short edges,
  relative to its first and last object.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace HigherCat.Bridge HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

noncomputable section

namespace HigherFusion.Condensation

variable {n : ℕ}

/-- The contractible space whose points are the vertices of the first index. -/
abbrev labelSpace (k : Fin (n + 1) → SimplexCategory) : NUpleSimplicialSpace.{u} (n + 1) :=
  NUpleSimplicialSpace.const (n + 1) (nerve (Codiscrete (ULift.{u} (Fin ((k 0).len + 1)))))

/-- The vertices of the first index as points of a contractible space. -/
def vertexLabels (k : Fin (n + 1) → SimplexCategory) :
    (vertexPoints.{u} n).obj k ⟶ labelSpace k where
  app _ := FurtherTheory.toNerveCodiscrete (X := (SimplicialObject.const _).obj _) id
  naturality _ _ _ := rfl

instance (k : Fin (n + 1) → SimplexCategory) : Mono (vertexLabels.{u} k) := by
  have (M : (Fin (n + 1) → SimplexCategory)ᵒᵖ) : Mono ((vertexLabels.{u} k).app M) := by
    have (L : SimplexCategoryᵒᵖ) : Mono (((vertexLabels.{u} k).app M).app L) := by
      rw [mono_iff_injective]
      intro x y h
      exact congrArg (fun F => (F.obj 0).as) h
    exact NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _

/-- The points `X_j` of the strings, made distinct. -/
def labelledPoints (k : Fin (n + 1) → SimplexCategory) :
    (vertexPoints.{u} n).obj k ⟶ (walkingBimoduleStrings.{u} n).obj k ⊗ labelSpace k :=
  lift (stringsPoints.app k) (vertexLabels k)

instance (k : Fin (n + 1) → SimplexCategory) : Mono (labelledPoints.{u} k) :=
  mono_of_mono_fac (lift_snd _ _)

/-- The objects `X_j` of the strings of bimodules in `K`, as a map of simplicial spaces. -/
def stringsVertices (K : NUpleSimplicialSpace.{u} (n + 1)) :
    (monadsAndBimodules K).zeroSlice ⟶
      HigherCat.vertexPower.flip.obj (coherentNat (𝟙_ (NUpleSimplicialSpace.{u} (n + 1))) K) where
  app a := (vertexObjects stringsPoints K).app (op (firstIndex n a.unop))
  naturality _ _ φ := (vertexObjects stringsPoints K).naturality (firstHom n φ.unop).op

/-- Two strings with the same short edges are joined by paths that are constant at the `X_j`. -/
theorem exists_paths_of_edges_eq {K : NUpleSimplicialSpace.{u} (n + 1)}
    (hK : IsCompleteNFoldSegal K) (lK : IsLocallyCondensationComplete K)
    {φ ψ : (walkingBimoduleStrings.{u} n).obj (firstIndex n ⦋2⦌) ⟶ K}
    (e₁ : (walkingBimoduleStrings.{u} n).map (firstHom n (SimplexCategory.δ (2 : Fin 3))) ≫ φ =
      (walkingBimoduleStrings.{u} n).map (firstHom n (SimplexCategory.δ (2 : Fin 3))) ≫ ψ)
    (e₂ : (walkingBimoduleStrings.{u} n).map (firstHom n (SimplexCategory.δ (0 : Fin 3))) ≫ φ =
      (walkingBimoduleStrings.{u} n).map (firstHom n (SimplexCategory.δ (0 : Fin 3))) ≫ ψ) :
    ∃ H : (walkingBimoduleStrings.{u} n).obj (firstIndex n ⦋2⦌) ⊗ labelSpace (firstIndex n ⦋2⦌) ⟶
        pathDiagram (Canon.InjectiveReplacement.obj K),
      H ≫ pathDiagram.ev _ 0 = (fst _ _ ≫ φ) ≫ Canon.InjectiveReplacement.unit K ∧
      H ≫ pathDiagram.ev _ 1 = (fst _ _ ≫ ψ) ≫ Canon.InjectiveReplacement.unit K ∧
      labelledPoints (firstIndex n ⦋2⦌) ≫ H = labelledPoints (firstIndex n ⦋2⦌) ≫
        (fst _ _ ≫ φ) ≫ Canon.InjectiveReplacement.unit K ≫ constantPaths _ := by
  have kK : ∀ M, SSet.KanComplex (K.obj M) := fun M => hK.1.1.kanComplex_obj 0 M.unop
  have kZ : ∀ A : NUpleSimplicialSpace.{u} (n + 1), SSet.KanComplex (coherentNat A K) :=
    fun A => kanComplex_coherentNat A kK
  have := kZ (𝟙_ _)
  have hM := isSegalSpace_zeroSlice_of_isNFoldSegal
    (isNFoldSegal_monadsAndBimodules_of_isLocallyCondensationComplete ⟨K, hK⟩ lK)
  let J := labelSpace.{u} (firstIndex n ⦋2⦌)
  let W := (walkingBimoduleStrings.{u} n).obj (firstIndex n ⦋2⦌)
  have := kZ (W ⊗ J)
  have := fibration_precomp (labelledPoints.{u} (firstIndex n ⦋2⦌)) kK
  let Z := coherentNat (𝟙_ (NUpleSimplicialSpace.{u} (n + 1))) K
  let e : coherentNat ((vertexPoints.{u} n).obj (firstIndex n ⦋2⦌)) K ⟶
      (HigherCat.vertexPower.flip.obj Z) _⦋2⦌ := (verticesPower K).app (op (firstIndex n ⦋2⦌))
  have : IsIso e := inferInstanceAs (IsIso ((verticesPower K).app (op (firstIndex n ⦋2⦌))))
  let p := coherentNat.precomp (labelledPoints (firstIndex n ⦋2⦌)) K ≫ e
  have hp : Fibration p := inferInstanceAs (Fibration (coherentNat.precomp _ K ≫ e))
  have w : coherentNat.precomp (fst W J) K ≫ p = (stringsVertices K).app (op ⦋2⦌) := by
    rw [← Category.assoc, ← coherentNat.precomp_comp, labelledPoints, lift_fst]
    rfl
  have hδ {i : Fin 3} (h : (walkingBimoduleStrings.{u} n).map (firstHom n (SimplexCategory.δ i)) ≫
      φ = (walkingBimoduleStrings.{u} n).map (firstHom n (SimplexCategory.δ i)) ≫ ψ) :
      ((monadsAndBimodules K).zeroSlice.δ i).app (op ⦋0⦌) (coherentNat.ofNatTrans φ) =
        ((monadsAndBimodules K).zeroSlice.δ i).app (op ⦋0⦌) (coherentNat.ofNatTrans ψ) :=
    (coherentNat.precomp_ofNatTrans _ φ).trans
      ((congrArg coherentNat.ofNatTrans h).trans (coherentNat.precomp_ofNatTrans _ ψ).symm)
  have hv {i : Fin 3} (h : (walkingBimoduleStrings.{u} n).map (firstHom n (SimplexCategory.δ i)) ≫
      φ = (walkingBimoduleStrings.{u} n).map (firstHom n (SimplexCategory.δ i)) ≫ ψ) (v : Fin 2) :
      ((stringsVertices K).app (op ⦋2⦌)).app (op ⦋0⦌) (coherentNat.ofNatTrans φ) (i.succAbove v) =
        ((stringsVertices K).app (op ⦋2⦌)).app (op ⦋0⦌) (coherentNat.ofNatTrans ψ)
          (i.succAbove v) := by
    have hn (χ : W ⟶ K) := congrFun (congrArg (fun t => t.app (op ⦋0⦌) (coherentNat.ofNatTrans χ))
      ((stringsVertices K).naturality (SimplexCategory.δ i).op)) v
    exact (hn φ).symm.trans ((congrArg
      (fun t => ((stringsVertices K).app (op ⦋1⦌)).app (op ⦋0⦌) t v) (hδ h)).trans (hn ψ))
  obtain ⟨c, h₁, h₀, hc⟩ := hM.exists_edge_over (isSegalSpace_vertexPower_flip_obj Z)
    (stringsVertices K) (coherentNat.precomp (fst W J) K) hp w (x := coherentNat.ofNatTrans φ)
    (y := coherentNat.ofNatTrans ψ) (hδ e₁) (hδ e₂) (funext fun v => match v with
      | 0 => hv e₁ 0
      | 1 => hv e₁ 1
      | 2 => hv e₂ 1)
  obtain ⟨H, H₀, H₁, hH⟩ := exists_toPaths_of_edge (h₁.trans (coherentNat.precomp_ofNatTrans _ _))
    (h₀.trans (coherentNat.precomp_ofNatTrans _ _))
  refine ⟨H, H₀, H₁, hH _ (((isIso_iff_bijective (e.app (op ⦋1⦌))).1 inferInstance).1 ?_)⟩
  refine hc.trans ((SSet.σ_naturality_apply e 0 _).symm.trans ?_)
  exact congrArg (fun t => e.app (op ⦋1⦌) (SimplicialObject.σ (coherentNat _ K) 0 t))
    ((congrArg _ (coherentNat.precomp_ofNatTrans _ _)).trans (coherentNat.precomp_ofNatTrans _ _))

/-- The projection from a product with the nerve of a codiscrete category is an equivalence. -/
theorem isWeakEquivalence_fst_nerve_codiscrete (W : SSet.{u}) [SSet.KanComplex W] (T : Type u)
    [Nonempty T] : IsWeakEquivalence (fst W (nerve (Codiscrete T))) := by
  have := kanComplex_nerve_codiscrete T
  have := kanComplex_nerve_codiscrete PUnit.{u + 1}
  have : IsIso (fst W (nerve (Codiscrete PUnit.{u + 1}))) := by
    rw [NatTrans.isIso_iff_isIso_app]
    refine fun L => (isIso_iff_bijective _).2 ⟨fun a b h => Prod.ext h ?_, fun w => ?_⟩
    · exact CategoryTheory.Functor.ext (fun _ => Codiscrete.ext rfl) fun _ _ _ => rfl
    · exact ⟨(w, Codiscrete.functor fun _ => ⟨⟩), rfl⟩
  rw [← whiskerLeft_fst W (nerveMap (Codiscrete.functorOfFun fun _ : T => PUnit.unit.{u + 1}))]
  exact (isWeakEquivalence_whiskerLeft_of_kanComplex W
    (isWeakEquivalence_nerveMap_functorOfFun _)).comp (isWeakEquivalence_of_isIso _)

/-- **A string is determined by its short edges**, relative to the objects `X₀` and `X₂`: two strict
strings with the same short edges induce the same map on functors into the arrows from `X₀` to
`X₂`. -/
theorem postcomp_eq_of_edges_eq {K : NUpleSimplicialSpace.{u} (n + 1)} (hK : IsCompleteNFoldSegal K)
    (lK : IsLocallyCondensationComplete K)
    {φ ψ : (walkingBimoduleStrings.{u} n).obj (firstIndex n ⦋2⦌) ⟶ K}
    (e₁ : (walkingBimoduleStrings.{u} n).map (firstHom n (SimplexCategory.δ (2 : Fin 3))) ≫ φ =
      (walkingBimoduleStrings.{u} n).map (firstHom n (SimplexCategory.δ (2 : Fin 3))) ≫ ψ)
    (e₂ : (walkingBimoduleStrings.{u} n).map (firstHom n (SimplexCategory.δ (0 : Fin 3))) ≫ φ =
      (walkingBimoduleStrings.{u} n).map (firstHom n (SimplexCategory.δ (0 : Fin 3))) ≫ ψ)
    {y₀ y₂ : K.Obj} (h₀ : objMap φ (stringsObj _ ⟨0⟩) = y₀) (h₂ : objMap φ (stringsObj _ ⟨2⟩) = y₂)
    (h₀' : objMap ψ (stringsObj _ ⟨0⟩) = y₀) (h₂' : objMap ψ (stringsObj _ ⟨2⟩) = y₂)
    {A : NUpleSimplicialSpace.{u} n} (c : SSet.π₀ (coherentNat A
      (((walkingBimoduleStrings.{u} n).obj (firstIndex n ⦋2⦌)).homSpace (stringsObj _ ⟨0⟩)
        (stringsObj _ ⟨2⟩)))) :
    SSet.mapπ₀ (coherentNat.postcomp A (homSpaceMapOfEq φ h₀ h₂)) c =
      SSet.mapπ₀ (coherentNat.postcomp A (homSpaceMapOfEq ψ h₀' h₂')) c := by
  obtain ⟨H, H₀, H₁, hH⟩ := exists_paths_of_edges_eq hK lK e₁ e₂
  let k := firstIndex n ⦋2⦌
  let W := (walkingBimoduleStrings.{u} n).obj k
  have kK : ∀ M, SSet.KanComplex (K.obj M) := fun M => hK.1.1.kanComplex_obj 0 M.unop
  have kR : ∀ M, SSet.KanComplex ((Canon.InjectiveReplacement.obj K).obj M) := fun M =>
    (fibrantObj ⟨K, hK⟩).property.1.1.kanComplex_obj 0 M.unop
  have kW : ∀ M, SSet.KanComplex (W.obj M) := fun M =>
    (isCompleteNFoldSegal_walkingBimoduleStrings k).1.1.kanComplex_obj 0 M.unop
  have kJ := kanComplex_nerve_codiscrete (ULift.{u} (Fin ((k 0).len + 1)))
  have kWJ : ∀ M, SSet.KanComplex ((W ⊗ labelSpace k).obj M) := fun M =>
    have := kW M
    kanComplex_tensor (W.obj M) (nerve (Codiscrete (ULift.{u} (Fin ((k 0).len + 1)))))
  have hr : ∀ M, IsWeakEquivalence ((fst W (labelSpace k)).app M) := fun M =>
    have := kW M
    isWeakEquivalence_fst_nerve_codiscrete (W.obj M) _
  let x (j : Fin 3) := objMap (labelledPoints.{u} k) ⟨j⟩
  have hx (j : Fin 3) : objMap (fst W (labelSpace k)) (x j) = stringsObj k ⟨j⟩ :=
    (congrArg (fun t : (vertexPoints.{u} n).obj k ⟶ W => objMap t ⟨j⟩)
      (lift_fst (stringsPoints.app k) (vertexLabels.{u} k))).trans (objMap_stringsPoints k ⟨j⟩)
  obtain ⟨c', rfl⟩ := (bijective_postcomp_homSpaceMapOfEq A hr kWJ kW (hx 0) (hx 2)).2 c
  let u := Canon.InjectiveReplacement.unit K
  have hH' {j : Fin 3} {y : K.Obj} (h : objMap φ (stringsObj k ⟨j⟩) = y) :
      objMap H (x j) = objMap (constantPaths _) (objMap u y) := by
    rw [← h, ← hx j]
    exact congrArg (fun t : (vertexPoints.{u} n).obj k ⟶ _ => objMap t ⟨j⟩) hH
  have hc {χ : W ⟶ K} {j : Fin 3} {y : K.Obj} (h : objMap χ (stringsObj k ⟨j⟩) = y) :
      objMap (fst W (labelSpace k) ≫ χ) (x j) = y := (congrArg (objMap χ) (hx j)).trans h
  refine (bijective_postcomp_homSpaceMapOfEq A (f := u)
    (fun M => toFibrant_mem ⟨K, hK⟩ M.unop) kK kR rfl rfl).1 ?_
  have key {χ : W ⟶ K} (h : objMap χ (stringsObj k ⟨0⟩) = y₀)
      (h' : objMap χ (stringsObj k ⟨2⟩) = y₂) :
      SSet.mapπ₀ (coherentNat.postcomp A (homSpaceMapOfEq u rfl rfl))
        (SSet.mapπ₀ (coherentNat.postcomp A (homSpaceMapOfEq χ h h'))
          (SSet.mapπ₀ (coherentNat.postcomp A (homSpaceMapOfEq _ (hx 0) (hx 2))) c')) =
      SSet.mapπ₀ (coherentNat.postcomp A (homSpaceMapOfEq ((fst W (labelSpace k) ≫ χ) ≫ u)
        (congrArg (objMap u) (hc h)) (congrArg (objMap u) (hc h')))) c' :=
    ((mapπ₀_postcomp_comp _ u (hc h) (hc h') rfl rfl _ _ c').trans (congrArg _
      (mapπ₀_postcomp_comp _ χ (hx 0) (hx 2) h h' (hc h) (hc h') c'))).symm
  exact (key h₀ h₂).trans
    ((postcomp_eq_of_paths kR H H₀ H₁ (hH' h₀) (hH' h₂) _ _ _ _ c').trans (key h₀' h₂').symm)

end HigherFusion.Condensation
