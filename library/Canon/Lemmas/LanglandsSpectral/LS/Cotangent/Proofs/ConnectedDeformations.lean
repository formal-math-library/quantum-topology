import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.DerivedGeometry.Postnikov.DiscreteModels
import Canon.Lemmas.DerivedGeometry.EtaleLift.HomologyClass
import Canon.Lemmas.DerivedGeometry.QCohTensorColimits
import Canon.Lemmas.LanglandsSpectral.ICN.PointsOverStageZero
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.LiftedPoints
import Canon.Lemmas.LanglandsSpectral.LS.ConnectedRelativeFibres
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeformationZero
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.SquareZeroSpheres

/-!
# Connected deformations

Let a Postnikov local prestack have connected deformations along `T ⊕ N[n]` for `n ≥ 2`.  Over a
simplicial module without homology in degrees below two a point over `K` then has one class of
deformations: `K ⊕ M` has a semifree model `R` without homology in degree one, so transport along
every step of the tower of `R` is full, and the stage zero of `R` is seen by `π₀`.

## Main results

* `LanglandsSpectral.isIso_resolvedClass_postnikovStep`
* `LanglandsSpectral.subsingleton_π₀_moduleFibre_deformations`
* `LanglandsSpectral.subsingleton_π₀_moduleFibre_deformations_of_exactAt_zero`
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite DerivedGeometry InfinityCat
open DerivedGeometry.DGQuotient (commQuotient commQuotientMap commQuotientMap_surjective
  commQuotientMap_eq_zero_iff homogeneousIdeal mem_homogeneousIdeal_of_mem
  component_mem_of_mem_homogeneousIdeal)
open DerivedGeometry.CotangentSpacePoint (pointVertex)
open CommDGAlgCat (homologyModule toHomologyModule homogeneousCycles toHomologyModule_eq_zero_iff)
open SSet (leftFibrations hoObj edgeClass)
open MonoidalCategory CartesianMonoidalCategory

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- The top cycles of the stage `n + 1` vanish when the algebra has no homology in degree
`n + 1`. -/
theorem eq_zero_of_mem_topCycles {A : CommDGAlgCat.{u} k} (hA : ∀ i < 0, A.obj.deg i = ⊥) (n : ℕ)
    [Subsingleton (homologyModule A ((n : ℤ) + 1))] {i : ℤ}
    {x : (postnikov hA (n + 1)).obj.carrier} (hx : x ∈ topCycles hA n i) : x = 0 := by
  by_cases hi : i = (n : ℤ) + 1
  · subst hi
    rw [topCycles, if_pos rfl] at hx
    obtain ⟨hxd, hdx⟩ := hx
    obtain ⟨a, ha, rfl⟩ := exists_eq_postnikovMap hA hxd
    have hda : A.obj.d a = 0 := eq_of_postnikovMap_eq hA (n := n + 1)
      (i := (n : ℤ) + 1 - 1) (by push_cast; omega) (A.obj.d_mem ha) (zero_mem _) (by
        rw [map_zero]
        exact ((postnikovMap hA (n + 1)).hom.map_d a).symm.trans hdx)
    have hb := (toHomologyModule_eq_zero_iff (A := A)
      (⟨a, ha, hda⟩ : homogeneousCycles A ((n : ℤ) + 1))).1 (Subsingleton.elim _ _)
    obtain ⟨w, hw, hwa⟩ := hb
    refine (postnikovMap_eq_zero_iff hA ha).2 ?_
    rw [show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; rfl, postnikovDeg_self]
    exact ⟨w, by push_cast; exact hw, hwa⟩
  · rw [topCycles, if_neg hi] at hx
    exact (Submodule.mem_bot k).1 hx

/-- **A step of the tower is invertible where the homology vanishes.** -/
theorem isIso_resolvedClass_postnikovStep {A : CommDGAlgCat.{u} k}
    (hA : ∀ i < 0, A.obj.deg i = ⊥) (n : ℕ) [Subsingleton (homologyModule A ((n : ℤ) + 1))] :
    IsIso (resolvedClass (postnikovStep hA n)) := by
  classical
  let S := postnikovSquareZero hA n
  have hquot : ∀ i : ℤ, i < 0 → (commQuotient S.isDGIdeal_ker).obj.deg i = ⊥ := fun i hi =>
    (Submodule.eq_bot_iff _).2 fun q hq => by
      obtain ⟨x, hx, rfl⟩ := DGQuotient.exists_commQuotientMap_eq hq
      rw [eq_zero_of_connective (postnikov_connective hA (n + 1)) hi hx, map_zero]
  have hbij : Function.Bijective (commQuotientMap S.isDGIdeal_ker).hom.toAlgHom := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, commQuotientMap_surjective⟩
    have hx' : x ∈ homogeneousIdeal (topCycles hA n) (mul_mem_topCycles hA n)
        (mul_mem_topCycles' hA n) := commQuotientMap_eq_zero_iff.1 hx
    rw [← DirectSum.sum_support_decompose (postnikov hA (n + 1)).obj.deg x]
    exact Finset.sum_eq_zero fun i _ => eq_zero_of_mem_topCycles hA n
      (component_mem_of_mem_homogeneousIdeal (topCycles_le hA n) hx' i)
  have : IsIso (resolvedClass (commQuotientMap S.isDGIdeal_ker)) :=
    isIso_resolvedClass_of_bijective (postnikov_connective hA (n + 1)) hquot _ hbij
  have : IsIso (resolvedClass (postnikovForget hA n)) := by
    obtain ⟨v, hv⟩ := exists_inv_resolvedClass hquot (postnikov_connective hA n)
      (postnikovForget hA n) (postnikovForget_surjective hA n)
      fun a ha hda => exists_postnikovForget_primitive' hA ha hda
    exact ⟨v, hv⟩
  rw [← commQuotientMap_postnikovForget hA n, resolvedClass_comp]
  infer_instance

/-- **Points over a semifree algebra without first homology are determined by their images over
the stage zero** where deformations along `T ⊕ N[n]` are connected for `n ≥ 2`. -/
theorem π₀_mk_eq_of_transports_stageZero {W : Over (animatedAlgebras k : SSet.{u + 1})}
    (hW : leftFibrations W.hom) (hl : IsPostnikovLocal W)
    (h : ∀ n : ℕ, InjectiveOnShift W (n + 2 : ℕ)) {A : CommDGAlgCat.{u} k}
    (hA : ∀ i < 0, A.obj.deg i = ⊥) (hsA : IsSemifree A)
    [Subsingleton (homologyModule A (1 : ℤ))] {x x' : (algebraFibre W A) _⦋0⦌}
    {y : (algebraFibre W (postnikov hA 0)) _⦋0⦌}
    (hx : Transports (resolvedClass (postnikovMap hA 0)) x y)
    (hx' : Transports (resolvedClass (postnikovMap hA 0)) x' y) :
    SSet.π₀.mk x = SSet.π₀.mk x' := by
  have := animatedAlgebras.quasicategory k
  refine π₀_mk_eq_of_full_postnikovSteps hW hl hA hsA (fun n => ?_) hx hx'
  cases n with
  | zero =>
    have : Subsingleton (homologyModule A (((0 : ℕ) : ℤ) + 1)) := by
      rw [Nat.cast_zero, zero_add]; infer_instance
    have := isIso_resolvedClass_postnikovStep hA 0
    exact IsTransport.full_of_isIso hW _
  | succ n => exact full_isTransport_postnikovStep hW hl hA hsA (n + 1) (h n) (h (n + 1))

variable {K : CommAlgCat.{u} k} {Y : Prestack k} {σ : Y.points _⦋0⦌}

attribute [local instance] rightModule isCentralScalar_rightModule squareZeroAlgebra

/-- The inclusion of `K` in `K ⊕ M`. -/
def simplicialInclusion (M : SimplicialObject (ModuleCat.{u} K)) :
    constantSimplicialAlgebra K ⟶ simplicialSquareZero M where
  app d := CommAlgCat.ofHom
    ({ TrivSqZeroExt.inlHom K (M.obj d) with commutes' := fun _ => rfl } :
      K →ₐ[k] TrivSqZeroExt K (M.obj d))
  naturality d d' θ := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun a => ?_)
    exact (TrivSqZeroExt.map_inl (M.map θ).hom a).symm

omit [Algebra ℚ k] in
/-- The inclusion is a section of the augmentation. -/
theorem simplicialInclusion_augmentation (M : SimplicialObject (ModuleCat.{u} K)) :
    simplicialInclusion M ≫ (simplicialAugmentation K).app M = 𝟙 _ :=
  NatTrans.ext (funext fun _ => CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl))

omit [Algebra ℚ k] in
/-- An injective map of `π₀` is a monomorphism on points. -/
theorem mono_edgeMap_piZero {x y : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge x y)
    (he : Function.Injective ((animatedAlgebras.piZeroChain e.edge).map
      (homOfLE (Fin.zero_le (1 : Fin 2)))).hom) :
    Mono (edgeMap (animatedAlgebras.piZero k) e) := by
  have : Mono ((animatedAlgebras.piZeroChain e.edge).map (homOfLE (Fin.zero_le (1 : Fin 2)))) :=
    ConcreteCategory.mono_of_injective _ he
  have hm : ∀ {A B : CommAlgCat.{u} k} (h : A = B), Mono (eqToHom h) := fun h => by
    subst h; infer_instance
  exact mono_comp' (hm _) (mono_comp' this (hm _))

/-- The animated algebra of a simplicial algebra. -/
abbrev simplicialVertex (B : SimplicialObject (CommAlgCat.{u} k)) :
    (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌ :=
  (animatedAlgebras.ofSimplicialAlgebraFunctor k).app _ (ComposableArrows.mk₀ B)

/-- The edge of a map of simplicial algebras. -/
abbrev simplicialEdge {B B' : SimplicialObject (CommAlgCat.{u} k)} (f : B ⟶ B') :
    SSet.Edge (simplicialVertex B) (simplicialVertex B') :=
  (nerve.edgeMk f).map (animatedAlgebras.ofSimplicialAlgebraFunctor k)

/-- An invertible edge stays invertible between equal vertices. -/
theorem isInvertibleEdge_ofEq {S : SSet.{u}} {x₀ x₁ y₀ y₁ : S _⦋0⦌} (e : SSet.Edge x₀ x₁)
    (h₀ : x₀ = y₀) (h₁ : x₁ = y₁) (he : InfinityCat.IsInvertibleEdge e) :
    InfinityCat.IsInvertibleEdge (e.ofEq h₀ h₁) :=
  InfinityCat.isInvertibleEdge_of_edge_eq (f := e) rfl he

omit [Algebra ℚ k] in
/-- Injective maps of components give injective maps of `π₀`. -/
theorem injective_piZero_simplicialEdge {B B' : SimplicialObject (CommAlgCat.{u} k)}
    (f : B ⟶ B')
    (hf : Function.Injective (SSet.mapπ₀ (((simplicialPoints k).map f).app (op ⟨1⟩)).hom)) :
    Function.Injective ((animatedAlgebras.piZeroChain (simplicialEdge f).edge).map
      (homOfLE (Fin.zero_le (1 : Fin 2)))).hom := by
  have e : (simplicialEdge f).edge = (ProductDiagram.toAnimated k).app (op ⦋1⦌)
      (ComposableArrows.mk₁ ((ProductDiagram.ofSimplicialAlgebra k).map f)) := by
    change (animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋1⦌) (ComposableArrows.mk₁ f) = _
    rw [← nerveMap_ofSimplicialAlgebra_comp_toAnimated]
    exact congrArg ((ProductDiagram.toAnimated k).app _) (CategoryTheory.nerveMap_app_mk₁ _ _)
  rw [e]
  exact injective_piZeroChain_map _ _ hf

/-- Points over `K ⊕ M` with one image over `K` are in one component, when points over a semifree
algebra with the homology of `K ⊕ M` in degree one are determined at the stage zero. -/
theorem π₀_mk_eq_of_transports_augmentation (M : SimplicialObject (ModuleCat.{u} K))
    (hM : ((normalisedChains K).obj M).ExactAt 0)
    (hstage : ∀ (A : CommDGAlgCat.{u} k) (hA : ∀ i < 0, A.obj.deg i = ⊥), IsSemifree A →
      (((normalisedChains K).obj M).ExactAt 1 → Subsingleton (homologyModule A (1 : ℤ))) →
        ∀ x x' y, Transports (W := Y.obj) (resolvedClass (postnikovMap hA 0)) x y →
          Transports (resolvedClass (postnikovMap hA 0)) x' y →
            SSet.π₀.mk x = SSet.π₀.mk x') :
    ∀ x x' y, Transports (W := Y.obj)
        (edgeClass (simplicialEdge ((simplicialAugmentation K).app M))) x y →
      Transports (edgeClass (simplicialEdge ((simplicialAugmentation K).app M))) x' y →
        SSet.π₀.mk x = SSet.π₀.mk x' := by
  have := animatedAlgebras.quasicategory k
  have hY := Y.property
  let B := simplicialSquareZero M
  obtain ⟨-, -, G, -, hG⟩ := isEquivalence_toAnimated k
  obtain ⟨e, he⟩ := hG.exists_edge (simplicialVertex B)
  obtain ⟨R, hR⟩ := exists_algebraVertex_eq (G.app _ (simplicialVertex B))
  obtain ⟨e, he⟩ : ∃ e : SSet.Edge ((toAnimated k).app _ (algebraVertex R)) (simplicialVertex B),
      InfinityCat.IsInvertibleEdge e :=
    ⟨e.ofEq (congrArg ((toAnimated k).app _) hR.symm) rfl, isInvertibleEdge_ofEq e _ _ he⟩
  have hA : ∀ i < 0, R.1.obj.deg i = ⊥ := fun i hi => (Submodule.eq_bot_iff _).2 fun a ha =>
    eq_zero_of_isSemifree_of_neg R.2 i hi a ha
  have hR₁ : ((normalisedChains K).obj M).ExactAt 1 → Subsingleton (homologyModule R.1 (1 : ℤ)) :=
    fun h₁ => (InjectiveSphereClasses.of_invertibleEdge 1 e he (injectiveSphereClasses_squareZero M
      h₁)).subsingleton_homologyModule (σ := algebraVertex R) (i := (0 : Fin 1))
  -- the model, resolved
  have hproj : IsIso (modelledMap (X := resolvedAlgebra R.1) (Y := R) (resolutionProj R.1)) :=
    (isInvertibleEdge_iff_isIso_class _).1 (InfinityCat.IsInvertibleEdge.map
      (IsHomologyBijective.isInvertibleEdge (X := resolvedAlgebra R.1) (Y := R)
        (isHomologyBijective_resolutionProj hA)) (toAnimated k))
  let φ : hoObj (resolvedPoint R.1) ⟶ hoObj (simplicialVertex B) :=
    modelledMap (X := resolvedAlgebra R.1) (Y := R) (resolutionProj R.1) ≫ edgeClass e
  have he' : IsIso (edgeClass e) := (isInvertibleEdge_iff_isIso_class e).1 he
  have hφ : IsIso φ := IsIso.comp_isIso' hproj he'
  let a := edgeClass (simplicialEdge ((simplicialAugmentation K).app M))
  let s := edgeClass (simplicialEdge (simplicialInclusion M))
  let c := inv φ ≫ resolvedClass (postnikovMap hA 0)
  obtain ⟨S, j, hj⟩ := exists_invertible_discreteEdge (postnikov_zero_discrete hA)
  have : IsIso (edgeClass j) := (isInvertibleEdge_iff_isIso_class j).1 hj
  let E := simplicialEdge ((simplicialAugmentation K).app M)
  let I := simplicialEdge (simplicialInclusion M)
  have : Mono (edgeMap (animatedAlgebras.piZero k) E) := mono_edgeMap_piZero _
    (injective_piZero_simplicialEdge _ (injective_mapπ₀_augmentation M hM))
  have hc : a ≫ s ≫ c = c := by
    obtain ⟨u', hu⟩ := TwoCells.exists_homMk_eq (edgeClass E ≫ edgeClass I)
    obtain ⟨c', hc'⟩ := TwoCells.exists_homMk_eq (c ≫ inv (edgeClass j))
    obtain ⟨t, ht⟩ := TwoCells.exists_homMk_eq (edgeClass u' ≫ edgeClass c')
    obtain ⟨s₁⟩ := (TwoCells.nonempty_compStruct_iff E I u').2 hu.symm
    obtain ⟨s₂⟩ := (TwoCells.nonempty_compStruct_iff u' c' t).2 ht.symm
    have hIE : edgeMap (animatedAlgebras.piZero k) I ≫ edgeMap (animatedAlgebras.piZero k) E =
        𝟙 _ := by
      obtain ⟨t'⟩ := (nerve.nonempty_compStruct_iff _ _ (𝟙 (constantSimplicialAlgebra K))).2
        (simplicialInclusion_augmentation M)
      refine (edgeMap_comp (animatedAlgebras.piZero k) (e := I) (e' := E)
        (t'.map (animatedAlgebras.ofSimplicialAlgebraFunctor k))).trans ?_
      rw [nerve.edgeMk_id]
      exact (congrArg (edgeMap (animatedAlgebras.piZero k)) (SSet.Edge.map_id _ _)).trans
        ((congrArg nerve.homEquiv (SSet.Edge.map_id _ _)).trans (nerve.homEquiv_id _))
    have hEI : edgeMap (animatedAlgebras.piZero k) E ≫ edgeMap (animatedAlgebras.piZero k) I =
        𝟙 _ := by
      exact (cancel_mono (edgeMap (animatedAlgebras.piZero k) E)).1 ((Category.assoc _ _ _).trans
        ((congrArg (edgeMap (animatedAlgebras.piZero k) E ≫ ·) hIE).trans
          ((Category.comp_id _).trans (Category.id_comp _).symm)))
    have key := edgeClass_eq_of_edgeMap_piZero_eq t c' (by
      rw [← edgeMap_comp _ s₂, ← edgeMap_comp _ s₁, hEI, Category.id_comp])
    refine (cancel_mono (inv (edgeClass j))).1 ?_
    exact ((congrArg (· ≫ inv (edgeClass j)) (Category.assoc a s c).symm).trans
      ((Category.assoc _ _ _).trans ((congrArg₂ (· ≫ ·) hu.symm hc'.symm).trans
        (ht.symm.trans (key.trans hc')))))
  intro x x' y hx hx'
  obtain ⟨z, hz⟩ := Transports.exists_right hY (s ≫ c) y
  obtain ⟨w, hw⟩ := Transports.exists_right hY (inv φ) x
  obtain ⟨w', hw'⟩ := Transports.exists_right hY (inv φ) x'
  have h₁ : Transports (resolvedClass (postnikovMap hA 0)) w z :=
    hw.div' hY ((congrArg (Transports (W := Y.obj) · x z) hc).mp (hx.trans hY hz)) rfl
  have h₂ : Transports (resolvedClass (postnikovMap hA 0)) w' z :=
    hw'.div' hY ((congrArg (Transports (W := Y.obj) · x' z) hc).mp (hx'.trans hY hz)) rfl
  have hww := hstage R.1 hA R.2 hR₁ w w' z h₁ h₂
  exact injective_transports_of_isIso hY (inv φ) x x' w' (hw.congr hY rfl hww) hw'

omit [Algebra ℚ k] in
/-- A point has one class of deformations over `M` where points over `K ⊕ M` with one image over
`K` are in one component. -/
theorem subsingleton_π₀_moduleFibre_of_augmentation (hσ : Y.proj.app _ σ = pointVertex K)
    (M : SimplicialObject (ModuleCat.{u} K))
    (hinj : ∀ x x' y, Transports (W := Y.obj)
        (edgeClass (simplicialEdge ((simplicialAugmentation K).app M))) x y →
      Transports (edgeClass (simplicialEdge ((simplicialAugmentation K).app M))) x' y →
        SSet.π₀.mk x = SSet.π₀.mk x') :
    Subsingleton (SSet.π₀ (moduleFibre (deformationsOver K Y σ) M)) := by
  have := animatedAlgebras.quasicategory k
  have hY := Y.property
  let B := simplicialSquareZero M
  let E := simplicialEdge ((simplicialAugmentation K).app M)
  let I := simplicialEdge (simplicialInclusion M)
  let m : (Δ[1] : SSet.{u + 1}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)
  let ι : SSet.Edge m (SSet.stdSimplex.obj₀Equiv.symm (Fin.last 1)) :=
    SSet.Edge.mk (SSet.yonedaEquiv (𝟙 _))
      (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
      (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
  have h₀ : (augmentationPath M).app _ m = simplicialVertex B :=
    (ι.map (augmentationPath M)).src_eq.symm.trans
      ((congrArg ((animatedAlgebras k : SSet.{u + 1}).δ 1) (augmentationPath_edge M)).trans
        E.src_eq)
  have ha : edgeClass (diagramEdge (augmentationPath M) ι h₀ (augmentationPath_one M)) =
      edgeClass E :=
    congrArg edgeClass (SSet.Edge.ext (augmentationPath_edge M))
  have hs : edgeClass I ≫ edgeClass E = 𝟙 _ := by
    obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff _ _ (𝟙 (constantSimplicialAlgebra K))).2
      (simplicialInclusion_augmentation M)
    refine ((TwoCells.nonempty_compStruct_iff I E _).1
      ⟨t.map (animatedAlgebras.ofSimplicialAlgebraFunctor k)⟩).trans ?_
    rw [nerve.edgeMk_id]
    exact (congrArg edgeClass (SSet.Edge.map_id _ _)).trans
      (SSet.Truncated.HomotopyCategory.homMk_id _)
  have hc := connected_relFibre_of_split hY (augmentationPath M) ι
    (leftAnodyne_vertexZero 1) h₀ (augmentationPath_one M) ha hs
    hinj (deformationPoint hσ)
  have := hc.1
  exact (HigherCat.isWeakEquivalence_of_isIso
    (deformationFibreIso M hσ).hom).bijective_mapπ₀.1.subsingleton

/-- **Deformations over a module without homology below degree two form one class** where
deformations along `T ⊕ N[n]` are connected for `n ≥ 2`. -/
theorem subsingleton_π₀_moduleFibre_deformations (hl : IsPostnikovLocal Y.obj)
    (h : ∀ n : ℕ, InjectiveOnShift Y.obj (n + 2 : ℕ)) (hσ : Y.proj.app _ σ = pointVertex K)
    (M : SimplicialObject (ModuleCat.{u} K))
    (hM : ∀ i < 2, ((normalisedChains K).obj M).ExactAt i) :
    Subsingleton (SSet.π₀ (moduleFibre (deformationsOver K Y σ) M)) :=
  subsingleton_π₀_moduleFibre_of_augmentation hσ M
    (π₀_mk_eq_of_transports_augmentation M (hM 0 (by norm_num)) fun _ hA hsA h₁ _ _ _ hx hx' =>
      have := h₁ (hM 1 (by norm_num))
      π₀_mk_eq_of_transports_stageZero Y.property hl h hA hsA hx hx')

/-- **Deformations over a module without homology in degree zero form one class** where
deformations along `T ⊕ N[n]` are connected for `n ≥ 1`. -/
theorem subsingleton_π₀_moduleFibre_deformations_of_exactAt_zero (hl : IsPostnikovLocal Y.obj)
    (h : ∀ n : ℕ, InjectiveOnShift Y.obj (n + 1 : ℕ)) (hσ : Y.proj.app _ σ = pointVertex K)
    (M : SimplicialObject (ModuleCat.{u} K)) (hM : ((normalisedChains K).obj M).ExactAt 0) :
    Subsingleton (SSet.π₀ (moduleFibre (deformationsOver K Y σ) M)) :=
  subsingleton_π₀_moduleFibre_of_augmentation hσ M
    (π₀_mk_eq_of_transports_augmentation M hM fun _ hA hsA _ _ _ _ hx hx' =>
      π₀_mk_eq_of_transports_postnikovMap Y.property hl h hA hsA hx hx')

omit [Algebra ℚ k] in
/-- A module in degree one has no homology in degree zero. -/
theorem exactAt_zero_suspendedModules (V : ModuleCat.{u} K) :
    ((normalisedChains K).obj ((suspendedModules K).obj V)).ExactAt 0 := by
  refine (HomologicalComplex.extend_exactAt_iff _ natDegrees (j := 0) (j' := 0) rfl).2
    (((HomologicalComplex.exactAt_single_obj (ComplexShape.down ℕ) 1 V 0 zero_ne_one)).of_iso
      ((CategoryTheory.Abelian.DoldKan.equivalence (A := ModuleCat.{u} K)).counitIso.app _).symm)

/-- Deformations over a suspended vector space form one class. -/
theorem subsingleton_π₀_deformations_suspendedModules (hl : IsPostnikovLocal Y.obj)
    (h : ∀ n : ℕ, InjectiveOnShift Y.obj (n + 1 : ℕ)) (hσ : Y.proj.app _ σ = pointVertex K)
    (V : ModuleCat.{u} K) :
    Subsingleton (SSet.π₀ (moduleFibre (deformationsOver K Y σ) ((suspendedModules K).obj V))) :=
  subsingleton_π₀_moduleFibre_deformations_of_exactAt_zero hl h hσ _
    (exactAt_zero_suspendedModules V)

end LanglandsSpectral

end
