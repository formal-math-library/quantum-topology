import Canon.Lemmas.InfinityCat.RationalOperadicColimit
import Canon.Lemmas.InfinityCat.RationalPairColimit
import Canon.Lemmas.InfinityCat.SectionKan.SlotTransport

/-!
# The tensor product of modules over a commutative algebra over the rational numbers

In the rational vector spaces let `M`, `N` and `P` be modules over a commutative algebra `R`.  The
module object of `P` is the tensor product of those of `M` and `N` if and only if a bilinear map
`M × N ⟶ P` makes `P` the tensor product of `M` and `N` over `R` in the sense of Mathlib.

## Main results

* `InfinityCat.FurtherTheory.RationalAlgebra.isModuleTensor_moduleObject_iff`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open scoped TensorProduct
open FoundationalLemmas.TensorPresentable
open FoundationalLemmas.TensorPresentable.RatVect hiding index

noncomputable section

namespace InfinityCat.FurtherTheory.RationalAlgebra

/-! ### Vector spaces as objects -/

/-- The family with one member under an object of the underlying infinity-category. -/
theorem underlyingIso_hom_app (V : Vect) : (underlyingIso.hom.app (op ⦋0⦌) (nerveEquiv.symm V)).1 =
    nerveEquiv.symm (single.obj V) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app underlyingIso_hom_ι (op ⦋0⦌)) _).trans
    (nerveMap_app_symm single V)

/-- Invertible edges between vector spaces are isomorphisms. -/
theorem exists_isIso_of_isInvertibleEdge {V W : Vect} {v w : (underlying proj : SSet.{1}) _⦋0⦌}
    (hv : v.1 = nerveEquiv.symm (single.obj V)) (hw : w.1 = nerveEquiv.symm (single.obj W))
    {e : Edge v w} (he : IsInvertibleEdge e) :
    ∃ φ : V ⟶ W, IsIso φ ∧ e.edge.1 = ComposableArrows.mk₁ (single.map φ) := by
  obtain rfl : v = underlyingIso.hom.app (op ⦋0⦌) (nerveEquiv.symm V) :=
    Subtype.ext (hv.trans (underlyingIso_hom_app V).symm)
  obtain rfl : w = underlyingIso.hom.app (op ⦋0⦌) (nerveEquiv.symm W) :=
    Subtype.ext (hw.trans (underlyingIso_hom_app W).symm)
  obtain ⟨φ, hφ⟩ := nerve.edgeMk_surjective ((e.map underlyingIso.inv).ofEq
    (Iso.hom_inv_id_app_apply underlyingIso (op ⦋0⦌) _)
    (Iso.hom_inv_id_app_apply underlyingIso (op ⦋0⦌) _))
  refine ⟨φ, isIso_of_isInvertibleEdge_edgeMk φ (isInvertibleEdge_of_edge_eq
    (f := e.map underlyingIso.inv) (congrArg Edge.edge hφ).symm (he.map _)), ?_⟩
  exact (congrArg Subtype.val ((Iso.inv_hom_id_app_apply underlyingIso (op ⦋1⦌) e.edge).symm.trans
    (congrArg (underlyingIso.hom.app (op ⦋1⦌)) (congrArg Edge.edge hφ).symm))).trans
      ((ConcreteCategory.congr_hom (NatTrans.congr_app underlyingIso_hom_ι (op ⦋1⦌)) _).trans
        (nerveMap_app_mk₁ _ φ))

section

variable (R V : Type) [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module ℚ V] [Module R V]
  [IsScalarTower ℚ R V]

/-- The vector space under a module object. -/
theorem forget_moduleObject : ((moduleForget proj (algebra R)).app (op ⦋0⦌) (moduleObject R V)).1 =
    nerveEquiv.symm (single.obj (ModuleCat.of ℚ V)) :=
  ComposableArrows.ext₀ (congrArg (fun b : Fin 1 → Bool =>
    (⟨1, fun j => member R V (b j)⟩ : RatVect.Fam)) (funext fun _ =>
      decide_eq_true (congrArg some (Subsingleton.elim (α := Fin 1) _ _))))

variable {V}

/-- An element of a module, as an element of the underlying vector space. -/
theorem mk₁_vector (v : V) : ComposableArrows.mk₁ (vector R v) =
    ComposableArrows.mk₁ (elements (X := fun _ : Fin 1 => ModuleCat.of ℚ V) fun _ => v) := by
  have key : ∀ b : Fin 1 → Bool, b = (fun _ => true) →
      ComposableArrows.mk₁ (elements fun j => coeff R V (b j) (TrivSqZeroExt.inr v)) =
        ComposableArrows.mk₁ (elements (X := fun _ : Fin 1 => ModuleCat.of ℚ V) fun _ => v) := by
    rintro _ rfl
    rfl
  exact key _ (funext fun _ => decide_eq_true (congrArg some (Subsingleton.elim (α := Fin 1) _ _)))

end

/-! ### The pair of modules -/

variable {R M N P : Type} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module ℚ M] [Module R M]
  [IsScalarTower ℚ R M] [AddCommGroup N] [Module ℚ N] [Module R N] [IsScalarTower ℚ R N]
  [AddCommGroup P] [Module ℚ P] [Module R P] [IsScalarTower ℚ R P]

/-- The object of a map out of two points. -/
abbrev pairAt (F : nerve (Under (FinPtd.of.{1} 2)) ⟶
    (commutativeModulesOver proj (algebra R) : SSet.{1})) {S : FinPtd.{1}}
    (f : FinPtd.of.{1} 2 ⟶ S) : (commutativeModulesOver proj (algebra R) : SSet.{1}) _⦋0⦌ :=
  F.app (op ⦋0⦌) (nerveEquiv.symm (Under.mk f))

/-- The edge of a map out of two points. -/
abbrev pairEdge (F : nerve (Under (FinPtd.of.{1} 2)) ⟶
    (commutativeModulesOver proj (algebra R) : SSet.{1})) {S : FinPtd.{1}}
    (f : FinPtd.of.{1} 2 ⟶ S) : (commutativeModulesOver proj (algebra R) : SSet.{1}) _⦋1⦌ :=
  F.app (op ⦋1⦌) (ComposableArrows.mk₁ (Under.homMk f : Under.mk (𝟙 _) ⟶ Under.mk f))

section

variable (β : M →ₗ[R] N →ₗ[R] P)

/-- The pair of `M` and `N` with the values of `β`. -/
theorem exists_pair : ∃ F, HasPushedValues proj (algebra R) (nerveMap (pairValues β)) F :=
  exists_hasPushedValues rfl (fun _ => pairValues_null β) (isCoCartesianEdge_pairValues β)

end

variable {β : M →ₗ[R] N →ₗ[R] P} {F : nerve (Under (FinPtd.of.{1} 2)) ⟶
    (commutativeModulesOver proj (algebra R) : SSet.{1})}
  (hF : HasPushedValues proj (algebra R) (nerveMap (pairValues β)) F)

include hF

/-- The module at a map out of the pair to one point. -/
theorem pairAt_eq_moduleObject {V : Type} [AddCommGroup V] [Module ℚ V] [Module R V]
    [IsScalarTower ℚ R V] {f : FinPtd.of.{1} 2 ⟶ FinPtd.of 1}
    (hV : Under.map f ⋙ pairValues β = values R V) : pairAt F f = (moduleObject R V).1 := by
  let y : (nerve (Under (FinPtd.of.{1} 2))) _⦋0⦌ := nerveEquiv.symm (Under.mk f)
  refine Subtype.ext (CommutativeModuleSimplex.ext ?_ (MarkedPointed.algebra_eq _)
    fun Δ p p' e => ?_)
  · refine (hF.chain_eq y).trans (SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
      (Eq.trans ?_ (yonedaEquiv_const _).symm)))
    exact (congrArg ((nerveMap (Under.forget _)).app _)
      (Equiv.apply_symm_apply SSet.yonedaEquiv y)).trans (ComposableArrows.ext₀ rfl)
  · refine (hF.map_eq y p).trans (Eq.trans ?_
      (congrArg (fun G => (nerveMap G).app Δ (MarkedPointed.ofMatched.app Δ p')) hV))
    change _ = (nerveMap (pairValues β)).app Δ ((nerveMap (Under.map f)).app Δ
      (MarkedPointed.ofMatched.app Δ p'))
    refine congrArg ((nerveMap (pairValues β)).app Δ) ?_
    obtain ⟨⟨θ, s⟩, hp⟩ := p
    obtain ⟨_, hp'⟩ := p'
    obtain rfl := e
    exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

/-- The edges from the pair to the modules. -/
theorem exists_edge_moduleObject {V : Type} [AddCommGroup V] [Module ℚ V] [Module R V]
    [IsScalarTower ℚ R V] {f : FinPtd.of.{1} 2 ⟶ FinPtd.of 1}
    (hV : Under.map f ⋙ pairValues β = values R V) :
    ∃ e : Edge (pairAt F (𝟙 _)) (moduleObject R V).1, e.edge = pairEdge F f ∧
      (commutativeModulesOver.proj proj (algebra R)).app _ e.edge = (nerve.edgeMk f).edge := by
  let g : Under.mk (𝟙 (FinPtd.of.{1} 2)) ⟶ Under.mk f := Under.homMk f
  exact ⟨((nerve.edgeMk g).map F).ofEq rfl (pairAt_eq_moduleObject hF hV), rfl,
    (congrArg (fun φ : nerve (Under (FinPtd.of.{1} 2)) ⟶ NFin.{1} =>
      φ.app (op ⦋1⦌) (ComposableArrows.mk₁ g)) hF.1).trans (nerveMap_app_mk₁ _ g)⟩

/-- The edges over the projections to the points are coCartesian. -/
theorem isCoCartesianEdge_rho (i : Fin 2) :
    IsCoCartesianEdge (commutativeModulesOver.proj proj (algebra R))
      (pairEdge F (FinPtd.rho.{1} 2 i)) := by
  have : InnerFibration proj := isCoCartesianFibration_proj.1
  exact hF.isCoCartesianEdge (isCoCartesianEdge_pairValues β) _
    ((congrArg NFin.IsInertEdge (nerveMap_app_mk₁ _ _)).mpr (NFin.isInertEdge_rho 2 i))

/-- The edges from the pair to the two modules. -/
theorem exists_edges : ∃ (e₀ : Edge (pairAt F (𝟙 _)) (moduleObject R M).1)
    (e₁ : Edge (pairAt F (𝟙 _)) (moduleObject R N).1),
      (commutativeModulesOver.proj proj (algebra R)).app _ e₀.edge = (NFin.rho 2 0).edge ∧
        IsCoCartesianEdge (commutativeModulesOver.proj proj (algebra R)) e₀.edge ∧
        (commutativeModulesOver.proj proj (algebra R)).app _ e₁.edge = (NFin.rho 2 1).edge ∧
        IsCoCartesianEdge (commutativeModulesOver.proj proj (algebra R)) e₁.edge := by
  obtain ⟨e₀, he₀, h₀⟩ := exists_edge_moduleObject hF (rho_zero_comp_pairValues β)
  obtain ⟨e₁, he₁, h₁⟩ := exists_edge_moduleObject hF (rho_one_comp_pairValues β)
  exact ⟨e₀, e₁, h₀, (congrArg (IsCoCartesianEdge _) he₀).mpr (isCoCartesianEdge_rho hF 0), h₁,
    (congrArg (IsCoCartesianEdge _) he₁).mpr (isCoCartesianEdge_rho hF 1)⟩

/-! ### The cocones -/

/-- The cocone of an edge over the fold consists of multilinear maps. -/
theorem exists_cocone {Q : Type} [AddCommGroup Q] [Module ℚ Q] [Module R Q] [IsScalarTower ℚ R Q]
    {g : Edge (pairAt F (𝟙 _)) (moduleObject R Q).1}
    (hg : (commutativeModulesOver.proj proj (algebra R)).app _ g.edge = (NFin.fold 2).edge) :
    ∃ c : TwoPointed.toUnder ⋙ pairValues β ⟶
        (Functor.const TwoPointed.{1}).obj (single.obj (ModuleCat.of ℚ Q)),
      nerveHomotopy c = modulePairCocone proj (algebra R) g hg := by
  have hX := hF.mem_fibre (Under.mk (𝟙 (FinPtd.of.{1} 2)))
  have h₀ : ι₀ ≫ modulePairCocone proj (algebra R) g hg =
      nerveMap (TwoPointed.toUnder ⋙ pairValues β) :=
    (ι₀_modulePairCocone g hg hX).trans ((hF.modulePair_eq hX).trans (nerveMap_comp' _ _).symm)
  have h₁ : ι₁ ≫ modulePairCocone proj (algebra R) g hg =
      nerveMap ((Functor.const TwoPointed.{1}).obj (single.obj (ModuleCat.of ℚ Q))) :=
    (ι₁_modulePairCocone g hg (moduleObject R Q).2).trans
      ((congrArg SSet.const (forget_moduleObject R Q)).trans (nerveMap_const _).symm)
  exact ⟨homotopyTransformation _ h₀ h₁, (eq_nerveHomotopy _ h₀ h₁).symm⟩

/-- The cocone of `β` consists of the products. -/
theorem modulePairCocone_app_eq {f : Edge (pairAt F (𝟙 _)) (moduleObject R P).1}
    (hf : (commutativeModulesOver.proj proj (algebra R)).app _ f.edge = (NFin.fold 2).edge)
    (he : f.edge = pairEdge F (FinPtd.fold 2)) (x : TwoPointed.{1}) :
    (modulePairCocone proj (algebra R) f hf).app (op ⦋1⦌)
      ((nerve TwoPointed.{1}).σ 0 (nerveEquiv.symm x), SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{1}))) =
        ComposableArrows.mk₁ (pairLeg β x) := by
  obtain ⟨e, hs, ht⟩ := f
  obtain rfl : e = _ := he
  have key : ∀ c : Fin 1 → Bool × Bool, c = (fun _ => (true, true)) →
      ComposableArrows.mk₁ (⟨fun _ => some (0 : Fin 1), pairProduct β (fun _ => some (0 : Fin 1))
        (pairMarks (TwoPointed.toUnder.obj x)) c⟩ : (TwoPointed.toUnder ⋙ pairValues β).obj x ⟶
          (⟨1, fun j => pairMember R M N P (c j)⟩ : RatVect.Fam)) =
        ComposableArrows.mk₁ (pairLeg β x) := by
    rintro _ rfl
    rfl
  have hm (j : Fin 1) : decide (some (0 : Fin 1) = some j) = true :=
    decide_eq_true (congrArg some (Subsingleton.elim _ _))
  refine (hF.map_eq _ _).trans ((congrArg ((nerveMap (pairValues β)).app (op ⦋1⦌)) ?_).trans
    ((nerveMap_app_mk₁ (pairValues β) (TwoPointed.toFold.app x)).trans
      (key _ (funext fun j => Prod.ext (hm j) (hm j)))))
  exact ComposableArrows.ext₁ rfl rfl (Under.UnderMorphism.ext rfl)

omit hF in
/-- The components of a cocone of multilinear maps. -/
theorem mk₁_app_eq {Q : Type} [AddCommGroup Q] [Module ℚ Q] [Module R Q] [IsScalarTower ℚ R Q]
    {g : Edge (pairAt F (𝟙 _)) (moduleObject R Q).1}
    {hg : (commutativeModulesOver.proj proj (algebra R)).app _ g.edge = (NFin.fold 2).edge}
    {c : TwoPointed.toUnder ⋙ pairValues β ⟶
      (Functor.const TwoPointed.{1}).obj (single.obj (ModuleCat.of ℚ Q))}
    (hc : nerveHomotopy c = modulePairCocone proj (algebra R) g hg) (x : TwoPointed.{1}) :
    ComposableArrows.mk₁ (c.app x) = (modulePairCocone proj (algebra R) g hg).app (op ⦋1⦌)
      ((nerve TwoPointed.{1}).σ 0 (nerveEquiv.symm x), SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{1}))) := by
  rw [← hc]
  exact (component_nerveHomotopy c x).symm.trans (component_eq_app_σ _ _)

/-- The tensor product of `M` and `N` is an operadic colimit. -/
theorem isOperadicColimit_pair (h : IsTensorProduct β)
    (hX : pairAt F (𝟙 _) ∈
      (fibre (commutativeModulesOver.proj proj (algebra R)) (NFin.pt 2)).obj (op ⦋0⦌))
    {f : Edge (pairAt F (𝟙 _)) (moduleObject R P).1}
    (hf : (commutativeModulesOver.proj proj (algebra R)).app _ f.edge = (NFin.fold 2).edge)
    (he : f.edge = pairEdge F (FinPtd.fold 2)) :
    IsOperadicColimit (modulePair proj (algebra R) ⟨_, hX⟩)
      (modulePairCocone proj (algebra R) f hf)
        ((moduleForget proj (algebra R)).app _ (moduleObject R P)) := by
  obtain ⟨c, hc⟩ := exists_cocone hF hf
  have hP : (moduleForget proj (algebra R)).app (op ⦋0⦌) (moduleObject R P) =
      underlyingIso.hom.app (op ⦋0⦌) (nerveEquiv.symm (ModuleCat.of ℚ P)) :=
    Subtype.ext ((forget_moduleObject R P).trans (underlyingIso_hom_app _).symm)
  rw [hF.modulePair_eq hX, ← hc, hP]
  exact isOperadicColimit_of_existsUnique c fun b γ hγ => existsUnique_desc h
    (fun x => mk₁_injective ((mk₁_app_eq hc x).trans (modulePairCocone_app_eq hF hf he x))) γ hγ

omit hF

/-- **The tensor product of modules is one of module objects.** -/
theorem isModuleTensor_moduleObject (h : IsTensorProduct β) :
    IsModuleTensor proj (algebra R) (moduleObject R M) (moduleObject R N) (moduleObject R P) := by
  obtain ⟨F, hF⟩ := exists_pair β
  obtain ⟨e₀, e₁, h₀, c₀, h₁, c₁⟩ := exists_edges hF
  obtain ⟨f, he, hf⟩ := exists_edge_moduleObject hF (fold_comp_pairValues β)
  exact ⟨isSymmetricMonoidal_proj, ⟨_, hF.mem_fibre (Under.mk (𝟙 _))⟩, e₀, e₁, f, hf, h₀, c₀, h₁,
    c₁, (isOperadicColimit_cuts_modulePair_iff hf).2 (isOperadicColimit_pair hF h _ hf he)⟩

variable (R M N P) in
/-- **The tensor product of module objects is one of modules.**  The edge from the pair to `P` gives
a map of `M ⊗[R] N` to `P`, which is invertible as both are the colimit, and linear over `R` as an
edge over the fold is. -/
theorem exists_isTensorProduct_of_isModuleTensor (h : IsModuleTensor proj (algebra R)
    (moduleObject R M) (moduleObject R N) (moduleObject R P)) :
    ∃ β : M →ₗ[R] N →ₗ[R] P, IsTensorProduct β := by
  obtain ⟨F, hF⟩ := exists_pair (TensorProduct.mk R M N)
  obtain ⟨e₀, e₁, h₀, c₀, h₁, c₁⟩ := exists_edges hF
  obtain ⟨f, he, hf⟩ := exists_edge_moduleObject hF (fold_comp_pairValues _)
  obtain ⟨g, hg, hgc⟩ := h.exists_edge (X := ⟨_, hF.mem_fibre (Under.mk (𝟙 _))⟩) h₀ c₀ h₁ c₁
  obtain ⟨w, T, hw, hT₂, hT₁, hT₀⟩ := exists_isInvertibleEdge_of_modulePairCocone hf hg
    (isOperadicColimit_pair hF (TensorProduct.isTensorProduct R M N) _ hf he) hgc
  obtain ⟨φ, hφ, hwφ⟩ :=
    exists_isIso_of_isInvertibleEdge (forget_moduleObject R _) (forget_moduleObject R P) hw
  -- the images of pure tensors under `φ`
  obtain ⟨c, hc⟩ := exists_cocone hF hf
  obtain ⟨γ, hγ⟩ := exists_cocone hF hg
  have hcγ : c ≫ (Functor.const _).map (single.map φ) = γ := by
    refine comp_eq_of_prism T (hT₂.trans hc.symm) (hT₀.trans ?_) (hT₁.trans hγ.symm)
    rw [nerveHomotopy_const_map, constEdge, Category.assoc]
    refine congrArg (snd _ _ ≫ ·) (SSet.yonedaEquiv.injective ?_)
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hwφ
  have h' : CommutativeModuleSimplex.chain g.edge.1 = SSet.yonedaEquiv.symm PairLinear.foldChain :=
    SSet.yonedaEquiv.injective (hg.trans (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm)
  have hm (m : M) (n : N) : IsComposite
      (ComposableArrows.mk₁ (elements (pairElements (R := R) (P := M ⊗[R] N) m n)))
      ((CommutativeModuleSimplex.toNerve g.edge.1 h').app (op ⦋1⦌)
        (ComposableArrows.mk₁ PairLinear.foldPair))
      (ComposableArrows.mk₁ (vector R (φ (m ⊗ₜ[R] n)))) := by
    rw [← PairLinear.modulePairCocone_app_pair hg h', ← mk₁_app_eq hγ, mk₁_vector, ← hcγ]
    refine isComposite_mk₁_iff.2 ⟨_, rfl, (Category.assoc _ _ _).symm.trans ?_⟩
    rw [mk₁_injective ((mk₁_app_eq hc _).trans (modulePairCocone_app_eq hF hf he _))]
    exact (congrArg (· ≫ single.map φ) (pairElements_pairLeg m n)).trans (elements_comp_single φ _)
  -- `φ` is linear over `R`
  have hlin (r : R) (m : M) (n : N) : φ ((r • m) ⊗ₜ[R] n) = r • φ (m ⊗ₜ[R] n) := by
    refine (carries_moduleObject_iff.1 (PairLinear.carries_of_fold hF h'
      (z := ComposableArrows.mk₁ (elements (tripleElements (P := M ⊗[R] N) m n r)))
      (a := ComposableArrows.mk₁ (elements (X := fun _ : Fin 1 => ModuleCat.of ℚ R) fun _ => r))
      ?_ ?_ ?_ (hm m n) (hm (r • m) n) ?_)).symm
    · rw [nerveMap_app_mk₁]
      exact isComposite_mk₁_iff.2 ⟨_, rfl, tripleElements_toPair m n r⟩
    · rw [nerveMap_app_mk₁]
      exact isComposite_mk₁_iff.2 ⟨_, rfl, tripleElements_absorb_zero m n r⟩
    · rw [nerveMap_app_mk₁]
      exact isComposite_mk₁_iff.2 ⟨_, rfl, tripleElements_toScalar m n r⟩
    · have e : (algebraSection proj (algebra R)).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (𝟙 (FinPtd.of.{1} 1))) = ComposableArrows.mk₁ (𝟙 (power R 1)) := by
        rw [show algebraSection proj (algebra R) = nerveMap (powers R) from
          (homVertexEquiv _ _).symm_apply_apply _]
        exact (nerveMap_app_mk₁ (powers R) (𝟙 _)).trans
          (congrArg ComposableArrows.mk₁ ((powers R).map_id _))
      rw [e]
      exact isComposite_mk₁_iff.2 ⟨_, rfl, Category.comp_id _⟩
  let l : M ⊗[R] N →ₗ[R] P :=
    { toFun := φ
      map_add' := map_add φ.hom
      map_smul' := fun r t => by
        refine TensorProduct.induction_on t ?_ (hlin r) fun s t hs ht => ?_
        · exact (congrArg φ (smul_zero r)).trans ((map_zero φ.hom).trans
            ((congrArg (r • ·) (map_zero φ.hom)).trans (smul_zero r)).symm)
        · exact (congrArg φ (smul_add r s t)).trans ((map_add φ.hom _ _).trans
            ((congrArg₂ (· + ·) hs ht).trans ((smul_add r _ _).symm.trans
              (congrArg (r • ·) (map_add φ.hom s t).symm)))) }
  exact ⟨(TensorProduct.mk R M N).compr₂ l, IsTensorProduct.of_equiv
    (LinearEquiv.ofBijective l (ConcreteCategory.bijective_of_isIso φ)) fun _ _ => rfl⟩

variable (R M N P) in
/-- **The tensor product of modules over a commutative algebra over `ℚ`** is the one of Mathlib. -/
theorem isModuleTensor_moduleObject_iff :
    IsModuleTensor proj (algebra R) (moduleObject R M) (moduleObject R N) (moduleObject R P) ↔
      ∃ β : M →ₗ[R] N →ₗ[R] P, IsTensorProduct β :=
  ⟨exists_isTensorProduct_of_isModuleTensor R M N P, fun ⟨_, h⟩ => isModuleTensor_moduleObject h⟩

end InfinityCat.FurtherTheory.RationalAlgebra
