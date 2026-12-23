import Canon.Lemmas.InfinityCat.RelativeTensor.Uniqueness
import Canon.Lemmas.InfinityCat.Stable.RightExactPrecomposition
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.SpectrumDiagrams
import Canon.Lemmas.InfinityCat.Stable.StablePushouts
import Canon.FurtherTheorems.PerfectStacks.SmallTensor

/-!
# Restriction along a functor that is balanced and exact in each variable

A functor `P` out of a two-sided bar construction that is balanced and exact in each variable stays
so after composition with an exact functor.  So restriction along `P` carries the exact functors
out of its target to functors that are balanced and exact in each variable, and `P` exhibits a
tensor product of small stable infinity-categories exactly when this restriction is an equivalence
for every test category.  Then every functor that is balanced and exact in each variable factors
through `P`, by an exact functor that is unique up to natural equivalence.

## Main results

* `FurtherTheorems.PerfectStacks.exactRestriction`: restriction along `P`.
* `FurtherTheorems.PerfectStacks.isSmallStableTensor_iff`: the criterion for a tensor product.
* `FurtherTheorems.PerfectStacks.IsSmallStableTensor.exists_factor`,
  `FurtherTheorems.PerfectStacks.IsSmallStableTensor.areNaturallyEquivalent`: the factorisation.
* `FurtherTheorems.PerfectStacks.IsSmallStableTensor.exists_isEquivalence`: two tensor products are
  equivalent.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
  InfinityCat

namespace FurtherTheorems.PerfectStacks

variable {A M N T E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A}

/-- A vertex of the simplicial set of exact functors is an exact functor. -/
theorem mem_rightExactFunctors_iff (x : ((ihom T).obj E) _⦋0⦌) :
    x ∈ (SSet.rightExactFunctors T E).obj (op ⦋0⦌) ↔
      SSet.IsRightExact ((homVertexEquiv T E).symm x) := by
  rw [InfinityFoundations.homVertexEquiv_symm_eq_homOfVertex]
  exact vertex_mem_fullSubcomplex_iff x

/-- A vertex of the simplicial set of balanced exact functors is a balanced exact functor. -/
theorem mem_balancedExactFunctors_iff (x : ((ihom (pullback r l)).obj E) _⦋0⦌) :
    x ∈ (balancedExactFunctors p r l E).obj (op ⦋0⦌) ↔
      IsBalancedExact p r l ((homVertexEquiv _ E).symm x) :=
  vertex_mem_fullSubcomplex_iff x

section Comp

variable [Quasicategory (tensoredUnderlying p r : SSet.{u})]
  [Quasicategory (tensoredUnderlying p l : SSet.{u})] [Quasicategory T] [Quasicategory E]
  {P : pullback r l ⟶ T}

/-- A functor that is balanced and exact in each variable stays so after composition with an exact
functor. -/
theorem IsBalancedExact.comp (hP : IsBalancedExact p r l P) {φ : T ⟶ E}
    (hφ : SSet.IsRightExact φ) : IsBalancedExact p r l (P ≫ φ) := by
  obtain ⟨hinv, H, h₁, h₂, heq⟩ := hP
  refine ⟨fun e he => isInvertibleEdge_of_edge_eq (f := (Edge.mk' (P.app _ e)).map φ) rfl
    ((hinv e he).map φ), H ≫ φ, fun y => ?_, fun x => ?_, ?_⟩
  · rw [← Category.assoc]
    exact isRightExact_comp (h₁ y) hφ
  · rw [← Category.assoc]
    exact isRightExact_comp (h₂ x) hφ
  · simpa only [Category.assoc] using heq.comp_right φ

/-- Restriction along a functor that is balanced and exact in each variable, on exact functors. -/
theorem range_pre_le_balancedExactFunctors (hP : IsBalancedExact p r l P) :
    Subcomplex.range ((SSet.rightExactFunctors T E).ι ≫ (MonoidalClosed.pre P).app E) ≤
      balancedExactFunctors p r l E :=
  range_le_fullSubcomplex _ fun x => by
    change IsBalancedExact p r l
      ((homVertexEquiv _ E).symm (((MonoidalClosed.pre P).app E).app _ x.1))
    rw [homVertexEquiv_symm_pre_app]
    exact hP.comp ((mem_rightExactFunctors_iff x.1).1 x.2)

/-- Restriction along a functor `P` that is balanced and exact in each variable, from the exact
functors out of its target to the functors that are balanced and exact in each variable. -/
noncomputable def exactRestriction (hP : IsBalancedExact p r l P) (E : SSet.{u}) [Quasicategory E] :
    (SSet.rightExactFunctors T E : SSet.{u}) ⟶ balancedExactFunctors p r l E :=
  Subcomplex.lift _ (range_pre_le_balancedExactFunctors hP)

/-- The restriction along `P` is precomposition with `P`. -/
theorem exactRestriction_ι (hP : IsBalancedExact p r l P) :
    exactRestriction hP E ≫ (balancedExactFunctors p r l E).ι =
      (SSet.rightExactFunctors T E).ι ≫ (MonoidalClosed.pre P).app E :=
  Subcomplex.lift_ι _ _

/-- The value of the restriction along `P` at an exact functor is the composite. -/
theorem exactRestriction_app_vertex (hP : IsBalancedExact p r l P)
    (x : (SSet.rightExactFunctors T E : SSet.{u}) _⦋0⦌) :
    ((exactRestriction hP E).app _ x).1 =
      homVertexEquiv (pullback r l) E (P ≫ (homVertexEquiv T E).symm x.1) :=
  congrArg (((MonoidalClosed.pre P).app E).app _) ((homVertexEquiv T E).apply_symm_apply x.1).symm

end Comp

/-- The functors to a quasicategory that are balanced and exact in each variable form a
quasicategory. -/
instance quasicategory_balancedExactFunctors [Quasicategory E] :
    Quasicategory (balancedExactFunctors p r l E : SSet.{u}) :=
  quasicategory_fullSubcomplex _

/-- **The criterion.**  A functor that is balanced and exact in each variable exhibits a tensor
product exactly when restriction along it is an equivalence for every test category. -/
theorem isSmallStableTensor_iff [Quasicategory (tensoredUnderlying p r : SSet.{u})]
    [Quasicategory (tensoredUnderlying p l : SSet.{u})] [Quasicategory T] {P : pullback r l ⟶ T}
    (hP : IsBalancedExact p r l P) :
    IsSmallStableTensor.{w} p r l P ↔
      (IsSmallStable.{w} (tensoredUnderlying p r : SSet.{u}) ∧
          IsSmallStable.{w} (tensoredUnderlying p l : SSet.{u}) ∧ IsSmallStable.{w} T) ∧
        ∀ (E : SSet.{u}) [Quasicategory E], IsSmallStable.{w} E →
          InfinityCat.IsEquivalence (exactRestriction hP E) := by
  refine ⟨fun ⟨h, _, hE⟩ => ⟨h, fun E _ hs => ?_⟩, fun ⟨h, hE⟩ => ⟨h, hP, fun E hs => ?_⟩⟩
  · obtain ⟨R, hR, hRe⟩ := hE E hs
    rwa [show exactRestriction hP E = R from (cancel_mono (balancedExactFunctors p r l E).ι).1
      ((exactRestriction_ι hP).trans hR.symm)]
  · have := hs.1.quasicategory
    exact ⟨_, exactRestriction_ι hP, hE E hs⟩

namespace IsSmallStableTensor

variable {P : pullback r l ⟶ T}

/-- **Factorisation.**  A functor into an object of `st` that is balanced and exact in each variable
factors through a tensor product by an exact functor. -/
theorem exists_factor (hP : IsSmallStableTensor.{w} p r l P) (hE : IsSmallStable.{w} E)
    {G : pullback r l ⟶ E} (hG : IsBalancedExact p r l G) :
    ∃ φ : T ⟶ E, SSet.IsRightExact φ ∧ AreNaturallyEquivalent (P ≫ φ) G := by
  obtain ⟨hM, hN, hT⟩ := hP.1
  have := hM.1.quasicategory
  have := hN.1.quasicategory
  have := hT.1.quasicategory
  have := hE.1.quasicategory
  obtain ⟨-, -, S, -, hS⟩ := ((isSmallStableTensor_iff hP.2.1).1 hP).2 E hE
  let v : (balancedExactFunctors p r l E : SSet.{u}) _⦋0⦌ :=
    ⟨homVertexEquiv (pullback r l) E G, (mem_balancedExactFunctors_iff _).2
      (by rwa [Equiv.symm_apply_apply])⟩
  refine ⟨(homVertexEquiv T E).symm (S.app _ v).1,
    (mem_rightExactFunctors_iff _).1 (S.app _ v).2, ?_⟩
  rw [areNaturallyEquivalent_iff_vertexIso, ← exactRestriction_app_vertex hP.2.1]
  exact nonempty_hoIso_map (balancedExactFunctors p r l E).ι
    (vertexIso_app_of_areNaturallyEquivalent hS v)

/-- **Uniqueness of the factor.**  Two exact functors out of a tensor product with naturally
equivalent restrictions along the universal functor are naturally equivalent. -/
theorem areNaturallyEquivalent (hP : IsSmallStableTensor.{w} p r l P) (hE : IsSmallStable.{w} E)
    {φ ψ : T ⟶ E} (hφ : SSet.IsRightExact φ) (hψ : SSet.IsRightExact ψ)
    (h : AreNaturallyEquivalent (P ≫ φ) (P ≫ ψ)) : AreNaturallyEquivalent φ ψ := by
  obtain ⟨hM, hN, hT⟩ := hP.1
  have := hM.1.quasicategory
  have := hN.1.quasicategory
  have := hT.1.quasicategory
  have := hE.1.quasicategory
  obtain ⟨-, -, S, hS, -⟩ := ((isSmallStableTensor_iff hP.2.1).1 hP).2 E hE
  let v : ∀ χ : T ⟶ E, SSet.IsRightExact χ → (SSet.rightExactFunctors T E : SSet.{u}) _⦋0⦌ :=
    fun χ hχ => ⟨homVertexEquiv T E χ, (mem_rightExactFunctors_iff _).2
      (by rwa [Equiv.symm_apply_apply])⟩
  have h' : ((ihom (pullback r l)).obj E).VertexIso
      ((exactRestriction hP.2.1 E).app _ (v φ hφ)).1
      ((exactRestriction hP.2.1 E).app _ (v ψ hψ)).1 := by
    rw [exactRestriction_app_vertex, exactRestriction_app_vertex]
    simpa [v] using areNaturallyEquivalent_iff_vertexIso.1 h
  obtain ⟨m⟩ := nonempty_hoIso_map S (vertexIso_fullSubcomplex h')
  obtain ⟨a⟩ := vertexIso_app_of_areNaturallyEquivalent hS (v φ hφ)
  obtain ⟨b⟩ := vertexIso_app_of_areNaturallyEquivalent hS (v ψ hψ)
  exact areNaturallyEquivalent_iff_vertexIso.2
    (nonempty_hoIso_map (SSet.rightExactFunctors T E).ι ⟨a ≪≫ m ≪≫ b.symm⟩)

/-- A functor that exhibits a tensor product still does so after an equivalence of its target. -/
theorem comp_isEquivalence (hP : IsSmallStableTensor.{w} p r l P) {T' : SSet.{u}} {φ : T ⟶ T'}
    (hφ : InfinityCat.IsEquivalence φ) (hT' : IsSmallStable.{w} T') :
    IsSmallStableTensor.{w} p r l (P ≫ φ) := by
  obtain ⟨hM, hN, hT⟩ := hP.1
  have := hM.1.quasicategory
  have := hN.1.quasicategory
  have := hT.1.quasicategory
  have := hT'.1.quasicategory
  have hb := hP.2.1.comp hφ.isRightExact
  refine (isSmallStableTensor_iff hb).2 ⟨⟨hM, hN, hT'⟩, fun E _ hE => ?_⟩
  rw [show exactRestriction hb E =
      rightExactPrecomp φ hφ.isRightExact ≫ exactRestriction hP.2.1 E from
    (cancel_mono (balancedExactFunctors p r l E).ι).1 (by
      rw [exactRestriction_ι, Category.assoc, exactRestriction_ι, reassoc_of% rightExactPrecomp_ι,
        MonoidalClosed.pre_map, NatTrans.comp_app])]
  exact (isEquivalence_rightExactPrecomp hφ).comp (((isSmallStableTensor_iff hP.2.1).1 hP).2 E hE)

/-- The identity is an exact functor. -/
theorem isRightExact_id (T : SSet.{u}) [Quasicategory T] : SSet.IsRightExact (𝟙 T) :=
  (isEquivalence_of_isIso (𝟙 T)).isRightExact

/-- **Uniqueness.**  Two tensor products are equivalent, by an equivalence that carries one
universal functor to the other. -/
theorem exists_isEquivalence (hP : IsSmallStableTensor.{w} p r l P) {T' : SSet.{u}}
    {P' : pullback r l ⟶ T'} (hP' : IsSmallStableTensor.{w} p r l P') :
    ∃ φ : T ⟶ T', InfinityCat.IsEquivalence φ ∧ AreNaturallyEquivalent (P ≫ φ) P' := by
  obtain ⟨-, -, hT⟩ := hP.1
  obtain ⟨-, -, hT'⟩ := hP'.1
  have := hT.1.quasicategory
  have := hT'.1.quasicategory
  obtain ⟨φ, hφ, e⟩ := hP.exists_factor hT' hP'.2.1
  obtain ⟨ψ, hψ, e'⟩ := hP'.exists_factor hT hP.2.1
  refine ⟨φ, ⟨inferInstance, inferInstance, ψ, ?_, ?_⟩, e⟩
  · refine hP.areNaturallyEquivalent hT (isRightExact_id T) (isRightExact_comp hφ hψ) ?_
    rw [Category.comp_id, ← Category.assoc]
    exact ((e.comp_right ψ).trans e').symm
  · refine hP'.areNaturallyEquivalent hT' (isRightExact_comp hψ hφ) (isRightExact_id T') ?_
    rw [Category.comp_id, ← Category.assoc]
    exact (e'.comp_right φ).trans e

end IsSmallStableTensor

end FurtherTheorems.PerfectStacks
