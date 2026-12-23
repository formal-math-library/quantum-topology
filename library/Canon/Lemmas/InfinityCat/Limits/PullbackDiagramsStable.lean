import Canon.Lemmas.ComplementaryLemmas.GridSpectra.Limits
import Canon.Lemmas.InfinityCat.Limits.PullbackDiagramsRestriction
import Canon.Lemmas.InfinityCat.PointedObjectsZero
import Canon.Lemmas.InfinityCat.Stable.Deloopings
import Canon.Lemmas.InfinityCat.Stable.LoopCriterion
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.LoopShift

/-!
# Stability of diagrams with prescribed pullback squares

Let `X` be a quasicategory with pullbacks and a terminal object.  Consider the diagrams in `X` that
carry given vertices of their shape to terminal objects and given squares to pullback squares.  Let
the shape contract from one of the given vertices, and let each of its vertices be the first corner
of a given square with given middle corners, functorially.  Then these diagrams form a stable
∞-category: the last corners of the squares give deloopings.

See more: Lurie, *Higher algebra*, Lemma 1.4.2.10 and Proposition 1.4.2.16.

## Main results

* `InfinityCat.isZeroVertex_of_isHomTerminal_of_transformation`: a criterion for zero objects.
* `InfinityCat.exists_isZeroVertex_pullbackDiagrams`: the zero object.
* `InfinityCat.isStableCategory_pullbackDiagrams`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (curry uncurry)

noncomputable section

namespace InfinityCat

/-- A terminal object whose constant map has a transformation to the identity is a zero object. -/
theorem isZeroVertex_of_isHomTerminal_of_transformation {X : SSet.{u}} [Quasicategory X]
    {t : X _⦋0⦌} (ht : IsHomTerminal X t) (H : X ⊗ Δ[1] ⟶ X) (h₀ : ι₀ ≫ H = SSet.const t)
    (h₁ : ι₁ ≫ H = 𝟙 X) : IsZeroVertex X t := by
  have : Quasicategory X.op := SSet.JoyalHorn.quasicategory_op
  obtain ⟨H', hH₀, hH₁⟩ := exists_transformation_op H
  refine ⟨IsStronglyInitial.isHomInitial (isStronglyInitial_of_isStronglyFinal_op
    ((isStronglyFinal_iff_isHomTerminal _).2 ?_)), ht⟩
  refine isHomTerminal_of_isHomInitial_of_transformation
    ((isHomTerminal_iff_isHomInitial_op _ _).1 ht) H' ?_ ?_
  · ext m x
    refine (hH₀ m x).trans ?_
    rw [h₁]
    rfl
  · ext m x
    refine (hH₁ m x).trans ?_
    rw [h₀]
    rfl

variable {J X : SSet.{u}} [Quasicategory X] {T : Set (J _⦋0⦌)}
  {Q : Set ((Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ J)}

/-- **The diagrams have a zero object** when the shape contracts from one of the vertices that go to
terminal objects. -/
theorem exists_isZeroVertex_pullbackDiagrams
    (hX : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ (c : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ X) (y : X _⦋0⦌),
      ι₁ ≫ c = p ∧ ι₀ ≫ c = const y ∧ IsFinalCone c y) (h₀ : ∃ t, IsHomTerminal X t)
    {θ : J ⊗ Δ[1] ⟶ J}
    (hT : ∀ v : (Δ[1] : SSet.{u}) _⦋0⦌, ∀ t ∈ T, (lift (𝟙 _) (const v) ≫ θ).app _ t ∈ T)
    (hQ : ∀ v : (Δ[1] : SSet.{u}) _⦋0⦌, ∀ q ∈ Q, q ≫ lift (𝟙 _) (const v) ≫ θ ∈ Q)
    {i : J _⦋0⦌} (hi : i ∈ T) (hθ₀ : ι₀ ≫ θ = SSet.const i) (hθ₁ : ι₁ ≫ θ = 𝟙 J) :
    ∃ F, IsZeroVertex (pullbackDiagrams T Q X : SSet.{u}) F := by
  let E := pullbackDiagrams T Q X
  obtain ⟨t, ht⟩ := id h₀
  have hmem : diagramVertex (SSet.const t : J ⟶ X) ∈ E.obj (op ⦋0⦌) :=
    (vertex_mem_fullSubcomplex_iff _).2 ⟨fun x _ => by
      rw [SSet.evalAt_app_diagramVertex, SSet.const_app_vertex]
      exact ht, fun q _ => by
      rw [homOfVertex_diagramVertex_eq]
      exact isPullbackSquare_map_of_isHomTerminal _ fun _ _ => by
        rw [SSet.comp_const, SSet.const_app_vertex]
        exact ht⟩
  let Z : (E : SSet.{u}) _⦋0⦌ := ⟨_, hmem⟩
  have hZ : IsHomTerminal (E : SSet.{u}) Z :=
    (isHomTerminal_pullbackDiagrams_iff hX h₀ Z).2 fun x =>
      (congrArg (IsHomTerminal X) ((SSet.evalAt_app_diagramVertex (SSet.const t : J ⟶ X) x).trans
        (SSet.const_app_vertex t x))).mpr ht
  obtain ⟨G, hG⟩ : ∃ G : (E : SSet.{u}) ⊗ Δ[1] ⟶ (E : SSet.{u}), ∀ v,
      (lift (𝟙 _) (const v) ≫ G) ≫ E.ι =
        E.ι ≫ (MonoidalClosed.pre (lift (𝟙 _) (const v) ≫ θ)).app X :=
    ⟨(β_ _ _).hom ≫ restrictPullbackDiagrams hT hQ, fun v => by
      rw [← Category.assoc (lift _ _), lift_braiding_hom]
      exact lift_const_restrictPullbackDiagrams hT hQ v⟩
  have hG₁ : ι₁ ≫ G = 𝟙 _ := by
    rw [← cancel_mono E.ι]
    refine (hG (stdSimplex.obj₀Equiv.symm 1)).trans ?_
    change E.ι ≫ (MonoidalClosed.pre (ι₁ ≫ θ)).app X = _
    rw [hθ₁, MonoidalClosed.pre_id]
    rfl
  have hG₀ : (ι₀ ≫ G) ≫ E.ι = E.ι ≫ (MonoidalClosed.pre (SSet.const i : J ⟶ J)).app X := by
    rw [← hθ₀]
    exact hG (stdSimplex.obj₀Equiv.symm 0)
  obtain ⟨K, hK₀, hK₁⟩ := exists_transformation_const_of_isHomTerminal hZ (ι₀ ≫ G) fun F => by
    refine (isHomTerminal_pullbackDiagrams_iff hX h₀ _).2 fun x => ?_
    rw [← NatTrans.comp_app_apply, ← Category.assoc, hG₀, Category.assoc, pre_app_comp_evalAt,
      SSet.const_app_vertex]
    exact ((vertex_mem_fullSubcomplex_iff _).1 F.2).1 i hi
  obtain ⟨H, H₀, H₁, -⟩ := MapEdge.exists_cls_eq (MapEdge.cls K hK₀ hK₁ ≫ MapEdge.cls G rfl hG₁)
  exact ⟨Z, isZeroVertex_of_isHomTerminal_of_transformation hZ H H₀ H₁⟩

/-- **The diagrams form a stable ∞-category** when they have a zero object and the shape has
squares at its vertices, functorially, that begin with the given vertex, go to pullback squares and
have middle corners that go to terminal objects: the last corners are deloopings. -/
theorem isStableCategory_pullbackDiagrams
    (hX : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ (c : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ X) (y : X _⦋0⦌),
      ι₁ ≫ c = p ∧ ι₀ ≫ c = const y ∧ IsFinalCone c y) (h₀ : ∃ t, IsHomTerminal X t)
    (hz : ∃ F, IsZeroVertex (pullbackDiagrams T Q X : SSet.{u}) F)
    {H : J ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ J}
    (hT : ∀ v, ∀ t ∈ T, (lift (𝟙 _) (const v) ≫ H).app _ t ∈ T)
    (hQ : ∀ v, ∀ q ∈ Q, q ≫ lift (𝟙 _) (const v) ≫ H ∈ Q)
    (h₀₀ : lift (𝟙 _) (const (unitSquareVertex 0 0)) ≫ H = 𝟙 J)
    (h₀₁ : ∀ x, (lift (𝟙 _) (const (unitSquareVertex 0 1)) ≫ H).app _ x ∈ T)
    (h₁₀ : ∀ x, (lift (𝟙 _) (const (unitSquareVertex 1 0)) ≫ H).app _ x ∈ T)
    (hx : ∀ x, lift (const x) (𝟙 _) ≫ H ∈ Q) :
    IsStableCategory (pullbackDiagrams T Q X : SSet.{u}) := by
  let E := pullbackDiagrams T Q X
  have hpb := exists_isFinalCone_pullbackDiagrams (T := T) (Q := Q) hX h₀ hX
  refine isStableCategory_of_loop hz (ComplementaryLemmas.exists_fibreSquare_of_isFinalCone hpb hz) ?_
  have hzero : ∀ F : (E : SSet.{u}) _⦋0⦌, IsZeroVertex (E : SSet.{u}) F ↔
      ∀ x, IsHomTerminal X ((E.ι ≫ evalAt X x).app _ F) := fun F => by
    rw [← isHomTerminal_pullbackDiagrams_iff hX h₀]
    exact ⟨fun h => h.2, fun h => isZeroVertex_of_isStronglyFinal hz
      ((isStronglyFinal_iff_isHomTerminal _).2 h)⟩
  let φ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ (E : SSet.{u}) ⟶ (E : SSet.{u}) :=
    restrictPullbackDiagrams hT hQ
  have hφ : ∀ v, (lift (const v) (𝟙 _) ≫ φ) ≫ E.ι =
      E.ι ≫ (MonoidalClosed.pre (lift (𝟙 _) (const v) ≫ H)).app X :=
    lift_const_restrictPullbackDiagrams hT hQ
  have hφ' : ∀ F x, (lift (𝟙 _) (const F) ≫ φ) ≫ E.ι ≫ evalAt X x =
      (lift (const x) (𝟙 _) ≫ H) ≫ homOfVertex F.1 := restrictPullbackDiagrams_value hT hQ
  have hval : ∀ v x, (lift (const v) (𝟙 _) ≫ φ) ≫ E.ι ≫ evalAt X x =
      E.ι ≫ evalAt X ((lift (𝟙 _) (const v) ≫ H).app _ x) := fun v x => by
    rw [← Category.assoc (_ ≫ φ), hφ, Category.assoc, pre_app_comp_evalAt]
  have hcurry : ∀ F, homOfVertex ((curry φ).app _ F) = lift (𝟙 _) (const F) ≫ φ := fun F => by
    rw [homOfVertex_app_eq, MonoidalClosed.uncurry_curry]
  have hmid : ∀ v, (∀ x, (lift (𝟙 _) (const v) ≫ H).app _ x ∈ T) → ∀ F,
      IsZeroVertex (E : SSet.{u}) ((homOfVertex ((curry φ).app _ F)).app _ v) := fun v hv F => by
    have e : (homOfVertex ((curry φ).app _ F)).app _ v = (lift (const v) (𝟙 _) ≫ φ).app _ F := by
      rw [hcurry]
      exact congrArg (φ.app (op ⦋0⦌)) (Prod.ext (SSet.const_app_vertex v F).symm
        (SSet.const_app_vertex F v))
    rw [e, hzero]
    intro x
    rw [← NatTrans.comp_app_apply, hval]
    exact ((vertex_mem_fullSubcomplex_iff _).1 F.2).1 _ (hv x)
  have hrange : Subcomplex.range (curry φ) ≤ loopDiagrams (E : SSet.{u}) := by
    rw [loopDiagrams, sset_fullSubcomplex_eq]
    refine range_le_fullSubcomplex _ fun F => (SSet.vertex_mem_fullSubcomplex_iff_pred _ _).1
      ((mem_loopDiagrams_iff _).2 ⟨⟨hmid _ h₀₁ F, ?_⟩, hmid _ h₁₀ F⟩)
    rw [hcurry]
    refine (isPullbackSquare_pullbackDiagrams_iff hX h₀ _).2 fun x => ?_
    rw [hφ']
    exact ((vertex_mem_fullSubcomplex_iff _).1 F.2).2 _ (hx x)
  have hcorner : ∀ v, Subcomplex.lift (curry φ) hrange ≫ (loopDiagrams (E : SSet.{u})).ι ≫
      evalAt (E : SSet.{u}) v = lift (const v) (𝟙 _) ≫ φ := fun v => by
    rw [Subcomplex.lift_ι_assoc, comp_evalAt, MonoidalClosed.uncurry_curry]
  have : Quasicategory (loopDiagrams (E : SSet.{u}) : SSet.{u}) := fullSubcomplex_isQuasicategory _
  refine isEquivalence_loopFirstCorner_of_delooping (isEquivalence_of_trivialFibration _
    (hasLiftingProperty_loopLastCorner (InfinityFoundations.exists_loopSquare hz hpb)))
      ((hcorner _).trans ?_) (hcorner _) (fun F hF => ?_) fun z hz' => ?_
  · rw [← cancel_mono E.ι, hφ, h₀₀, MonoidalClosed.pre_id]
    rfl
  · refine (hzero _).2 fun x => ?_
    rw [← NatTrans.comp_app_apply, hval]
    exact (hzero F).1 hF _
  · refine (isPullbackSquare_pullbackDiagrams_iff hX h₀ _).2 fun x => ?_
    rw [Category.assoc, hval]
    exact (isPullbackSquare_pullbackDiagrams_iff hX h₀ _).1 hz' _

end InfinityCat
