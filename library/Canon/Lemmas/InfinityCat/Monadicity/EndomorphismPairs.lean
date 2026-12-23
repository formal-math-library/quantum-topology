/-
Endofunctors with compatible endofunctors of a simplicial set over the functors out of `D`.
-/
import Canon.InfinityCat.EndomorphismMonoidal
import Canon.Lemmas.InfinityCat.Monadicity.FinalObjects
import Canon.Lemmas.InfinityCat.Monadicity.Precomposition

/-!
# Compatible pairs of endofunctors

Let `p : S ⟶ Fun(D, C)`.  An endofunctor `U` of `C` and an endofunctor `Φ` of `S` are compatible
if `Φ` lifts composition with `U`.  Compatible pairs form a simplicial monoid acting on `S`, so
their families give a diagram on `Δᵒᵖ` that maps to the action of `Fun(C, C)` on `C` through the
values at the objects of `D`.

When `p` lifts homotopies from the end `1` and `S` has a final vertex `t` over `G`, evaluation
at `t` is a trivial fibration from pairs onto the comma category of `- ∘ G` over `G`; hence a
final vertex there gives one among pairs.

## Main definitions and results

* `InfinityCat.Monadicity.compatiblePairs p`, `InfinityCat.Monadicity.pairDiagram p`.
* `InfinityCat.Monadicity.pairsToEvaluation p`: the values at the objects of `D`.
* `InfinityCat.Monadicity.exists_isStronglyFinal_pair`: the final pair.
* `InfinityCat.Monadicity.isStronglyFinal_pairPower`: final families.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

noncomputable section

namespace InfinityCat.Monadicity

variable {C D S : SSet.{u}}

/-- Composition of a simplex of functors with a simplex of endofunctors of the same degree. -/
def postEval (D C : SSet.{u}) : (ihom D).obj C ⊗ (ihom C).obj C ⟶ (ihom D).obj C where
  app _ := ↾fun z => Functor.HomObj.comp z.1 z.2
  naturality _ _ _ := rfl

/-- Composition on the inside with `G` is composition with endofunctors at the vertex of `G`. -/
theorem pre_eq_postEval (G : D ⟶ C) :
    (MonoidalClosed.pre G).app C =
      lift (SSet.const (homVertexEquiv D C G)) (𝟙 _) ≫ postEval D C := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_eq]
  ext k ⟨d, U⟩
  rfl

variable (p : S ⟶ (ihom D).obj C)

/-- The pairs of an endofunctor of `C` and an endofunctor of `S` over composition with it. -/
def compatiblePairs : ((ihom C).obj C ⊗ (ihom S).obj S).Subcomplex where
  obj k := {x | ∀ (l : SimplexCategoryᵒᵖ) (θ : k ⟶ l) (s : S.obj l),
    p.app l (((ihom.ev S).app S).app l (s, ((ihom S).obj S).map θ x.2)) =
      (postEval D C).app l (p.app l s, ((ihom C).obj C).map θ x.1)}
  map {k k'} θ₀ x hx l θ s := by
    change p.app l (((ihom.ev S).app S).app l
        (s, ((ihom S).obj S).map θ (((ihom S).obj S).map θ₀ x.2))) =
      (postEval D C).app l (p.app l s, ((ihom C).obj C).map θ (((ihom C).obj C).map θ₀ x.1))
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
    exact hx l (θ₀ ≫ θ) s

variable {p}

/-- A map is a family of compatible pairs as soon as its transpose lies over composition. -/
theorem range_le_compatiblePairs {Z : SSet.{u}} (z : Z ⟶ (ihom C).obj C ⊗ (ihom S).obj S)
    (h : (S ◁ (z ≫ snd _ _)) ≫ (ihom.ev S).app S ≫ p =
      (p ⊗ₘ (z ≫ fst _ _)) ≫ postEval D C) :
    Subcomplex.range z ≤ compatiblePairs p := by
  rintro k _ ⟨y, rfl⟩ l θ s
  refine Eq.trans ?_ ((congrArg (fun φ : S ⊗ Z ⟶ _ => φ.app l (s, Z.map θ y)) h).trans ?_)
  · exact congrArg (fun w => p.app l (((ihom.ev S).app S).app l (s, w)))
      (NatTrans.naturality_apply (z ≫ snd _ _) θ y).symm
  · exact congrArg (fun w => (postEval D C).app l (p.app l s, w))
      (NatTrans.naturality_apply (z ≫ fst _ _) θ y)

/-- A compatible pair lies over composition at every simplex of its degree. -/
theorem compatiblePairs_eval {k : SimplexCategoryᵒᵖ} {U : EndofunctorSimplex C k}
    {Φ : EndofunctorSimplex S k} (h : (U, Φ) ∈ (compatiblePairs p).obj k) (s : S.obj k) :
    p.app k (Φ.eval s) = (postEval D C).app k (p.app k s, U) := by
  refine Eq.trans ?_ ((h k (𝟙 k) s).trans ?_)
  · exact congrArg (fun w => p.app k (((ihom.ev S).app S).app k (s, w)))
      (((ihom S).obj S).map_id_apply k Φ).symm
  · exact congrArg (fun w => (postEval D C).app k (p.app k s, w))
      (((ihom C).obj C).map_id_apply k U)

/-- The identities are compatible. -/
theorem one_mem_compatiblePairs (k : SimplexCategoryᵒᵖ) :
    ((1 : EndofunctorSimplex C k), (1 : EndofunctorSimplex S k)) ∈ (compatiblePairs p).obj k :=
  fun _ _ _ => rfl

/-- Compatible pairs compose. -/
theorem mul_mem_compatiblePairs {k : SimplexCategoryᵒᵖ} {U U' : EndofunctorSimplex C k}
    {Φ Φ' : EndofunctorSimplex S k} (h : (U, Φ) ∈ (compatiblePairs p).obj k)
    (h' : (U', Φ') ∈ (compatiblePairs p).obj k) :
    (U * U', Φ * Φ') ∈ (compatiblePairs p).obj k := fun l θ s => by
  change p.app l (((ihom.ev S).app S).app l
      (((ihom.ev S).app S).app l (s, ((ihom S).obj S).map θ Φ'), ((ihom S).obj S).map θ Φ)) =
    (postEval D C).app l ((postEval D C).app l (p.app l s, ((ihom C).obj C).map θ U'),
      ((ihom C).obj C).map θ U)
  rw [h l θ, h' l θ]

/-- Ordered products of compatible pairs are compatible. -/
theorem segProd_mem_compatiblePairs {k : SimplexCategoryᵒᵖ} {n : ℕ}
    {U : Fin n → EndofunctorSimplex C k} {Φ : Fin n → EndofunctorSimplex S k}
    (h : ∀ i, (U i, Φ i) ∈ (compatiblePairs p).obj k) (a b : ℕ) :
    (MonoidNerve.segProd U a b, MonoidNerve.segProd Φ a b) ∈ (compatiblePairs p).obj k := by
  simp only [MonoidNerve.segProd]
  induction List.range' a (b - a) with
  | nil => exact one_mem_compatiblePairs k
  | cons i L ih =>
    simp only [List.map_cons, List.prod_cons]
    refine mul_mem_compatiblePairs ?_ ih
    split
    · exact h _
    · exact one_mem_compatiblePairs k

variable (p)

/-- The simplicial set of families of `n` compatible pairs with an element of `S`. -/
def pairPower (n : ℕ) : (endofunctorPower C n ⊗ (endofunctorPower S n ⊗ S)).Subcomplex where
  obj k := {x | ∀ i, (x.1 i, x.2.1 i) ∈ (compatiblePairs p).obj k}
  map θ _ hx i := (compatiblePairs p).map θ (hx i)

/-- Composition over intervals of families of compatible pairs. -/
def pairPowerMap {m n : ℕ} (φ : Fin (m + 1) →o Fin (n + 1)) :
    (pairPower p n : SSet.{u}) ⟶ (pairPower p m : SSet.{u}) :=
  Subcomplex.lift ((pairPower p n).ι ≫ (endofunctorPowerMap C φ ⊗ₘ endofunctorMarkedMap S φ))
    (by
      rintro k _ ⟨x, rfl⟩ i
      exact segProd_mem_compatiblePairs x.2 _ _)

/-- Composition over intervals is computed in the families. -/
theorem pairPowerMap_ι {m n : ℕ} (φ : Fin (m + 1) →o Fin (n + 1)) :
    pairPowerMap p φ ≫ (pairPower p m).ι =
      (pairPower p n).ι ≫ (endofunctorPowerMap C φ ⊗ₘ endofunctorMarkedMap S φ) :=
  Subcomplex.lift_ι _ _

/-- The compatible pairs acting on `S`, as a functor on `Δᵒᵖ`. -/
def pairDiagram : SmallDeltaOp.{u} ⥤ SSet.{u} where
  obj X := (pairPower p X.len : SSet.{u})
  map f := pairPowerMap p (SmallDeltaOp.vertexMap f)
  map_id X := by
    refine (cancel_mono (pairPower p X.len).ι).1 ((pairPowerMap_ι p _).trans ?_)
    change _ ≫ ((compositionDiagram C).map (𝟙 X) ⊗ₘ (evaluationDiagram S).map (𝟙 X)) = _
    simp only [CategoryTheory.Functor.map_id, id_tensorHom_id]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  map_comp {X Y Z} f g := by
    refine (cancel_mono (pairPower p Z.len).ι).1 ((pairPowerMap_ι p _).trans ?_)
    rw [Category.assoc, pairPowerMap_ι, ← Category.assoc, pairPowerMap_ι, Category.assoc]
    refine congrArg ((pairPower p X.len).ι ≫ ·) ?_
    change ((compositionDiagram C).map (f ≫ g) ⊗ₘ (evaluationDiagram S).map (f ≫ g)) = _
    simp only [Functor.map_comp]
    exact (tensorHom_comp_tensorHom _ _ _ _).symm

/-- The endofunctors of `C` of families of compatible pairs. -/
def pairsToComposition : pairDiagram p ⟶ compositionDiagram C where
  app X := (pairPower p X.len).ι ≫ fst _ _
  naturality _ _ _ := rfl

/-- A family of compatible pairs with an element of `S`, at an object of `D`: the endofunctors,
and the value there of the functor that the element lies over. -/
def pairsValue (n : ℕ) : D ⊗ (pairPower p n : SSet.{u}) ⟶ endofunctorPower C n ⊗ C :=
  lift (snd _ _ ≫ (pairPower p n).ι ≫ fst _ _)
    ((D ◁ ((pairPower p n).ι ≫ snd _ _ ≫ snd _ _ ≫ p)) ≫ (ihom.ev D).app C)

/-- The values at the objects of `D` commute with composition over intervals. -/
theorem pairsValue_naturality {m n : ℕ} (φ : Fin (m + 1) →o Fin (n + 1)) :
    (D ◁ pairPowerMap p φ) ≫ pairsValue p m = pairsValue p n ≫ endofunctorMarkedMap C φ := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by ext k ⟨d, x⟩; rfl) ?_
  ext k ⟨d, x⟩
  exact congrArg (fun w => ((ihom.ev D).app C).app k (d, w))
    (compatiblePairs_eval (segProd_mem_compatiblePairs x.2 _ _) x.1.2.2)

/-- The families of compatible pairs with their values at the objects of `D`, as a map of
diagrams to the action of endofunctors on `C`. -/
def pairsToEvaluation : (pairDiagram p ⋙ tensorLeft D) ⟶ evaluationDiagram C where
  app X := pairsValue p X.len
  naturality _ _ f := pairsValue_naturality p (SmallDeltaOp.vertexMap f)

/-- The value of a pair at a vertex of `S`. -/
def pairAt (t : S _⦋0⦌) : (compatiblePairs p : SSet.{u}) ⟶ S :=
  lift (SSet.const t) ((compatiblePairs p).ι ≫ snd _ _) ≫ (ihom.ev S).app S

variable {p}

/-- The value of a pair at a vertex over `G` lies over the composite with `G`. -/
theorem pairAt_comp {G : D ⟶ C} {t : S _⦋0⦌} (ht : p.app _ t = homVertexEquiv D C G) :
    pairAt p t ≫ p =
      ((compatiblePairs p).ι ≫ fst _ _) ≫ (MonoidalClosed.pre G).app C := by
  rw [pre_eq_postEval]
  ext k x
  refine (compatiblePairs_eval x.2 _).trans ?_
  refine congrArg (fun w => (postEval D C).app k (w, x.1.1)) ?_
  exact (NatTrans.naturality_apply p (SimplexCategory.const k.unop ⦋0⦌ 0).op t).trans
    (congrArg _ ht)

/-- A family of compatible pairs given on a boundary extends over the simplex, with prescribed
endofunctors and prescribed values at a final vertex over `G`. -/
theorem exists_compatible_extension (hp : LiftsHomotopiesFromOne p) {G : D ⟶ C} {t : S _⦋0⦌}
    (ht : IsStronglyFinal t) (htG : p.app _ t = homVertexEquiv D C G) {n : ℕ}
    (σ : (∂Δ[n] : SSet.{u}) ⟶ (compatiblePairs p : SSet.{u})) (u : Δ[n] ⟶ (ihom C).obj C)
    (w : Δ[n] ⟶ S) (hσu : σ ≫ (compatiblePairs p).ι ≫ fst _ _ = ∂Δ[n].ι ≫ u)
    (hσw : σ ≫ pairAt p t = ∂Δ[n].ι ≫ w) (hw : w ≫ p = u ≫ (MonoidalClosed.pre G).app C) :
    ∃ l : Δ[n] ⟶ (compatiblePairs p : SSet.{u}), ∂Δ[n].ι ≫ l = σ ∧
      l ≫ (compatiblePairs p).ι ≫ fst _ _ = u ∧ l ≫ pairAt p t = w := by
  let A : S.Subcomplex := Subcomplex.range (SSet.yonedaEquiv.symm t)
  have hA : ∀ {k} (s : S.obj k), s ∈ A.obj k →
      s = (SSet.const t : S ⟶ S).app k s := by
    rintro k s ⟨z, rfl⟩
    exact congrArg (fun φ : Δ[0] ⟶ S => φ.app k z) (SSet.yonedaEquiv_symm_zero t)
  obtain ⟨H, h₀, h₁, hH⟩ := ht.exists_contraction
  let r : S ⟶ (A : SSet.{u}) := Subcomplex.lift (SSet.const t) (by
    rintro k _ ⟨s, rfl⟩
    exact ⟨(SSet.const (stdSimplex.obj₀Equiv.symm 0) : S ⟶ Δ[0]).app k s,
      congrArg (fun φ : Δ[0] ⟶ S => φ.app k _) (SSet.yonedaEquiv_symm_zero t)⟩)
  let T := A.unionProd (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex)
  obtain ⟨a, ha₁, ha₂⟩ := exists_glue ((∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).preimage (snd S _))
    (A.preimage (fst S Δ[n])) T
    (fun k x hx => ((Subcomplex.mem_unionProd_iff _ _ _).1 hx).imp id id)
    (lift (Subcomplex.ι _ ≫ fst _ _)
      (Subcomplex.lift (Subcomplex.ι _ ≫ snd _ _) (by rintro k _ ⟨x, rfl⟩; exact x.2) ≫
        σ ≫ (compatiblePairs p).ι ≫ snd _ _) ≫ (ihom.ev S).app S)
    (Subcomplex.ι _ ≫ snd _ _ ≫ w)
    (fun k x h₁' h₂' => by
      refine Eq.trans ?_
        (congrArg (fun φ : (∂Δ[n] : SSet.{u}) ⟶ S => φ.app k ⟨x.2, h₁'⟩) hσw)
      exact congrArg (fun y => ((ihom.ev S).app S).app k (y, (σ.app k ⟨x.2, h₁'⟩).1.2))
        (hA x.1 h₂'))
  have ha : a ≫ p = T.ι ≫ (p ⊗ₘ u) ≫ postEval D C := by
    ext k ⟨⟨s, y⟩, hxy⟩
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hxy with h | h
    · refine (congrArg (p.app k) (ha₁ k _ hxy h)).trans ?_
      refine (compatiblePairs_eval (σ.app k ⟨y, h⟩).2 s).trans ?_
      refine congrArg (fun z => (postEval D C).app k (p.app k s, z)) ?_
      exact congrArg (fun φ : (∂Δ[n] : SSet.{u}) ⟶ _ => φ.app k ⟨y, h⟩) hσu
    · refine (congrArg (p.app k) (ha₂ k _ hxy h)).trans ?_
      refine (congrArg (fun φ : Δ[n] ⟶ _ => φ.app k y) hw).trans ?_
      rw [pre_eq_postEval]
      refine congrArg (fun z => (postEval D C).app k (z, u.app k y)) ?_
      exact ((congrArg (p.app k) (hA s h)).trans
        ((NatTrans.naturality_apply p (SimplexCategory.const k.unop ⦋0⦌ 0).op t).trans
          (congrArg _ htG))).symm
  obtain ⟨c, hca, hcp⟩ := hp.exists_extension_of_retraction r H h₀
    (h₁.trans (Subcomplex.lift_ι _ _).symm)
    (by
      ext k ⟨⟨s, z, hz⟩, τ'⟩
      subst hz
      refine (congrArg (fun φ : Δ[0] ⊗ Δ[1] ⟶ S => φ.app k (z, τ')) hH).trans ?_
      exact (congrArg (fun φ : Δ[0] ⟶ S => φ.app k z) (SSet.yonedaEquiv_symm_zero t)).symm)
    _ a _ ha
  let z : Δ[n] ⟶ (ihom C).obj C ⊗ (ihom S).obj S := lift u (curry c)
  have hc : (S ◁ curry c) ≫ (ihom.ev S).app S = c :=
    MonoidalClosed.whiskerLeft_curry_ihom_ev_app _ _ _
  let l : Δ[n] ⟶ (compatiblePairs p : SSet.{u}) := Subcomplex.lift z
    (range_le_compatiblePairs z (by
      simp only [z, lift_fst, lift_snd]
      rw [reassoc_of% hc, hcp]))
  refine ⟨l, ?_, ?_, ?_⟩
  · refine (cancel_mono (compatiblePairs p).ι).1 ?_
    rw [Category.assoc, Subcomplex.lift_ι, comp_lift]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst, Category.assoc, hσu]
    · rw [lift_snd, ← MonoidalClosed.curry_natural_left, MonoidalClosed.curry_eq_iff,
        MonoidalClosed.uncurry_eq]
      ext k ⟨s, y⟩
      exact (congrArg (fun φ : (T : SSet.{u}) ⟶ S => φ.app k ⟨(s, y.1),
        (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl y.2)⟩) hca).trans (ha₁ k _ _ y.2)
  · rw [Subcomplex.lift_ι_assoc, lift_fst]
  · ext k y
    refine Eq.trans ?_ ((congrArg (fun φ : (T : SSet.{u}) ⟶ S => φ.app k
      ⟨((SSet.const t : Δ[n] ⟶ S).app k y, y), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr
        ⟨(SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[n] ⟶ Δ[0]).app k y,
          congrArg (fun φ : Δ[0] ⟶ S => φ.app k _) (SSet.yonedaEquiv_symm_zero t)⟩)⟩) hca).trans
        (ha₂ k _ _ ⟨(SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[n] ⟶ Δ[0]).app k y,
          congrArg (fun φ : Δ[0] ⟶ S => φ.app k _) (SSet.yonedaEquiv_symm_zero t)⟩))
    exact congrArg (fun φ : S ⊗ Δ[n] ⟶ S => φ.app k ((SSet.const t : Δ[n] ⟶ S).app k y, y)) hc

section FinalPair

variable (G : D ⟶ C)

/-- The functors out of `D` over `G`. -/
abbrev functorsOver : SSet.{u} :=
  overObjects (𝟙 ((ihom D).obj C)) (homVertexEquiv D C G)

/-- The projection of the functors out of `D` over `G`. -/
abbrev functorsOverBase : functorsOver G ⟶ (ihom D).obj C :=
  overObjects.base _ _

/-- The identity of `G`, among the functors over `G`. -/
def functorsOverSelf : (functorsOver G) _⦋0⦌ :=
  SSet.yonedaEquiv (overObjects.mk (SSet.const (homVertexEquiv D C G))
    (SSet.const (homVertexEquiv D C G)) (by rw [comp_const, Category.comp_id]) (comp_const _ _))

/-- The identity of `G` is final among the functors over `G`. -/
theorem isStronglyFinal_functorsOverSelf [Quasicategory C] :
    IsStronglyFinal (functorsOverSelf G) := by
  let X : SSet.QCat.{u} := ⟨(ihom D).obj C, inferInstance⟩
  have key := (Adjunction.identity X).isStronglyFinal_counitObject (homVertexEquiv D C G)
  have e : (SSet.const (homVertexEquiv D C G) : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom D).obj C) =
      (SSet.const (homVertexEquiv D C G) ▷ Δ[1]) ≫ fst _ _ := by
    rw [whiskerRight_fst, comp_const]
  refine Eq.mpr (congrArg IsStronglyFinal (congrArg SSet.yonedaEquiv ?_)) key
  exact overObjects.hom_ext ((overObjects.mk_base _ _ _ _).trans (overObjects.mk_base _ _ _ _).symm)
    ((overObjects.homotopy_mk _ _ _ _).trans (e.trans (overObjects.homotopy_mk _ _ _ _).symm))

/-- The identity of `G` lies over `G`. -/
theorem functorsOverBase_self :
    (functorsOverBase G).app _ (functorsOverSelf G) = homVertexEquiv D C G :=
  (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (overObjects.mk_base _ _ _ _)).trans (SSet.yonedaEquiv_const _))

/-- The comma category of composition with `G` over `G`. -/
abbrev endofunctorsOver : SSet.{u} :=
  overObjects ((MonoidalClosed.pre G).app C) (homVertexEquiv D C G)

/-- An endofunctor over `G` as a functor over `G`. -/
def endofunctorsOverFunctors : endofunctorsOver G ⟶ functorsOver G :=
  overObjects.mk (overObjects.base _ _ ≫ (MonoidalClosed.pre G).app C)
    (overObjects.homotopy (𝟙 (endofunctorsOver G)))
    (by rw [overObjects.ι₀_homotopy, Category.id_comp]; exact (Category.comp_id _).symm)
    (overObjects.ι₁_homotopy _)

/-- A compatible pair as an endofunctor over `G`: its value at the identity of `G`. -/
def pairsToComma : (compatiblePairs (functorsOverBase G) : SSet.{u}) ⟶ endofunctorsOver G :=
  overObjects.mk ((compatiblePairs _).ι ≫ fst _ _)
    (overObjects.homotopy (pairAt (functorsOverBase G) (functorsOverSelf G)))
    (by
      rw [overObjects.ι₀_homotopy, ← pairAt_comp (functorsOverBase_self G)]
      exact Category.comp_id _)
    (overObjects.ι₁_homotopy _)

/-- The endofunctor of the image of a pair is the endofunctor of the pair. -/
theorem pairsToComma_base :
    pairsToComma G ≫ overObjects.base _ _ = (compatiblePairs _).ι ≫ fst _ _ :=
  overObjects.mk_base _ _ _ _

/-- The image of a pair as a functor over `G` is its value at the identity of `G`. -/
theorem pairsToComma_functors :
    pairsToComma G ≫ endofunctorsOverFunctors G =
      pairAt (functorsOverBase G) (functorsOverSelf G) := by
  refine overObjects.hom_ext ?_ ?_
  · rw [Category.assoc, endofunctorsOverFunctors, overObjects.mk_base, reassoc_of% pairsToComma_base G]
    exact (Category.assoc _ _ _).symm.trans (pairAt_comp (functorsOverBase_self G)).symm
  · rw [overObjects.homotopy_comp, endofunctorsOverFunctors, overObjects.homotopy_mk,
      ← overObjects.homotopy_comp, Category.comp_id, pairsToComma, overObjects.homotopy_mk]

/-- Boundaries lift along the value at the identity of `G`: it is a trivial fibration. -/
theorem exists_pair_lift [Quasicategory C] {n : ℕ} (σ : (∂Δ[n] : SSet.{u}) ⟶
      (compatiblePairs (functorsOverBase G) : SSet.{u}))
    (τ : Δ[n] ⟶ endofunctorsOver G) (hστ : σ ≫ pairsToComma G = ∂Δ[n].ι ≫ τ) :
    ∃ l : Δ[n] ⟶ (compatiblePairs (functorsOverBase G) : SSet.{u}),
      ∂Δ[n].ι ≫ l = σ ∧ l ≫ pairsToComma G = τ := by
  obtain ⟨l, hl, hlu, hlw⟩ := exists_compatible_extension
    (overObjects.liftsHomotopiesFromOne_base _ _) (isStronglyFinal_functorsOverSelf G)
    (functorsOverBase_self G) σ (τ ≫ overObjects.base _ _) (τ ≫ endofunctorsOverFunctors G)
    (by rw [← pairsToComma_base, reassoc_of% hστ])
    (by rw [← pairsToComma_functors, reassoc_of% hστ])
    (by rw [Category.assoc, endofunctorsOverFunctors, overObjects.mk_base, Category.assoc])
  refine ⟨l, hl, overObjects.hom_ext ?_ ?_⟩
  · rw [Category.assoc, pairsToComma_base, hlu]
  · rw [pairsToComma, overObjects.homotopy_comp, overObjects.homotopy_mk,
      ← overObjects.homotopy_comp, hlw, endofunctorsOverFunctors, overObjects.homotopy_comp,
      overObjects.homotopy_mk, ← overObjects.homotopy_comp, Category.comp_id]

/-- A final vertex of the comma category gives a final pair. -/
theorem exists_isStronglyFinal_pair [Quasicategory C] {w : (endofunctorsOver G) _⦋0⦌}
    (hw : IsStronglyFinal w) :
    ∃ e : (compatiblePairs (functorsOverBase G) : SSet.{u}) _⦋0⦌,
      IsStronglyFinal e ∧ (pairsToComma G).app _ e = w := by
  have : IsEmpty ((∂Δ[0] : SSet.{u}) _⦋0⦌) :=
    ⟨fun x => x.2 fun _ => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩⟩
  obtain ⟨σ₀⟩ := nonempty_hom_of_isEmpty (X := (∂Δ[0] : SSet.{u}))
    (compatiblePairs (functorsOverBase G) : SSet.{u})
  obtain ⟨e, -, he⟩ := exists_pair_lift G σ₀ (SSet.yonedaEquiv.symm w) (hom_ext_of_isEmpty_vertex _ _)
  have hew : (pairsToComma G).app _ (SSet.yonedaEquiv e) = w := by
    rw [← SSet.yonedaEquiv_comp, he, Equiv.apply_symm_apply]
  refine ⟨SSet.yonedaEquiv e, fun n σ hσ => ?_, hew⟩
  obtain ⟨τ, hτ⟩ := hw n (σ ≫ pairsToComma G)
    ((congrArg ((pairsToComma G).app _) hσ).trans hew)
  obtain ⟨l, hl, -⟩ := exists_pair_lift G σ τ hτ.symm
  exact ⟨l, hl⟩

end FinalPair

section FinalPower

/-- The entries of a family of endofunctors. -/
def endofunctorPowerEntry (X : SSet.{u}) {n : ℕ} (i : Fin n) :
    endofunctorPower X n ⟶ (ihom X).obj X where
  app _ := ↾fun U => U i
  naturality _ _ _ := rfl

/-- The map into families of endofunctors with given entries. -/
def endofunctorPowerLift {X Z : SSet.{u}} {n : ℕ} (f : Fin n → (Z ⟶ (ihom X).obj X)) :
    Z ⟶ endofunctorPower X n where
  app k := ↾fun (y : Z.obj k) (i : Fin n) => (f i).app k y
  naturality _ _ θ :=
    ConcreteCategory.hom_ext _ _ fun y => funext fun i => NatTrans.naturality_apply (f i) θ y

/-- The pairs in a family of compatible pairs. -/
def pairPowerEntry (p : S ⟶ (ihom D).obj C) {n : ℕ} (i : Fin n) :
    (pairPower p n : SSet.{u}) ⟶ (compatiblePairs p : SSet.{u}) :=
  Subcomplex.lift ((pairPower p n).ι ≫
      lift (fst _ _ ≫ endofunctorPowerEntry C i) (snd _ _ ≫ fst _ _ ≫ endofunctorPowerEntry S i))
    (by
      rintro k _ ⟨x, rfl⟩
      exact x.2 i)

/-- A family of final pairs with a final element of `S` is final. -/
theorem isStronglyFinal_pairPower {p : S ⟶ (ihom D).obj C} {n : ℕ}
    (z : (pairPower p n : SSet.{u}) _⦋0⦌)
    (hz : ∀ i, IsStronglyFinal ((pairPowerEntry p i).app _ z)) (ht : IsStronglyFinal z.1.2.2) :
    IsStronglyFinal z := by
  intro m σ hσ
  choose l hl using fun i => hz i m (σ ≫ pairPowerEntry p i)
    (congrArg ((pairPowerEntry p i).app _) hσ)
  obtain ⟨s, hs⟩ := ht m (σ ≫ (pairPower p n).ι ≫ snd _ _ ≫ snd _ _)
    (congrArg (fun w : (pairPower p n : SSet.{u}) _⦋0⦌ => w.1.2.2) hσ)
  let f : Δ[m + 1] ⟶ endofunctorPower C n ⊗ (endofunctorPower S n ⊗ S) :=
    lift (endofunctorPowerLift fun i => l i ≫ (compatiblePairs p).ι ≫ fst _ _)
      (lift (endofunctorPowerLift fun i => l i ≫ (compatiblePairs p).ι ≫ snd _ _) s)
  refine ⟨Subcomplex.lift f (by
    rintro k _ ⟨y, rfl⟩ i
    exact ((l i).app k y).2), ?_⟩
  refine (cancel_mono (pairPower p n).ι).1 ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _)).trans ?_)
  refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun y => ?_
  exact Prod.ext
    (funext fun i => congrArg
      (fun φ : (∂Δ[m + 1] : SSet.{u}) ⟶ (compatiblePairs p : SSet.{u}) => (φ.app k y).1.1) (hl i))
    (Prod.ext
      (funext fun i => congrArg
      (fun φ : (∂Δ[m + 1] : SSet.{u}) ⟶ (compatiblePairs p : SSet.{u}) => (φ.app k y).1.2) (hl i))
      (congrArg (fun φ : (∂Δ[m + 1] : SSet.{u}) ⟶ S => φ.app k y) hs))

end FinalPower

end InfinityCat.Monadicity
