import Canon.HigherFusion.GappedBoundary.LoopValues
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.TransposeClasses
import Canon.Lemmas.FurtherTheory.GappedBoundary.EndTransposition
import Canon.Lemmas.FurtherNotions.EndAlgebra.Category

/-!
# The endomorphisms of a 1-morphism are the points of its endomorphism algebra

Let `f` be a 1-morphism of the fully dualizable part and `r` its right adjoint. Their composite is
an algebra object: the unit is the unit of the adjunction, the product comes from the counit. Freed
and Teleman build the fusion category of their main theorem as this algebra and identify it with
the endomorphisms of `f` by transposition (Remark 3.7). Here the same is proved of
`HigherFusion.FusEmbedding.IsEndCategory`.

## Main definitions and results

* `FurtherNotions.EndAlgebra.IsPointsComparison`: an equivalence of the category of points of the
  algebra, the 2-morphisms into it from the identity, with a monoidal category.
* `FurtherNotions.EndAlgebra.exists_rightAdjoint`: the right adjoint exists.
* `FurtherNotions.EndAlgebra.exists_isPointsComparison`: the category of endomorphisms of `f` is the
  category of points.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherFusion
  BraidedDualizability.Reading CobordismLow.DimensionTwo.DualPart

open scoped Bicategory

noncomputable section

namespace FurtherNotions.EndAlgebra

section Classes

universe v w

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)} (hX : IsCompleteNFoldSegal X) {a b : X.Obj}
  {f : (X.homSpace a b).Obj}

/-- The 2-morphism of the homotopy 2-category that an endomorphism of `f` gives. -/
def cell (g : hoCat ((X.homSpace a b).homSpace f f)) :
    (arrowHom hX a b).obj (hoCat.mk f) ⟶ (arrowHom hX a b).obj (hoCat.mk f) :=
  (arrowHom hX a b).map (hoCat.homMk g.as)

/-- Two endomorphisms give one 2-morphism exactly when they are isomorphic. -/
theorem cell_eq_iff (g g' : hoCat ((X.homSpace a b).homSpace f f)) :
    cell hX g = cell hX g' ↔ Nonempty (g ≅ g') := by
  have hY := isCompleteNFoldSegal_homSpace hX a b
  exact ⟨fun h => nonempty_iso_of_homMk_eq hY ((arrowHom hX a b).map_injective h),
    fun ⟨i⟩ => congrArg (arrowHom hX a b).map (homMk_eq_of_iso hY i)⟩

/-- The composite edge of a chain of two endomorphisms gives the composite. -/
theorem cell_chainTwo (T : hoCat (endChainSpace (X.homSpace a b) f ⦋2⦌)) :
    cell hX ((hoCat.map (chainEdge f (SimplexCategory.δ (1 : Fin 3)))).obj T) =
      cell hX ((hoCat.map (chainEdge f (SimplexCategory.δ (2 : Fin 3)))).obj T) ≫
        cell hX ((hoCat.map (chainEdge f (SimplexCategory.δ (0 : Fin 3)))).obj T) := by
  obtain ⟨h₁, h₂, h₃⟩ := FurtherTheory.chainTwoToComp_sides (X.homSpace a b) f
  rw [← h₁, ← h₂, ← h₃]
  exact (congrArg (arrowHom hX a b).map (hoCat.homMk_comp
    (objMap (FurtherTheory.chainTwoToComp (X.homSpace a b) f) T.as)).symm).trans
      (Functor.map_comp _ _ _)

section Monoidal

open MonoidalCategory

variable {B : Type w} [Category.{v} B] [MonoidalCategory B]

/-- The unit of a category of endomorphisms is the identity. -/
theorem nonempty_iso_unit_iff (c : EndComparisons (X.homSpace a b) f B)
    (g : hoCat ((X.homSpace a b).homSpace f f)) :
    Nonempty (c.realize.obj g ≅ 𝟙_ B) ↔ cell hX g = 𝟙 _ := by
  have := c.isEquivalence
  let e := hoCat.mk ((X.homSpace a b).idHom f)
  have he : cell hX e = 𝟙 _ :=
    (congrArg (arrowHom hX a b).map (hoCat.homMk_idHom f)).trans ((arrowHom hX a b).map_id _)
  have i : c.realize.obj e ≅ 𝟙_ B :=
    eqToIso (congrArg (fun h => c.realize.obj (hoCat.mk h))
      (objMap_chainEdge_idChain f (SimplexCategory.σ (0 : Fin 1))).symm) ≪≫
    (c.unitIso.app (hoCat.mk (idChain (X.homSpace a b) f ⦋0⦌))).symm
  rw [← he, cell_eq_iff]
  exact ⟨fun ⟨j⟩ => ⟨c.realize.preimageIso (j ≪≫ i.symm)⟩, fun ⟨j⟩ => ⟨c.realize.mapIso j ≪≫ i⟩⟩

/-- The tensor product of a category of endomorphisms is composition, the first factor last. -/
theorem nonempty_iso_tensor_iff (c : EndComparisons (X.homSpace a b) f B)
    (g g₁ g₂ : hoCat ((X.homSpace a b).homSpace f f)) :
    Nonempty (c.realize.obj g ≅ c.realize.obj g₁ ⊗ c.realize.obj g₂) ↔
      cell hX g = cell hX g₂ ≫ cell hX g₁ := by
  have := c.isEquivalence
  have := (isSegalChains f (isCompleteNFoldSegal_homSpace hX a b)).pair
  obtain ⟨T, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := edgePair (X.homSpace a b) f) (g₁, g₂)
  have i₁ := (CategoryTheory.Prod.fst _ _).mapIso i
  have i₂ := (CategoryTheory.Prod.snd _ _).mapIso i
  have he := (cell_chainTwo hX T).trans
    (congrArg₂ (· ≫ ·) ((cell_eq_iff hX _ g₂).2 ⟨i₂⟩) ((cell_eq_iff hX _ g₁).2 ⟨i₁⟩))
  have j := (c.tensorIso.app T).symm ≪≫ (c.realize.mapIso i₁ ⊗ᵢ c.realize.mapIso i₂)
  rw [← he, cell_eq_iff]
  exact ⟨fun ⟨k⟩ => ⟨c.realize.preimageIso (k ≪≫ j.symm)⟩, fun ⟨k⟩ => ⟨c.realize.mapIso k ≪≫ j⟩⟩

end Monoidal

variable {r : (X.homSpace b a).Obj} {w w' : (X.homSpace a a).Obj}
  (i : (arrowHom hX a a).obj (hoCat.mk (X.idHom a)) ≅ 𝟙 _)
  (ψ : (arrowHom hX a a).obj (hoCat.mk w) ≅
    (arrowHom hX a b).obj (hoCat.mk f) ≫ (arrowHom hX b a).obj (hoCat.mk r))
  (ψ' : (arrowHom hX a a).obj (hoCat.mk w') ≅
    (arrowHom hX a b).obj (hoCat.mk f) ≫ (arrowHom hX b a).obj (hoCat.mk r))

/-- The point of the composite of `f` and `r` that a 2-morphism from the identity to `w` gives,
where `ψ` reads `w` as that composite and `i` the identity arrow as the identity. -/
def point (p : hoCat ((X.homSpace a a).homSpace (X.idHom a) w)) :
    𝟙 (markedObj (n := n + 1) hX a) ⟶
      (arrowHom hX a b).obj (hoCat.mk f) ≫ (arrowHom hX b a).obj (hoCat.mk r) :=
  i.inv ≫ (arrowHom hX a a).map (hoCat.homMk p.as) ≫ ψ.hom

/-- Composing with the comparison of two readings does not change points. -/
theorem point_compRight {k : hoCat ((X.homSpace a a).homSpace w w')}
    (hk : (arrowHom hX a a).map (hoCat.homMk k.as) = ψ.hom ≫ ψ'.inv)
    (p : hoCat ((X.homSpace a a).homSpace (X.idHom a) w)) :
    point hX i ψ' ((compRight (isCompleteNFoldSegal_homSpace hX a a) (X.idHom a) k).obj p) =
      point hX i ψ p := by
  have h := congrArg (arrowHom hX a a).map
    (homMk_compFunctor_obj (isCompleteNFoldSegal_homSpace hX a a) p k)
  refine (congrArg (fun q => i.inv ≫ q ≫ ψ'.hom)
    (h.trans ((arrowHom hX a a).map_comp _ _))).trans ?_
  simp only [hk, point, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The endomorphism that transposition makes of a point gives back the point. -/
theorem unit_cell (adj : Bicategory.Adjunction ((arrowHom hX a b).obj (hoCat.mk f))
      ((arrowHom hX b a).obj (hoCat.mk r)))
    {Q : hoCat ((X.homSpace a a).homSpace (X.idHom a) w) ⥤
      hoCat ((X.homSpace a b).homSpace f f)} (hQ : IsTransposition hX adj i ψ Q)
    (p : hoCat ((X.homSpace a a).homSpace (X.idHom a) w)) :
    adj.unit ≫ cell hX (Q.obj p) ▷ (arrowHom hX b a).obj (hoCat.mk r) = point hX i ψ p := by
  refine Eq.trans ?_ (adj.homEquiv₂.apply_symm_apply (point hX i ψ p))
  have h : cell hX (Q.obj p) = (λ_ _).inv ≫ adj.homEquiv₂.symm (point hX i ψ p) := hQ p
  rw [h, Bicategory.Adjunction.homEquiv₂_apply]
  generalize adj.homEquiv₂.symm (point hX i ψ p) = q
  bicategory

open MonoidalCategory in
/-- The functor `G` compares the points of the composite of `f` and `r` with the monoidal category
`B`: it is an equivalence, the unit of `B` is the unit of the adjunction, and the tensor product is
the product of points that the counit gives. -/
def IsPointsComparison {B : Type w} [Category.{v} B] [MonoidalCategory B]
    (adj : Bicategory.Adjunction ((arrowHom hX a b).obj (hoCat.mk f))
      ((arrowHom hX b a).obj (hoCat.mk r)))
    (G : hoCat ((X.homSpace a a).homSpace (X.idHom a) w) ⥤ B) : Prop :=
  G.IsEquivalence ∧ (∀ p, Nonempty (G.obj p ≅ 𝟙_ B) ↔ point hX i ψ p = adj.unit) ∧
    ∀ p p₁ p₂, Nonempty (G.obj p ≅ G.obj p₁ ⊗ G.obj p₂) ↔
      point hX i ψ p =
        FurtherTheory.internalEndProduct adj (point hX i ψ p₁) (point hX i ψ p₂)

/-- Transposition followed by the comparison with the endomorphisms of `f` compares points. -/
theorem isPointsComparison_comp {B : Type w} [Category.{v} B] [MonoidalCategory B]
    (c : EndComparisons (X.homSpace a b) f B)
    (adj : Bicategory.Adjunction ((arrowHom hX a b).obj (hoCat.mk f))
      ((arrowHom hX b a).obj (hoCat.mk r)))
    {Q : hoCat ((X.homSpace a a).homSpace (X.idHom a) w') ⥤
      hoCat ((X.homSpace a b).homSpace f f)} [Q.IsEquivalence] (hQ : IsTransposition hX adj i ψ' Q)
    {k : hoCat ((X.homSpace a a).homSpace w w')}
    (hk : (arrowHom hX a a).map (hoCat.homMk k.as) = ψ.hom ≫ ψ'.inv) :
    IsPointsComparison hX i ψ adj
      ((compRight (isCompleteNFoldSegal_homSpace hX a a) (X.idHom a) k ⋙ Q) ⋙ c.realize) := by
  have := c.isEquivalence
  have : IsIso ((arrowHom hX a a).map (hoCat.homMk k.as)) := hk ▸ inferInstance
  have := isIso_of_reflects_iso (hoCat.homMk k.as) (arrowHom hX a a)
  have := isEquivalence_compRight (isCompleteNFoldSegal_homSpace hX a a) (a := X.idHom a) k.as
  let R := compRight (isCompleteNFoldSegal_homSpace hX a a) (X.idHom a) k
  have hR : R.IsEquivalence := this
  have key : ∀ p, adj.unit ≫ cell hX (Q.obj (R.obj p)) ▷ (arrowHom hX b a).obj (hoCat.mk r) =
      point hX i ψ p := fun p =>
    (unit_cell hX i ψ' adj hQ (R.obj p)).trans (point_compRight hX i ψ ψ' hk p)
  have inj := (FurtherTheory.transpose_bijective adj).1
  refine ⟨inferInstance, fun p => ?_, fun p p₁ p₂ => ?_⟩
  · refine (nonempty_iso_unit_iff hX c (Q.obj (R.obj p))).trans ?_
    rw [← key, ← inj.eq_iff]
    simp
  · refine (nonempty_iso_tensor_iff hX c (Q.obj (R.obj p)) (Q.obj (R.obj p₁))
      (Q.obj (R.obj p₂))).trans ?_
    rw [← key, ← key, ← key, ← FurtherTheory.transpose_comp, ← inj.eq_iff]

end Classes

section Theory

universe v w

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)
  {a b : (E.part.obj (1 : ℕ)).Obj} {f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj}

/-- The fully dualizable part is a complete 3-fold Segal space. -/
theorem complete_part : IsCompleteNFoldSegal (E.part.obj (1 : ℕ)) :=
  E.part_complete.2 (1 : ℕ)

variable (f) in
/-- Every 1-morphism of the fully dualizable part has a right adjoint. -/
theorem exists_rightAdjoint :
    ∃ r : ((E.part.obj (1 : ℕ)).homSpace b a).Obj, Nonempty (Bicategory.Adjunction
      ((arrowHom (n := 0) (complete_part E) a b).obj (hoCat.mk f))
      ((arrowHom (n := 0) (complete_part E) b a).obj (hoCat.mk r))) := by
  obtain ⟨g, ⟨adj⟩⟩ := (adjoints_of_admitsAdjointCells (n := 1) (complete_part E)
    (admitsAdjointCells_one_of_isFullyDualizable E.isPart.2.1.2)
    ((arrowHom (n := 0) (complete_part E) a b).obj (hoCat.mk f))).2
  obtain ⟨r, ⟨i⟩⟩ := exists_arrowHom_iso (n := 0) (complete_part E) g
  exact ⟨r, ⟨adj.ofIsoRight i⟩⟩

-- The implicit arguments at `n := 0` are slow to unify with the literal `3`.
set_option maxHeartbeats 800000 in
/-- A functor that keeps products gives, after composition with a fixed cell and before a linear
functor, a linear functor. -/
theorem preservesScalarMultiples_compRight {x y x' y' : (E.part.obj (1 : ℕ)).Obj}
    {l m o : ((E.part.obj (1 : ℕ)).homSpace x y).Obj}
    {l' o' : ((E.part.obj (1 : ℕ)).homSpace x' y').Obj}
    (hU : IsCompleteNFoldSegal ((E.part.obj (1 : ℕ)).homSpace x y))
    (k : hoCat (((E.part.obj (1 : ℕ)).homSpace x y).homSpace m o))
    (Q : hoCat (((E.part.obj (1 : ℕ)).homSpace x y).homSpace l o) ⥤
      hoCat (((E.part.obj (1 : ℕ)).homSpace x' y').homSpace l' o'))
    (hQ : ∀ {a'} {φ : a' ⟶ a'} {g h} {η θ : g ⟶ h}, IsUnitMultiple (C := E.part) φ η θ →
      IsUnitMultiple (C := E.part) φ (Q.map η) (Q.map θ))
    {B : Type w} [Category.{v} B] [Preadditive B] [Linear ℂ B]
    {G : hoCat (((E.part.obj (1 : ℕ)).homSpace x' y').homSpace l' o') ⥤ B}
    (hG : E.PreservesScalarMultiples G) :
    E.PreservesScalarMultiples ((compRight (n := 0) hU l k ⋙ Q) ⋙ G) := by
  intro z g h η θ H
  refine hG z _ _ (isScalarMultiple_map E (T := compRight (n := 0) hU l k ⋙ Q) ?_ H)
  intro a' φ g h η θ H
  exact hQ (H.compRight E.part_complete hU k)

variable {B : Type w} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [MonoidalPreadditive B] [MonoidalLinear ℂ B]
  {r : ((E.part.obj (1 : ℕ)).homSpace b a).Obj} {w : ((E.part.obj (1 : ℕ)).homSpace a a).Obj}

-- The implicit arguments at `n := 0` are slow to unify with the literal `3`.
set_option maxHeartbeats 800000 in
/-- **The endomorphisms of `f` are the points of its endomorphism algebra.** Let `r` be a right
adjoint of `f` and `w` their composite. If `B` is the category of endomorphisms of `f`, the
2-morphisms from the identity to `w` are linearly equivalent to `B`; the unit of `B` is the unit of
the adjunction, and `⊗` the product of points that the counit gives. -/
theorem exists_isPointsComparison (h : E.IsEndCategory B f)
    (adj : Bicategory.Adjunction ((arrowHom (n := 0) (complete_part E) a b).obj (hoCat.mk f))
      ((arrowHom (n := 0) (complete_part E) b a).obj (hoCat.mk r)))
    (i : (arrowHom (n := 0) (complete_part E) a a).obj
      (hoCat.mk ((E.part.obj (1 : ℕ)).idHom a)) ≅ 𝟙 _)
    (ψ : (arrowHom (n := 0) (complete_part E) a a).obj (hoCat.mk w) ≅
      (arrowHom (n := 0) (complete_part E) a b).obj (hoCat.mk f) ≫
        (arrowHom (n := 0) (complete_part E) b a).obj (hoCat.mk r)) :
    ∃ G, IsPointsComparison (B := B) (n := 0) (complete_part E) i ψ adj G ∧
      E.PreservesScalarMultiples G := by
  obtain ⟨c, hc⟩ := (isEndCategory_iff E).1 h
  obtain ⟨w', ψ', Q, hQ, hm, hT⟩ := exists_transpose_keeps E.part_complete adj i f
  have hU := isCompleteNFoldSegal_homSpace (complete_part E) a a
  obtain ⟨k, hk⟩ := exists_map_homMk_eq (arrowHom (n := 0) (complete_part E) a a) hU.1
    (ψ.hom ≫ ψ'.inv)
  exact ⟨(compRight (n := 0) hU ((E.part.obj (1 : ℕ)).idHom a) k ⋙ Q) ⋙ c.realize,
    isPointsComparison_comp (n := 0) (complete_part E) i ψ ψ' c adj hT hk,
    preservesScalarMultiples_compRight E hU k Q hm hc⟩

end Theory

end FurtherNotions.EndAlgebra
