import Canon.Lemmas.HigherFusion.GappedBoundary.Chains.ChainSegal
import Canon.Lemmas.HigherFusion.GappedBoundary.Chains.EndExists
import Canon.Lemmas.HigherFusion.GappedBoundary.ChainFunctorCompare
import Canon.Lemmas.HigherFusion.GappedBoundary.ReadingCalculus

/-!
# Grids of loops as chain diagrams

For an object `x` of a complete fold Segal space the grids of loops with a fixed length along `x`
form a chain diagram, columns and faces are maps of diagrams, a grid two long along `x` is the
pair of its columns and a grid of length zero along `x` is trivial.

## Main results

* `HigherFusion.rowDiagram`, `columnMap`, `rowFace`.
* `HigherFusion.isEquivalence_column_one`, `isEquivalence_columnCons`, `isEquivalence_columnPair`.
* `HigherFusion.unique_hom_rowZero`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion

section Push

variable {n : ℕ} {Y Y' Y'' : NUpleSimplicialSpace.{u} (n + 2)} {y : Y.Obj} {y' : Y'.Obj}
  {y'' : Y''.Obj}

/-- A map that carries the base point to the base point maps the diagrams of chains. -/
def chainsPushMap (g : Y ⟶ Y') (h : objMap g y = y') : chainCats y ⟶ chainCats y' where
  app a := (pushChain g h a.unop).toCatHom
  naturality a b φ := by
    refine Cat.Hom.ext ?_
    exact (hoCat.map_comp _ _).symm.trans
      ((congrArg hoCat.map (endChainsMap_comp_endChainsPush g h φ.unop)).trans
        (hoCat.map_comp _ _))

/-- Maps of diagrams compose as the maps inducing them. -/
theorem chainsPushMap_comp (g : Y ⟶ Y') (g' : Y' ⟶ Y'') (h : objMap g y = y')
    (h' : objMap g' y' = y'') {k : Y ⟶ Y''} (hk : objMap k y = y'') (e : g ≫ g' = k) :
    chainsPushMap g h ≫ chainsPushMap g' h' = chainsPushMap k hk := by
  subst e
  refine NatTrans.ext (funext fun a => Cat.Hom.ext ?_)
  exact (hoCat.map_comp _ _).symm.trans
    (congrArg hoCat.map (endChainsPush_comp g g' h h' a.unop))

/-- Reading an arrow of an image is the map of the arrows. -/
theorem pushChain_comp_endChainsOneToHom (g : Y ⟶ Y') (h : objMap g y = y') :
    pushChain g h ⦋1⦌ ⋙ hoCat.map (endChainsOneToHom y') =
      hoCat.map (endChainsOneToHom y) ⋙ pushArrow g h := by
  have hid : ∀ {Z : NUpleSimplicialSpace.{u} (n + 2)} (z : Z.Obj),
      edgeArrow Z z (𝟙 ⦋1⦌) = hoCat.map (endChainsOneToHom z) := fun {Z} z => by
    rw [edgeArrow_eq, show endChainsMap z (𝟙 ⦋1⦌) = 𝟙 _ from (endChains Z z).map_id (op ⦋1⦌),
      hoCat.map_id, Functor.id_comp]
  rw [← hid, ← hid]
  exact pushChain_comp_edgeArrow g h (𝟙 ⦋1⦌)

end Push

section Pairs

variable {m : ℕ} {U A B : NUpleSimplicialSpace.{u} (m + 1)}

/-- A joint equivalence to a product of fold Segal spaces gives one on all levels of the spaces of
arrows between two objects. -/
theorem isWeakEquivalence_lift_pairArrows (hU : IsNFoldSegal U) (hA : IsNFoldSegal A)
    (hB : IsNFoldSegal B) (p : U ⟶ A) (q : U ⟶ B)
    (h : ∀ K, IsWeakEquivalence ((lift p q).app K)) (t t' : U.Obj)
    (K : (Fin m → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((lift (homSpaceMap p t t') (homSpaceMap q t t')).app K) := by
  have key : ∀ (p' : U ⟶ A) (q' : U ⟶ B), lift p q ≫ fst A B = p' → lift p q ≫ snd A B = q' →
      IsWeakEquivalence ((lift (homSpaceMap p' t t') (homSpaceMap q' t t')).app K) := by
    rintro p' q' rfl rfl
    have kAB : ∀ K, SSet.KanComplex ((A ⊗ B).obj K) := fun K =>
      have := CellSeparation.kanComplex_obj hA K
      have := CellSeparation.kanComplex_obj hB K
      kanComplex_tensor _ _
    have h₁ := isWeakEquivalence_homSpaceMapOfEq_app (lift p q) (x := t) (x' := t') rfl rfl
      (CellSeparation.kanComplex_obj hU) kAB h K
    rw [homSpaceMapOfEq_rfl] at h₁
    have : IsIso (lift ((homSpaceMap (fst A B) (objMap (lift p q) t) (objMap (lift p q) t')).app K)
        ((homSpaceMap (snd A B) (objMap (lift p q) t) (objMap (lift p q) t')).app K)) :=
      isIso_lift_homSpaceMap_app _ _ (isIso_lift_fst_snd_app A B) _ _ _
    have h₂ := h₁.comp (isWeakEquivalence_of_isIso
      (lift ((homSpaceMap (fst A B) (objMap (lift p q) t) (objMap (lift p q) t')).app K)
        ((homSpaceMap (snd A B) (objMap (lift p q) t) (objMap (lift p q) t')).app K)))
    rw [comp_lift, ← NatTrans.comp_app, ← NatTrans.comp_app, ← homSpaceMap_comp,
      ← homSpaceMap_comp] at h₂
    exact h₂
  exact key p q (lift_fst p q) (lift_snd p q)

end Pairs

/-- Where two maps are jointly an equivalence to a product of spaces complete after the second
direction, the endomorphisms of an object are pairs of endomorphisms of its two images. -/
theorem isEquivalence_prod'_pushArrow {m : ℕ} {U A B : NUpleSimplicialSpace.{u} (m + 1 + 1)}
    (hU : IsNFoldSegal U) (hA : IsNFoldSegal A) (hB : IsNFoldSegal B)
    (cA : ∀ i : Fin m, SatisfiesCSS A i.succ.succ) (cB : ∀ i : Fin m, SatisfiesCSS B i.succ.succ)
    (p : U ⟶ A) (q : U ⟶ B) (hw : ∀ K, IsWeakEquivalence ((lift p q).app K)) {t : U.Obj}
    {a : A.Obj} {b : B.Obj} (ha : objMap p t = a) (hb : objMap q t = b) :
    ((pushArrow p ha).prod' (pushArrow q hb)).IsEquivalence := by
  subst ha hb
  have := PairEquivalence.isEquivalence_prod' (hU.homSpace t t) (hA.homSpace _ _)
    (hB.homSpace _ _) (fun i => PairEquivalence.satisfiesCSS_homSpace (cA i) _ _)
    (fun i => PairEquivalence.satisfiesCSS_homSpace (cB i) _ _)
    (isWeakEquivalence_lift_pairArrows hU hA hB p q hw t t)
  simpa only [pushArrow, homSpaceMapOfEq_rfl] using this

/-- The arrows of the grids one longer along `x` are pairs of an arrow of the first column and an
arrow of the rest. -/
theorem isEquivalence_prod'_firstColumn {m : ℕ} {Y : NUpleSimplicialSpace.{u} (m + 1 + 2)}
    (hY : IsNFoldSegal Y) (cY : ∀ i : Fin m, SatisfiesCSS Y i.succ.succ.succ) (y : Y.Obj) (a : ℕ) :
    ((pushArrow (chainEdge y (SimplexCategory.mkOfSucc (0 : Fin (a + 1))))
        (objMap_chainEdge_idChain y _)).prod'
      (pushArrow (endChainsMap y (SimplexCategory.δ (0 : Fin (a + 2))))
        (objMap_endChainsMap_idChain y _))).IsEquivalence :=
  isEquivalence_prod'_pushArrow (isNFoldSegal_endChainSpace hY y ⦋a + 1⦌)
    (hY.homSpace (n := m + 1 + 1) y y) (isNFoldSegal_endChainSpace hY y ⦋a⦌)
    (fun i => PairEquivalence.satisfiesCSS_homSpace (cY i) y y)
    (fun i => satisfiesCSS_endChainSpace (cY i) y ⦋a⦌) _ _ (isWeakEquivalence_lift_firstEdge hY y a)
    (objMap_chainEdge_idChain y _) (objMap_endChainsMap_idChain y _)

/-- Endomorphisms of a chain of length zero are all uniquely isomorphic. -/
theorem unique_hom_arrowZero {m : ℕ} {Y : NUpleSimplicialSpace.{u} (m + 1 + 2)}
    (hY : IsNFoldSegal Y) (y : Y.Obj)
    (s t : hoCat ((endChainSpace Y y ⦋0⦌).homSpace (idChain Y y ⦋0⦌) (idChain Y y ⦋0⦌))) :
    Nonempty (Unique (s ⟶ t)) := by
  let T := toPoint (endChainSpace Y y ⦋0⦌)
  have hU := isNFoldSegal_endChainSpace hY y ⦋0⦌
  have hP := isNFoldSegal_const_point.{u} (m := m + 1 + 1)
  have cP (a b) (i : Fin m) : SatisfiesCSS (NUpleSimplicialSpace.homSpace
      ((Functor.const (Fin (m + 1 + 1) → SimplexCategory)ᵒᵖ).obj (Δ[0] : SSet.{u})) a b) i.succ :=
    PairEquivalence.satisfiesCSS_homSpace (satisfiesCSS_const_point _) a b
  have := PairEquivalence.isEquivalence_prod'
    (hU.homSpace (idChain Y y ⦋0⦌) (idChain Y y ⦋0⦌)) (hP.homSpace _ _) (hP.homSpace _ _)
    (cP _ _) (cP _ _) (isWeakEquivalence_lift_pairArrows hU hP hP T T
      (isWeakEquivalence_lift_toPoint y) _ _)
  exact unique_hom_of_diagonal (hoCat.map (homSpaceMap T (idChain Y y ⦋0⦌) (idChain Y y ⦋0⦌))) s t

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 3)} (hX : IsCompleteNFoldSegal X) (x : X.Obj)

/-- The diagram of grids of a fixed length along `x`. -/
abbrev rowDiagram (a : ℕ) : ChainDiagram.{u, u} :=
  endChainDiagram (idChain X x ⦋a⦌) (isCompleteNFoldSegal_endChainSpace hX x a)

/-- The diagram of chains of loops. -/
abbrev loopDiagram : ChainDiagram.{u, u} :=
  endChainDiagram (X.idHom x) (PairEquivalence.isCompleteNFoldSegal_homSpace hX x x)

/-- A column, as a map of diagrams. -/
abbrev columnMap {a : ℕ} (f : ⦋1⦌ ⟶ ⦋a⦌) :
    (rowDiagram hX x a).diagram ⟶ (loopDiagram hX x).diagram :=
  chainsPushMap (chainEdge x f) (objMap_chainEdge_idChain x f)

/-- A map along `x`, as a map of diagrams. -/
abbrev rowFace {a b : ℕ} (φ : ⦋b⦌ ⟶ ⦋a⦌) :
    (rowDiagram hX x a).diagram ⟶ (rowDiagram hX x b).diagram :=
  chainsPushMap (endChainsMap x φ) (objMap_endChainsMap_idChain x φ)

/-- Maps along the loops only, on grids. -/
theorem map_gridMap_id {a : ℕ} {b b' : SimplexCategory} (g : b' ⟶ b) :
    hoCat.map (gridMap X x (𝟙 ⦋a⦌) g) = hoCat.map (endChainsMap (idChain X x ⦋a⦌) g) := by
  have h : hoCat.map (endChainsPush (endChainsMap x (𝟙 ⦋a⦌))
      (objMap_endChainsMap_idChain x (𝟙 ⦋a⦌)) b) = 𝟭 _ := by
    have e : endChainsMap x (𝟙 ⦋a⦌) = 𝟙 _ := (endChains X x).map_id (op ⦋a⦌)
    refine Eq.trans ?_ (pushChain_id (rfl : objMap (𝟙 _) (idChain X x ⦋a⦌) = _) b)
    simp only [e]
  exact (hoCat.map_comp _ _).trans ((congrArg (· ⋙ _) h).trans (Functor.id_comp _))

/-- A map along `x` only, on grids one long along the loops. -/
theorem map_gridMap_one {a a' : ℕ} (φ : ⦋a'⦌ ⟶ ⦋a⦌) :
    hoCat.map (gridMap X x φ (𝟙 ⦋1⦌)) = ChainDiagram.functor (rowFace hX x φ) := by
  exact (hoCat.map_comp _ _).trans ((congrArg (_ ⋙ ·) ((congrArg hoCat.map
    ((endChains _ (idChain X x ⦋a'⦌)).map_id (op ⦋1⦌))).trans (hoCat.map_id _))).trans
      (Functor.comp_id _))

/-- The columns of an image are columns. -/
theorem rowFace_comp_columnMap {a b : ℕ} (φ : ⦋b⦌ ⟶ ⦋a⦌) (f : ⦋1⦌ ⟶ ⦋b⦌) {c : ⦋1⦌ ⟶ ⦋a⦌}
    (hc : f ≫ φ = c) : rowFace hX x φ ≫ columnMap hX x f = columnMap hX x c :=
  chainsPushMap_comp _ _ _ _ _ (by rw [endChainsMap_comp_chainEdge, hc])

/-- A grid one long along `x` is its column. -/
theorem isEquivalence_column_one :
    (ChainDiagram.functor (columnMap hX x (𝟙 ⦋1⦌))).IsEquivalence := by
  have := isEquivalence_map_endChainsOneToHom (X.idHom x)
  have := isEquivalence_map_endChainsOneToHom (idChain X x ⦋1⦌)
  let P := X.curry.obj (op ⦋0⦌)
  let c : (∏ᶜ fun _ : Fin 2 => P) ⟶ P ⊗ P := lift (Pi.π _ 0) (Pi.π _ 1)
  have : IsIso c := ⟨Pi.lift (fun i => if i = 0 then fst P P else snd P P), by
    refine Pi.hom_ext _ _ fun i => ?_
    fin_cases i <;> simp [c], by
    ext : 1 <;> simp [c]⟩
  have : ∀ K, IsIso ((endChainsOneToHom x).app K) := fun K => by
    have : IsIso (c.app K) := inferInstance
    dsimp only [endChainsOneToHom, hoPullbackFunctor.map]
    exact hoPullback.isIso_map _ _ _ _ _
  have hI : IsIso (endChainsOneToHom x) := NatIso.isIso_of_isIso_app _
  have hK : IsIso (chainEdge x (𝟙 ⦋1⦌)) := by
    rw [chainEdge, show endChainsMap x (𝟙 ⦋1⦌) = 𝟙 _ from (endChains X x).map_id (op ⦋1⦌)]
    infer_instance
  let K := chainEdge x (𝟙 ⦋1⦌)
  have h₀ : objMap (inv K) (X.idHom x) = idChain X x ⦋1⦌ := by
    rw [← objMap_chainEdge_idChain x (𝟙 ⦋1⦌)]
    change objMap (K ≫ inv K) _ = _
    rw [IsIso.hom_inv_id]
    rfl
  have e₁ : ChainDiagram.functor (P := rowDiagram hX x 1) (columnMap hX x (𝟙 ⦋1⦌)) ⋙
      pushChain (inv K) h₀ ⦋1⦌ = 𝟭 _ := by
    refine (hoCat.map_comp _ _).symm.trans ((congrArg hoCat.map ?_).trans
      (pushChain_id (rfl : objMap (𝟙 _) (idChain X x ⦋1⦌) = idChain X x ⦋1⦌) ⦋1⦌))
    refine (endChainsPush_comp _ _ _ _ _).trans ?_
    simp only [K, IsIso.hom_inv_id]
  have e₂ : pushChain (inv K) h₀ ⦋1⦌ ⋙
      ChainDiagram.functor (P := rowDiagram hX x 1) (columnMap hX x (𝟙 ⦋1⦌)) = 𝟭 _ := by
    refine (hoCat.map_comp _ _).symm.trans ((congrArg hoCat.map ?_).trans
      (pushChain_id (rfl : objMap (𝟙 _) (X.idHom x) = X.idHom x) ⦋1⦌))
    refine (endChainsPush_comp _ _ _ _ _).trans ?_
    simp only [K, IsIso.inv_hom_id]
  exact (CategoryTheory.Equivalence.mk _ (pushChain (inv K) h₀ ⦋1⦌) (eqToIso e₁.symm)
    (eqToIso e₂)).isEquivalence_functor

/-- A grid at least one long along `x` is its first column and the rest. -/
theorem isEquivalence_columnCons (a : ℕ) :
    ((ChainDiagram.functor (columnMap hX x (SimplexCategory.mkOfSucc (0 : Fin (a + 1))))).prod'
      (ChainDiagram.functor
          (rowFace hX x (SimplexCategory.δ (0 : Fin (a + 2)))))).IsEquivalence := by
  have := isEquivalence_map_endChainsOneToHom (X.idHom x)
  have := isEquivalence_map_endChainsOneToHom (idChain X x ⦋a⦌)
  have := isEquivalence_map_endChainsOneToHom (idChain X x ⦋a + 1⦌)
  have := isEquivalence_prod'_firstColumn (m := n) hX.1 (fun _ => hX.2.2 _) x a
  let A := ChainDiagram.functor (columnMap hX x (SimplexCategory.mkOfSucc (0 : Fin (a + 1))))
  let F := ChainDiagram.functor (rowFace hX x (SimplexCategory.δ (0 : Fin (a + 2))))
  let H := (hoCat.map (endChainsOneToHom (X.idHom x))).prod
    (hoCat.map (endChainsOneToHom (idChain X x ⦋a⦌)))
  have hH : H.IsEquivalence :=
    ((hoCat.map (endChainsOneToHom (X.idHom x))).asEquivalence.prod
      (hoCat.map (endChainsOneToHom (idChain X x ⦋a⦌))).asEquivalence).isEquivalence_functor
  have : (hoCat.map (endChainsOneToHom (idChain X x ⦋a + 1⦌)) ⋙
      (pushArrow (chainEdge x (SimplexCategory.mkOfSucc (0 : Fin (a + 1))))
        (objMap_chainEdge_idChain x _)).prod'
      (pushArrow (endChainsMap x (SimplexCategory.δ (0 : Fin (a + 2))))
        (objMap_endChainsMap_idChain x _))).IsEquivalence :=
    inferInstance
  have hAF : A.prod' F ⋙ H = hoCat.map (endChainsOneToHom (idChain X x ⦋a + 1⦌)) ⋙
      (pushArrow (chainEdge x (SimplexCategory.mkOfSucc (0 : Fin (a + 1))))
        (objMap_chainEdge_idChain x _)).prod'
      (pushArrow (endChainsMap x (SimplexCategory.δ (0 : Fin (a + 2))))
        (objMap_endChainsMap_idChain x _)) := by
    exact (congrArg₂ Functor.prod' (pushChain_comp_endChainsOneToHom _ _)
      (pushChain_comp_endChainsOneToHom _ _) :)
  have : (A.prod' F ⋙ H).IsEquivalence := hAF ▸ ‹_›
  exact @Functor.isEquivalence_of_comp_right _ _ _ _ _ _ (A.prod' F) H hH ‹_›

/-- A grid two long along `x` is the pair of its columns, the one first along `x` first. -/
theorem isEquivalence_columnPair :
    ((ChainDiagram.functor (columnMap hX x (SimplexCategory.δ (2 : Fin 3)))).prod'
      (ChainDiagram.functor (columnMap hX x (SimplexCategory.δ (0 : Fin 3))))).IsEquivalence := by
  have := isEquivalence_column_one hX x
  have := isEquivalence_columnCons hX x 1
  have h := isEquivalence_prod'_comp
    (ChainDiagram.functor (columnMap hX x (SimplexCategory.mkOfSucc (0 : Fin 2))))
    (ChainDiagram.functor (rowFace hX x (SimplexCategory.δ (0 : Fin 3))))
    (ChainDiagram.functor (columnMap hX x (𝟙 ⦋1⦌)))
  have hc : ChainDiagram.functor (rowFace hX x (SimplexCategory.δ (0 : Fin 3))) ⋙
      ChainDiagram.functor (columnMap hX x (𝟙 ⦋1⦌)) =
      ChainDiagram.functor (columnMap hX x (SimplexCategory.δ (0 : Fin 3))) :=
    congrArg (fun Φ => ChainDiagram.functor Φ)
      (rowFace_comp_columnMap hX x (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌) (Category.id_comp _))
  have hf : SimplexCategory.mkOfSucc (0 : Fin 2) = SimplexCategory.δ (2 : Fin 3) := by
    ext i; fin_cases i <;> rfl
  rw [hc, hf] at h
  exact h

/-- Grids of length zero along `x` are all uniquely isomorphic. -/
theorem unique_hom_rowZero (W W' : (rowDiagram hX x 0).Underlying) :
    Nonempty (Unique (W ⟶ W')) := by
  have := isEquivalence_map_endChainsOneToHom (idChain X x ⦋0⦌)
  let E := hoCat.map (endChainsOneToHom (idChain X x ⦋0⦌))
  obtain ⟨u⟩ := unique_hom_arrowZero (m := n) hX.1 x (E.obj W) (E.obj W')
  exact ⟨@Equiv.unique _ _ u (Functor.FullyFaithful.ofFullyFaithful E).homEquiv⟩

end HigherFusion

end
