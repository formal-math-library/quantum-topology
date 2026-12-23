/-
The grids of double loops of a fold Segal space are powers of the double loops.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.Chains.LoopFunctors
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Grids of double loops as powers

For an object `x` of a fold Segal space the homotopy category of grids of `a` by `b` double loops
is the category of families of `a * b` double loops: the grids satisfy the Segal condition in both
indices, so they make the double loops a monoid object among monoidal categories. Completeness is
needed only in the directions after the third, so that equivalent morphisms of double loops lie in
one path component.

* `FurtherTheory.LoopGrids.isEquivalence_chainEdges`: chains are families of endomorphisms.
* `FurtherTheory.LoopGrids.isEquivalence_gridCells_of_isNFoldSegal`: grids are families of cells.
* `FurtherTheory.LoopGrids.isEquivalence_gridCells`: in particular in a complete fold Segal space.
-/

universe u v w

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherFusion
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace FurtherTheory.LoopGrids

section Families

variable {C D E : Type*} [Category C] [Category D] [Category E]

/-- A family of functors indexed by nothing is an equivalence from a contractible category. -/
theorem isEquivalence_pi'_empty (hne : Nonempty C)
    (hu : ∀ s t : C, Nonempty (Unique (s ⟶ t))) (F : Fin 0 → C ⥤ D) :
    (Functor.pi' F).IsEquivalence where
  faithful := ⟨fun {s t} f g _ => by
    obtain ⟨u⟩ := hu s t
    exact Subsingleton.elim f g⟩
  full := ⟨fun {s t} f => by
    obtain ⟨u⟩ := hu s t
    exact ⟨default, funext fun i => i.elim0⟩⟩
  essSurj := ⟨fun _ => ⟨hne.some, ⟨Pi.isoMk fun i => i.elim0⟩⟩⟩

/-- A family is an equivalence when its first member and a functor to a category of families of
the others jointly are. -/
theorem isEquivalence_pi'_cons {n : ℕ} (A : C ⥤ D) (R : C ⥤ E) (F : Fin n → E ⥤ D)
    [(A.prod' R).IsEquivalence] [(Functor.pi' F).IsEquivalence] (G : Fin (n + 1) → C ⥤ D)
    (h₀ : G 0 = A) (hs : ∀ i, G i.succ = R ⋙ F i) : (Functor.pi' G).IsEquivalence := by
  obtain rfl : G = Fin.cases A (fun i => R ⋙ F i) :=
    funext (Fin.cases h₀ hs)
  refine
    { faithful := ⟨fun {s t} f g h => ?_⟩
      full := ⟨fun {s t} f => ?_⟩
      essSurj := ⟨fun d => ?_⟩ }
  · refine (A.prod' R).map_injective (Prod.ext (congrFun h 0) ?_)
    exact (Functor.pi' F).map_injective (funext fun i => congrFun h i.succ)
  · refine ⟨(A.prod' R).preimage (f 0, (Functor.pi' F).preimage fun i => f i.succ), ?_⟩
    have h := (A.prod' R).map_preimage (f 0, (Functor.pi' F).preimage fun i => f i.succ)
    funext i
    induction i using Fin.cases with
    | zero => exact congrArg Prod.fst h
    | succ i =>
      refine (congrArg (F i).map (congrArg Prod.snd h)).trans ?_
      exact congrFun ((Functor.pi' F).map_preimage fun i => f i.succ) i
  · let T := (A.prod' R).objPreimage (d 0, (Functor.pi' F).objPreimage fun i => d i.succ)
    let e := (A.prod' R).objObjPreimageIso (d 0, (Functor.pi' F).objPreimage fun i => d i.succ)
    let e' := (Functor.pi' F).objObjPreimageIso fun i => d i.succ
    refine ⟨T, ⟨Pi.isoMk (Fin.cases ?_ fun i => ?_)⟩⟩
    · exact (CategoryTheory.Prod.fst D E).mapIso e
    · exact (F i).mapIso ((CategoryTheory.Prod.snd D E).mapIso e) ≪≫ Pi.isoApp e' i

/-- A family of families of equivalences is an equivalence on the pairs of indices. -/
theorem isEquivalence_pi'_comp_pi' {I J : Type} (P : I → C ⥤ D) (Q : J → D ⥤ E)
    [(Functor.pi' P).IsEquivalence] [(Functor.pi' Q).IsEquivalence]
    (G : J × I → C ⥤ E) (h : ∀ p, G p = P p.2 ⋙ Q p.1) : (Functor.pi' G).IsEquivalence := by
  obtain rfl : G = fun p => P p.2 ⋙ Q p.1 := funext h
  refine
    { faithful := ⟨fun {s t} f g h => ?_⟩
      full := ⟨fun {s t} f => ?_⟩
      essSurj := ⟨fun d => ?_⟩ }
  · exact (Functor.pi' P).map_injective (funext fun i =>
      (Functor.pi' Q).map_injective (funext fun j => congrFun h (j, i)))
  · refine ⟨(Functor.pi' P).preimage fun i => (Functor.pi' Q).preimage fun j => f (j, i),
      funext fun p => ?_⟩
    refine (congrArg (Q p.1).map (congrFun ((Functor.pi' P).map_preimage
      fun i => (Functor.pi' Q).preimage fun j => f (j, i)) p.2)).trans ?_
    obtain ⟨j, i⟩ := p
    exact congrFun ((Functor.pi' Q).map_preimage (X := (Functor.pi' P).obj s i)
      (Y := (Functor.pi' P).obj t i) fun j => f (j, i)) j
  · let q : I → D := fun i => (Functor.pi' Q).objPreimage fun j => d (j, i)
    exact ⟨(Functor.pi' P).objPreimage q, ⟨Pi.isoMk fun p =>
      (Q p.1).mapIso (Pi.isoApp ((Functor.pi' P).objObjPreimageIso q) p.2) ≪≫
        Pi.isoApp ((Functor.pi' Q).objObjPreimageIso fun j => d (j, p.2)) p.1⟩⟩

/-- A family followed by an equivalence. -/
theorem isEquivalence_pi'_comp {I : Type} (P : I → C ⥤ D) [(Functor.pi' P).IsEquivalence]
    (H : D ⥤ E) [H.IsEquivalence] : (Functor.pi' fun i => P i ⋙ H).IsEquivalence :=
  Functor.isEquivalence_of_iso
    (NatIso.pi' fun _ => Iso.refl _ :
      Functor.pi' P ⋙ Functor.pi (fun _ : I => H) ≅ Functor.pi' fun i => P i ⋙ H)

/-- A pair is an equivalence when it is a family over two indices. -/
theorem isEquivalence_prod'_of_pi' (G : Fin 2 × Fin 1 → C ⥤ D) [(Functor.pi' G).IsEquivalence] :
    ((G (0, 0)).prod' (G (1, 0))).IsEquivalence where
  faithful := ⟨fun {_ _ _ _} h => (Functor.pi' G).map_injective (funext fun
    | (0, 0) => congrArg Prod.fst h
    | (1, 0) => congrArg Prod.snd h)⟩
  full := ⟨fun f => ⟨(Functor.pi' G).preimage fun
      | (0, 0) => f.1
      | (1, 0) => f.2,
    Prod.ext (congrFun ((Functor.pi' G).map_preimage _) (0, 0))
      (congrFun ((Functor.pi' G).map_preimage _) (1, 0))⟩⟩
  essSurj := ⟨fun d =>
    let e := (Functor.pi' G).objObjPreimageIso fun
      | (0, 0) => d.1
      | (1, 0) => d.2
    ⟨_, ⟨Iso.prod (Pi.isoApp e (0, 0)) (Pi.isoApp e (1, 0))⟩⟩⟩

end Families

section Chains

variable {n : ℕ}

/-- The image of the rest of a chain under a later edge is the edge. -/
theorem δ_zero_comp_mkOfSucc {a : ℕ} (i : Fin a) :
    SimplexCategory.mkOfSucc i ≫ SimplexCategory.δ (0 : Fin (a + 2)) =
      SimplexCategory.mkOfSucc i.succ := by
  ext j
  fin_cases j <;> simp [SimplexCategory.mkOfSucc, SimplexCategory.δ] <;> rfl

/-- The chains of endomorphisms of an object of a fold Segal space, complete after the second
direction, are the families of endomorphisms at their successive edges. -/
theorem isEquivalence_chainEdges {Y : NUpleSimplicialSpace.{u} (n + 2)} (y : Y.Obj)
    (hY : IsNFoldSegal Y) (cY : ∀ i : Fin n, SatisfiesCSS Y i.succ.succ) : ∀ b : ℕ,
      (Functor.pi' fun i : Fin b => edgeArrow Y y (SimplexCategory.mkOfSucc i)).IsEquivalence
  | 0 => isEquivalence_pi'_empty ⟨hoCat.mk (idChain Y y ⦋0⦌)⟩
      (fun s t => ⟨@uniqueOfSubsingleton _ (subsingleton_hom_chainZero y hY s t)
        (nonempty_hom_chainZero y hY s t).some⟩) _
  | b + 1 => by
    have := isEquivalence_chainEdges y hY cY b
    have := isEquivalence_firstRest y hY cY b
    refine isEquivalence_pi'_cons (edgeArrow Y y (SimplexCategory.mkOfSucc (0 : Fin (b + 1))))
      (hoCat.map (endChainsMap y (SimplexCategory.δ (0 : Fin (b + 2)))))
      (fun i => edgeArrow Y y (SimplexCategory.mkOfSucc i)) _ rfl fun i => ?_
    rw [hoCat_map_comp_edgeArrow, δ_zero_comp_mkOfSucc]

variable {X : NUpleSimplicialSpace.{u} (n + 3)} (x : X.Obj) {B : Type w} [Category.{v} B]

/-- The endomorphisms of a chain of identities along `x` are the families of double loops at its
successive edges. -/
theorem isEquivalence_chainArrows (hX : IsNFoldSegal X)
    (cX : ∀ i : Fin n, SatisfiesCSS X i.succ.succ.succ) : ∀ a : ℕ,
    (Functor.pi' fun j : Fin a => pushArrow (chainEdge x (SimplexCategory.mkOfSucc j))
      (objMap_chainEdge_idChain x _)).IsEquivalence
  | 0 => isEquivalence_pi'_empty ⟨hoCat.mk (NUpleSimplicialSpace.idHom _ _)⟩
      (unique_hom_arrowZero hX x) _
  | a + 1 => by
    have := isEquivalence_chainArrows hX cX a
    have := isEquivalence_prod'_firstColumn hX cX x a
    refine isEquivalence_pi'_cons
      (pushArrow (chainEdge x (SimplexCategory.mkOfSucc (0 : Fin (a + 1))))
        (objMap_chainEdge_idChain x _))
      (pushArrow (endChainsMap x (SimplexCategory.δ (0 : Fin (a + 2))))
        (objMap_endChainsMap_idChain x _))
      (fun j => pushArrow (chainEdge x (SimplexCategory.mkOfSucc j))
        (objMap_chainEdge_idChain x _)) _ rfl fun j => ?_
    exact (pushArrow_comp _ _ _ _ _ _
      (by rw [endChainsMap_comp_chainEdge, δ_zero_comp_mkOfSucc])).symm

/-- **Grids are powers.** In a fold Segal space, complete after the third direction, the grids of
`a` by `b` double loops are, on homotopy categories, the families of their cells. -/
theorem isEquivalence_gridCells_of_isNFoldSegal (hX : IsNFoldSegal X)
    (cX : ∀ i : Fin n, SatisfiesCSS X i.succ.succ.succ)
    (G : hoCat ((X.homSpace x x).homSpace (X.idHom x) (X.idHom x)) ⥤ B) [G.IsEquivalence]
    (a b : ℕ) :
    (Functor.pi' fun p : Fin a × Fin b => cellFunctor X x G (SimplexCategory.mkOfSucc p.1)
      (SimplexCategory.mkOfSucc p.2)).IsEquivalence := by
  have := isEquivalence_chainEdges (idChain X x ⦋a⦌)
    (isNFoldSegal_endChainSpace hX x ⦋a⦌) (fun i => satisfiesCSS_endChainSpace (cX i) x ⦋a⦌) b
  have := isEquivalence_chainArrows x hX cX a
  have := isEquivalence_pi'_comp (fun j : Fin a =>
    pushArrow (chainEdge x (SimplexCategory.mkOfSucc j)) (objMap_chainEdge_idChain x _)) G
  refine isEquivalence_pi'_comp_pi'
    (fun i : Fin b => edgeArrow (endChainSpace X x ⦋a⦌) (idChain X x ⦋a⦌)
      (SimplexCategory.mkOfSucc i))
    (fun j : Fin a => pushArrow (chainEdge x (SimplexCategory.mkOfSucc j))
      (objMap_chainEdge_idChain x _) ⋙ G) _ fun p => ?_
  refine (Functor.assoc _ _ _).symm.trans (Eq.trans ?_ (Functor.assoc _ _ _))
  exact congrArg (· ⋙ G) (pushChain_comp_edgeArrow (chainEdge x (SimplexCategory.mkOfSucc p.1))
    (objMap_chainEdge_idChain x _) (SimplexCategory.mkOfSucc p.2))

/-- In a complete fold Segal space grids are the families of their cells. -/
theorem isEquivalence_gridCells (hX : IsCompleteNFoldSegal X)
    (G : hoCat ((X.homSpace x x).homSpace (X.idHom x) (X.idHom x)) ⥤ B) [G.IsEquivalence]
    (a b : ℕ) :
    (Functor.pi' fun p : Fin a × Fin b => cellFunctor X x G (SimplexCategory.mkOfSucc p.1)
      (SimplexCategory.mkOfSucc p.2)).IsEquivalence :=
  isEquivalence_gridCells_of_isNFoldSegal x hX.1 (fun _ => hX.2.2 _) G a b

end Chains

end FurtherTheory.LoopGrids

end
