import Canon.Lemmas.Bordism.Higher.ColouredClosedCells
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherCat.LoopingEmptyBoundary
import Canon.Lemmas.FurtherNotions.ClosedCellComponents
import Canon.FurtherNotions.FilledBordism

/-!
# Path data of filled surfaces do not matter

An object of `FurtherNotions.filledBord E` is a bordism with coloured boundary whose faces in the first
three directions are joined to empty bordisms by paths.  Two objects with the same bordism are
isomorphic: the faces are empty, a family of bordisms over a face with an empty member is empty, and
an empty bordism is given by its intervals, as one of the unit part.  So the paths can be shrunk.

## Main results

* `FurtherNotions.π₀_mk_eq_of_closedCells`: closed 3-morphisms, or 4-morphisms between them, over one
  bordism lie in one path component.
* `FurtherNotions.nonempty_iso_of_toCell_eq`: **objects with the same bordism are isomorphic.**
-/

universe u

open Bundle CategoryTheory Opposite Simplicial HigherBord HigherCat
open HigherCat.NUpleSimplicialSpace

noncomputable section

namespace FurtherNotions

section Gamma

variable {n k : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)} {m : SegalGamma}

/-- A cell has empty boundary as soon as its faces on the levels with an entry `⦋0⦌` have no
entries. -/
theorem hasEmptyBoundary_of_zero {M : (Fin (n + k) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    {p : ((A.obj m).obj M).obj L}
    (h : ∀ (M' : (Fin (n + k) → SimplexCategory)ᵒᵖ) (φ : M ⟶ M') (i : Fin (n + k)), (i : ℕ) < k →
      (∀ a b, (φ.unop i).toOrderHom a = (φ.unop i).toOrderHom b) → (M'.unop i).len = 0 →
        ((noEntries A m).app M').app L (((A.obj m).map φ).app L p) =
          ((A.obj m).map φ).app L p) : HasEmptyBoundary k A m M L p := by
  intro M' φ i hi hφ
  have h' : ∀ a : Fin (n + k), ∃ (N : SimplexCategory) (ψ : M'.unop a ⟶ N) (φ' : N ⟶ M.unop a),
      φ.unop a = ψ ≫ φ' ∧ (a = i → N.len = 0 ∧ ∀ x y, φ'.toOrderHom x = φ'.toOrderHom y) := by
    intro a
    by_cases ha : a = i
    · subst ha
      exact ⟨⦋0⦌, SimplexCategory.const _ _ 0,
        SimplexCategory.const _ _ ((φ.unop a).toOrderHom 0),
        SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => hφ x 0)),
        fun _ => ⟨rfl, fun _ _ => rfl⟩⟩
    · exact ⟨M'.unop a, 𝟙 _, φ.unop a, (Category.id_comp _).symm, fun h => absurd h ha⟩
  choose N ψ φ' hψ hN using h'
  have e : φ = (Quiver.Hom.op φ' : M ⟶ op N) ≫ Quiver.Hom.op ψ :=
    Quiver.Hom.unop_inj (funext fun a => hψ a)
  rw [e, Functor.map_comp]
  have h₁ := h (op N) (Quiver.Hom.op φ') i hi (hN i rfl).2 (hN i rfl).1
  refine (congrArg (fun t => t.app L (((A.obj m).map (Quiver.Hom.op φ' : M ⟶ op N)).app L p))
    ((noEntries A m).naturality (Quiver.Hom.op ψ))).trans ?_
  exact congrArg (((A.obj m).map (Quiver.Hom.op ψ)).app L) h₁

/-- On the levels with an entry `⦋0⦌` in one of the first `k` directions the cells with empty
boundary are those without entries. -/
theorem isIso_emptyBoundaryUnit_app (L : Fin (n + k) → SimplexCategory) (i : Fin (n + k))
    (hi : (i : ℕ) < k) (hL : L i = ⦋0⦌) : IsIso ((emptyBoundaryUnit k A m).app (op L)) := by
  have h : A.map (SegalGamma.unitHom m) ≫ A.map (SegalGamma.zeroHom m) = 𝟙 _ := by
    rw [← A.map_comp, SegalGamma.hom_to_zero_ext (_ ≫ _) (𝟙 _), A.map_id]
  have : ∀ q, IsIso (((emptyBoundaryUnit k A m).app (op L)).app q) := fun q => by
    rw [isIso_iff_bijective]
    refine ⟨fun x y hxy => ?_, fun p => ⟨((A.map (SegalGamma.zeroHom m)).app _).app q p.1,
      Subtype.ext ?_⟩⟩
    · have e := congrArg (((A.map (SegalGamma.zeroHom m)).app (op L)).app q)
        (congrArg Subtype.val hxy)
      have e' (z) : ((A.map (SegalGamma.zeroHom m)).app (op L)).app q
          (((A.map (SegalGamma.unitHom m)).app (op L)).app q z) = z :=
        congrArg (fun t : A.obj (0 : ℕ) ⟶ A.obj (0 : ℕ) => (t.app (op L)).app q z) h
      exact (e' x).symm.trans (e.trans (e' y))
    · have hs : Subsingleton (Fin ((L i).len + 1)) := by
        rw [hL]
        exact inferInstanceAs (Subsingleton (Fin 1))
      have e := p.2 (op L) (𝟙 _) i hi fun a b => congrArg _ (hs.elim a b)
      rw [(A.obj m).map_id] at e
      exact e
  exact NatIso.isIso_of_isIso_app _

variable (k A) in
/-- The closed cells of the part with empty boundary, as closed cells. -/
def ofEmptyBoundary : relLooping k (emptyBoundaryUnit k A (1 : ℕ)) ⟶ closedCells k A :=
  relLoopingMap k (𝟙 _) ((emptyBoundaryIncl k A).app (1 : ℕ)) rfl

/-- Let the cells with empty boundary form a union of path components.  Two closed cells over one
cell with empty boundary come from two closed cells over one cell of the part with empty
boundary. -/
theorem exists_ofEmptyBoundary_eq
    (hm : ∀ M, IsComponentwiseMono (((emptyBoundaryIncl k A).app (1 : ℕ)).app M))
    {K : Fin n → SimplexCategory} {c c' : ((closedCells k A).obj (op K)) _⦋0⦌}
    (hc : HasEmptyBoundary k A (1 : ℕ) (op (loopIndex k K)) (op ⦋0⦌)
      ((closedCells.toCell k A K).app (op ⦋0⦌) c))
    (h : (closedCells.toCell k A K).app (op ⦋0⦌) c = (closedCells.toCell k A K).app (op ⦋0⦌) c') :
    ∃ d d', ((ofEmptyBoundary k A).app (op K)).app (op ⦋0⦌) d = c ∧
      ((ofEmptyBoundary k A).app (op K)).app (op ⦋0⦌) d' = c' ∧
      (relLooping.toCell k (emptyBoundaryUnit k A (1 : ℕ)) K).app (op ⦋0⦌) d =
        (relLooping.toCell k (emptyBoundaryUnit k A (1 : ℕ)) K).app (op ⦋0⦌) d' := by
  let i := (emptyBoundaryIncl k A).app (1 : ℕ)
  have hi : emptyBoundaryUnit k A (1 : ℕ) ≫ i = 𝟙 _ ≫ A.map (SegalGamma.unitHom (1 : ℕ)) := rfl
  have lift (b : ((closedCells k A).obj (op K)) _⦋0⦌)
      (hb : HasEmptyBoundary k A (1 : ℕ) (op (loopIndex k K)) (op ⦋0⦌)
        ((closedCells.toCell k A K).app (op ⦋0⦌) b)) :
      ∃ d, ((ofEmptyBoundary k A).app (op K)).app (op ⦋0⦌) d = b := by
    let a : (((emptyBoundary k A).obj (1 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌ := ⟨_, hb⟩
    obtain ⟨g, hg⟩ := (BraidedDualizability.FFT.isComponentwiseMono_relLoopingMap k i hi hm K).2
      (SSet.const b : Δ[0] ⟶ _) (SSet.const a) ((SSet.const_comp _ _).trans
        (SSet.const_comp a (i.app (op (loopIndex k K)))).symm)
    exact ⟨SSet.yonedaEquiv g, (SSet.yonedaEquiv_comp g _).symm.trans
      ((congrArg SSet.yonedaEquiv hg).trans (SSet.yonedaEquiv_const b))⟩
  obtain ⟨d', rfl⟩ := lift c' (h ▸ hc)
  obtain ⟨d, rfl⟩ := lift c hc
  have hI (d) := congrArg (fun t => t.app (op ⦋0⦌) d)
    (BraidedDualizability.FFT.relLoopingMap_app_comp_toCell k (𝟙 _) i hi K)
  exact ⟨d, d', rfl, rfl, Subtype.ext ((hI d).symm.trans (h.trans (hI d')))⟩

/-- Let the cells with empty boundary form a union of path components.  Two closed cells over one
cell with empty boundary lie in one path component. -/
theorem π₀_mk_eq_of_hasEmptyBoundary
    (hm : ∀ M, IsComponentwiseMono (((emptyBoundaryIncl k A).app (1 : ℕ)).app M))
    {K : Fin n → SimplexCategory} {c c' : ((closedCells k A).obj (op K)) _⦋0⦌}
    (hc : HasEmptyBoundary k A (1 : ℕ) (op (loopIndex k K)) (op ⦋0⦌)
      ((closedCells.toCell k A K).app (op ⦋0⦌) c))
    (h : (closedCells.toCell k A K).app (op ⦋0⦌) c = (closedCells.toCell k A K).app (op ⦋0⦌) c') :
    SSet.π₀.mk c = SSet.π₀.mk c' := by
  obtain ⟨d, d', rfl, rfl, hd⟩ := exists_ofEmptyBoundary_eq hm hc h
  exact congrArg (SSet.mapπ₀ ((ofEmptyBoundary k A).app (op K)))
    (PathData.π₀_mk_eq_of_toCell_eq k _ isIso_emptyBoundaryUnit_app K hd)

end Gamma

section Bordisms

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E] {N d : ℕ} {m : SegalGamma}

/-- A tuple of bordisms with coloured boundary is unchanged when its entries are forgotten exactly
when they are empty. -/
theorem noEntries_eq_iff {M : (Fin d → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (p : (((PBordStrBdryGamma F E N d).obj m).obj M).obj L) :
    ((noEntries (PBordStrBdryGamma F E N d) m).app M).app L p = p ↔ ∀ β : Fin m, p.1.2 β = ∅ := by
  have h (β : Fin m) : (((noEntries (PBordStrBdryGamma F E N d) m).app M).app L p).1.2 β = ∅ :=
    Set.iUnion_eq_empty.2 fun b : Fin 0 => b.elim0
  refine ⟨fun e β => ?_, fun e => Subtype.ext (Prod.ext rfl (funext fun β => ?_))⟩
  · rw [← e]
    exact h β
  · exact (h β).trans (e β).symm

/-- A tuple of bordisms with coloured boundary has empty boundary in the first three directions as
soon as a pullback of it has. -/
theorem hasEmptyBoundary_of_map {M : (Fin 4 → SimplexCategory)ᵒᵖ} {L L' : SimplexCategoryᵒᵖ}
    (p : (((PBordStrBdryGamma F E N 4).obj m).obj M).obj L) (v : L ⟶ L')
    (hv : HasEmptyBoundary (n := 1) 3 (PBordStrBdryGamma F E N 4) m M L'
      ((((PBordStrBdryGamma F E N 4).obj m).obj M).map v p)) :
    HasEmptyBoundary (n := 1) 3 (PBordStrBdryGamma F E N 4) m M L p := by
  refine hasEmptyBoundary_of_zero fun M' φ i hi hφ h0 => (noEntries_eq_iff _).2 fun β => ?_
  refine StableBdryTuple.eq_empty_of_spatial i h0 _ β v.unop.toOrderHom ?_
  have h := (noEntries_eq_iff _).1 (hv M' φ i hi hφ) β
  exact h

/-- The tuples with empty boundary form a union of path components. -/
theorem isComponentwiseMono_emptyBoundaryIncl (M : (Fin 4 → SimplexCategory)ᵒᵖ) :
    IsComponentwiseMono
      (((emptyBoundaryIncl (n := 1) 3 (PBordStrBdryGamma F E N 4)).app m).app M) :=
  ⟨fun _ _ _ h => Subtype.ext h, fun _ s v ⟨⟨_, hw⟩, e⟩ =>
    ⟨⟨s, hasEmptyBoundary_of_map s v.op (e ▸ hw)⟩, rfl⟩⟩

/-- The bordism under a closed 3-morphism, or under a 4-morphism between two of them, has empty
boundary in the first three directions. -/
theorem hasEmptyBoundary_toCell {K : Fin 1 → SimplexCategory}
    (c : ((closedCells 3 (n := 1) (PBordStrBdryGamma F E N 4)).obj (op K)) _⦋0⦌) :
    HasEmptyBoundary (n := 1) 3 (PBordStrBdryGamma F E N 4) (1 : ℕ) (op (loopIndex 3 K)) (op ⦋0⦌)
      ((closedCells.toCell 3 (n := 1) (PBordStrBdryGamma F E N 4) K).app (op ⦋0⦌) c) := by
  refine hasEmptyBoundary_of_zero fun M' φ i hi hφ h0 => (noEntries_eq_iff _).2 fun β => ?_
  obtain ⟨e, he⟩ := exists_π₀_mk_map_toCell_eq c φ.unop hi hφ
  exact (PBordStrBdryGamma.eq_empty_iff_of_π₀_mk_eq h0 he β).2
    (Set.iUnion_eq_empty.2 fun b : Fin 0 => b.elim0)

/-- Closed 3-morphisms, or 4-morphisms between them, over one bordism lie in one path component. -/
theorem π₀_mk_eq_of_closedCells {K : Fin 1 → SimplexCategory}
    {c c' : ((closedCells 3 (n := 1) (PBordStrBdryGamma F E N 4)).obj (op K)) _⦋0⦌}
    (h : (closedCells.toCell 3 (n := 1) (PBordStrBdryGamma F E N 4) K).app (op ⦋0⦌) c =
      (closedCells.toCell 3 (n := 1) (PBordStrBdryGamma F E N 4) K).app (op ⦋0⦌) c') :
    SSet.π₀.mk c = SSet.π₀.mk c' :=
  π₀_mk_eq_of_hasEmptyBoundary (n := 1) (k := 3) isComponentwiseMono_emptyBoundaryIncl
    (hasEmptyBoundary_toCell c) h

end Bordisms

/-- Objects in one path component are isomorphic. -/
theorem nonempty_iso_of_π₀_mk_eq {Z : NUpleSimplicialSpace.{u} 1} {x y : Z.Obj}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) : Nonempty ((hoCat.mk x : hoCat Z) ≅ hoCat.mk y) := by
  induction (SSet.π₀.mk_eq_mk_iff _ _).1 h with
  | rel x y e => exact e.elim hoCat.nonempty_iso_of_edge
  | refl x => exact ⟨Iso.refl _⟩
  | symm x y _ ih => exact (ih h.symm).map Iso.symm
  | trans x y z h₁ h₂ ih₁ ih₂ =>
    obtain ⟨e₁⟩ := ih₁ ((SSet.π₀.mk_eq_mk_iff _ _).2 h₁)
    obtain ⟨e₂⟩ := ih₂ ((SSet.π₀.mk_eq_mk_iff _ _).2 h₂)
    exact ⟨e₁ ≪≫ e₂⟩

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]

/-- **Path data do not matter**: objects of `filledBord E` with the same bordism are isomorphic. -/
theorem nonempty_iso_of_toCell_eq {C C' : ((filledBord E).obj (1 : ℕ)).Obj}
    (h : (closedCells.toCell 3 (n := 1) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
        (zeroIndex 1)).app (op ⦋0⦌) C =
      (closedCells.toCell 3 (n := 1) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
        (zeroIndex 1)).app (op ⦋0⦌) C') :
    Nonempty ((hoCat.mk C : hoCat ((filledBord E).obj (1 : ℕ))) ≅ hoCat.mk C') :=
  nonempty_iso_of_π₀_mk_eq (π₀_mk_eq_of_closedCells h)

end FurtherNotions
