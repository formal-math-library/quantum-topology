import Canon.Lemmas.HigherCat.EdgeImage
import Canon.Lemmas.FurtherNotions.FilledBordism.ClassUnique.FamilyClass
import Canon.Lemmas.FurtherNotions.FilledBordism.PathData

/-!
# Path data of 4-morphisms between filled surfaces do not matter

Whether two arrows between the same objects of `FurtherNotions.filledBord E` have the same class depends
only on their bordisms.  As for the objects, the paths from the faces to empty bordisms can be
shrunk.  Shrinking is a homotopy that is natural in the level.  So the two arrows move along paths
with the same paths of sources and of targets, and such paths do not change whether the classes
agree.

## Main results

* `FurtherNotions.PathData.homOfEdge_eq_of_toCell_eq`: whether two arrows of closed cells have the same
  class depends only on their cells.
* `FurtherNotions.homOfEdge_eq_of_toCell_eq`: **the same for the bordisms with coloured boundary.**
-/

universe u

open Bundle CategoryTheory Opposite Simplicial HigherBord HigherCat MonoidalCategory
  CartesianMonoidalCategory
open HigherCat.NUpleSimplicialSpace

noncomputable section

namespace FurtherNotions

namespace PathData

/-- A homotopy of maps of simplicial spaces moves two arrows with the same ends along paths with the
same paths of sources and of targets.  If the classes of their starts agree, so do those of their
ends. -/
theorem homOfEdge_eq_of_homotopy {X Y : NUpleSimplicialSpace.{u} 1} {f g : X ⟶ Y}
    (T : X ⋙ cylinder ⟶ Y) (h₀ : Functor.whiskerLeft X (cylinderEnd 0) ≫ T = f)
    (h₁ : Functor.whiskerLeft X (cylinderEnd 1) ≫ T = g) {c c' : (X.zeroSlice _⦋1⦌) _⦋0⦌}
    (hc : ∀ j : Fin 2, (X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) c =
      (X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) c')
    (H : ∀ {x y : Y.Obj} (hs ht hs' ht'),
      hoCat.homOfEdge (X := Y) (x := x) (y := y)
        ((f.app (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))).app (op ⦋0⦌) c) hs ht =
      hoCat.homOfEdge
        ((f.app (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))).app (op ⦋0⦌) c') hs' ht')
    {x y : Y.Obj} (hs ht hs' ht') :
    hoCat.homOfEdge (X := Y) (x := x) (y := y)
        ((g.app (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))).app (op ⦋0⦌) c) hs ht =
      hoCat.homOfEdge
        ((g.app (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))).app (op ⦋0⦌) c') hs' ht' := by
  let γ (b : (X.zeroSlice _⦋1⦌) _⦋0⦌) : Δ[1] ⟶ Y.zeroSlice _⦋1⦌ :=
    lift (SSet.const b) (𝟙 Δ[1]) ≫ T.app (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))
  have h (i : Fin 2) (b : (X.zeroSlice _⦋1⦌) _⦋0⦌) : intervalVertex i ≫ γ b = SSet.const
      (((Functor.whiskerLeft X (cylinderEnd i) ≫ T).app
        (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))).app (op ⦋0⦌) b) := by
    have e : intervalVertex i ≫ lift (SSet.const b) (𝟙 Δ[1]) =
        SSet.const b ≫ cylinderIncl i (X.zeroSlice _⦋1⦌) := by
      rw [cylinderIncl, comp_lift, comp_lift, SSet.comp_const, SSet.comp_const, Category.comp_id,
        Category.comp_id]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans
      ((Category.assoc _ _ _).trans (SSet.const_comp _ _)))
  subst h₀ h₁
  refine homOfEdge_eq_of_paths (h 0 c) (h 1 c) (h 0 c') (h 1 c') (fun j => ?_) H hs ht hs' ht'
  have e (b : (X.zeroSlice _⦋1⦌) _⦋0⦌) :
      γ b ≫ Y.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op =
        lift (SSet.const ((X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) b))
          (𝟙 Δ[1]) ≫ T.app (op ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))) := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (T.naturality _).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)))
    exact (lift_whiskerRight (SSet.const b) (𝟙 Δ[1]) (X.zeroSlice.map _)).trans
      (congrArg (lift · (𝟙 Δ[1])) (SSet.const_comp _ _))
  rw [e, e, hc]

/-- **Arrows over the same cells.**  Let `u : U ⟶ X` be an isomorphism on the levels with an entry
`⦋0⦌` in one of the first `k` directions.  Let `c` and `c'` be two arrows of closed cells of dimension
`k` with the same ends, and let `d` and `d'` be two others over the same two cells of `X`.  If `d` and
`d'` have the same class, so have `c` and `c'`. -/
theorem homOfEdge_eq_of_toCell_eq : ∀ (k : ℕ) {U X : NUpleSimplicialSpace.{0} (1 + k)}
    (u : U ⟶ X) (_ : ∀ (L : Fin (1 + k) → SimplexCategory) (i : Fin (1 + k)), (i : ℕ) < k →
      L i = ⦋0⦌ → IsIso (u.app (op L))) {x y z w : (relLooping k (n := 1) u).Obj}
    {c c' d d' : ((relLooping k (n := 1) u).zeroSlice _⦋1⦌) _⦋0⦌} (hs ht hs' ht' ks kt ks' kt'),
    (relLooping.toCell k u ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app (op ⦋0⦌) c =
      (relLooping.toCell k u ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app (op ⦋0⦌) d →
    (relLooping.toCell k u ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app (op ⦋0⦌) c' =
      (relLooping.toCell k u ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app (op ⦋0⦌) d' →
    hoCat.homOfEdge (x := z) (y := w) d ks kt = hoCat.homOfEdge d' ks' kt' →
      hoCat.homOfEdge (x := x) (y := y) c hs ht = hoCat.homOfEdge c' hs' ht' := by
  intro k
  induction k with
  | zero =>
    intro U X u _ x y z w c c' d d' hs ht hs' ht' ks kt ks' kt' h h' H
    obtain rfl : c = d := h
    obtain rfl : c' = d' := h'
    obtain rfl := bijective_objZero.1 (hs.symm.trans ks)
    obtain rfl := bijective_objZero.1 (ht.symm.trans kt)
    exact H
  | succ k ih =>
    intro U X u hu x y z w c c' d d' hs ht hs' ht' ks kt ks' kt' h h' H
    obtain ⟨P, S, T, h₀, h₁, hP⟩ := exists_shrink k (n := 1) u fun L => hu L 0 (Nat.succ_pos k)
    refine homOfEdge_eq_of_homotopy T h₀ h₁ (Fin.forall_fin_two.2
      ⟨hs.trans hs'.symm, ht.trans ht'.symm⟩) ?_ hs ht hs' ht'
    obtain ⟨a, b, -⟩ := hoCat.exists_map_homOfEdge_eq P c hs ht
    obtain ⟨a', b', -⟩ := hoCat.exists_map_homOfEdge_eq P c' hs' ht'
    obtain ⟨p, q, ε⟩ := hoCat.exists_map_homOfEdge_eq P d ks kt
    obtain ⟨p', q', ε'⟩ := hoCat.exists_map_homOfEdge_eq P d' ks' kt'
    obtain ⟨r, s, e⟩ := hoCat.exists_map_homOfEdge_eq S _ a b
    obtain ⟨r', s', e'⟩ := hoCat.exists_map_homOfEdge_eq S _ a' b'
    have hP' (c) := congrArg (fun t => t.app (op ⦋0⦌) c)
      (hP ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))
    have i := ih _ (fun L i hi hL => hu _ i.succ (Nat.succ_lt_succ hi) hL) a b a' b' p q p' q'
      ((hP' c).trans (h.trans (hP' d).symm)) ((hP' c').trans (h'.trans (hP' d').symm))
      (ε.symm.trans ((congrArg _ H).trans ε'))
    intro x' y' p q p' q'
    obtain rfl := bijective_objZero.1 (r.symm.trans p)
    obtain rfl := bijective_objZero.1 (s.symm.trans q)
    exact e.symm.trans ((congrArg _ i).trans e')

end PathData

/-- If all closed cells lie over cells with empty boundary, and these form a union of path
components, then the closed cells of the part with empty boundary are all closed cells. -/
theorem isIso_ofEmptyBoundary {n k : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)}
    (hm : ∀ M, IsComponentwiseMono (((emptyBoundaryIncl k A).app (1 : ℕ)).app M))
    (hA : ∀ (K : Fin n → SimplexCategory) (c : ((closedCells k A).obj (op K)) _⦋0⦌),
      HasEmptyBoundary k A (1 : ℕ) (op (loopIndex k K)) (op ⦋0⦌)
        ((closedCells.toCell k A K).app (op ⦋0⦌) c)) : IsIso (ofEmptyBoundary k A) := by
  have hi : emptyBoundaryUnit k A (1 : ℕ) ≫ (emptyBoundaryIncl k A).app (1 : ℕ) =
    𝟙 _ ≫ A.map (SegalGamma.unitHom (1 : ℕ)) := rfl
  have h (K : Fin n → SimplexCategory) : IsIso ((ofEmptyBoundary k A).app (op K)) := by
    have hK := (BraidedDualizability.FFT.isComponentwiseMono_relLoopingMap k _ hi hm K).1
    have (L : SimplexCategoryᵒᵖ) : IsIso (((ofEmptyBoundary k A).app (op K)).app L) := by
      rw [isIso_iff_bijective]
      refine ⟨hK.1 L, fun s => hK.2 L.unop s (SimplexCategory.const _ _ 0) ?_⟩
      obtain ⟨d, -, hd, -⟩ := exists_ofEmptyBoundary_eq hm (hA K (((closedCells k A).obj (op K)).map
        (SimplexCategory.const ⦋0⦌ L.unop 0).op s)) rfl
      exact ⟨d, hd⟩
    exact NatIso.isIso_of_isIso_app _
  have (K : (Fin n → SimplexCategory)ᵒᵖ) : IsIso ((ofEmptyBoundary k A).app K) := h K.unop
  exact NatIso.isIso_of_isIso_app _

/-- Let all closed cells lie over cells with empty boundary, and let these form a union of path
components.  Then whether two arrows with the same ends have the same class depends only on the cells
under them. -/
theorem homOfEdge_eq_of_hasEmptyBoundary {k : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + k)}
    (hm : ∀ M, IsComponentwiseMono (((emptyBoundaryIncl k A).app (1 : ℕ)).app M))
    (hA : ∀ (K : Fin 1 → SimplexCategory) (c : ((closedCells k A).obj (op K)) _⦋0⦌),
      HasEmptyBoundary k A (1 : ℕ) (op (loopIndex k K)) (op ⦋0⦌)
        ((closedCells.toCell k A K).app (op ⦋0⦌) c))
    {x y z w : (closedCells k (n := 1) A).Obj}
    {c c' d d' : ((closedCells k (n := 1) A).zeroSlice _⦋1⦌) _⦋0⦌} (hs ht hs' ht' ks kt ks' kt')
    (h : (closedCells.toCell k A ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app (op ⦋0⦌) c =
      (closedCells.toCell k A ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app (op ⦋0⦌) d)
    (h' : (closedCells.toCell k A ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app (op ⦋0⦌) c' =
      (closedCells.toCell k A ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app (op ⦋0⦌) d')
    (H : hoCat.homOfEdge (x := z) (y := w) d ks kt = hoCat.homOfEdge d' ks' kt') :
    hoCat.homOfEdge (x := x) (y := y) c hs ht = hoCat.homOfEdge c' hs' ht' := by
  have := isIso_ofEmptyBoundary hm hA
  let i := ofEmptyBoundary (n := 1) k A
  let v (b : ((closedCells k (n := 1) A).zeroSlice _⦋1⦌) _⦋0⦌) :=
    ((inv i).app (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))).app (op ⦋0⦌) b
  have hi (b) : (i.app (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))).app (op ⦋0⦌) (v b) = b :=
    congrArg (fun t => (t.app (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))).app (op ⦋0⦌) b)
      (IsIso.inv_hom_id i)
  have hu : emptyBoundaryUnit k A (1 : ℕ) ≫ (emptyBoundaryIncl k A).app (1 : ℕ) =
    𝟙 _ ≫ A.map (SegalGamma.unitHom (1 : ℕ)) := rfl
  have hcell {b b'} (hb : (closedCells.toCell k A ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app
      (op ⦋0⦌) b = (closedCells.toCell k A ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app
        (op ⦋0⦌) b') :
      (relLooping.toCell k (emptyBoundaryUnit k A (1 : ℕ))
        ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app (op ⦋0⦌) (v b) =
      (relLooping.toCell k (emptyBoundaryUnit k A (1 : ℕ))
        ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app (op ⦋0⦌) (v b') := by
    have hI (b) := congrArg (fun t => t.app (op ⦋0⦌) b)
      (BraidedDualizability.FFT.relLoopingMap_app_comp_toCell k (𝟙 _) _ hu
        ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))
    refine Subtype.ext ((hI (v b)).symm.trans (Eq.trans ?_ (hI (v b'))))
    exact (congrArg _ (hi b)).trans (hb.trans (congrArg _ (hi b').symm))
  obtain ⟨a, b, -⟩ := hoCat.exists_map_homOfEdge_eq (inv i) c hs ht
  obtain ⟨a', b', -⟩ := hoCat.exists_map_homOfEdge_eq (inv i) c' hs' ht'
  obtain ⟨p, q, ε⟩ := hoCat.exists_map_homOfEdge_eq (inv i) d ks kt
  obtain ⟨p', q', ε'⟩ := hoCat.exists_map_homOfEdge_eq (inv i) d' ks' kt'
  have key := PathData.homOfEdge_eq_of_toCell_eq k _ isIso_emptyBoundaryUnit_app a b a' b' p q p' q'
    (hcell h) (hcell h') (ε.symm.trans ((congrArg _ H).trans ε'))
  obtain ⟨r, s, e⟩ := hoCat.exists_map_homOfEdge_eq i (v c) a b
  obtain ⟨r', s', e'⟩ := hoCat.exists_map_homOfEdge_eq i (v c') a' b'
  have last : ∀ {x' y' b b'} (p q p' q'), b = c → b' = c' →
      hoCat.homOfEdge (X := closedCells k (n := 1) A) (x := x') (y := y') b p q =
        hoCat.homOfEdge b' p' q' → hoCat.homOfEdge c hs ht = hoCat.homOfEdge c' hs' ht' := by
    rintro x' y' b b' p q p' q' rfl rfl h
    obtain rfl := bijective_objZero.1 (p.symm.trans hs)
    obtain rfl := bijective_objZero.1 (q.symm.trans ht)
    exact h
  exact last r s r' s' (hi c) (hi c') (e.symm.trans ((congrArg _ key).trans e'))

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ}

/-- **Path data do not matter.**  Let `c` and `c'` be two arrows with the same ends, and let `d` and
`d'` be two others over the same two bordisms.  If `d` and `d'` have the same class, so have `c` and
`c'`. -/
theorem homOfEdge_eq_of_toCell_eq
    {x y z w : (closedCells 3 (n := 1) (PBordStrBdryGamma F E n 4)).Obj}
    {c c' d d' : ((closedCells 3 (n := 1) (PBordStrBdryGamma F E n 4)).zeroSlice _⦋1⦌) _⦋0⦌}
    (hs ht hs' ht' ks kt ks' kt')
    (h : (closedCells.toCell 3 (n := 1) (PBordStrBdryGamma F E n 4)
        ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app (op ⦋0⦌) c =
      (closedCells.toCell 3 (n := 1) (PBordStrBdryGamma F E n 4)
        ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app (op ⦋0⦌) d)
    (h' : (closedCells.toCell 3 (n := 1) (PBordStrBdryGamma F E n 4)
        ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app (op ⦋0⦌) c' =
      (closedCells.toCell 3 (n := 1) (PBordStrBdryGamma F E n 4)
        ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app (op ⦋0⦌) d')
    (H : hoCat.homOfEdge (x := z) (y := w) d ks kt = hoCat.homOfEdge d' ks' kt') :
    hoCat.homOfEdge (x := x) (y := y) c hs ht = hoCat.homOfEdge c' hs' ht' :=
  homOfEdge_eq_of_hasEmptyBoundary (k := 3) isComponentwiseMono_emptyBoundaryIncl
    (fun _ => hasEmptyBoundary_toCell) hs ht hs' ht' ks kt ks' kt' h h' H

end FurtherNotions
