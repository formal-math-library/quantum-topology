import Canon.CobordismLurie.HomotopyBicategory.Proofs.CellsHypotheses
import Canon.CobordismLurie.HomotopyBicategory.Proofs.MarkedAdjoints
import Canon.Lemmas.Links3.Proofs.HigherCat.StrictCells
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AdjointComposite.OneMorphisms
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AdjointInvariance

/-!
# Adjoint morphisms with exact faces

`Canon.MultiSimplicialSpace.IsAdjointPair f g` asks for a unit, a counit and two triangle
identities all of whose simplices have the required faces exactly. The official notion
`HigherCat.AdmitsAdjoints.IsAdjointPair` presents an adjunction by a 4-simplex and arrows of
homotopy categories. In an injectively fibrant complete n-fold Segal space a morphism has a right
adjoint in the first sense exactly when it has one in the second, and likewise for left adjoints.

## Main results

* `Published3.Links.StrictAdjoint.isAdjointPair_of_adjunction`: an adjunction in the homotopy
  bicategory of the pinned space gives an adjoint pair with exact faces.
* `Published3.Links.StrictAdjoint.exists_isAdjointPair`: so does a 4-simplex presenting an
  adjunction, up to paths.
* `Published3.Links.StrictAdjoint.exists_isAdjointPair_right_iff`, `exists_isAdjointPair_left_iff`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLurie
open CobordismLow.DimensionTwo.DualPart hiding cellVertex
open Canon.MultiSimplicialSpace
open Canon (MultiSimplex MultiSimplicialSpace)

namespace Published3.Links.StrictAdjoint

open StrictCells

section Arrows

variable {Z : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z} {p q r : HoPoint hZ}

/-- A morphism whose arrow is an identity does nothing before another. -/
theorem arrow_comp_of_left {f : p ⟶ q} (g : q ⟶ r)
    (h : HoPoint.arrow f = HoArrow.id p.point) : HoPoint.arrow (f ≫ g) = HoPoint.arrow g := by
  obtain ⟨p⟩ := p
  obtain ⟨q⟩ := q
  obtain rfl : q = p := congrArg HoArrow.tgt h
  rw [HoPoint.arrow_injective (h.trans (HoPoint.arrow_id _).symm), Category.id_comp]

/-- The inverse of a morphism whose arrow is an identity has an identity as arrow. -/
theorem arrow_inv_of_id {f : p ⟶ q} [IsIso f] (h : HoPoint.arrow f = HoArrow.id p.point) :
    HoPoint.arrow (inv f) = HoArrow.id q.point := by
  have e : q.point = p.point := congrArg HoArrow.tgt h
  rw [← arrow_comp_of_left (inv f) h, IsIso.hom_inv_id, HoPoint.arrow_id, e]

end Arrows

section Pinned

variable {W : SimplicialObject (SimplicialObject SSet.{u})} (hW : IsPinned W)

/-- An arrow over two triangles exhibits the horizontal composite of its short sides. -/
theorem arrow_hcomp {N : ℕ} {ω : levelPoint W N} {i j k i' j' k' : Fin (N + 1)} {hij : i ≤ j}
    {hjk : j ≤ k} {hij' : i' ≤ j'} {hjk' : j' ≤ k'}
    {α : hW.Cell (edgeOf W ω i j) (edgeOf W ω i' j')}
    {β : hW.Cell (edgeOf W ω j k) (edgeOf W ω j' k')} {T : HoArrow (W _⦋2⦌)}
    (hs : T.src = triangleOf W ω i j k) (ht : T.tgt = triangleOf W ω i' j' k')
    (h₂ : T.map (W.δ 2) = HoPoint.arrow α) (h₀ : T.map (W.δ 0) = HoPoint.arrow β) :
    HoPoint.arrow (hW.hcomp hij hjk hij' hjk' α β) = T.map (W.δ 1) := by
  obtain ⟨w, rfl⟩ := HoPoint.exists_arrow_eq (hZ := hW.segal 2) T (p := ⟨triangleOf W ω i j k⟩)
    (q := ⟨triangleOf W ω i' j' k'⟩) hs ht
  rw [hW.hcomp_eq_face w (HoPoint.arrow_injective ((hW.arrow_face _ _ _ _).trans h₂))
    (HoPoint.arrow_injective ((hW.arrow_face _ _ _ _).trans h₀))]
  exact hW.arrow_face _ _ _ _

variable {ω : levelPoint W 4} {p : hW.Cell (edgeOf W ω 1 2) (edgeOf W ω 3 4)}
  {q : hW.Cell (edgeOf W ω 0 1) (edgeOf W ω 2 3)} [IsIso p] [IsIso q]
  {η : hW.Cell (edgeOf W ω 1 1) (edgeOf W ω 1 3)} {ε : hW.Cell (edgeOf W ω 0 2) (edgeOf W ω 2 2)}
  {T T' : HoArrow (W _⦋2⦌)}

/-- The first triangle identity of a 4-simplex whose two copies of the sides are the same. -/
theorem isComposite_left (h : hW.IsTriangleData p q η ε)
    (hp : HoPoint.arrow p = HoArrow.id (edgeOf W ω 1 2))
    (hq : HoPoint.arrow q = HoArrow.id (edgeOf W ω 0 1))
    (ht : triangleOf W ω 2 3 4 = triangleOf W ω 0 1 2)
    (hs : T.src = triangleOf W ω 3 3 4 ∧ T.tgt = triangleOf W ω 1 3 4)
    (h₂ : T.map (W.δ 2) = HoPoint.arrow η) (h₀ : T.map (W.δ 0) = HoArrow.id (edgeOf W ω 3 4))
    (hs' : T'.src = triangleOf W ω 1 2 4 ∧ T'.tgt = triangleOf W ω 1 2 2)
    (h₂' : T'.map (W.δ 2) = HoArrow.id (edgeOf W ω 1 2))
    (h₀' : T'.map (W.δ 0) = HoPoint.arrow ε) :
    HoArrow.IsComposite (T.map (W.δ 1)) (T'.map (W.δ 1)) (HoArrow.id (edgeOf W ω 1 2)) := by
  have c : HoPoint.arrow (hW.hcomp (ω := ω) (i := 2) (j := 3) (k := 4) (i' := 0) (j' := 1)
      (k' := 2) (by decide) (by decide) (by decide) (by decide) (inv q) (inv p)) =
      HoArrow.id (edgeOf W ω 2 4) := by
    refine (arrow_hcomp hW (T := HoArrow.id (triangleOf W ω 2 3 4)) rfl ht ?_ ?_).trans ?_
    all_goals rw [HoArrow.map_id_arrow]
    · rw [arrow_inv_of_id hq]
      exact congrArg HoArrow.id (IsPinned.levelMap_δ_two ω 2 3 4)
    · rw [arrow_inv_of_id hp]
      exact congrArg HoArrow.id (IsPinned.levelMap_δ_zero ω (by decide) (by decide))
    · exact congrArg HoArrow.id (IsPinned.levelMap_δ_one ω (by decide) (by decide))
  have s : HoPoint.arrow (hW.sourceCell (i := 3) (j := 4) (i' := 1) (j' := 2) (by decide)
      (by decide) (inv p)) = HoArrow.id (edgeOf W ω 3 3) := by
    rw [IsPinned.sourceCell, hW.arrow_degenerateCell, hW.arrow_face, arrow_inv_of_id hp,
      HoArrow.map_id_arrow, HoArrow.map_id_arrow]
    refine congrArg HoArrow.id (Eq.trans (congrArg (levelMap (SimplexCategory.σ (0 : Fin 1)))
      (IsPinned.levelMap_edge_vertex ω (by decide)).1) (IsPinned.levelMap_levelMap ?_ ω))
    ext t
    fin_cases t <;> rfl
  have t₁ : HoPoint.arrow (hW.hcomp (ω := ω) (i := 3) (j := 3) (k := 4) (i' := 1) (j' := 3)
      (k' := 4) (by decide) (by decide) (by decide) (by decide)
      (hW.sourceCell (by decide) (by decide) (inv p) ≫ η) (𝟙 _)) = T.map (W.δ 1) :=
    arrow_hcomp hW hs.1 hs.2 (h₂.trans (arrow_comp_of_left _ s).symm) h₀
  have t₂ : HoPoint.arrow (hW.hcomp (ω := ω) (i := 1) (j := 2) (k := 4) (i' := 1) (j' := 2)
      (k' := 2) (by decide) (by decide) (by decide) (by decide) (𝟙 _) (hW.copyCounit p q ε)) =
        T'.map (W.δ 1) :=
    arrow_hcomp hW hs'.1 hs'.2 h₂' (h₀'.trans (arrow_comp_of_left _ c).symm)
  have e : HoPoint.arrow (hW.leftZigzag p q η ε) = HoArrow.id (edgeOf W ω 1 2) := by
    rw [← arrow_comp_of_left _ hp, h.left, HoPoint.arrow_id]
  rw [← t₁, ← t₂, ← e]
  exact HoPoint.isComposite_arrow _ _

/-- The second triangle identity of a 4-simplex whose two copies of the sides are the same. -/
theorem isComposite_right (h : hW.IsTriangleData p q η ε)
    (hq : HoPoint.arrow q = HoArrow.id (edgeOf W ω 0 1))
    (hs : T.src = triangleOf W ω 0 1 1 ∧ T.tgt = triangleOf W ω 0 1 3)
    (h₂ : T.map (W.δ 2) = HoArrow.id (edgeOf W ω 0 1)) (h₀ : T.map (W.δ 0) = HoPoint.arrow η)
    (hs' : T'.src = triangleOf W ω 0 2 3 ∧ T'.tgt = triangleOf W ω 2 2 3)
    (h₂' : T'.map (W.δ 2) = HoPoint.arrow ε)
    (h₀' : T'.map (W.δ 0) = HoArrow.id (edgeOf W ω 2 3)) :
    HoArrow.IsComposite (T.map (W.δ 1)) (T'.map (W.δ 1)) (HoArrow.id (edgeOf W ω 0 1)) := by
  rw [← hq, ← h.right, ← arrow_hcomp hW (α := 𝟙 _) (β := η) (hij := by decide) (hjk := le_rfl)
    (hij' := by decide) (hjk' := by decide) hs.1 hs.2 h₂ h₀,
    ← arrow_hcomp hW (α := ε) (β := 𝟙 _) (hij := by decide) (hjk := by decide) (hij' := le_rfl)
    (hjk' := by decide) hs'.1 hs'.2 h₂' h₀']
  exact HoPoint.isComposite_arrow _ _

end Pinned

variable {n : ℕ} {X : MultiSimplicialSpace.{0} (n + 2)} {x y : X.Object}

/-- The ends of a morphism are its objects. -/
theorem levelMap_cellVertex_hom (f : (Hom x y).Object) (i : Fin 2) :
    levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (cellVertex f.1) = mark (![x, y] i) :=
  (map_cellVertex _ f.1).trans ((congrArg cellVertex (simplexVertex_hom f i)).trans
    (objectSimplex_map (![x, y] i) _))

/-- The edges of a simplex pinned by constant paths. -/
theorem edgeOf_pinAt {N : ℕ} (Q : X.Simplices N) {i j : Fin (N + 1)} (hij : i ≤ j)
    {s : X.Simplices 1} (h : subsimplex (SimplexCategory.mkOfLe i j hij) Q = s) :
    edgeOf (pinned (firstTwo X)) (pinAt (cellVertex Q)) i j = pinAt (cellVertex s) := by
  subst h
  refine (levelMap_pinAt _ _).trans (congrArg pinAt ((map_cellVertex _ Q).trans
    (congrArg (fun θ => cellVertex (subsimplex θ Q)) ?_)))
  ext t
  fin_cases t
  exacts [rfl, congrArg Fin.val (sup_of_le_right hij)]

/-- The triangles of a simplex pinned by constant paths. -/
theorem triangleOf_pinAt {N : ℕ} (Q : X.Simplices N) {i j k : Fin (N + 1)} (hij : i ≤ j)
    (hjk : j ≤ k) {s : X.Simplices 2}
    (h : subsimplex (SimplexCategory.mkOfLeComp i j k hij hjk) Q = s) :
    triangleOf (pinned (firstTwo X)) (pinAt (cellVertex Q)) i j k = pinAt (cellVertex s) := by
  subst h
  refine (levelMap_pinAt _ _).trans (congrArg pinAt ((map_cellVertex _ Q).trans
    (congrArg (fun θ => cellVertex (subsimplex θ Q)) ?_)))
  have e : i ⊔ j ⊔ k = k := by rw [sup_of_le_right hij, sup_of_le_right hjk]
  ext t
  fin_cases t
  exacts [rfl, congrArg Fin.val (sup_of_le_right hij), congrArg Fin.val e]

variable (hX : Canon.IsInjectivelyFibrant X) (hN : X.IsNFoldSegalSpace)

include hX hN in
/-- A 4-simplex with three given consecutive triangles, the first and last of them equal. -/
theorem exists_fourSimplex {f : (Hom x y).Object} {g : (Hom y x).Object} {b : (Hom x x).Object}
    {a : (Hom y y).Object} {α β : X.Simplices 2} (hβ : IsComposite f g b β)
    (hα : IsComposite g f a α) : ∃ Q : X.Simplices 4,
      subsimplex (SimplexCategory.mkOfLeComp (0 : Fin 5) 1 2 (by decide) (by decide)) Q = α ∧
      subsimplex (SimplexCategory.mkOfLeComp (1 : Fin 5) 2 3 (by decide) (by decide)) Q = β ∧
      subsimplex (SimplexCategory.mkOfLeComp (2 : Fin 5) 3 4 (by decide) (by decide)) Q = α := by
  have hS := hN.isSegalSpace_direction_zero
  obtain ⟨Q₃, a₃, b₃⟩ := exists_glue hX hS 1 1 1 α β
    ((congrArg (subsimplex · α) (show frontOverlap 1 1 = SimplexCategory.δ (0 : Fin 3) by
      decide)).trans (hα.2.1.trans (hβ.1.symm.trans (congrArg (subsimplex · β)
        (show SimplexCategory.δ (2 : Fin 3) = backOverlap 1 1 by decide)))))
  obtain ⟨Q, a₄, b₄⟩ := exists_glue hX hS 2 1 1 Q₃ α
    ((subsimplex_of_part b₃ (η := SimplexCategory.δ (0 : Fin 3)) (by decide)).trans
      (hβ.2.1.trans (hα.1.symm.trans (congrArg (subsimplex · α)
        (show SimplexCategory.δ (2 : Fin 3) = backOverlap 1 1 by decide)))))
  refine ⟨Q, ?_, ?_, ?_⟩
  · exact (subsimplex_of_part a₄ (η := frontPart 1 1 1) (by decide)).trans a₃
  · exact (subsimplex_of_part a₄ (η := backPart 1 1 1) (by decide)).trans b₃
  · exact (congrArg (subsimplex · Q) (show _ = backPart 2 1 1 by decide)).trans b₄

/-- 2-morphisms whose cells compose to an identity compose to the identity. -/
theorem componentComp_eq_identity (hrows : ∀ a, IsSegalSpace ((firstTwo X).obj a))
    (hZ : IsSegalSpace ((pinned (firstTwo X)) _⦋1⦌)) {f k : (Hom x y).Object}
    (p : (Hom f k).Object) (q : (Hom k f).Object)
    (h : HoArrow.IsComposite (cellArrow p) (cellArrow q) (HoArrow.id (pinAt (cellVertex f.1)))) :
    componentComp (isInjectivelyFibrant_hom x y hX) (fun l ↦ (hN.hom hX x y).isSegal 0 l)
      (SSet.π₀.mk p) (SSet.π₀.mk q) = SSet.π₀.mk (identity f) := by
  obtain ⟨c, P, hP⟩ := exists_isComposite_of_isSegalSpace (isInjectivelyFibrant_hom x y hX)
    (fun l ↦ (hN.hom hX x y).isSegal 0 l) p q
  rw [componentComp_eq _ _ hP]
  exact π₀_mk_eq_of_cellArrow_eq hX hrows
    (((isComposite_cellArrow hP).unique hZ h).trans (cellArrow_identity f).symm)

variable {hrows : ∀ a, IsSegalSpace ((firstTwo X).obj a)}
  {hcols : ∀ b, IsSegalSpace (firstTwo X ⋙ (evaluation _ _).obj b)}

variable (hrows hcols) in
/-- A morphism as a 1-morphism of the homotopy bicategory of the pinned space. -/
noncomputable def strictArr (f : (Hom x y).Object) :
    valueObj hrows hcols (mark x) ⟶ valueObj hrows hcols (mark y) :=
  valueArr hrows hcols (cellVertex f.1)
    ((congrArg (levelMap · _) SimplexCategory.δ_one_eq_const).trans (levelMap_cellVertex_hom f 0))
    ((congrArg (levelMap · _) SimplexCategory.δ_zero_eq_const).trans (levelMap_cellVertex_hom f 1))

include hX hN in
/-- An adjunction between the 1-morphisms of two morphisms makes them an adjoint pair. -/
theorem isAdjointPair_of_adjunction {f : (Hom x y).Object} {g : (Hom y x).Object}
    (adj : Bicategory.Adjunction (strictArr hrows hcols f) (strictArr hrows hcols g)) :
    IsAdjointPair f g := by
  have hS := hN.isSegalSpace_direction_zero
  obtain ⟨b, β, hβ⟩ := exists_isComposite_of_isSegalSpace hX hS f g
  obtain ⟨a, α, hα⟩ := exists_isComposite_of_isSegalSpace hX hS g f
  obtain ⟨Q, q₀, q₁, q₂⟩ := exists_fourSimplex hX hN hβ hα
  have hW := (isMarked_pinned hrows hcols).isPinned
  let W := pinned (firstTwo X)
  let ω : levelPoint W 4 := pinAt (cellVertex Q)
  -- the edges
  have E01 := (subsimplex_of_part q₀ (η := SimplexCategory.δ (2 : Fin 3)) rfl).trans hα.1
  have E12 := (subsimplex_of_part q₁ (η := SimplexCategory.δ (2 : Fin 3)) rfl).trans hβ.1
  have E23 := (subsimplex_of_part q₂ (η := SimplexCategory.δ (2 : Fin 3)) rfl).trans hα.1
  have E34 := (subsimplex_of_part q₂ (η := SimplexCategory.δ (0 : Fin 3)) rfl).trans hα.2.1
  have E02 := (subsimplex_of_part q₀ (η := SimplexCategory.δ (1 : Fin 3)) rfl).trans hα.2.2
  have E13 := (subsimplex_of_part q₁ (η := SimplexCategory.δ (1 : Fin 3)) rfl).trans hβ.2.2
  have E24 := (subsimplex_of_part q₂ (η := SimplexCategory.δ (1 : Fin 3)) rfl).trans hα.2.2
  have E : ∀ {z : X.Object} {i : Fin 5},
      simplexVertex i Q = objectSimplex z (MultiSimplex.zero (n + 1)) →
        subsimplex (SimplexCategory.mkOfLe i i le_rfl) Q = (identity z).1 := by
    intro z i hz
    refine (congrArg (subsimplex · Q) (show _ = SimplexCategory.σ (0 : Fin 1) ≫
      SimplexCategory.const ⦋0⦌ ⦋4⦌ i by ext t; fin_cases t <;> rfl)).trans ?_
    exact (subsimplex_subsimplex _ _ Q).symm.trans
      ((congrArg (subsimplex (SimplexCategory.σ (0 : Fin 1))) hz).trans (map_degenerate_self z _))
  have e₀₁ : edgeOf W ω 0 1 = pinAt (cellVertex g.1) :=
    edgeOf_pinAt Q (by decide) (edge_congr E01)
  have e₁₂ : edgeOf W ω 1 2 = pinAt (cellVertex f.1) :=
    edgeOf_pinAt Q (by decide) (edge_congr E12)
  have e₂₃ : edgeOf W ω 2 3 = pinAt (cellVertex g.1) :=
    edgeOf_pinAt Q (by decide) (edge_congr E23)
  have e₃₄ : edgeOf W ω 3 4 = pinAt (cellVertex f.1) :=
    edgeOf_pinAt Q (by decide) (edge_congr E34)
  -- the adjunction on the simplex
  let B₀ : (⟨edgeOf W ω 0 1⟩ : HoPoint (hW.segal 1)) ≅
    MarkedArr.point (strictArr hrows hcols g) := eqToIso (congrArg HoPoint.mk e₀₁)
  let A₁ : (⟨edgeOf W ω 1 2⟩ : HoPoint (hW.segal 1)) ≅
    MarkedArr.point (strictArr hrows hcols f) := eqToIso (congrArg HoPoint.mk e₁₂)
  let B₂ : (⟨edgeOf W ω 2 3⟩ : HoPoint (hW.segal 1)) ≅
    MarkedArr.point (strictArr hrows hcols g) := eqToIso (congrArg HoPoint.mk e₂₃)
  let A₃ : (⟨edgeOf W ω 3 4⟩ : HoPoint (hW.segal 1)) ≅
    MarkedArr.point (strictArr hrows hcols f) := eqToIso (congrArg HoPoint.mk e₃₄)
  have data := (isTriangleData_on_iff B₀ A₁ B₂ A₃ adj.unit adj.counit).2
    ((triangles_iff adj.unit adj.counit).1 ⟨adj.left_triangle, adj.right_triangle⟩)
  have hp : HoPoint.arrow (A₁.hom ≫ A₃.inv) = HoArrow.id (edgeOf W ω 1 2) := by
    simp only [A₁, A₃, eqToIso.hom, eqToIso.inv, eqToHom_trans]
    exact HoPoint.arrow_eqToHom _
  have hq : HoPoint.arrow (B₀.hom ≫ B₂.inv) = HoArrow.id (edgeOf W ω 0 1) := by
    simp only [B₀, B₂, eqToIso.hom, eqToIso.inv, eqToHom_trans]
    exact HoPoint.arrow_eqToHom _
  -- the unit and the counit with exact faces
  obtain ⟨u, hu⟩ := exists_cellArrow_eq hX hrows (p := identity x) (q := b)
    (HoPoint.arrow (unitOn A₁ B₂ adj.unit))
    (edgeOf_pinAt Q le_rfl (E (simplexVertex_of_part q₁ 0 (hβ.simplexVertex_eq 0))))
    (edgeOf_pinAt Q (by decide) (edge_congr E13))
  obtain ⟨v, hv⟩ := exists_cellArrow_eq hX hrows (p := a) (q := identity y)
    (HoPoint.arrow (counitOn B₀ A₁ adj.counit)) (edgeOf_pinAt Q (by decide) (edge_congr E02))
    (edgeOf_pinAt Q le_rfl (E (simplexVertex_of_part q₁ 1 (hβ.simplexVertex_eq 1))))
  -- the triangles
  have hQ : ∀ i, simplexVertex i Q =
      objectSimplex (![y, x, y, x, y] i) (MultiSimplex.zero (n + 1)) := fun i ↦ by
    fin_cases i
    · exact simplexVertex_of_part q₀ 0 (hα.simplexVertex_eq 0)
    · exact simplexVertex_of_part q₀ 1 (hα.simplexVertex_eq 1)
    · exact simplexVertex_of_part q₀ 2 (hα.simplexVertex_eq 2)
    · exact simplexVertex_of_part q₁ 2 (hβ.simplexVertex_eq 2)
    · exact simplexVertex_of_part q₂ 2 (hα.simplexVertex_eq 2)
  obtain ⟨k, E14⟩ : ∃ k : (Hom x y).Object,
      subsimplex (SimplexCategory.mkOfLe (1 : Fin 5) 4 (by decide)) Q = k.1 :=
    ⟨polygonEdge hQ 1 4 (by decide), rfl⟩
  obtain ⟨l, E03⟩ : ∃ l : (Hom y x).Object,
      subsimplex (SimplexCategory.mkOfLe (0 : Fin 5) 3 (by decide)) Q = l.1 :=
    ⟨polygonEdge hQ 0 3 (by decide), rfl⟩
  let t₁₃₄ : Triangle b f k := ⟨_, isComposite_mkOfLeComp Q 1 3 4 (by decide) (by decide)
    (edge_congr E13) (edge_congr E34) E14⟩
  let t₁₂₄ : Triangle f a k := ⟨_, isComposite_mkOfLeComp Q 1 2 4 (by decide) (by decide)
    (edge_congr E12) (edge_congr E24) E14⟩
  let t₀₁₃ : Triangle g b l := ⟨_, isComposite_mkOfLeComp Q 0 1 3 (by decide) (by decide)
    (edge_congr E01) (edge_congr E13) E03⟩
  let t₀₂₃ : Triangle a g l := ⟨_, isComposite_mkOfLeComp Q 0 2 3 (by decide) (by decide)
    (edge_congr E02) (edge_congr E23) E03⟩
  refine isAdjointPair_of_isZigzag hX hN (β := ⟨β, hβ⟩) (α := ⟨α, hα⟩) (u := SSet.π₀.mk u)
    (v := SSet.π₀.mk v) ⟨k, t₁₃₄, t₁₂₄, ?_, ?_⟩ ⟨l, t₀₁₃, t₀₂₃, ?_, ?_⟩
  · obtain ⟨T, h₀, h₁, h₂, h₃⟩ := exists_tetrahedron Q 1 2 3 4 (by decide) (by decide) (by decide)
    exact ⟨T, h₀.trans q₂, h₁, h₂, h₃.trans q₁⟩
  · obtain ⟨p, hp'⟩ := exists_isHComp hX hS (leftTriangle f).2 t₁₃₄.2 u (identity f)
    obtain ⟨q, hq'⟩ := exists_isHComp hX hS t₁₂₄.2 (rightTriangle f).2 (identity f) v
    refine (congrArg₂ (componentComp _ _) (hcompClass_eq hX hN hp')
      (hcompClass_eq hX hN hq')).trans (componentComp_eq_identity hX hN hrows (hW.segal 1) p q ?_)
    obtain ⟨T, s₁, s₂, T₂, T₀, T₁⟩ := exists_arrow_of_isHComp hp'
    obtain ⟨T', s₁', s₂', T₂', T₀', T₁'⟩ := exists_arrow_of_isHComp hq'
    have d₁ : subsimplex (SimplexCategory.mkOfLeComp (3 : Fin 5) 3 4 le_rfl (by decide)) Q =
        (leftTriangle f).1 :=
      subsimplex_of_part (edge_congr E34 (i := 3) (j := 4) (hij := by decide))
        (η := SimplexCategory.σ 0) (by decide)
    have d₂ : subsimplex (SimplexCategory.mkOfLeComp (1 : Fin 5) 2 2 (by decide) le_rfl) Q =
        (rightTriangle f).1 :=
      subsimplex_of_part (edge_congr E12 (i := 1) (j := 2) (hij := by decide))
        (η := SimplexCategory.σ 1) (by decide)
    rw [← T₁, ← T₁', ← e₁₂]
    exact isComposite_left hW data hp hq
      ((triangleOf_pinAt Q _ _ q₂).trans (triangleOf_pinAt Q _ _ q₀).symm)
      ⟨s₁.trans (triangleOf_pinAt Q _ _ d₁).symm, s₂.trans (triangleOf_pinAt Q _ _ rfl).symm⟩
      (T₂.trans hu) (T₀.trans ((cellArrow_identity f).trans (congrArg HoArrow.id e₃₄.symm)))
      ⟨s₁'.trans (triangleOf_pinAt Q _ _ rfl).symm, s₂'.trans (triangleOf_pinAt Q _ _ d₂).symm⟩
      (T₂'.trans ((cellArrow_identity f).trans (congrArg HoArrow.id e₁₂.symm))) (T₀'.trans hv)
  · obtain ⟨T, h₀, h₁, h₂, h₃⟩ := exists_tetrahedron Q 0 1 2 3 (by decide) (by decide) (by decide)
    exact ⟨T, h₀.trans q₁, h₁, h₂, h₃.trans q₀⟩
  · obtain ⟨p, hp'⟩ := exists_isHComp hX hS (rightTriangle g).2 t₀₁₃.2 (identity g) u
    obtain ⟨q, hq'⟩ := exists_isHComp hX hS t₀₂₃.2 (leftTriangle g).2 v (identity g)
    refine (congrArg₂ (componentComp _ _) (hcompClass_eq hX hN hp')
      (hcompClass_eq hX hN hq')).trans (componentComp_eq_identity hX hN hrows (hW.segal 1) p q ?_)
    obtain ⟨T, s₁, s₂, T₂, T₀, T₁⟩ := exists_arrow_of_isHComp hp'
    obtain ⟨T', s₁', s₂', T₂', T₀', T₁'⟩ := exists_arrow_of_isHComp hq'
    have d₁ : subsimplex (SimplexCategory.mkOfLeComp (0 : Fin 5) 1 1 (by decide) le_rfl) Q =
        (rightTriangle g).1 :=
      subsimplex_of_part (edge_congr E01 (i := 0) (j := 1) (hij := by decide))
        (η := SimplexCategory.σ 1) (by decide)
    have d₂ : subsimplex (SimplexCategory.mkOfLeComp (2 : Fin 5) 2 3 le_rfl (by decide)) Q =
        (leftTriangle g).1 :=
      subsimplex_of_part (edge_congr E23 (i := 2) (j := 3) (hij := by decide))
        (η := SimplexCategory.σ 0) (by decide)
    rw [← T₁, ← T₁', ← e₀₁]
    exact isComposite_right hW data hq
      ⟨s₁.trans (triangleOf_pinAt Q _ _ d₁).symm, s₂.trans (triangleOf_pinAt Q _ _ rfl).symm⟩
      (T₂.trans ((cellArrow_identity g).trans (congrArg HoArrow.id e₀₁.symm))) (T₀.trans hu)
      ⟨s₁'.trans (triangleOf_pinAt Q _ _ rfl).symm, s₂'.trans (triangleOf_pinAt Q _ _ d₂).symm⟩
      (T₂'.trans hv) (T₀'.trans ((cellArrow_identity g).trans (congrArg HoArrow.id e₂₃.symm)))

include hX in
/-- Every 1-morphism between two objects in the pinned space is one of a morphism. -/
theorem exists_strictArr_iso (c : valueObj hrows hcols (mark x) ⟶ valueObj hrows hcols (mark y)) :
    ∃ f : (Hom x y).Object, Nonempty (strictArr hrows hcols f ≅ c) ∧
      SSet.π₀.mk (cellVertex f.1) = SSet.π₀.mk (mapPoint (pinnedι _) (MarkedArr.edge c)) := by
  have hm : pinnedMarks (firstTwo X) (MarkedArr.edge c) = fun i => mark (![x, y] i) := by
    funext i
    rw [pinnedMarks_apply]
    fin_cases i
    · exact (congrArg (fun θ => markOf _ (levelMap θ (MarkedArr.edge c)))
        SimplexCategory.δ_one_eq_const.symm).trans (MarkedArr.start_eq c)
    · exact (congrArg (fun θ => markOf _ (levelMap θ (MarkedArr.edge c)))
        SimplexCategory.δ_zero_eq_const.symm).trans (MarkedArr.end_eq c)
  obtain ⟨z, hz⟩ := mem_range_markFibreι (MarkedArr.edge c) hm
  obtain ⟨w, hw⟩ := (isWeakEquivalence_toMarkFibre hX x y (op ⦋0⦌)).bijective_mapπ₀.2
    (SSet.π₀.mk z)
  obtain ⟨w, rfl⟩ := w.mk_surjective
  obtain ⟨f, rfl⟩ := objectSimplex_surjective (Y := Hom x y) w
  have e : SSet.π₀.mk (pinAt (cellVertex f.1)) = SSet.π₀.mk (MarkedArr.edge c) := by
    rw [← pin_lineObject f, ← toMarkFibre_comp_ι (hasVertices_lineι x y), ← hz]
    refine (SSet.mapπ₀_mk ((markFibreι (firstTwo X) _).app (op ⦋0⦌)) _).symm.trans
      ((congrArg (SSet.mapπ₀ ((markFibreι (firstTwo X) _).app (op ⦋0⦌))) ?_).trans
        (SSet.mapπ₀_mk _ z))
    exact (SSet.mapπ₀_mk _ _).symm.trans hw
  obtain ⟨i⟩ := HoPoint.nonempty_iso_of_π₀_eq
    (p := MarkedArr.point (strictArr hrows hcols f)) (q := MarkedArr.point c) e
  refine ⟨f, ⟨isoOfCell i⟩, ?_⟩
  conv_lhs => rw [← mapPoint_pinnedι_pinAt (cellVertex f.1)]
  exact π₀_mk_app_eq (((pinnedι (firstTwo X)).app (op ⦋1⦌)).app (op ⦋0⦌)) e

include hN in
/-- The rows of the first two directions are Segal spaces. -/
theorem isSegalSpace_firstTwo_row (a : SimplexCategoryᵒᵖ) : IsSegalSpace ((firstTwo X).obj a) :=
  .of_iso ((firstTwoIso X).symm.app a)
    (HomotopyBicategory.isSegalSpace_cellsOne_row (isNFoldSegal_of_canon hN) a)

include hN in
/-- The columns of the first two directions are Segal spaces. -/
theorem isSegalSpace_firstTwo_column (b : SimplexCategoryᵒᵖ) :
    IsSegalSpace (firstTwo X ⋙ (evaluation _ _).obj b) :=
  .of_iso (Functor.isoWhiskerRight (firstTwoIso X).symm _)
    (HomotopyBicategory.isSegalSpace_cellsOne_column (isNFoldSegal_of_canon hN) b)

/-- Every edge is a morphism. -/
theorem exists_cellVertex_eq (e : levelPoint (firstTwo X) 1) :
    ∃ (x y : X.Object) (f : (Hom x y).Object), cellVertex f.1 = e := by
  obtain ⟨s, rfl⟩ : ∃ s : X.Simplices 1, cellVertex s = e :=
    objectSimplex_surjective (Y := X.slice.obj (op ⦋1⦌)) e
  obtain ⟨x, hx⟩ := objectSimplex_surjective (simplexVertex 0 s)
  obtain ⟨y, hy⟩ := objectSimplex_surjective (simplexVertex 1 s)
  obtain ⟨f, rfl⟩ := exists_hom_of_vertices s hx.symm hy.symm
  exact ⟨x, y, f, rfl⟩

include hX hN in
/-- A 4-simplex presenting an adjunction is, up to paths, one of an adjoint pair, when the rows are
complete. This applies to deloopings too, which are not complete in the first direction. -/
theorem exists_isAdjointPair_of_rows (hR : ∀ a, IsCompleteSegalSpace ((firstTwo X).obj a))
    {ω : levelPoint (firstTwo X) 4} (hω : AdmitsAdjoints.IsAdjunctionCell (firstTwo X) ω) :
    ∃ (x y : X.Object) (f : (Hom x y).Object) (g : (Hom y x).Object), IsAdjointPair f g ∧
      SSet.π₀.mk (cellVertex f.1) = SSet.π₀.mk (edgeOf (firstTwo X) ω 1 2) ∧
      SSet.π₀.mk (cellVertex g.1) = SSet.π₀.mk (edgeOf (firstTwo X) ω 2 3) := by
  have hrows := isSegalSpace_firstTwo_row hN
  have hcols := isSegalSpace_firstTwo_column hN
  obtain ⟨x, y, f, hf⟩ := exists_cellVertex_eq (edgeOf (firstTwo X) ω 1 2)
  obtain ⟨ω', α, β, _, _, η, ε, hω', hπ, hd⟩ :=
    CobordismGeneral.Algebras.exists_pinned_adjunction_left hrows hcols (hR _) hω
      (pinAt (cellVertex f.1)) (by rw [mapPoint_pinnedι_pinAt, hf])
  obtain ⟨c, hc', ⟨adj⟩⟩ := CobordismGeneral.Algebras.exists_adjunction_left
    (h := isMarked_pinned hrows hcols) (strictArr hrows hcols f) hω' hd
  obtain ⟨g, ⟨i⟩, hg⟩ := exists_strictArr_iso hX c
  exact ⟨x, y, f, g, isAdjointPair_of_adjunction hX hN (adj.ofIsoRight i.symm),
    congrArg SSet.π₀.mk hf, hg.trans (hc' ▸ hπ)⟩

variable (hC : X.IsCompleteNFoldSegalSpace)

include hC in
/-- The rows of the first two directions of a complete n-fold Segal space are complete. -/
theorem isCompleteSegalSpace_firstTwo_row (a : SimplexCategoryᵒᵖ) :
    IsCompleteSegalSpace ((firstTwo X).obj a) :=
  .of_iso ((firstTwoIso X).symm.app a)
    (HomotopyBicategory.isCompleteSegalSpace_cellsOne_row (isCompleteNFoldSegal_of_canon hC) a)

include hX hC in
/-- A 4-simplex presenting an adjunction is, up to paths, one of an adjoint pair. -/
theorem exists_isAdjointPair {ω : levelPoint (firstTwo X) 4}
    (hω : AdmitsAdjoints.IsAdjunctionCell (firstTwo X) ω) :
    ∃ (x y : X.Object) (f : (Hom x y).Object) (g : (Hom y x).Object), IsAdjointPair f g ∧
      SSet.π₀.mk (cellVertex f.1) = SSet.π₀.mk (edgeOf (firstTwo X) ω 1 2) ∧
      SSet.π₀.mk (cellVertex g.1) = SSet.π₀.mk (edgeOf (firstTwo X) ω 2 3) :=
  exists_isAdjointPair_of_rows hX hC.toIsNFoldSegalSpace (isCompleteSegalSpace_firstTwo_row hC) hω

include hX hC in
/-- A morphism has a right adjoint with exact faces exactly when its edge has one. -/
theorem exists_isAdjointPair_right_iff (f : (Hom x y).Object) : (∃ g, IsAdjointPair f g) ↔
    ∃ r, AdmitsAdjoints.IsAdjointPair (firstTwo X) (cellVertex f.1) r := by
  refine ⟨fun ⟨g, h⟩ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨ω, hω, hf, hg⟩ := HigherCat.Bridge.exists_isAdjunctionCell hX
      hC.toIsNFoldSegalSpace.isSegalSpace_direction_zero h
    exact ⟨cellVertex g.1, ω, hω, ⟨.id _, HoArrow.isIso_id _, rfl, hf.symm⟩,
      ⟨.id _, HoArrow.isIso_id _, rfl, hg.symm⟩⟩
  · have hrows := isSegalSpace_firstTwo_row hC.toIsNFoldSegalSpace
    have hcols := isSegalSpace_firstTwo_column hC.toIsNFoldSegalSpace
    rw [← mapPoint_pinnedι_pinAt (cellVertex f.1)] at h
    obtain ⟨c, ⟨adj⟩⟩ := (HomotopyBicategory.exists_isAdjointPair_right_iff (hrows := hrows)
      (hcols := hcols) (isCompleteSegalSpace_firstTwo_row hC _)
      (isCompleteSegalSpace_firstTwo_row hC _) (strictArr hrows hcols f)).1 h
    obtain ⟨g, ⟨i⟩, -⟩ := exists_strictArr_iso hX c
    exact ⟨g, isAdjointPair_of_adjunction hX hC.toIsNFoldSegalSpace (adj.ofIsoRight i.symm)⟩

include hX hC in
/-- A morphism has a left adjoint with exact faces exactly when its edge has one. -/
theorem exists_isAdjointPair_left_iff (g : (Hom x y).Object) : (∃ f, IsAdjointPair f g) ↔
    ∃ l, AdmitsAdjoints.IsAdjointPair (firstTwo X) l (cellVertex g.1) := by
  refine ⟨fun ⟨f, h⟩ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨ω, hω, hf, hg⟩ := HigherCat.Bridge.exists_isAdjunctionCell hX
      hC.toIsNFoldSegalSpace.isSegalSpace_direction_zero h
    exact ⟨cellVertex f.1, ω, hω, ⟨.id _, HoArrow.isIso_id _, rfl, hf.symm⟩,
      ⟨.id _, HoArrow.isIso_id _, rfl, hg.symm⟩⟩
  · have hrows := isSegalSpace_firstTwo_row hC.toIsNFoldSegalSpace
    have hcols := isSegalSpace_firstTwo_column hC.toIsNFoldSegalSpace
    rw [← mapPoint_pinnedι_pinAt (cellVertex g.1)] at h
    obtain ⟨c, ⟨adj⟩⟩ := (HomotopyBicategory.exists_isAdjointPair_left_iff (hrows := hrows)
      (hcols := hcols) (isCompleteSegalSpace_firstTwo_row hC _)
      (isCompleteSegalSpace_firstTwo_row hC _) (strictArr hrows hcols g)).1 h
    obtain ⟨f, ⟨i⟩, -⟩ := exists_strictArr_iso hX c
    exact ⟨f, isAdjointPair_of_adjunction hX hC.toIsNFoldSegalSpace (adj.ofIsoLeft i.symm)⟩

end Published3.Links.StrictAdjoint
