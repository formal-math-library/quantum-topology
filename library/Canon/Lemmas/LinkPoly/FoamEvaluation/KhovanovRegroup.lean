/-
Three stacked foams of Khovanov.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovColourSum
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovStack
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackAssoc

/-!
# Stacking three of Khovanov's foams

Stacking three foams in either order gives the same triangles up to their names and a piecewise
affine change of the height.  The colour sum does not see these, so neither does the value.

## Main results

* `KhovanovFoam.IsRenamed.colourSum_eq`: the colour sum does not depend on the names of the
  triangles and the places of their vertices.
* `KhovanovFoam.Foam.value_stack_assoc`: three stacked foams have one value.
-/

namespace KhovanovFoam

open GlFoam GlFoam.Triangulation LinkPoly.FoamEvaluation

section Rename

variable {T T' : ℕ} {vertex : Fin T → Fin 3 → Space} {vertex' : Fin T' → Fin 3 → Space}
  {e : Fin T ≃ Fin T'} {φ : Space → Space}

/-- A side of a renamed triangle. -/
def renameSide (e : Fin T ≃ Fin T') : Fin T × Fin 3 ≃ Fin T' × Fin 3 :=
  e.prodCongr (Equiv.refl _)

variable (vertex) in
/-- The triangles of the three sides follow each other in this order when one turns around the
first side by the left-hand rule. -/
def SideOrder (s s' s'' : Fin T × Fin 3) : Prop :=
  LeftHandOrder (head vertex s - tail vertex s) (inward vertex s) (inward vertex s')
    (inward vertex s'')

variable (vertex vertex' e φ) in
/-- The triangles `vertex'` are the triangles `vertex` under other names, with their vertices moved
by an injective map that keeps the order of the triangles around singular edges. -/
structure IsRenamed : Prop where
  injective : Function.Injective φ
  vertex_eq : ∀ t k, vertex' (e t) k = φ (vertex t k)
  order_iff : ∀ s s' s'', IsBinding vertex s → edge vertex s' = edge vertex s →
    edge vertex s'' = edge vertex s →
    (SideOrder vertex' (renameSide e s) (renameSide e s') (renameSide e s'') ↔
      SideOrder vertex s s' s'')

namespace IsRenamed

variable (h : IsRenamed vertex vertex' e φ)
include h

theorem tail_side (s : Fin T × Fin 3) : tail vertex' (renameSide e s) = φ (tail vertex s) :=
  h.vertex_eq _ _

theorem head_side (s : Fin T × Fin 3) : head vertex' (renameSide e s) = φ (head vertex s) :=
  h.vertex_eq _ _

theorem edge_side (s : Fin T × Fin 3) :
    edge vertex' (renameSide e s) = (edge vertex s).map φ := by
  rw [edge, edge, h.tail_side, h.head_side, Sym2.map_mk]

theorem edge_side_inj {s s' : Fin T × Fin 3} :
    edge vertex' (renameSide e s') = edge vertex' (renameSide e s) ↔
      edge vertex s' = edge vertex s := by
  rw [h.edge_side, h.edge_side, (Sym2.map.injective h.injective).eq_iff]

theorem card_sidesAlong (s : Fin T × Fin 3) :
    (sidesAlong vertex' (renameSide e s)).card = (sidesAlong vertex s).card := by
  rw [← Finset.card_map (renameSide e).toEmbedding (s := sidesAlong vertex s)]
  refine congrArg Finset.card (Finset.ext fun s' => ?_)
  obtain ⟨s', rfl⟩ := (renameSide e).surjective s'
  simp [sidesAlong, h.edge_side_inj]

theorem isBinding_side {s : Fin T × Fin 3} :
    IsBinding vertex' (renameSide e s) ↔ IsBinding vertex s := by
  unfold IsBinding
  rw [h.card_sidesAlong]

theorem isRegular_side {s : Fin T × Fin 3} :
    Triangulation.IsRegular vertex' (renameSide e s) ↔ Triangulation.IsRegular vertex s := by
  unfold Triangulation.IsRegular
  rw [h.card_sidesAlong]

theorem isTurn_iff {s s' s'' : Fin T × Fin 3} (hs : IsBinding vertex s) :
    IsTurn vertex' (renameSide e s) (renameSide e s') (renameSide e s'') ↔
      IsTurn vertex s s' s'' := by
  unfold IsTurn
  rw [h.edge_side_inj, h.edge_side_inj]
  exact and_congr_right fun h₁ => and_congr_right fun h₂ => h.order_iff s s' s'' hs h₁ h₂

theorem isColouring_iff {c : Fin T → Fin 3} :
    IsColouring vertex' (c ∘ e.symm) ↔ IsColouring vertex c := by
  unfold IsColouring
  rw [← (renameSide e).forall_congr_right]
  refine forall_congr' fun s => ?_
  rw [← (renameSide e).forall_congr_right]
  simp only [h.edge_side_inj, h.isBinding_side, h.isRegular_side, ne_eq,
    (renameSide e).injective.eq_iff]
  simp [renameSide]

theorem eulerChar_map (A : Finset (Fin T)) :
    eulerChar vertex' (A.map e.toEmbedding) = eulerChar vertex A := by
  have image : ∀ {β γ : Type} [DecidableEq β] [DecidableEq γ] {f : Fin T × Fin 3 → β}
      {f' : Fin T' × Fin 3 → γ} {g : β → γ}, Function.Injective g →
      (∀ s, f' (renameSide e s) = g (f s)) →
      ((A.map e.toEmbedding ×ˢ (Finset.univ : Finset (Fin 3))).image f').card =
        ((A ×ˢ (Finset.univ : Finset (Fin 3))).image f).card := by
    intro β γ _ _ f f' g hg hf
    rw [← Finset.card_image_of_injective _ hg, Finset.image_image]
    refine congrArg Finset.card (Finset.ext fun x => ?_)
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true]
    rw [← (renameSide e).exists_congr_right]
    simp only [hf, Function.comp_apply]
    simp [renameSide]
  rw [eulerChar, eulerChar, image h.injective h.tail_side,
    image (Sym2.map.injective h.injective) h.edge_side, Finset.card_map]

omit h in
theorem pairSurface_eq (c : Fin T → Fin 3) (i j : Fin 3) :
    pairSurface (c ∘ e.symm) i j = (pairSurface c i j).map e.toEmbedding := by
  ext t
  simp [pairSurface]

/-- The singular curves keep their number of negative ones. -/
theorem card_isNegative (c : Fin T → Fin 3) :
    Nat.card {C : SingularCurve vertex' // IsNegative vertex' (c ∘ e.symm) C} =
      Nat.card {C : SingularCurve vertex // IsNegative vertex c C} := by
  let σ : {s // IsBinding vertex s} ≃ {s // IsBinding vertex' s} :=
    (renameSide e).subtypeEquiv fun s => h.isBinding_side.symm
  have hσ : ∀ s s', SingularMeet vertex s s' ↔ SingularMeet vertex' (σ s) (σ s') := by
    intro s s'
    unfold SingularMeet
    rw [show ((σ s).1) = renameSide e s.1 from rfl, show ((σ s').1) = renameSide e s'.1 from rfl,
      h.edge_side, h.edge_side]
    simp only [Sym2.mem_map]
    constructor
    · rintro ⟨v, hv, hv'⟩
      exact ⟨φ v, ⟨v, hv, rfl⟩, v, hv', rfl⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, v', hv', hvv⟩
      exact ⟨v, hv, h.injective hvv ▸ hv'⟩
  refine (Nat.card_congr ((Quot.congr σ hσ).subtypeEquiv fun C => ?_)).symm
  unfold IsNegative
  rw [← σ.exists_congr_right]
  refine exists_congr fun s => ?_
  rw [← (renameSide e).exists_congr_right]
  refine exists_congr fun s' => ?_
  rw [← (renameSide e).exists_congr_right]
  refine exists_congr fun s'' => and_congr ?_ (and_congr (h.isTurn_iff s.2).symm ?_)
  · exact ((Quot.congr σ hσ).apply_eq_iff_eq (x := Quot.mk _ s)).symm
  · simp [σ, renameSide]

/-- The colour sum does not depend on the names of the triangles and the places of their
vertices. -/
theorem colourSum_eq {dots : Fin T → ℕ} {dots' : Fin T' → ℕ} (hd : ∀ t, dots' (e t) = dots t) :
    colourSum vertex' dots' = colourSum vertex dots := by
  classical
  refine (Fintype.sum_equiv (e.arrowCongr (Equiv.refl (Fin 3))) _ _ fun c => ?_).symm
  rw [show e.arrowCongr (Equiv.refl (Fin 3)) c = c ∘ e.symm from rfl]
  simp only [h.isColouring_iff]
  refine if_congr Iff.rfl ?_ rfl
  rw [colourValue, colourValue, h.card_isNegative, pairSurface_eq, pairSurface_eq, pairSurface_eq,
    h.eulerChar_map, h.eulerChar_map, h.eulerChar_map, ← e.prod_comp]
  simp [hd]

end IsRenamed

end Rename

namespace Foam

section Order

variable {Γ₀ Γ₁ Γ₂ : Web} (U : Foam Γ₀ Γ₁) (V : Foam Γ₁ Γ₂)

theorem sideOrder_lowerSide {s s' s'' : Fin U.numTriangles × Fin 3} :
    SideOrder (U.stackVertex V) (U.lowerSide V s) (U.lowerSide V s') (U.lowerSide V s'') ↔
      SideOrder U.vertex s s' s'' := by
  simp only [SideOrder, LeftHandOrder, RightHandOrder, inward, tail_lowerSide, head_lowerSide,
    stackVertex_castAdd, det3_lowerHalf, div_pos_iff_of_pos_right (zero_lt_two' ℝ)]

theorem sideOrder_upperSide {s s' s'' : Fin V.numTriangles × Fin 3} :
    SideOrder (U.stackVertex V) (U.upperSide V s) (U.upperSide V s') (U.upperSide V s'') ↔
      SideOrder V.vertex s s' s'' := by
  simp only [SideOrder, LeftHandOrder, RightHandOrder, inward, tail_upperSide, head_upperSide,
    stackVertex_natAdd, det3_upperHalf, div_pos_iff_of_pos_right (zero_lt_two' ℝ)]

/-- Along a singular edge of the lower foam there are sides of this foam only. -/
theorem exists_lowerSide {s : Fin U.numTriangles × Fin 3}
    {s' : Fin (U.numTriangles + V.numTriangles) × Fin 3} (hs : IsBinding U.vertex s)
    (h : edge (U.stackVertex V) s' = edge (U.stackVertex V) (U.lowerSide V s)) :
    ∃ u, s' = U.lowerSide V u := by
  induction s' using U.stackSide_induction V with
  | lower u => exact ⟨u, rfl⟩
  | upper w =>
    obtain ⟨e, rfl, -⟩ := (U.edge_lowerSide_eq_upperSide V).1 h.symm
    exact absurd hs (U.not_isBinding_topSide e)

/-- Along a singular edge of the upper foam there are sides of this foam only. -/
theorem exists_upperSide {s : Fin V.numTriangles × Fin 3}
    {s' : Fin (U.numTriangles + V.numTriangles) × Fin 3} (hs : IsBinding V.vertex s)
    (h : edge (U.stackVertex V) s' = edge (U.stackVertex V) (U.upperSide V s)) :
    ∃ w, s' = U.upperSide V w := by
  induction s' using U.stackSide_induction V with
  | lower u =>
    obtain ⟨e, -, rfl⟩ := (U.edge_lowerSide_eq_upperSide V).1 h
    exact absurd hs (V.not_isBinding_bottomSide e)
  | upper w => exact ⟨w, rfl⟩

end Order

section Assoc

variable {Γ₀ Γ₁ Γ₂ Γ₃ : Web} (U : Foam Γ₀ Γ₁) (V : Foam Γ₁ Γ₂) (W : Foam Γ₂ Γ₃)

/-- The triangles of three stacked foams, named in either order. -/
noncomputable def assocTriangle : Fin ((U.stack V).numTriangles + W.numTriangles) ≃
    Fin (U.numTriangles + (V.stack W).numTriangles) :=
  finCongr (Nat.add_assoc _ _ _)

theorem rename_lowest (s : Fin U.numTriangles × Fin 3) :
    renameSide (assocTriangle U V W) ((U.stack V).lowerSide W (U.lowerSide V s)) =
      U.lowerSide (V.stack W) s :=
  rfl

theorem rename_middle (s : Fin V.numTriangles × Fin 3) :
    renameSide (assocTriangle U V W) ((U.stack V).lowerSide W (U.upperSide V s)) =
      U.upperSide (V.stack W) (V.lowerSide W s) :=
  rfl

theorem rename_highest (s : Fin W.numTriangles × Fin 3) :
    renameSide (assocTriangle U V W) ((U.stack V).upperSide W s) =
      U.upperSide (V.stack W) (V.upperSide W s) :=
  Prod.ext (Fin.ext (Nat.add_assoc _ _ _)) rfl

theorem tail_lowest (s : Fin U.numTriangles × Fin 3) :
    tail ((U.stack V).stackVertex W) ((U.stack V).lowerSide W (U.lowerSide V s)) =
      lowerHalf (lowerHalf (tail U.vertex s)) :=
  ((U.stack V).tail_lowerSide W _).trans (congrArg lowerHalf (U.tail_lowerSide V s))

theorem tail_middle (s : Fin V.numTriangles × Fin 3) :
    tail ((U.stack V).stackVertex W) ((U.stack V).lowerSide W (U.upperSide V s)) =
      lowerHalf (upperHalf (tail V.vertex s)) :=
  ((U.stack V).tail_lowerSide W _).trans (congrArg lowerHalf (U.tail_upperSide V s))

theorem sideOrder_lowest {s s' s'' : Fin U.numTriangles × Fin 3} :
    SideOrder ((U.stack V).stackVertex W) ((U.stack V).lowerSide W (U.lowerSide V s))
        ((U.stack V).lowerSide W (U.lowerSide V s')) ((U.stack V).lowerSide W (U.lowerSide V s'')) ↔
      SideOrder U.vertex s s' s'' :=
  ((U.stack V).sideOrder_lowerSide W).trans (U.sideOrder_lowerSide V)

theorem sideOrder_middle {s s' s'' : Fin V.numTriangles × Fin 3} :
    SideOrder ((U.stack V).stackVertex W) ((U.stack V).lowerSide W (U.upperSide V s))
        ((U.stack V).lowerSide W (U.upperSide V s')) ((U.stack V).lowerSide W (U.upperSide V s'')) ↔
      SideOrder V.vertex s s' s'' :=
  ((U.stack V).sideOrder_lowerSide W).trans (U.sideOrder_upperSide V)

/-- An assertion about the sides of three stacked foams holds once it holds for those of each. -/
theorem assocSide_induction {p : Fin ((U.stack V).numTriangles + W.numTriangles) × Fin 3 → Prop}
    (lowest : ∀ s, p ((U.stack V).lowerSide W (U.lowerSide V s)))
    (middle : ∀ s, p ((U.stack V).lowerSide W (U.upperSide V s)))
    (highest : ∀ s, p ((U.stack V).upperSide W s)) (s) : p s := by
  refine (U.stack V).stackSide_induction W (fun s => ?_) highest s
  exact U.stackSide_induction V (P := fun s => p ((U.stack V).lowerSide W s)) lowest middle s

theorem isRenamed_assoc : IsRenamed ((U.stack V).stackVertex W) (U.stackVertex (V.stack W))
    (assocTriangle U V W) regroup where
  injective := regroup_injective
  vertex_eq t k := by
    suffices h : ∀ s, tail (U.stackVertex (V.stack W)) (renameSide (assocTriangle U V W) s) =
      regroup (tail ((U.stack V).stackVertex W) s) from h (t, k)
    refine U.assocSide_induction V W (fun s => ?_) (fun s => ?_) fun s => ?_
    · rw [rename_lowest, tail_lowest, regroup_lower_lower (U.height_tail s).2]
      exact U.tail_lowerSide (V.stack W) s
    · rw [rename_middle, tail_middle, regroup_lower_upper (V.height_tail s).1 (V.height_tail s).2]
      exact (U.tail_upperSide (V.stack W) _).trans (congrArg upperHalf (V.tail_lowerSide W s))
    · rw [rename_highest, (U.stack V).tail_upperSide W, regroup_upper (W.height_tail s).1]
      exact (U.tail_upperSide (V.stack W) _).trans (congrArg upperHalf (V.tail_upperSide W s))
  order_iff s s' s'' := by
    induction s using U.assocSide_induction V W with
    | lowest s =>
      intro hs h₁ h₂
      have hs' := isBinding_lowerSide.1 hs
      obtain ⟨s', rfl⟩ := (U.stack V).exists_lowerSide W hs' h₁
      obtain ⟨s'', rfl⟩ := (U.stack V).exists_lowerSide W hs' h₂
      obtain ⟨s', rfl⟩ := U.exists_lowerSide V (isBinding_lowerSide.1 hs')
        (((U.stack V).edge_lowerSide_inj W).1 h₁)
      obtain ⟨s'', rfl⟩ := U.exists_lowerSide V (isBinding_lowerSide.1 hs')
        (((U.stack V).edge_lowerSide_inj W).1 h₂)
      rw [rename_lowest, rename_lowest, rename_lowest]
      exact (U.sideOrder_lowerSide (V.stack W)).trans (U.sideOrder_lowest V W).symm
    | middle s =>
      intro hs h₁ h₂
      have hs' := isBinding_lowerSide.1 hs
      obtain ⟨s', rfl⟩ := (U.stack V).exists_lowerSide W hs' h₁
      obtain ⟨s'', rfl⟩ := (U.stack V).exists_lowerSide W hs' h₂
      obtain ⟨s', rfl⟩ := U.exists_upperSide V (isBinding_upperSide.1 hs')
        (((U.stack V).edge_lowerSide_inj W).1 h₁)
      obtain ⟨s'', rfl⟩ := U.exists_upperSide V (isBinding_upperSide.1 hs')
        (((U.stack V).edge_lowerSide_inj W).1 h₂)
      rw [rename_middle, rename_middle, rename_middle]
      exact (U.sideOrder_upperSide (V.stack W)).trans
        ((V.sideOrder_lowerSide W).trans (U.sideOrder_middle V W).symm)
    | highest s =>
      intro hs h₁ h₂
      obtain ⟨s', rfl⟩ := (U.stack V).exists_upperSide W (isBinding_upperSide.1 hs) h₁
      obtain ⟨s'', rfl⟩ := (U.stack V).exists_upperSide W (isBinding_upperSide.1 hs) h₂
      rw [rename_highest, rename_highest, rename_highest]
      exact (U.sideOrder_upperSide (V.stack W)).trans
        ((V.sideOrder_upperSide W).trans ((U.stack V).sideOrder_upperSide W).symm)

end Assoc

theorem not_isBoundary (F : Foam Web.empty Web.empty) (s : Fin F.numTriangles × Fin 3) :
    ¬ IsBoundary F.vertex s := by
  rw [F.isBetween.isBoundary_iff]
  rintro (h | h)
  · exact (F.exists_eq_bottomSide h.1 h.2).choose.elim0
  · exact (F.exists_eq_topSide h.1 h.2).choose.elim0

/-- Three stacked foams have the same value in either order of stacking. -/
theorem value_stack_assoc {Γ Γ' : Web} (U : Foam Web.empty Γ) (V : Foam Γ Γ')
    (W : Foam Γ' Web.empty) : value ((U.stack V).stack W).vertex ((U.stack V).stack W).dots =
      value (U.stack (V.stack W)).vertex (U.stack (V.stack W)).dots := by
  obtain ⟨p, hp, hp'⟩ := exists_constantCoeff_eq_value ((U.stack V).stack W).isComplex
    ((U.stack V).stack W).not_isBoundary ((U.stack V).stack W).dots
  obtain ⟨q, hq, hq'⟩ := exists_constantCoeff_eq_value (U.stack (V.stack W)).isComplex
    (U.stack (V.stack W)).not_isBoundary (U.stack (V.stack W)).dots
  rw [← hp', ← hq']
  refine congrArg _ (IsFractionRing.injective _ (FractionRing (MvPolynomial (Fin 3) ℤ)) ?_)
  rw [hp, hq]
  exact ((U.isRenamed_assoc V W).colourSum_eq fun t =>
    (congrFun (Fin.append_assoc U.dots V.dots W.dots) t).symm).symm

end Foam

end KhovanovFoam
