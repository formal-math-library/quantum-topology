import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Full
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.SegalSpace
import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.HigherCat.InvertibleComponent
import Canon.Lemmas.HigherCat.Proofs.HorizontalComposites.TwoFaces

/-!
# Gluing 2-morphisms at the object where they meet

An arrow of triangles of a bisimplicial Segal space glues its two short sides along a path of their
middle objects. With the ends of the short sides fixed, the gluing is a 2-automorphism of the
identity of the middle object, and in a complete space each of these automorphisms is a gluing.

## Main results

* `HigherCat.Bridge.exists_glued`: the automorphism of a gluing.
* `HigherCat.Bridge.exists_eq_map_σ`: an invertible 2-morphism between identities is degenerate.
* `HigherCat.Bridge.map_δ_zero_eq_map_δ_one`: inserting a degenerate 2-morphism changes no class.
-/

universe u

open CategoryTheory Simplicial Opposite CobordismLow.DualLink CobordismLow.DimensionTwo.DualPart

namespace HigherCat.Bridge

variable {Y : SimplicialObject (SimplicialObject SSet.{u})}

/-- Images along two operators compose. -/
theorem map_op_map_op_arrow {W : SimplicialObject (SimplicialObject SSet.{u})} {a c d : ℕ}
    {θ : ⦋c⦌ ⟶ ⦋a⦌} {φ : ⦋d⦌ ⟶ ⦋c⦌} {ψ : ⦋d⦌ ⟶ ⦋a⦌} (e : φ ≫ θ = ψ) (w : HoArrow (W _⦋a⦌)) :
    (w.map (W.map θ.op)).map (W.map φ.op) = w.map (W.map ψ.op) := by
  subst e
  rw [HoArrow.map_map, ← Functor.map_comp, ← op_comp]

/-- The identity operator fixes every arrow. -/
theorem map_op_id_arrow {W : SimplicialObject (SimplicialObject SSet.{u})} {a : ℕ}
    (w : HoArrow (W _⦋a⦌)) : w.map (W.map (𝟙 ⦋a⦌ : ⦋a⦌ ⟶ ⦋a⦌).op) = w := by
  rw [op_id, CategoryTheory.Functor.map_id]
  exact HoPoint.map_id_arrow_eq w

/-- The identity operator fixes every point. -/
theorem levelMap_id {W : SimplicialObject (SimplicialObject SSet.{u})} {a : ℕ}
    (x : levelPoint W a) : levelMap (𝟙 ⦋a⦌ : ⦋a⦌ ⟶ ⦋a⦌) x = x := by
  change ((W.map (𝟙 ⦋a⦌ : ⦋a⦌ ⟶ ⦋a⦌).op).app (op ⦋0⦌)).app (op ⦋0⦌) x = x
  rw [op_id, CategoryTheory.Functor.map_id]
  rfl

/-- The space of invertible arrows is included by path components. -/
theorem isComponentInclusion_invSpace {Z : SimplicialObject SSet.{u}}
    (hZ : ∀ m : ℕ, SSet.KanComplex (Z _⦋m⦌)) : IsComponentInclusion (invSpace Z).ι where
  injective _ := Subtype.val_injective
  mem_range := by
    rintro m s v ⟨⟨a, ha⟩, e⟩
    refine ⟨⟨s, fun w => ?_⟩, rfl⟩
    have h := ha 0
    rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id_apply] at h
    rw [SimplexCategory.eq_const_of_zero v] at e
    refine (isInvertible_congr_of_π₀_mk_eq hZ ?_).1 h
    exact (congrArg SSet.π₀.mk e).trans (π₀_mk_vertex_eq s _ _)

/-- An invertible 2-morphism between two identities of a complete space is degenerate. -/
theorem exists_eq_map_σ (hrow : IsCompleteSegalSpace (Y _⦋1⦌))
    (hcol : IsCompleteSegalSpace (Y ⋙ (evaluation _ _).obj (op ⦋0⦌))) (z : HoArrow (Y _⦋1⦌))
    (hz : z.IsIso) {x y : levelPoint Y 0}
    (hs : z.src = levelMap (SimplexCategory.σ (0 : Fin 1)) x)
    (ht : z.tgt = levelMap (SimplexCategory.σ (0 : Fin 1)) y) :
    ∃ e : HoArrow (Y _⦋0⦌), e.src = x ∧ e.tgt = y ∧ e.map (Y.σ 0) = z := by
  obtain ⟨f, rfl⟩ := HoPoint.exists_arrow_eq (hZ := hrow.1) z
    (p := ⟨levelMap (SimplexCategory.σ (0 : Fin 1)) x⟩)
    (q := ⟨levelMap (SimplexCategory.σ (0 : Fin 1)) y⟩) hs ht
  have : IsIso f := (HoPoint.isIso_iff f).2 hz
  obtain ⟨g, gs, gt, hg⟩ := isPath_of_isIso hrow f
  let Z : SimplicialObject SSet.{u} := Y ⋙ (evaluation _ _).obj (op ⦋0⦌)
  have hK : ∀ m : ℕ, SSet.KanComplex (Z _⦋m⦌) := hcol.1.1
  have := hK 0
  have := hK 1
  have := kanComplex_invSpace hK
  obtain ⟨v, vs, vt, rfl⟩ := exists_hoArrow_lift (φ := constSpaceMap (invSpace Z).ι)
    (fun _ => isComponentInclusion_invSpace hK) (fun e he _ => he) g
    (x := (toInvSpace Z).app (op ⦋0⦌) x) (y := (toInvSpace Z).app (op ⦋0⦌) y) gs gt
  obtain ⟨w, ws, wt, rfl⟩ := HoArrow.exists_lift (constSpaceMap (toInvSpace Z))
    (fun _ => hK 0) (fun _ => kanComplex_invSpace hK) (fun _ => hcol.2) v vs vt
  refine ⟨w.map (constMap (Y _⦋0⦌)), (constMap_app_zero_apply _ _).trans ws,
    (constMap_app_zero_apply _ _).trans wt, ?_⟩
  rw [← hg, HoArrow.map_map, HoArrow.map_map, HoArrow.map_map, ← constMap_naturality]
  exact (congrArg (fun k => w.map (k ≫ constMap (Y _⦋1⦌)))
    ((congrArg constSpaceMap (toInvSpace_ι Z)).symm.trans
      ((Functor.const SimplexCategoryᵒᵖ).map_comp _ _))).trans
    (congrArg (HoArrow.map · w) (Category.assoc _ _ _))

/-- Simplices with a degenerate first edge are degenerate: the square of the degeneracy on the first
vertex is a homotopy pullback. -/
theorem isHomotopyPullback_σ_zero
    (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation SimplexCategoryᵒᵖ SSet.{u}).obj b))
    (b : SimplexCategoryᵒᵖ) :
    IsHomotopyPullback ((Y.δ (1 : Fin 2)).app b) ((Y.σ (0 : Fin 2)).app b)
      ((Y.σ (0 : Fin 1)).app b) ((Y.δ (2 : Fin 3)).app b) := by
  have hK : ∀ m : ℕ, SSet.KanComplex ((Y _⦋m⦌).obj b) := (hcols b).1
  have := hK 0
  have := hK 1
  have := hK 2
  have sq : IsHomotopyPullback ((Y.δ (2 : Fin 3)).app b) ((Y.δ (0 : Fin 3)).app b)
      ((Y.δ (0 : Fin 2)).app b) ((Y.δ (1 : Fin 2)).app b) :=
    FurtherTheory.FusionLoops.HigherCat.IsSegalSpace.isHomotopyPullback_δ (hcols b)
  have w : Y.δ (1 : Fin 2) ≫ Y.σ (0 : Fin 1) = Y.σ (0 : Fin 2) ≫ Y.δ (2 : Fin 3) := by
    simp only [SimplicialObject.δ, SimplicialObject.σ]
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp,
      show SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2) =
        SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) by decide]
  refine (sq.paste_iff (congrArg (fun k => k.app b) w)).1 ?_
  have e₁ : (Y.σ (0 : Fin 2)).app b ≫ (Y.δ (0 : Fin 3)).app b = 𝟙 _ :=
    congrArg (fun k => k.app b) (Y.δ_comp_σ_self (i := (0 : Fin 2)))
  have e₂ : (Y.σ (0 : Fin 1)).app b ≫ (Y.δ (0 : Fin 2)).app b = 𝟙 _ :=
    congrArg (fun k => k.app b) (Y.δ_comp_σ_self (i := (0 : Fin 1)))
  rw [e₁, e₂]
  exact (isHomotopyPullback_flip_iff _ _ _ _).1 (isHomotopyPullback_id_left _)

/-- An arrow between degenerate triangles whose first side is degenerate has the same second and
long side. -/
theorem map_δ_zero_eq_map_δ_one (hrows : ∀ a, IsSegalSpace (Y.obj a))
    (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation SimplexCategoryᵒᵖ SSet.{u}).obj b))
    {g g' : levelPoint Y 1} {U : HoArrow (Y _⦋2⦌)}
    (hs : U.src = levelMap (SimplexCategory.σ (0 : Fin 2)) g)
    (ht : U.tgt = levelMap (SimplexCategory.σ (0 : Fin 2)) g') {e : HoArrow (Y _⦋0⦌)}
    (es : e.src = startOf g) (et : e.tgt = startOf g') (h : e.map (Y.σ 0) = U.map (Y.δ 2)) :
    U.map (Y.δ 0) = U.map (Y.δ 1) := by
  obtain ⟨B, -, -, -, rfl⟩ := HoArrow.exists_lift_of_cover (fun b => (hrows _).kanComplex_obj b)
    (fun b => (hrows _).kanComplex_obj b) (fun b => (hrows _).kanComplex_obj b)
    (fun b => (hrows _).kanComplex_obj b) (isHomotopyPullback_σ_zero hcols) g g' e U es et hs ht h
  rw [HoArrow.map_map, HoArrow.map_map]
  exact congrArg (HoArrow.map · B) ((Y.δ_comp_σ_self (i := (0 : Fin 2))).trans
    (Y.δ_comp_σ_succ (i := (0 : Fin 2))).symm)

/-- **The automorphism of a gluing.** Let `W` be an arrow between triangles under the pinned
triangles `S` and `T`, with the short sides under the pinned 2-morphisms `α` and `β`. Then `W` is
under a pinned arrow `V` with the first side `α` whose second side is the long side of a pinned
arrow `U` between degenerate triangles, with second side `β` and an invertible first side. -/
theorem exists_glued (hrows : ∀ a, IsSegalSpace (Y.obj a))
    (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)) {S T : levelPoint (pinned Y) 2}
    {α β : HoArrow ((pinned Y) _⦋1⦌)} (αs : α.src = levelMap (SimplexCategory.δ (2 : Fin 3)) S)
    (αt : α.tgt = levelMap (SimplexCategory.δ (2 : Fin 3)) T)
    (βs : β.src = levelMap (SimplexCategory.δ (0 : Fin 3)) S)
    (βt : β.tgt = levelMap (SimplexCategory.δ (0 : Fin 3)) T) {W : HoArrow (Y _⦋2⦌)}
    (Ws : W.src = mapPoint (pinnedι Y) S) (Wt : W.tgt = mapPoint (pinnedι Y) T)
    (h₂ : W.map (Y.δ 2) = α.map ((pinnedι Y).app (op ⦋1⦌)))
    (h₀ : W.map (Y.δ 0) = β.map ((pinnedι Y).app (op ⦋1⦌))) :
    ∃ V U : HoArrow ((pinned Y) _⦋2⦌), V.src = S ∧ V.tgt = T ∧
      V.map ((pinnedι Y).app (op ⦋2⦌)) = W ∧ V.map ((pinned Y).δ 2) = α ∧
      U.src = levelMap (SimplexCategory.σ (0 : Fin 2))
        (levelMap (SimplexCategory.δ (0 : Fin 3)) S) ∧
      U.tgt = levelMap (SimplexCategory.σ (0 : Fin 2))
        (levelMap (SimplexCategory.δ (0 : Fin 3)) T) ∧
      U.map ((pinned Y).δ 0) = β ∧ U.map ((pinned Y).δ 1) = V.map ((pinned Y).δ 0) ∧
      (U.map ((pinned Y).δ 2)).IsIso := by
  let s : ⦋3⦌ ⟶ ⦋2⦌ := SimplexCategory.σ (1 : Fin 3)
  let a : ⦋1⦌ ⟶ ⦋3⦌ := SimplexCategory.mkOfLe 0 1 (by decide)
  let b : ⦋1⦌ ⟶ ⦋3⦌ := SimplexCategory.mkOfLe 2 3 (by decide)
  have ea : a ≫ s = SimplexCategory.δ (2 : Fin 3) := by decide
  have eb : b ≫ s = SimplexCategory.δ (0 : Fin 3) := by decide
  obtain ⟨w, ws, wt, wW, wa, wb⟩ := exists_arrow_lift_faces hrows (θ := a) (θ' := b) (by decide)
    (by decide) (by decide) (by decide) (s := levelMap s S) (t := levelMap s T)
    (W.map (Y.map s.op)) ((congrArg (levelMap s) Ws).trans (levelMap_mapPoint _ s S))
    ((congrArg (levelMap s) Wt).trans (levelMap_mapPoint _ s T)) α
    (αs.trans (IsPinned.levelMap_levelMap ea S).symm)
    (αt.trans (IsPinned.levelMap_levelMap ea T).symm)
    (h₂.symm.trans (map_op_map_op_arrow ea W).symm) β
    (βs.trans (IsPinned.levelMap_levelMap eb S).symm)
    (βt.trans (IsPinned.levelMap_levelMap eb T).symm)
    (h₀.symm.trans (map_op_map_op_arrow eb W).symm)
  have e₂ : SimplexCategory.δ (2 : Fin 4) ≫ s = 𝟙 ⦋2⦌ := by decide
  have e₀ : SimplexCategory.δ (0 : Fin 4) ≫ s =
      SimplexCategory.σ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) := by decide
  refine ⟨w.map ((pinned Y).map (SimplexCategory.δ (2 : Fin 4)).op),
    w.map ((pinned Y).map (SimplexCategory.δ (0 : Fin 4)).op), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (congrArg (levelMap _) ws).trans ((IsPinned.levelMap_levelMap e₂ S).trans ?_)
    exact levelMap_id S
  · refine (congrArg (levelMap _) wt).trans ((IsPinned.levelMap_levelMap e₂ T).trans ?_)
    exact levelMap_id T
  · rw [← HoArrow.map_map_op, wW, map_op_map_op_arrow e₂, map_op_id_arrow]
  · exact (map_op_map_op_arrow (by decide) w).trans wa
  · exact (congrArg (levelMap _) ws).trans ((IsPinned.levelMap_levelMap e₀ S).trans
      (IsPinned.levelMap_levelMap rfl S).symm)
  · exact (congrArg (levelMap _) wt).trans ((IsPinned.levelMap_levelMap e₀ T).trans
      (IsPinned.levelMap_levelMap rfl T).symm)
  · exact (map_op_map_op_arrow (by decide) w).trans wb
  · exact (map_op_map_op_arrow rfl w).trans (map_op_map_op_arrow (by decide) w).symm
  · let c : ⦋1⦌ ⟶ ⦋3⦌ := SimplexCategory.mkOfLe 1 2 (by decide)
    have hc : (w.map ((pinned Y).map (SimplexCategory.δ (0 : Fin 4)).op)).map ((pinned Y).δ 2) =
        w.map ((pinned Y).map c.op) := map_op_map_op_arrow (by decide) w
    rw [hc]
    have hW := isPinned_pinned hrows hcols
    obtain ⟨f, hf⟩ := HoPoint.exists_arrow_eq (hZ := hW.segal 1) (w.map ((pinned Y).map c.op))
      (p := ⟨(w.map ((pinned Y).map c.op)).src⟩) (q := ⟨(w.map ((pinned Y).map c.op)).tgt⟩) rfl rfl
    have hα : (α.map ((pinned Y).δ 0)).IsIso := by
      obtain ⟨k, hk⟩ := HoPoint.exists_arrow_eq (hZ := hW.segal 0) (α.map ((pinned Y).δ 0))
        (p := ⟨(α.map ((pinned Y).δ 0)).src⟩) (q := ⟨(α.map ((pinned Y).δ 0)).tgt⟩) rfl rfl
      have : IsIso k := isIso_cell_zero hrows hcols k
      exact hk ▸ (HoPoint.isIso_iff k).1 inferInstance
    have hi : ((HoPoint.arrow f).map ((pinnedι Y).app (op ⦋1⦌))).IsIso := by
      have e : (HoPoint.arrow f).map ((pinnedι Y).app (op ⦋1⦌)) =
          ((α.map ((pinned Y).δ 0)).map ((pinnedι Y).app (op ⦋0⦌))).map (Y.σ 0) := by
        rw [hf, ← HoArrow.map_map_op, wW, map_op_map_op_arrow rfl]
        refine Eq.trans ?_ (congrArg (HoArrow.map (Y.σ 0))
          (HoArrow.map_map_op (pinnedι Y) (SimplexCategory.δ (0 : Fin 2)) α))
        rw [← h₂]
        refine Eq.trans ?_ (congrArg (HoArrow.map (Y.σ 0)) (map_op_map_op_arrow rfl W).symm)
        exact (map_op_map_op_arrow (by decide) W).symm
      rw [e]
      exact (hα.map _).map _
    have hk : IsIso (hW.face (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) rfl rfl f) :=
      isIso_cell_zero hrows hcols _
    have := isIso_of_isIso_pinnedι hrows hcols (θ := SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
      (v := (1 : Fin 2)) (fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _) (by decide) (by decide)
      f hi
    exact hf ▸ (HoPoint.isIso_iff f).1 inferInstance

end HigherCat.Bridge
