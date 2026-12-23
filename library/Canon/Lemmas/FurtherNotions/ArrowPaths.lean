import Canon.Lemmas.HigherCat.EdgeClass
import Canon.Lemmas.HigherCat.HoCatSegalSpace

/-!
# Arrows joined to a degenerate arrow are isomorphisms

In a simplicial space, let a path of arrows start at a degenerate arrow.  Its two ends run along
paths of objects, and the class of the arrow at its other end in the homotopy category is that of
the degenerate arrow with these two paths.  Such classes compose, and for equal paths they are
identities, so they are isomorphisms.

## Main results

* `FurtherNotions.isIso_homOfEdge_of_path`: the class of an arrow joined to a degenerate arrow is an
  isomorphism.
* `FurtherNotions.nonempty_iso_of_path`: objects joined by a path are isomorphic.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace FurtherNotions

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)} {x y z : X.Obj}
  {p : (X.zeroSlice _⦋0⦌) _⦋0⦌}

section Span

variable {s t r : Δ[1] ⟶ X.zeroSlice _⦋0⦌} (hs₀ : intervalVertex 0 ≫ s = SSet.const p)
  (hs₁ : intervalVertex 1 ≫ s = SSet.const (X.objZero x))
  (ht₀ : intervalVertex 0 ≫ t = SSet.const p)
  (ht₁ : intervalVertex 1 ≫ t = SSet.const (X.objZero y))
  (hr₀ : intervalVertex 0 ≫ r = SSet.const p)
  (hr₁ : intervalVertex 1 ≫ r = SSet.const (X.objZero z))

/-- The degenerate arrow at `p`, with a path from `p` to `x` at its source and a path from `p` to
`y` at its target, as an arrow from `x` to `y`. -/
def spanArrow : (X.homSpace x y).Obj :=
  SSet.yonedaEquiv (mapSpace.pathPoint X.zeroSlice ((X.zeroSlice.σ 0).app (op ⦋0⦌) p) s t
    (by rw [hs₀, mapSpace.edgeSource_σ]) hs₁ (by rw [ht₀, mapSpace.edgeTarget_σ]) ht₁)

/-- The classes of these arrows compose. -/
theorem homMk_spanArrow_comp :
    hoCat.homMk (spanArrow hs₀ hs₁ ht₀ ht₁) ≫ hoCat.homMk (spanArrow ht₀ ht₁ hr₀ hr₁) =
      hoCat.homMk (spanArrow hs₀ hs₁ hr₀ hr₁) := by
  let S := X.zeroSlice
  have hd : ∀ j : Fin 3, triangleVertex S ((S.σ 0).app (op ⦋0⦌) ((S.σ 0).app (op ⦋0⦌) p)) j = p :=
    fun j => by
      have h : SimplexCategory.const ⦋0⦌ ⦋2⦌ j ≫ SimplexCategory.σ (0 : Fin 2) ≫
          SimplexCategory.σ (0 : Fin 1) = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
      simp only [triangleVertex, SimplicialObject.σ, ← NatTrans.comp_app_apply, ← Functor.map_comp,
        ← op_comp, h, op_id, S.map_id]
      rfl
  let w := compSpace.pathPoint S ((S.σ 0).app (op ⦋0⦌) ((S.σ 0).app (op ⦋0⦌) p)) s t r
    (by rw [hs₀, hd]) hs₁ (by rw [ht₀, hd]) ht₁ (by rw [hr₀, hd]) hr₁
  have k := hoCat.homMk_comp (X := X) (x := x) (y := y) (z := z) (SSet.yonedaEquiv w)
  have c₁ : objMap (X.compFirst x y z) (SSet.yonedaEquiv w) = spanArrow hs₀ hs₁ ht₀ ht₁ :=
    (SSet.yonedaEquiv_comp w _).symm.trans (congrArg SSet.yonedaEquiv
      ((compSpace.pathPoint_first S _ _ _ _ _ _ _ _ _ _).trans
        (mapSpace.pathPoint_congr S (δ_σ_σ p 2) _ _ _ _ _ _ _ _)))
  have c₂ : objMap (X.compSecond x y z) (SSet.yonedaEquiv w) = spanArrow ht₀ ht₁ hr₀ hr₁ :=
    (SSet.yonedaEquiv_comp w _).symm.trans (congrArg SSet.yonedaEquiv
      ((compSpace.pathPoint_second S _ _ _ _ _ _ _ _ _ _).trans
        (mapSpace.pathPoint_congr S (δ_σ_σ p 0) _ _ _ _ _ _ _ _)))
  have c₃ : objMap (X.compComposite x y z) (SSet.yonedaEquiv w) = spanArrow hs₀ hs₁ hr₀ hr₁ :=
    (SSet.yonedaEquiv_comp w _).symm.trans (congrArg SSet.yonedaEquiv
      ((compSpace.pathPoint_composite S _ _ _ _ _ _ _ _ _ _).trans
        (mapSpace.pathPoint_congr S (δ_σ_σ p 1) _ _ _ _ _ _ _ _)))
  rw [c₁, c₂, c₃] at k
  exact k

/-- With twice the same path the class is the identity. -/
theorem homMk_spanArrow_self : hoCat.homMk (spanArrow hs₀ hs₁ hs₀ hs₁) = 𝟙 (hoCat.mk x) := by
  refine Eq.trans ?_ (hoCat.homMk_idHom x)
  rw [idHom_eq_idPoint]
  exact hoCat.homMk_eq_of_isEquivalentObj (isEquivalentObj_of_nonempty_edge _ ⟨edgeOfEndpoints
    (mapSpace.pathEdge X.zeroSlice s hs₁)
    (mapSpace.vertex_zero_comp_pathEdge X.zeroSlice s hs₀ hs₁)
    (mapSpace.vertex_one_comp_pathEdge X.zeroSlice s hs₁)⟩)

/-- These classes are isomorphisms. -/
theorem isIso_homMk_spanArrow : IsIso (hoCat.homMk (spanArrow hs₀ hs₁ ht₀ ht₁)) :=
  ⟨hoCat.homMk (spanArrow ht₀ ht₁ hs₀ hs₁),
    (homMk_spanArrow_comp hs₀ hs₁ ht₀ ht₁ hs₀ hs₁).trans (homMk_spanArrow_self hs₀ hs₁),
    (homMk_spanArrow_comp ht₀ ht₁ hs₀ hs₁ ht₀ ht₁).trans (homMk_spanArrow_self ht₀ ht₁)⟩

end Span

/-- Objects joined by a path are isomorphic. -/
theorem nonempty_iso_of_path {s : Δ[1] ⟶ X.zeroSlice _⦋0⦌}
    (h₀ : intervalVertex 0 ≫ s = SSet.const (X.objZero x))
    (h₁ : intervalVertex 1 ≫ s = SSet.const (X.objZero y)) :
    Nonempty ((hoCat.mk x : hoCat X) ≅ hoCat.mk y) := by
  have := isIso_homMk_spanArrow (s := SSet.const (X.objZero x)) (SSet.comp_const _ _)
    (SSet.comp_const _ _) h₀ h₁
  exact ⟨asIso (hoCat.homMk (spanArrow (s := SSet.const (X.objZero x)) (SSet.comp_const _ _)
    (SSet.comp_const _ _) h₀ h₁))⟩

/-- **An arrow joined to a degenerate arrow gives an isomorphism** of the homotopy category. -/
theorem isIso_homOfEdge_of_path {e : (X.zeroSlice _⦋1⦌) _⦋0⦌} (γ : Δ[1] ⟶ X.zeroSlice _⦋1⦌)
    (h₀ : intervalVertex 0 ≫ γ = SSet.const ((X.zeroSlice.σ 0).app (op ⦋0⦌) p))
    (h₁ : intervalVertex 1 ≫ γ = SSet.const e) (hs : edgeSource X.zeroSlice e = X.objZero x)
    (ht : edgeTarget X.zeroSlice e = X.objZero y) : IsIso (hoCat.homOfEdge e hs ht) := by
  let S := X.zeroSlice
  let s := γ ≫ S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
  let t := γ ≫ S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
  have hs₀ : intervalVertex 0 ≫ s = SSet.const p := by
    rw [reassoc_of% h₀, SSet.const_comp]
    exact congrArg SSet.const (mapSpace.edgeSource_σ S p)
  have ht₀ : intervalVertex 0 ≫ t = SSet.const p := by
    rw [reassoc_of% h₀, SSet.const_comp]
    exact congrArg SSet.const (mapSpace.edgeTarget_σ S p)
  have hs₁ : intervalVertex 1 ≫ s = SSet.const (X.objZero x) := by
    rw [reassoc_of% h₁, SSet.const_comp]
    exact congrArg SSet.const hs
  have ht₁ : intervalVertex 1 ≫ t = SSet.const (X.objZero y) := by
    rw [reassoc_of% h₁, SSet.const_comp]
    exact congrArg SSet.const ht
  -- the degenerate arrow with the two paths slides to the arrow with constant paths
  let E : Δ[1] ⟶ mapSpace S (X.objZero x) (X.objZero y) :=
    hoPullback.mk γ (SSet.stdSimplex.isTerminalObj₀.from Δ[1])
      (MonoidalClosed.curry (intervalMax ≫ lift s t))
      (by
        rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl,
          reassoc_of% lift_const_zero_id_intervalMax, comp_lift])
      (by
        have h : intervalVertex 1 ≫ lift s t =
            lift (SSet.const (X.objZero x)) (SSet.const (X.objZero y)) := by
          rw [comp_lift, hs₁, ht₁]
        rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl,
          reassoc_of% lift_const_one_id_intervalMax,
          ← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from Δ[1])
            (SSet.stdSimplex.obj₀Equiv.symm 1), Category.assoc, h])
  have hE₀ : SSet.yonedaEquiv (intervalVertex 0 ≫ E) = spanArrow hs₀ hs₁ ht₀ ht₁ :=
    congrArg SSet.yonedaEquiv ((hoPullback.comp_mk _ _ _ _ _ _).trans (hoPullback.mk_congr _ _ h₀
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      (pathSpace.vertex_zero_comp_curry_intervalMax _)))
  have hE₁ : SSet.yonedaEquiv (intervalVertex 1 ≫ E) = mapSpace.point S e hs ht := by
    refine congrArg SSet.yonedaEquiv ((hoPullback.comp_mk _ _ _ _ _ _).trans ?_)
    rw [hoPullback.lift_eq_mk]
    refine hoPullback.mk_congr _ _ h₁ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    rw [pathSpace.vertex_one_comp_curry_intervalMax, comp_lift, hs₁, ht₁, ← Category.assoc,
      comp_lift, SSet.const_comp, SSet.const_comp]
    exact (congrArg₂ (fun a b => lift (SSet.const a) (SSet.const b) ≫ pathSpace.const _) hs ht).symm
  have key : hoCat.homMk (spanArrow hs₀ hs₁ ht₀ ht₁) = hoCat.homOfEdge e hs ht := by
    refine hoCat.homMk_eq_of_isEquivalentObj (isEquivalentObj_of_nonempty_edge _ ⟨?_⟩)
    exact hE₀ ▸ hE₁ ▸ edgeOfEndpoints E rfl rfl
  exact key ▸ isIso_homMk_spanArrow hs₀ hs₁ ht₀ ht₁

end FurtherNotions
