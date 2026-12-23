import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesCospans
import Canon.Lemmas.InfinityCat.NerveSlice
import Canon.Lemmas.InfinityCat.NerveStrictSquare

/-!
# Pushouts of a category are pushout squares of its nerve

## Main results

* `CoherentNerve.isPushoutSquare_squareNerveMap`: the square of a pushout.
-/

universe v u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
  FoundationalLemmas.SigmaInfinity

namespace CoherentNerve

attribute [local instance 2000] Preorder.smallCategory

/-- The chain of a diagram at two comparable indices. -/
theorem functor_comp_eq_mk₁ {D : Type*} [Category D] {P : Type*} [Preorder P] (S : P ⥤ D)
    (w : Fin 2 →o P) {a b : P} (ha : w 0 = a) (hb : w 1 = b) (h : a ≤ b) :
    (w.monotone.functor ⋙ S : ComposableArrows D 1) =
      ComposableArrows.mk₁ (S.map (homOfLE h)) := by
  subst ha hb
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **The square of a pushout is a pushout square of the nerve.** -/
theorem isPushoutSquare_squareNerveMap {C : Type (max u v)} [Category.{v} C] {A B A' B' : C}
    {top : A ⟶ B} {left : A ⟶ A'} {right : B ⟶ B'} {bot : A' ⟶ B'}
    (hP : IsPushout top left right bot) :
    IsPushoutSquare
      ((unitSquareTriangle 0 1).map
        (squareNerveMap.{v, max u v} (squareOfMaps top left right bot hP.w.symm)))
      ((unitSquareTriangle 1 0).map
        (squareNerveMap.{v, max u v} (squareOfMaps top left right bot hP.w.symm))) := by
  let S := squareOfMaps top left right bot hP.w.symm
  let K : SSet.{max u v} := squareSpan.{max u v}
  let v : K _⦋0⦌ → Fin 2 × Fin 2 := fun k => squareVertices k.1 0
  have hv : ∀ k, v k ≤ (1, 1) := fun k => ⟨Fin.le_last _, Fin.le_last _⟩
  rw [isPushoutSquare_iff_squareSpan, squareNerveMap_vertex]
  refine (isColimitCocone_nerve_iff_of_legs.{v, u} (K := K)
    (p := squareSpan.ι ≫ squareNerveMap.{v, max u v} S) _ ?_ (a := S.obj (1, 1)) ?_
    (α := fun k => S.map (homOfLE (hv k))) fun k => ?_).2 fun b β hβ => ?_
  · rw [ι₀_comp_assoc, ← Category.assoc ι₀, ι₀_squareCollapse, Category.id_comp]
  · rw [ι₁_comp_assoc, ← Category.assoc ι₁, ι₁_squareCollapse, const_comp, comp_const,
      squareNerveMap_vertex]
  · refine functor_comp_eq_mk₁ S (a := v k) (b := (1, 1)) (squareVertices
      (squareCollapse.app (op ⦋1⦌) (squareSpan.ι.app _ (K.σ 0 k), SSet.yonedaEquiv (𝟙 Δ[1]))))
      ?_ ?_ _
    · exact Prod.ext (max_eq_left (Fin.zero_le _)) (max_eq_left (Fin.zero_le _))
    · exact Prod.ext (max_eq_right (Fin.le_last _)) (max_eq_right (Fin.le_last _))
  -- the vertices and the edges of the span
  let k₀ : K _⦋0⦌ := ⟨unitSquareVertex 0 0, .inl fun _ => rfl⟩
  let k₁ : K _⦋0⦌ := ⟨unitSquareVertex 1 0, .inr fun _ => rfl⟩
  let k₂ : K _⦋0⦌ := ⟨unitSquareVertex 0 1, .inl fun _ => rfl⟩
  let e₁ : Edge k₀ k₁ := Edge.mk
    ⟨(unitSquareEdge 0 0 1 0).edge, .inr fun l => by fin_cases l <;> rfl⟩
    (Subtype.ext (unitSquareEdge 0 0 1 0).src_eq) (Subtype.ext (unitSquareEdge 0 0 1 0).tgt_eq)
  let e₂ : Edge k₀ k₂ := Edge.mk
    ⟨(unitSquareEdge 0 0 0 1).edge, .inl fun l => by fin_cases l <;> rfl⟩
    (Subtype.ext (unitSquareEdge 0 0 0 1).src_eq) (Subtype.ext (unitSquareEdge 0 0 0 1).tgt_eq)
  have hs₁ : nerve.homEquiv (e₁.map (squareSpan.ι ≫ squareNerveMap.{v, max u v} S)) = top :=
    nerve.homEquiv.symm.injective ((Equiv.symm_apply_apply _ _).trans
      (Edge.ext ((squareNerveMap_edge S 0 0 1 0 _ _).trans
        (congrArg ComposableArrows.mk₁ (squareOfMaps_top top left right bot _ _)))))
  have hs₂ : nerve.homEquiv (e₂.map (squareSpan.ι ≫ squareNerveMap.{v, max u v} S)) = left :=
    nerve.homEquiv.symm.injective ((Equiv.symm_apply_apply _ _).trans
      (Edge.ext ((squareNerveMap_edge S 0 0 0 1 _ _).trans
        (congrArg ComposableArrows.mk₁ (squareOfMaps_left top left right bot _ _)))))
  -- the legs
  have hr : S.map (homOfLE (hv k₁)) = right := squareOfMaps_right top left right bot _ _
  have hb : S.map (homOfLE (hv k₂)) = bot := squareOfMaps_bottom top left right bot _ _
  have h₀ : S.map (homOfLE (hv k₀)) = top ≫ right :=
    (S.map_comp (homOfLE (show ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0) from ⟨Fin.zero_le _, le_rfl⟩))
      (homOfLE (show ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1) from ⟨le_rfl, Fin.zero_le _⟩))).trans
        (congrArg₂ (· ≫ ·) (squareOfMaps_top top left right bot _ _)
          (squareOfMaps_right top left right bot _ _))
  -- the map out of the pushout
  have h₁ : top ≫ (show B ⟶ b from β k₁) = β k₀ := hs₁ ▸ hβ e₁
  have h₂ : left ≫ (show A' ⟶ b from β k₂) = β k₀ := hs₂ ▸ hβ e₂
  have hd₁ := hP.inl_desc (β k₁) (β k₂) (h₁.trans h₂.symm)
  have hd₂ := hP.inr_desc (β k₁) (β k₂) (h₁.trans h₂.symm)
  refine ⟨hP.desc (β k₁) (β k₂) (h₁.trans h₂.symm), fun k => ?_, fun f hf => hP.hom_ext
    ((congrArg (· ≫ f) hr.symm).trans ((hf k₁).trans hd₁.symm))
    ((congrArg (· ≫ f) hb.symm).trans ((hf k₂).trans hd₂.symm))⟩
  obtain rfl | rfl | rfl : k = k₀ ∨ k = k₁ ∨ k = k₂ := by
    have hk : k.1 = unitSquareVertex (v k).1 (v k).2 := Prod.ext
      (SSet.stdSimplex.ext _ _ fun l => by
        obtain rfl := Subsingleton.elim (α := Fin 1) l 0
        rfl)
      (SSet.stdSimplex.ext _ _ fun l => by
        obtain rfl := Subsingleton.elim (α := Fin 1) l 0
        rfl)
    have hz : (v k).1 = 0 ∨ (v k).2 = 0 := k.2.imp (fun h => h 0) fun h => h 0
    generalize v k = a at hk hz
    obtain ⟨i, j⟩ := a
    fin_cases i <;> fin_cases j
    · exact .inl (Subtype.ext hk)
    · exact .inr (.inr (Subtype.ext hk))
    · exact .inr (.inl (Subtype.ext hk))
    · simp at hz
  · exact (congrArg (· ≫ _) h₀).trans
      ((Category.assoc _ _ _).trans ((congrArg (top ≫ ·) hd₁).trans h₁))
  · exact (congrArg (· ≫ _) hr).trans hd₁
  · exact (congrArg (· ≫ _) hb).trans hd₂

end CoherentNerve
