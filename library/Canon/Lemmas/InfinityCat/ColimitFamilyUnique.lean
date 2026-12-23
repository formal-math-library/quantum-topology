import Canon.Lemmas.InfinityCat.FunctorColimit
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.IntegralTransform.BaseChange.Colimits

/-!
# Colimits of equivalent diagrams, also with a parameter

Colimit cocones on diagrams that are isomorphic in the homotopy category of diagrams have
isomorphic vertices.  A family of colimit cocones depending on a parameter `x : X` is one colimit
cocone in `Fun(X, E)`, so two families on diagrams joined by an invertible transformation have
naturally equivalent colimit maps (Lurie, *Higher topos theory*, Proposition 4.3.2.15).

## Main results

* `InfinityCat.IsColimitCocone.nonempty_iso_of_isIso`
* `InfinityCat.areNaturallyEquivalent_of_colimitFamilies`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {K X E : SSet.{u}} [Quasicategory E]

open MapEdge (cls mapVertex)

/-- **Colimits of isomorphic diagrams are isomorphic.** -/
theorem IsColimitCocone.nonempty_iso_of_isIso {p p' : K ⟶ E} {h h' : K ⊗ Δ[1] ⟶ E}
    {x x' : E _⦋0⦌} (hh : IsColimitCocone h x) (hh' : IsColimitCocone h' x') (h₀ : ι₀ ≫ h = p)
    (h₀' : ι₀ ≫ h' = p')
    (m : Truncated.HomotopyCategory.mk (V := (truncation 2).obj (SimplicialCategory.sHom K E))
        (mapVertex p) ≅ Truncated.HomotopyCategory.mk (mapVertex p')) :
    Nonempty (Truncated.HomotopyCategory.mk (V := (truncation 2).obj E) x ≅
      Truncated.HomotopyCategory.mk x') := by
  obtain ⟨h₁, -⟩ := id hh
  obtain ⟨h₁', -⟩ := id hh'
  obtain ⟨a, ha⟩ := hh.exists_cls_comp_constCls_eq h₀ h₁ (m.hom ≫ cls h' h₀' h₁')
  obtain ⟨b, hb⟩ := hh'.exists_cls_comp_constCls_eq h₀' h₁' (m.inv ≫ cls h h₀ h₁)
  obtain ⟨c, hc, hc'⟩ := exists_constCls_comp_eq K a b
  obtain ⟨d, hd, hd'⟩ := exists_constCls_comp_eq K b a
  refine ⟨⟨Truncated.HomotopyCategory.homMk a.toTruncated,
    Truncated.HomotopyCategory.homMk b.toTruncated, ?_, ?_⟩⟩
  · refine hc.trans ((hh.homMk_eq_of_cls_comp_eq h₀ h₁ c (Edge.id x) ?_).trans
      (Truncated.HomotopyCategory.homMk_id _))
    rw [← hc', ← Category.assoc, ha, Category.assoc, hb, ← Category.assoc, m.hom_inv_id,
      Category.id_comp, constCls_id, Category.comp_id]
  · refine hd.trans ((hh'.homMk_eq_of_cls_comp_eq h₀' h₁' d (Edge.id x') ?_).trans
      (Truncated.HomotopyCategory.homMk_id _))
    rw [← hd', ← Category.assoc, hb, Category.assoc, ha, ← Category.assoc, m.inv_hom_id,
      Category.id_comp, constCls_id, Category.comp_id]

/-- A family of cylinders, as a cylinder of maps. -/
noncomputable def curryFamily (G : (K ⊗ X) ⊗ Δ[1] ⟶ E) : K ⊗ Δ[1] ⟶ (ihom X).obj E :=
  MonoidalClosed.curry (lift (lift (snd _ _ ≫ fst _ _) (fst _ _)) (snd _ _ ≫ snd _ _) ≫ G)

omit [Quasicategory E] in
/-- The value of a family of cylinders at a parameter. -/
theorem curryFamily_comp_evalAt (G : (K ⊗ X) ⊗ Δ[1] ⟶ E) (x : X _⦋0⦌) :
    curryFamily G ≫ SSet.evalAt E x = lift (𝟙 K) (SSet.const x) ▷ Δ[1] ≫ G := by
  rw [comp_evalAt, curryFamily, MonoidalClosed.uncurry_curry, ← Category.assoc]
  congr 1

/-- **A family of colimit cocones is a colimit cocone of maps.** -/
theorem isColimitCocone_curryFamily {G : (K ⊗ X) ⊗ Δ[1] ⟶ E} {a : X ⟶ E}
    (hG₁ : ι₁ ≫ G = snd K X ≫ a)
    (hG : ∀ x : X _⦋0⦌,
      IsColimitCocone (lift (𝟙 K) (SSet.const x) ▷ Δ[1] ≫ G) (a.app _ x)) :
    IsColimitCocone (curryFamily G) (homVertexEquiv X E a) := by
  have he : ∀ L : SSet.{u}, MonoidalClosed.uncurry (SSet.const (X := L) (homVertexEquiv X E a)) =
      fst X L ≫ a := fun L => by
    refine MonoidalClosed.curry_injective ?_
    rw [MonoidalClosed.curry_uncurry]
    ext m t
    apply Functor.functorHom_ext
    intro Y f
    rfl
  have hι : ι₁ ≫ curryFamily G = SSet.const (homVertexEquiv X E a) := by
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_natural_left, curryFamily, MonoidalClosed.uncurry_curry, he]
    ext d ⟨k, l⟩
    exact congrArg (fun φ : K ⊗ X ⟶ E => φ.app d (l, k)) hG₁
  refine isColimitCocone_of_evalAt hι fun x => ?_
  have e := comp_evalAt (SSet.const (homVertexEquiv X E a) : (Δ[0] : SSet.{u}) ⟶ (ihom X).obj E) x
  rw [const_comp_evalAt, he, lift_fst_assoc, const_comp] at e
  have e' := congrArg SSet.yonedaEquiv e
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at e'
  rw [curryFamily_comp_evalAt, e']
  exact hG x

/-- **Families of colimit cocones on equivalent families of diagrams have equivalent colimit
maps.** -/
theorem areNaturallyEquivalent_of_colimitFamilies {G G' : (K ⊗ X) ⊗ Δ[1] ⟶ E} {a a' : X ⟶ E}
    (hG₁ : ι₁ ≫ G = snd K X ≫ a)
    (hG : ∀ x : X _⦋0⦌,
      IsColimitCocone (lift (𝟙 K) (SSet.const x) ▷ Δ[1] ≫ G) (a.app _ x))
    (hG'₁ : ι₁ ≫ G' = snd K X ≫ a')
    (hG' : ∀ x : X _⦋0⦌,
      IsColimitCocone (lift (𝟙 K) (SSet.const x) ▷ Δ[1] ≫ G') (a'.app _ x))
    (W : (K ⊗ X) ⊗ Δ[1] ⟶ E) (W₀ : ι₀ ≫ W = ι₀ ≫ G) (W₁ : ι₁ ≫ W = ι₀ ≫ G')
    (hW : IsInvertibleTransformation W) : AreNaturallyEquivalent a a' := by
  have key : ∀ i : K ⟶ K ⊗ Δ[1], ∀ j : K ⊗ X ⟶ (K ⊗ X) ⊗ Δ[1],
      (X ◁ i) ≫ lift (lift (snd _ _ ≫ fst _ _) (fst _ _)) (snd _ _ ≫ snd _ _) =
        lift (snd X K) (fst X K) ≫ j → ∀ H : (K ⊗ X) ⊗ Δ[1] ⟶ E,
      i ≫ curryFamily H = MonoidalClosed.curry (lift (snd X K) (fst X K) ≫ j ≫ H) := by
    intro i j h H
    rw [curryFamily, ← MonoidalClosed.curry_natural_left, ← Category.assoc, h, Category.assoc]
  have k₀ : (X ◁ (ι₀ : K ⟶ K ⊗ Δ[1])) ≫
      lift (lift (snd _ _ ≫ fst _ _) (fst _ _)) (snd _ _ ≫ snd _ _) =
        lift (snd X K) (fst X K) ≫ (ι₀ : K ⊗ X ⟶ (K ⊗ X) ⊗ Δ[1]) := by
    ext d ⟨x, k⟩ <;> rfl
  have k₁ : (X ◁ (ι₁ : K ⟶ K ⊗ Δ[1])) ≫
      lift (lift (snd _ _ ≫ fst _ _) (fst _ _)) (snd _ _ ≫ snd _ _) =
        lift (snd X K) (fst X K) ≫ (ι₁ : K ⊗ X ⟶ (K ⊗ X) ⊗ Δ[1]) := by
    ext d ⟨x, k⟩ <;> rfl
  have c₀ : ι₀ ≫ curryFamily W = ι₀ ≫ curryFamily G := by
    rw [key _ _ k₀, key _ _ k₀, W₀]
  have c₁ : ι₁ ≫ curryFamily W = ι₀ ≫ curryFamily G' := by
    rw [key _ _ k₁, key _ _ k₀, W₁]
  have hW' : IsInvertibleTransformation (curryFamily W) := fun k => by
    have h := isInvertibleEdge_of_components
      (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ curryFamily W))) fun x => by
        obtain ⟨I⟩ := (hW ((k, x) : (K ⊗ X : SSet.{u}) _⦋0⦌)).nonempty_invStruct
        refine ⟨I.ofEq ?_⟩
        change _ = (SSet.evalAt E x).app _
          (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ curryFamily W))
        rw [← SSet.yonedaEquiv_comp, Category.assoc, curryFamily_comp_evalAt,
          ← Category.assoc, lift_whiskerRight]
        refine congrArg (fun φ => SSet.yonedaEquiv (lift φ (𝟙 Δ[1]) ≫ W)) ?_
        ext d t <;> rfl
    obtain ⟨I⟩ := h
    exact isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl
      ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
  have := MapEdge.isIso_cls (curryFamily W) c₀ c₁ hW'
  obtain ⟨m⟩ := (isColimitCocone_curryFamily hG₁ hG).nonempty_iso_of_isIso
    (isColimitCocone_curryFamily hG'₁ hG') rfl rfl (asIso (cls (curryFamily W) c₀ c₁))
  exact areNaturallyEquivalent_iff_nonempty_iso.2 ⟨m⟩

end InfinityCat
