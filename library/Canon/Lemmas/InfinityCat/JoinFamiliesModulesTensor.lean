import Canon.Lemmas.InfinityCat.JoinFamiliesModulesValues
import Canon.Lemmas.InfinityCat.OperadicColimitConst
import Canon.Lemmas.InfinityCat.OrderedMonoidBar
import Canon.Lemmas.FurtherNotions.InfinityTests.SimplicialShape

/-!
# The tensor product of modules in a join-semilattice

For a partial order with finite joins the bar construction of two modules over a commutative
algebra is constant at their join, so the join is their tensor product.

## Main results

* `InfinityCat.ModFam.vertexFam_modulePair`: the values of a pair of modules.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open ChainFactorization.JoinFam

namespace InfinityCat

/-- A colimit of a simplicial object in the nerve of a thin category without isomorphisms other
than identities is its one value. -/
theorem eq_of_isColimitCocone_of_thin {J : Type u} [Category.{0} J] [Quiver.IsThin J]
    (hJ : ∀ x y : J, (x ≅ y) → x = y) {U : SSet.{u}} (e : U ≅ nerve J)
    {h : NDelta.{u} 1 ⊗ Δ[1] ⟶ U} {x : U _⦋0⦌} (hcol : IsColimitCocone h x) :
    (ι₀ ≫ h).app _ vertexZero = x := by
  obtain ⟨hx, hs⟩ := hcol
  obtain ⟨F, hF⟩ : ∃ F : (DeltaN.{u} 1)ᵒᵖ ⥤ J, nerveMap F = ι₀ ≫ h ≫ e.hom :=
    ⟨_, nerveMap_functorOfNerveMap _⟩
  obtain ⟨c, hc, hpt⟩ := exists_nerveCocone_eq (h ≫ e.hom) (e.hom.app _ x) hF.symm
    (ι₁_comp_comp_eq_const e.hom hx)
  have hcol' : IsColimitCocone (nerveCocone c) (nerveEquiv.symm c.pt) :=
    (congrArg₂ IsColimitCocone hc hpt).mpr ((isColimitCocone_comp_iso_iff e.hom h x).2 ⟨hx, hs⟩)
  have hval := (nonempty_isColimit_iff_of_thin hJ F c).1
    ((isColimitCocone_nerveCocone_iff c).1 hcol')
  apply injective_app_zero e
  rw [← hpt, hval]
  exact (congrArg (fun φ : NDelta.{u} 1 ⟶ nerve J => φ.app _ vertexZero) hF).symm.trans
    (nerveMap_app_mk₀ F _)

namespace ModFam

variable {L : Type u} [SemilatticeSup L] [OrderBot L]
  {A : (operadAlgebras (𝟙 NFin.{u}) (JoinFam.proj L) : SSet.{u}) _⦋0⦌}
  (X : (fibre (commutativeModulesOver.proj (JoinFam.proj L) A) (NFin.pt 2) : SSet.{u}) _⦋0⦌)

/-- A pair of modules has at an injective map the values of the pair of its object. -/
theorem vertexFam_modulePair (P : TwoPointed.{u}) :
    vertexFam ((modulePair (JoinFam.proj L) A X).app _ (nerveEquiv.symm P)) =
      ⟨P.right.card, fun j => value (pairVertex X.1.1) (Arrow.mk P.hom) j⟩ :=
  vertexFam_map X.1.1 _

variable {X} {Y : (underlying (commutativeModulesOver.proj (JoinFam.proj L) A) : SSet.{u}) _⦋0⦌}
  (f : Edge X.1 Y.1)
  (hf : (commutativeModulesOver.proj (JoinFam.proj L) A).app _ f.edge = (NFin.fold 2).edge)

/-- The edges of the cocone of an edge over the fold. -/
theorem exists_component_modulePairCocone (P : TwoPointed.{u}) :
    ∃ g : (⟨P.right.card, fun j => value (pairVertex X.1.1) (Arrow.mk P.hom) j⟩ : JoinFam L) ⟶
        ⟨1, fun _ => moduleValue Y⟩, (∀ a, g.1 a ≠ none) ∧
      SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm P)) (𝟙 _) ≫
        modulePairCocone (JoinFam.proj L) A f hf) = ComposableArrows.mk₁ g := by
  obtain ⟨S, T, g, hg⟩ := ComposableArrows.mk₁_surjective
    (SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm P)) (𝟙 _) ≫
      modulePairCocone (JoinFam.proj L) A f hf) : ComposableArrows (JoinFam L) 1)
  have hS : S = ⟨P.right.card, fun j => value (pairVertex X.1.1) (Arrow.mk P.hom) j⟩ := by
    refine Eq.trans ?_ (vertexFam_modulePair X P)
    refine (congrArg (fun z : ComposableArrows (JoinFam L) 1 => z.obj 0) hg).symm.trans ?_
    refine congrArg vertexFam (?_ : (nerve (JoinFam L)).δ 1 _ = _)
    refine (δ_one_component _ _).trans ?_
    exact congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm P)) (ι₀_modulePairCocone f hf X.2)
  have hT : T = ⟨1, fun _ => moduleValue Y⟩ := by
    refine (congrArg (fun z : ComposableArrows (JoinFam L) 1 => z.obj 1) hg).symm.trans ?_
    refine (congrArg vertexFam (?_ : (nerve (JoinFam L)).δ 0 _ = _)).trans
      (congrArg vertexFam (forget_module Y))
    refine (δ_zero_component _ _).trans ?_
    refine (congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm P))
      (ι₁_modulePairCocone f hf Y.2)).trans ?_
    exact const_app_vertex _ _
  subst hS hT
  refine ⟨g, fun a ha => ?_, hg⟩
  have hi : ComposableArrows.mk₁ ((JoinFam.index L).map g) =
      ComposableArrows.mk₁ (TwoPointed.toPoint.{u}.ι.app P).hom.right := by
    refine (nerveMap_app_mk₁ (JoinFam.index L) g).symm.trans ?_
    refine (congrArg ((JoinFam.proj L).app _) hg).symm.trans ?_
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    refine (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (modulePairCocone_comp f hf)).trans (Category.assoc _ _ _).symm))).trans ?_
    refine (SSet.yonedaEquiv_comp _ _).trans ?_
    exact (congrArg (semiInertArrows.target.app _)
      (component_nerveHomotopy TwoPointed.toPoint.ι P)).trans (nerveMap_app_mk₁ _ _)
  obtain ⟨h₀, h₁, hi'⟩ := (mk₁_eq_mk₁_iff _ _).1 hi
  have e := congrFun hi' a
  exact Option.some_ne_none _ (e.symm.trans ha)

/-- The value of a pair of modules at a point of the image is at least the member there. -/
theorem objectValue_le_value (P : TwoPointed.{u}) (i : Fin 2) (j : Fin P.right.card)
    (h : P.hom i = some j) : objectValue X i ≤ value (pairVertex X.1.1) (Arrow.mk P.hom) j :=
  memOr_le_value (pairVertex X.1.1) (Arrow.mk P.hom) i j h

/-- The values of a pair of modules are at most the join of the two members. -/
theorem value_le_sup (P : TwoPointed.{u}) (j : Fin P.right.card) :
    value (pairVertex X.1.1) (Arrow.mk P.hom) j ≤ objectValue X 0 ⊔ objectValue X 1 := by
  refine value_le _ (Arrow.mk P.hom) j (le_of_eq_of_le (base_pairVertex_over X.1)
    ((le_objectValue X 0).trans le_sup_left)) fun i _ => ?_
  have key : ∀ i : Fin 2, objectValue X i ≤ objectValue X 0 ⊔ objectValue X 1 :=
    Fin.forall_fin_two.2 ⟨le_sup_left, le_sup_right⟩
  exact key i

include hf in
/-- The target of an edge over the fold is above both members. -/
theorem sup_le_moduleValue : objectValue X 0 ⊔ objectValue X 1 ≤ moduleValue Y := by
  let P : TwoPointed.{u} := TwoPointed.cuts.obj (op (DeltaN.of fun _ => ⦋0⦌))
  obtain ⟨g, hg, -⟩ := exists_component_modulePairCocone f hf P
  have key : ∀ (i : Fin 2) (j : Fin P.right.card), P.hom i = some j →
      objectValue X i ≤ moduleValue Y := fun i j hij => by
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (hg j)
    exact (objectValue_le_value P i j hij).trans (g.2 j b hb)
  exact sup_le (key 0 _ rfl) (key 1 _ rfl)

/-- The cocone of an edge to the join of the two members has coCartesian edges. -/
theorem isCoCartesianEdge_component_modulePairCocone
    (hY : moduleValue Y = objectValue X 0 ⊔ objectValue X 1) (P : TwoPointed.{u}) :
    IsCoCartesianEdge (JoinFam.proj L)
      (SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm P)) (𝟙 _) ≫
        modulePairCocone (JoinFam.proj L) A f hf)) := by
  obtain ⟨g, hg, e⟩ := exists_component_modulePairCocone f hf P
  rw [e]
  refine (JoinFam.isCoCartesianEdge_iff g).2 fun b => ?_
  have key : ∀ i : Fin 2, objectValue X i ≤
      JoinFam.push g.1 (fun j => value (pairVertex X.1.1) (Arrow.mk P.hom) j) b := fun i => by
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (P.prop.1 i)
    obtain ⟨b', hb'⟩ := Option.ne_none_iff_exists'.1 (hg j)
    obtain rfl : b' = b := Subsingleton.elim (α := Fin 1) _ _
    exact (objectValue_le_value P i j hj).trans (JoinFam.le_push g.1 (fun j : Fin P.right.card =>
      value (pairVertex X.1.1) (Arrow.mk P.hom) j) hb')
  exact le_of_eq_of_le hY (sup_le (key 0) (key 1))

/-- **The operadic colimit in a join-semilattice.**  The cocone of an edge over the fold is an
operadic colimit diagram exactly when its target is the join of the two members. -/
theorem isOperadicColimit_iff :
    IsOperadicColimit (nerveMap TwoPointed.cuts ≫ modulePair (JoinFam.proj L) A X)
        (nerveMap TwoPointed.cuts ▷ Δ[1] ≫ modulePairCocone (JoinFam.proj L) A f hf)
        ((moduleForget (JoinFam.proj L) A).app _ Y) ↔
      moduleValue Y = objectValue X 0 ⊔ objectValue X 1 := by
  have hι₀ : ι₀ ≫ nerveMap TwoPointed.cuts ▷ Δ[1] ≫ modulePairCocone (JoinFam.proj L) A f hf =
      nerveMap TwoPointed.cuts ≫ modulePair (JoinFam.proj L) A X :=
    (ι₀_comp_assoc _ _).trans (congrArg (_ ≫ ·) (ι₀_modulePairCocone f hf X.2))
  constructor
  · rintro ⟨-, σ, c, hσ₁, hσ, hσ₀, hc, -⟩
    refine le_antisymm ?_ (sup_le_moduleValue f hf)
    let P : TwoPointed.{u} := TwoPointed.cuts.obj (op (DeltaN.of fun _ => ⦋0⦌))
    let G : NDelta.{u} 1 ⊗ Δ[1] ⟶ nerve (JoinFam L) := NDelta.{u} 1 ◁ stdSimplex.δ 2 ≫ σ
    have hE : IsCoCartesianEdge (JoinFam.proj L)
        (SSet.yonedaEquiv (lift (SSet.const vertexZero) (𝟙 _) ≫ G)) := by
      refine (congrArg (fun φ => IsCoCartesianEdge _ (SSet.yonedaEquiv φ)) ?_).mpr (hσ vertexZero)
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ σ)
        ((lift_whiskerLeft _ _ _).trans (congrArg (lift _) (Category.id_comp _))))
    obtain ⟨S, T, g, hg⟩ := ComposableArrows.mk₁_surjective
      (SSet.yonedaEquiv (lift (SSet.const vertexZero) (𝟙 _) ≫ G) : ComposableArrows (JoinFam L) 1)
    have hS : S = ⟨P.right.card, fun j => value (pairVertex X.1.1) (Arrow.mk P.hom) j⟩ := by
      refine Eq.trans ?_ (vertexFam_modulePair X P)
      refine (congrArg (fun z : ComposableArrows (JoinFam L) 1 => z.obj 0) hg).symm.trans ?_
      refine congrArg vertexFam (?_ : (nerve (JoinFam L)).δ 1 _ = _)
      refine (δ_one_component G vertexZero).trans ?_
      have h : ι₀ ≫ G = nerveMap TwoPointed.cuts ≫ modulePair (JoinFam.proj L) A X := by
        refine Eq.trans ?_ ((congrArg (ι₀ ≫ ·) hσ₁).trans hι₀)
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ σ) (ι₀_whiskerLeft_δ_two _)).trans
          (Category.assoc _ _ _))
      exact (congrArg (fun φ => φ.app (op ⦋0⦌) vertexZero) h).trans
        (congrArg ((modulePair (JoinFam.proj L) A X).app _) (nerveMap_app_mk₀ TwoPointed.cuts _))
    have hT : T = ⟨1, fun _ => moduleValue Y⟩ := by
      refine (congrArg (fun z : ComposableArrows (JoinFam L) 1 => z.obj 1) hg).symm.trans ?_
      refine (congrArg vertexFam (?_ : (nerve (JoinFam L)).δ 0 _ = _)).trans
        (congrArg vertexFam (forget_module Y))
      refine (δ_zero_component G vertexZero).trans ?_
      have h : ι₁ ≫ G = ι₀ ≫ c ≫ (underlying (JoinFam.proj L)).ι := by
        refine Eq.trans ?_ (congrArg (ι₀ ≫ ·) hσ₀)
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ σ)
          (ι₀_whiskerLeft_δ_zero _)).symm.trans (Category.assoc _ _ _))
      exact (congrArg (fun φ => φ.app (op ⦋0⦌) vertexZero) h).trans
        (congrArg Subtype.val (eq_of_isColimitCocone_of_thin (J := JoinFam.Fibre L 1)
          (fun x y i => JoinFam.Fibre.ext (funext fun a => le_antisymm (i.hom.down a)
            (i.inv.down a))) (JoinFam.fibreIso 1).symm hc))
    subst hS hT
    rw [hg] at hE
    exact ((JoinFam.isCoCartesianEdge_iff g).1 hE (0 : Fin 1)).trans
      (JoinFam.push_le _ _ fun j _ => value_le_sup P j)
  · intro hY
    have := JoinFam.isSymmetricMonoidal_proj L
    refine (congrArg (fun p => IsOperadicColimit p _ _) hι₀).mp
      (isOperadicColimit_of_isSifted isSifted_nDelta_one
        (nerveMap TwoPointed.cuts ▷ Δ[1] ≫ modulePairCocone (JoinFam.proj L) A f hf) ?_ fun k => ?_)
    · exact (ι₁_comp_assoc _ _).trans ((congrArg (_ ≫ ·) (ι₁_modulePairCocone f hf Y.2)).trans
        (comp_const _ _))
    · obtain ⟨Z, rfl⟩ := nerveEquiv.symm.surjective k
      refine (congrArg (fun φ => IsCoCartesianEdge (JoinFam.proj L) (SSet.yonedaEquiv φ)) ?_).mpr
        (isCoCartesianEdge_component_modulePairCocone f hf hY (TwoPointed.cuts.obj Z))
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
      refine (lift_whiskerRight _ _ _).trans (congrArg (lift · _) ?_)
      exact (SSet.const_comp _ _).trans (congrArg SSet.const (nerveMap_app_mk₀ TwoPointed.cuts _))

end ModFam

end InfinityCat
