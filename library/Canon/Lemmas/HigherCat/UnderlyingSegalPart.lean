import Canon.Lemmas.HigherCat.HoPullbackEnds
import Canon.Lemmas.HigherCat.LoopingReplacement
import Canon.Lemmas.HigherCat.UnderlyingSegalComponents

/-!
# The underlying n-fold Segal space of a part

Let `Z` be a part of an n-uple simplicial space `X` that is a union of path components at every
level.  The underlying n-fold Segal space of `Z` is the part of that of `X` over `Z`: it consists of
the cells whose images in `X` lie in `Z`.

## Main results

* `HigherCat.isComponentwiseMono_underlyingSegal_map`
* `HigherCat.mem_range_underlyingSegal_map_iff`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

section Step

variable {n : ℕ} {S T : SimplicialObject (NUpleSimplicialSpace.{u} n)} (σ : T ⟶ S)
  (hσ : ∀ a K, IsComponentwiseMono ((σ.app a).app K)) (a : SimplexCategoryᵒᵖ)
  (K : (Fin n → SimplexCategory)ᵒᵖ)

include hσ

/-- A point of the step in the first direction lies in a union of path components as soon as the
point below does: the objects at its vertices are joined to those of the point below. -/
theorem mem_range_restrictObjects_map_iff (L : SimplexCategoryᵒᵖ)
    (x : ((((restrictObjects n).obj S).obj a).obj K).obj L) :
    x ∈ Set.range (((((restrictObjects n).map σ).app a).app K).app L) ↔
      ((((restrictObjectsι n).app S).app a).app K).app L x ∈
        Set.range (((σ.app a).app K).app L) := by
  have h' := isComponentwiseMono_restrictObjects_map σ hσ a K
  refine ⟨?_, fun hx => (h'.mem_range_iff (L := L.unop) x 0).2 ?_⟩
  · rintro ⟨z, rfl⟩
    exact ⟨_, congrArg (fun t => ((t.app a).app K).app L z)
      ((restrictObjectsι n).naturality σ).symm⟩
  · replace hx := ((hσ a K).mem_range_iff (L := L.unop) _ 0).1 hx
    rw [vertex, ← NatTrans.naturality_apply] at hx
    obtain ⟨hf, hg, e⟩ := restrictObjects_map_app_app S σ a K
    rw [e]
    refine (Supplements.mem_range_hoPullbackMap_iff hf hg ((hσ _ _).vertexPower a) ⦋0⦌ _).2
      ⟨hx, ?_⟩
    -- the objects at the vertices, in the directions of `K`
    have hp := π₀_mk_app_fst_eq (((((vertexMaps n).app S).app a).app K))
      ((vertexPower.obj a).map ((S.obj (op ⦋0⦌)).map (toZero K.unop).op)) (vertex (n := L.unop) x 0)
    have hv := ((hσ (op ⦋0⦌) K).vertexPower a).mem_range_of_π₀_mk_eq hp
    obtain ⟨t, ht⟩ := hv.1 (by
      obtain ⟨z, hz⟩ := hx
      refine ⟨((((vertexMaps n).app T).app a).app K).app _ z, ?_⟩
      refine (congrArg (fun t => ((t.app a).app K).app (op ⦋0⦌) z)
        ((vertexMaps n).naturality σ)).symm.trans ?_
      exact congrArg (((((vertexMaps n).app S).app a).app K).app (op ⦋0⦌)) hz)
    let φ : zeroIndex n ⟶ K.unop := fun i => SimplexCategory.const _ _ 0
    refine ⟨((vertexPower.obj a).map ((T.obj (op ⦋0⦌)).map φ.op)).app _ t, funext fun v => ?_⟩
    have hφ : (S.obj (op ⦋0⦌)).map (toZero K.unop).op ≫ (S.obj (op ⦋0⦌)).map φ.op = 𝟙 _ := by
      rw [← Functor.map_comp, ← op_comp, hom_zeroIndex_ext (φ ≫ toZero K.unop) (𝟙 _), op_id,
        CategoryTheory.Functor.map_id]
    refine (congrArg (fun u => u.app (op ⦋0⦌) (t v))
      ((σ.app (op ⦋0⦌)).naturality φ.op)).trans ?_
    refine (congrArg (((S.obj (op ⦋0⦌)).map φ.op).app (op ⦋0⦌)) (congrFun ht v)).trans ?_
    exact congrArg (fun u => u.app (op ⦋0⦌) ((hoPullback.snd
      ((((vertexMaps n).app S).app a).app K) ((vertexPower.obj a).map
        ((S.obj (op ⦋0⦌)).map (toZero K.unop).op))).app _ (vertex (n := L.unop) x 0) v)) hφ

end Step

/-- The maps of underlying n-fold Segal spaces that come from a union of path components are unions
of path components. -/
theorem isComponentwiseMono_underlyingSegal_map : ∀ (n : ℕ) {Z X : NUpleSimplicialSpace.{u} n}
    (ι : Z ⟶ X), (∀ K, IsComponentwiseMono (ι.app K)) →
      ∀ K, IsComponentwiseMono (((underlyingSegal n).map ι).app K)
  | 0, _, _, _, hι, K => hι K
  | 1, _, _, _, hι, K => hι K
  | n + 2, _, _, ι, hι, K =>
    isComponentwiseMono_underlyingSegal_map (n + 1)
      (((restrictObjects (n + 1)).map ((splitFirst (n + 1)).map ι)).app (op (K.unop 0)))
      (isComponentwiseMono_restrictObjects_map _
        (fun a κ => hι (op ((consFunctor (n + 1)).obj (a.unop, κ.unop)))) _)
      (op fun j => K.unop j.succ)

/-- **The underlying n-fold Segal space of a part is the part over it**: a cell of the underlying
n-fold Segal space of `X` comes from that of a union of path components of `X` exactly when its
image in `X` lies in this union. -/
theorem mem_range_underlyingSegal_map_iff : ∀ (n : ℕ) {Z X : NUpleSimplicialSpace.{u} n}
    (ι : Z ⟶ X), (∀ K, IsComponentwiseMono (ι.app K)) → ∀ K L
      (x : (((underlyingSegal n).obj X).obj K).obj L),
      x ∈ Set.range ((((underlyingSegal n).map ι).app K).app L) ↔
        (((underlyingSegalCounit n).app X).app K).app L x ∈ Set.range ((ι.app K).app L)
  | 0, _, _, _, _, _, _, _ => Iff.rfl
  | 1, _, _, _, _, _, _, _ => Iff.rfl
  | n + 2, Z, X, ι, hι, K, L, x => by
    have hσ : ∀ a κ, IsComponentwiseMono ((((splitFirst (n + 1)).map ι).app a).app κ) :=
      fun a κ => hι (op ((consFunctor (n + 1)).obj (a.unop, κ.unop)))
    let K' : (Fin (n + 1) → SimplexCategory)ᵒᵖ := op fun j => K.unop j.succ
    refine (mem_range_underlyingSegal_map_iff (n + 1)
      (((restrictObjects (n + 1)).map ((splitFirst (n + 1)).map ι)).app (op (K.unop 0)))
      (isComponentwiseMono_restrictObjects_map _ hσ _) K' L x).trans ?_
    refine (mem_range_restrictObjects_map_iff _ hσ _ K' L _).trans ?_
    -- the relabelling of the multi-index
    let τ := relabelFirst (n + 1) K.unop
    let τ' : (consFunctor (n + 1)).obj (K.unop 0, fun j => K.unop j.succ) ⟶ K.unop :=
      fun i => Fin.cases (𝟙 _) (fun _ => 𝟙 _) i
    have hτ : τ' ≫ τ = 𝟙 _ := funext fun i => by
      induction i using Fin.cases with
      | zero => exact Category.comp_id (𝟙 (K.unop 0))
      | succ i => exact Category.comp_id (𝟙 (K.unop i.succ))
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨(Z.map τ.op).app L z, ?_⟩
      refine (congrArg (fun t => t.app L z) (ι.naturality τ.op)).trans ?_
      exact congrArg ((X.map τ.op).app L) hz
    · rintro ⟨z, hz⟩
      refine ⟨(Z.map τ'.op).app L z, ?_⟩
      refine (congrArg (fun t => t.app L z) (ι.naturality τ'.op)).trans ?_
      refine (congrArg ((X.map τ'.op).app L) hz).trans ?_
      have h : X.map τ.op ≫ X.map τ'.op = 𝟙 _ := by
        rw [← X.map_comp, ← op_comp, hτ, op_id, X.map_id]
      exact congrArg (fun t => t.app L
        (((((restrictObjectsι (n + 1)).app ((splitFirst (n + 1)).obj X)).app (op (K.unop 0))).app
          K').app L ((((underlyingSegalCounit (n + 1)).app _).app K').app L x))) h

end HigherCat
