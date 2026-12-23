import Canon.InfinityCat.FinPointedSmash
import Canon.InfinityCat.SymmetricMonoidal

/-!
# Segal's category `Γ` and the skeletal category of pointed finite sets

The library has two descriptions of the category of pointed finite sets: Segal's category `Γ`
of the sets `⟨m⟩ = {0, …, m}` pointed at `0`, `HigherCat.SegalGamma`, over which symmetric
monoidal fold Segal spaces are defined, and the skeletal category `InfinityCat.FinPtd` of the
sets `{*, 1, …, n}`, whose nerve is the base `InfinityCat.NFin` of symmetric monoidal
∞-categories.  The functor `InfinityCat.FinPtd.ofGamma` from the first to the second is an
isomorphism of categories: it has an inverse, and so its nerve is an isomorphism from the
nerve of `Γ` to the nerve of pointed finite sets.  It sends the Segal morphisms `γ_β` of `Γ` to
the pointed maps `ρ^β`.

## Main definitions and results

* `InfinityCat.FinPtd.toGamma`: the inverse functor.
* `InfinityCat.FinPtd.ofGamma_comp_toGamma`, `InfinityCat.FinPtd.toGamma_comp_ofGamma`: the
  two composites are the identity functors.
* `InfinityCat.FinPtd.isIso_nerveMap_ofGamma`: the nerve of `ofGamma` is an isomorphism.
* `InfinityCat.FinPtd.ofGamma_map_segalMorphism`: `ofGamma` sends `γ_β` to `ρ^β`.
-/

universe u

open CategoryTheory Simplicial

namespace InfinityCat

namespace FinPtd

/-- The pointed map of `⟨m⟩ = {0, …, m}` to `⟨k⟩` given by a function from `{1, …, m}` to
`{*, 1, …, k}`: the base point `0` goes to `0`, and the element `i + 1` goes to `0` if the
point with number `i` goes to the base point and to `j + 1` if it goes to the point with
number `j`. -/
def gammaHom {m k : ℕ} (α : Fin m → Option (Fin k)) :
    @Quiver.Hom HigherCat.SegalGamma _ m k :=
  InducedCategory.homMk
    { toFun := Fin.cases 0 fun i => (α i).elim 0 Fin.succ
      map_point := rfl }

/-- The value of `gammaHom α` at the element `i + 1`. -/
theorem gammaHom_succ {m k : ℕ} (α : Fin m → Option (Fin k)) (i : Fin m) :
    (gammaHom α).hom.toFun i.succ = (α i).elim 0 Fin.succ :=
  rfl

/-- The functor from the skeletal category of pointed finite sets to Segal's category `Γ`
that is inverse to `FinPtd.ofGamma`: it sends `{*, 1, …, n}` to `⟨n⟩`. -/
def toGamma : FinPtd.{u} ⥤ HigherCat.SegalGamma where
  obj n := n.card
  map α := gammaHom α
  map_id n := by
    apply InducedCategory.hom_ext
    apply Pointed.Hom.ext
    funext j
    refine Fin.cases rfl (fun i => rfl) j
  map_comp α β := by
    apply InducedCategory.hom_ext
    apply Pointed.Hom.ext
    funext j
    refine Fin.cases rfl (fun i => ?_) j
    change ((α i).bind β).elim 0 Fin.succ =
      (gammaHom β).hom.toFun ((gammaHom α).hom.toFun i.succ)
    rw [gammaHom_succ]
    cases α i with
    | none => rfl
    | some x => rfl

/-- The functor `FinPtd.ofGamma` followed by `FinPtd.toGamma` is the identity of Segal's
category `Γ`. -/
theorem ofGamma_comp_toGamma : ofGamma.{u} ⋙ toGamma.{u} = 𝟭 HigherCat.SegalGamma := by
  refine CategoryTheory.Functor.hext (fun m => rfl) fun m k f => heq_of_eq ?_
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext j
  refine Fin.cases f.hom.map_point.symm (fun i => ?_) j
  change (if h : f.hom.toFun i.succ = 0 then none
    else some ((f.hom.toFun i.succ).pred h)).elim 0 Fin.succ = f.hom.toFun i.succ
  by_cases h : f.hom.toFun i.succ = 0
  · rw [dif_pos h]
    exact h.symm
  · rw [dif_neg h]
    exact Fin.succ_pred _ h

/-- The functor `FinPtd.toGamma` followed by `FinPtd.ofGamma` is the identity of the skeletal
category of pointed finite sets. -/
theorem toGamma_comp_ofGamma : toGamma.{u} ⋙ ofGamma.{u} = 𝟭 FinPtd.{u} := by
  refine CategoryTheory.Functor.hext (fun n => rfl) ?_
  rintro ⟨m⟩ ⟨k⟩ α
  refine heq_of_eq (funext fun i : Fin m => ?_)
  change (if h : (gammaHom α).hom.toFun i.succ = 0 then none
    else some (((gammaHom α).hom.toFun i.succ).pred h)) = α i
  cases hα : α i with
  | none =>
    have h0 : (gammaHom α).hom.toFun i.succ = 0 :=
      (gammaHom_succ α i).trans (congrArg (fun o : Option (Fin k) => o.elim 0 Fin.succ) hα)
    rw [dif_pos h0]
  | some x =>
    have h1 : (gammaHom α).hom.toFun i.succ = x.succ :=
      (gammaHom_succ α i).trans (congrArg (fun o : Option (Fin k) => o.elim 0 Fin.succ) hα)
    have h0 : ¬ (gammaHom α).hom.toFun i.succ = 0 := by
      rw [h1]
      exact Fin.succ_ne_zero x
    rw [dif_neg h0]
    exact congrArg some ((Fin.pred_eq_iff_eq_succ h0).2 h1)

/-- The nerve of Segal's category `Γ` is isomorphic to the nerve of the skeletal category of
pointed finite sets, through the nerve of the functor `FinPtd.ofGamma`. -/
theorem isIso_nerveMap_ofGamma : IsIso (nerveMap ofGamma.{0}) :=
  ⟨nerveMap toGamma.{0}, congrArg nerveMap ofGamma_comp_toGamma.{0},
    congrArg nerveMap toGamma_comp_ofGamma.{0}⟩

/-- The functor `FinPtd.ofGamma` sends the Segal morphism `γ_β` of `Γ` to the pointed map
`ρ^β`. -/
theorem ofGamma_map_segalMorphism (m : ℕ) (β : Fin m) :
    ofGamma.{u}.map (HigherCat.SegalGamma.segalMorphism m β) = FinPtd.rho.{u} m β := by
  refine funext fun i : Fin m => ?_
  have key : (HigherCat.SegalGamma.segalMorphism m β).hom.toFun i.succ =
      if i = β then (1 : Fin 2) else 0 := by
    change (if (i.succ : Fin (m + 1)).val = β.succ.val then (1 : Fin 2) else 0) = _
    by_cases hi : i = β
    · rw [if_pos hi, if_pos (by rw [hi])]
    · rw [if_neg hi, if_neg fun h => hi (Fin.succ_injective _ (Fin.ext h))]
  change (if h : (HigherCat.SegalGamma.segalMorphism m β).hom.toFun i.succ = 0 then none
    else some (((HigherCat.SegalGamma.segalMorphism m β).hom.toFun i.succ).pred h)) =
    if i = β then some (0 : Fin 1) else none
  by_cases hi : i = β
  · have h1 : (HigherCat.SegalGamma.segalMorphism m β).hom.toFun i.succ = 1 :=
      key.trans (if_pos hi)
    rw [dif_neg (by rw [h1]; decide), if_pos hi]
    exact congrArg some (Subsingleton.elim _ _)
  · have h0 : (HigherCat.SegalGamma.segalMorphism m β).hom.toFun i.succ = 0 :=
      key.trans (if_neg hi)
    rw [dif_pos h0, if_neg hi]

end FinPtd

end InfinityCat
