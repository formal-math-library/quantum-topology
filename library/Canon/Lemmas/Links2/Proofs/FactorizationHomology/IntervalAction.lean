import Canon.Bridge.Proofs.FactorizationHomology.Existence.Module

/-!
# The action along a collar is the official module structure

The proofs build the right action of the coefficients `A` on the value `M` of coherent data at a
surface `S` by attaching discs along a collar `c` (`FactorizationHomology.Bridge.FamPseudo`,
`intervalAction`), with an associator from the isotopy between two successive attachments
(`actAssoc`).  The official notion is the relation `FactorizationHomology.IsIntervalModuleOf`: the
right `A`-module category `M` is the value at `S` of the factorization homology with coefficients in
`A`, with the action given by attaching discs along `c`.

Whenever the proofs' data give a functor on all surfaces, its official action is the one of the
proofs and no other: a right action of `A` on `M` satisfies the official relation exactly when it is
equal to `intervalAction`, so that its associator is `actAssoc`.

## Main results

* `SendsAttachmentsTo.unique`: a functor determines the official action.
* `sendsAttachmentsTo_standardMap_iff`, `isIntervalModuleOf_moduleMap_iff`: the official action is
  `intervalAction`.
* `exists_actionAssocIso_eq`: its associator is `actAssoc`.
-/

universe w

open CategoryTheory MonoidalCategory InfinityCat FactorizationHomology FactorizationHomology.Bridge
  FactorizationHomology.Bridge.FamPseudo PrTensor PrTensor.PrOp PrTensor.PrOp.Fam Simplicial

noncomputable section

namespace Published2.Links.FactorizationHomology

variable {k : Type w} [CommRing k]

section Unique

/-- A functor of two variables is determined by the functor of pairs. -/
theorem uncurry₂_injective {A B D : Pr.{w, w, w + 1} k} :
    Function.Injective (uncurry₂ : (A.carrier ⥤ B.carrier ⥤ D.carrier) → _) := fun _ _ h =>
  Functor.uncurry_obj_injective (congrArg (pairFunctor A B ⋙ ·) h)

variable {A M : Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier]
  {α β : MonoidalRightAction A.carrier M.carrier}

/-- Two actions carried by the same 2-simplices have the same functor of two variables. -/
theorem CarriesRightAction.flip_eq {s₁ s₂ s₃ s₄ s₅ : (PrOp.{w} k) _⦋2⦌}
    (hα : letI := α; CarriesRightAction A M s₁ s₂ s₃ s₄ s₅)
    (hβ : letI := β; CarriesRightAction A M s₁ s₂ s₃ s₄ s₅) :
    (letI := α; MonoidalRightAction.curriedAction A.carrier M.carrier).flip =
      (letI := β; MonoidalRightAction.curriedAction A.carrier M.carrier).flip := by
  obtain ⟨_, _, ⟨_, a, ha, -⟩, -⟩ := hα
  obtain ⟨_, _, ⟨_, b, hb, -⟩, -⟩ := hβ
  exact uncurry₂_injective (congrArg Hom.multi (edge_injective
    (((δ_zero_triangle _ _ a).symm.trans (congrArg _ (ha.symm.trans hb))).trans
      (δ_zero_triangle _ _ b))))

/-- Five 2-simplices carry at most one right action. -/
theorem CarriesRightAction.unique {s₁ s₂ s₃ s₄ s₅ : (PrOp.{w} k) _⦋2⦌}
    (hα : letI := α; CarriesRightAction A M s₁ s₂ s₃ s₄ s₅)
    (hβ : letI := β; CarriesRightAction A M s₁ s₂ s₃ s₄ s₅) : α = β := by
  have E := CarriesRightAction.flip_eq hα hβ
  obtain @⟨⟨o, r, l, f, s, t⟩, hf, _, _, _, _, _, _, _, _, _, _⟩ := α
  obtain @⟨⟨o', r', l', f', s', t'⟩, hf', _, _, _, _, _, _, _, _, _, _⟩ := β
  obtain rfl : o = o' := funext₂ fun m a => congrArg (fun F => (F.obj m).obj a) E
  obtain rfl : @r = @r' := funext fun m => funext fun a => funext fun b => funext fun g =>
    eq_of_heq (congr_arg_heq (fun F => (F.obj m).map g) E)
  obtain rfl : @l = @l' := funext fun m => funext fun m' => funext fun g => funext fun a =>
    eq_of_heq (congr_arg_heq (fun F => (F.map g).app a) E)
  obtain rfl : @f = @f' := funext fun m => funext fun m' => funext fun a => funext fun a' =>
    funext fun g => funext fun h => (hf g h).trans (hf' g h).symm
  obtain ⟨_, _, hsα, huα⟩ := hα
  obtain ⟨_, _, hsβ, huβ⟩ := hβ
  obtain rfl : s = s' := funext fun m => funext fun a => funext fun b => Iso.ext
    (congrFun (congrArg (fun c => cellApp c (fun i : Fin 3 => match i with
      | 0 => m
      | 1 => a
      | 2 => b : (triple M A A).total)) (hsα.unique hsβ)) (0 : Fin 1))
  obtain rfl : t = t' := funext fun m => Iso.ext_inv
    (congrFun (congrArg (fun c => cellApp c (fun i : Fin 1 => match i with
      | 0 => m : (single M).total)) (huα.unique huβ)) (0 : Fin 1))
  rfl

/-- A functor on the oriented surfaces sends the attachments of discs along a collar to at most one
right action. -/
theorem SendsAttachmentsTo.unique {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k}
    {S : Surface.{w + 1} false} {c : Surface.plane.{w + 1} false ⟶ S}
    (hα : letI := α; SendsAttachmentsTo 𝔽 c A M) (hβ : letI := β; SendsAttachmentsTo 𝔽 c A M) :
    α = β :=
  CarriesRightAction.unique hα.choose_spec.1 hβ.choose_spec.1

end Unique

section Standard

variable {P : Surface.{w + 1} false → Prop}
  {V : FamPseudo k (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false) P}
  {A M : Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier] (Γ : V.PlaneMul A) (ι : V.InertIso)
  {S : Surface.{w + 1} false} (hM : V.HasValue S M) {c : Surface.plane.{w + 1} false ⟶ S}
  (hc : Surface.IsProperAtEnd c) (hP : ∀ T, P T) (hΓ : Γ.IsAlgebra ι)
  (α : MonoidalRightAction A.carrier M.carrier)

/-- The functor of the proofs sends the attachments of discs along the collar to a right action
exactly when this is the action of the proofs. -/
theorem sendsAttachmentsTo_standardMap_iff :
    (letI := α; SendsAttachmentsTo (standardMap Γ ι hM hc hP) c A M) ↔
      α = intervalAction Γ ι hM hc hΓ :=
  ⟨fun h => SendsAttachmentsTo.unique h (sendsAttachmentsTo_standardMap Γ ι hM hc hP hΓ),
    fun h => h ▸ sendsAttachmentsTo_standardMap Γ ι hM hc hP hΓ⟩

open MonoidalRightAction in
include hΓ in
/-- **The associator along a collar.** When the functor of the proofs sends the attachments of discs
along the collar to a right action, the action attaches the disc and its associator is that of the
proofs. -/
theorem exists_actionAssocIso_eq
    (h : letI := α; SendsAttachmentsTo (standardMap Γ ι hM hc hP) c A M) :
    ∃ e : ∀ m a, m ⊙ᵣ a = ((actFunctor Γ hM hc).obj m).obj a, ∀ m a b,
      (αᵣ m a b).hom = eqToHom (e m (a ⊗ b)) ≫ (actAssoc Γ ι hM hc m a b).hom ≫
        eqToHom (by rw [e, e]) := by
  obtain rfl := (sendsAttachmentsTo_standardMap_iff Γ ι hM hc hP hΓ α).1 h
  exact ⟨fun _ _ => rfl, fun m a b => ((Category.id_comp _).trans (Category.comp_id _)).symm⟩

end Standard

variable {V : DiskPseudo.{w} k} (hV : V.HasProjections) (hF : V.IsFusing) {A : Pr.{w, w, w + 1} k}
  [MonoidalCategory A.carrier] [BraidedCategory A.carrier] {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
  (hθ : TensorCat.IsTwist θ) (Γ : (extendedData hV).PlaneMul A) (ι : (extendedData hV).InertIso)
  (hΓ : Γ.IsAlgebra ι) (hb : Γ.IsBalanced ι θ) {S : Surface.{w + 1} false} [Small.{w} S]
  {c : Surface.plane.{w + 1} false ⟶ S} (hc : Surface.IsProperAtEnd c)
  (α : MonoidalRightAction A.carrier (moduleValue hV S).carrier)

include hF hθ hb in
/-- **The action along a collar.** For the factorization homology of the proofs with coefficients in
a balanced braided monoidal category, a right action on the value at a surface is the official
module structure of the collar exactly when it is the action of the proofs. -/
theorem isIntervalModuleOf_moduleMap_iff :
    (letI := α; IsIntervalModuleOf (moduleMap hV Γ ι hc) c A θ (moduleValue hV S)) ↔
      α = intervalAction Γ ι (hasValue_moduleValue hV S) hc hΓ :=
  have key := isIntervalModuleOf_moduleMap hV hF hθ Γ ι hΓ hb hc
  ⟨fun h => SendsAttachmentsTo.unique h.2.1 key.2.1, fun h => h ▸ key⟩

end Published2.Links.FactorizationHomology

end
