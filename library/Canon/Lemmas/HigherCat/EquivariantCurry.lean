import Canon.Lemmas.HigherCat.EquivariantPairing

/-!
# Maps to the space of equivariant maps

Maps from a simplicial set `W` to the simplicial set of equivariant maps from `S` to `K` are the
pairings `W × S ⟶ K` that are equivariant in the second argument.

## Main definitions

* `HigherCat.equivariantHom.curryEquiv`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

universe u

namespace HigherCat

variable (G : SSet.{u}) [MonObj G] {W W' S K K' : SSet.{u}} [ModObj G S] [ModObj G K] [ModObj G K']

/-- A pairing is equivariant in its second argument. -/
def IsEquivariantPairing (p : W ⊗ S ⟶ K) : Prop :=
  ∀ (c : SimplexCategoryᵒᵖ) (w : W.obj c) (g : G.obj c) (s : S.obj c),
    p.app c (w, smulApp G S g s) = smulApp G K g (p.app c (w, s))

/-- The pairing of a map to the space of equivariant maps. -/
def equivariantHom.uncurry (z : W ⟶ (equivariantHom G S K).toSSet) : W ⊗ S ⟶ K where
  app c := ↾fun p => (z.app c p.1).1.app c (𝟙 c) p.2
  naturality c d θ := by
    ext ⟨w, s⟩
    have h₁ : z.app d (W.map θ w) = (equivariantHom G S K).toSSet.map θ (z.app c w) :=
      NatTrans.naturality_apply z θ w
    refine (congrArg (fun a : (equivariantHom G S K).toSSet.obj d => a.1.app d (𝟙 d) (S.map θ s))
      h₁).trans ?_
    refine Eq.trans ?_ (congrArg (fun f => f s) ((z.app c w).1.naturality θ (𝟙 c)))
    exact congrArg (fun b => (z.app c w).1.app d b (S.map θ s))
      ((Category.comp_id θ).trans (Category.id_comp θ).symm)

/-- **Maps to the space of equivariant maps are the pairings that are equivariant in the second
argument.** -/
def equivariantHom.curryEquiv : {p : W ⊗ S ⟶ K // IsEquivariantPairing G p} ≃
    (W ⟶ (equivariantHom G S K).toSSet) where
  toFun p := equivariantHom.curry G p.1 p.2
  invFun z := ⟨equivariantHom.uncurry G z, fun c w g s => (z.app c w).2 c (𝟙 c) g s⟩
  left_inv p := by
    refine Subtype.ext ?_
    ext c ⟨w, s⟩
    exact congrArg (fun a => p.1.app c (a, s)) (Functor.map_id_apply W c w)
  right_inv z := by
    ext n w
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext s
    have h₁ : z.app c (W.map b w) = (equivariantHom G S K).toSSet.map b (z.app n w) :=
      NatTrans.naturality_apply z b w
    refine (congrArg (fun a : (equivariantHom G S K).toSSet.obj c => a.1.app c (𝟙 c) s)
      h₁).trans ?_
    exact congrArg (fun a => (z.app n w).1.app c a s) (Category.comp_id b)

end HigherCat
