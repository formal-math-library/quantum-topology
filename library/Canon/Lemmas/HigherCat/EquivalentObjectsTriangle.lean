import Canon.HigherCat.DwyerKan
import Canon.HigherCat.UnderlyingSegal
import Canon.Lemmas.HigherCat.ArrowEnds
import Canon.Lemmas.HigherCat.ArrowVertex

/-!
# A composable pair through an equivalent object

If two objects `x` and `y` of a 2-fold simplicial space are equivalent, then 1-morphisms from `x` to
`y` and back compose to one equivalent to the identity of `x`.  So a property of 1-morphisms that is
carried along the 2-morphisms, if it holds for the composite, holds for the identity of `x`.

## Main results

* `HigherCat.exists_triangle_of_isEquivalentObj`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

open NUpleSimplicialSpace

/-- An arrow of a simplicial space gives a cell of the level `1`, whose ends lie in the path
components of the ends of the arrow. -/
theorem exists_cell_of_homSpace {W : NUpleSimplicialSpace.{u} (0 + 1)} {f g : W.Obj}
    (a : (W.homSpace f g).Obj) :
    ∃ (L : Fin (0 + 1) → SimplexCategory) (α β : zeroIndex (0 + 1) ⟶ L)
      (c : (W.obj (op L)) _⦋0⦌), (α 0).toOrderHom 0 ≤ (β 0).toOrderHom 0 ∧
        SSet.π₀.mk ((W.map α.op).app _ c) = SSet.π₀.mk f ∧
          SSet.π₀.mk ((W.map β.op).app _ c) = SSet.π₀.mk g := by
  let K : Fin 0 → SimplexCategory := zeroIndex 0
  let e : zeroIndex (0 + 1) ⟶ (consFunctor 0).obj (⦋0⦌, K) :=
    fun i => Fin.cases (𝟙 ⦋0⦌) (fun j => j.elim0) i
  have he : e ≫ toZero _ = 𝟙 _ := hom_zeroIndex_ext _ _
  have hmap {L L' : Fin (0 + 1) → SimplexCategory} (φ : zeroIndex (0 + 1) ⟶ L) (ψ : L ⟶ L')
      (c : (W.obj (op L')) _⦋0⦌) : (W.map φ.op).app _ ((W.map ψ.op).app _ c) =
        (W.map (φ ≫ ψ).op).app _ c := by
    rw [op_comp, W.map_comp]
    rfl
  have key (j : Fin 2) : SSet.π₀.mk ((W.map (e ≫ consEnd K j).op).app _ (W.homSpaceCell a)) =
      SSet.π₀.mk (![f, g] j) := by
    have h := congrArg (SSet.mapπ₀ (W.map e.op)) (W.π₀_mk_map_homSpaceCell a j)
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hmap, hmap, he, op_id, W.map_id] at h
    exact h
  exact ⟨_, e ≫ consEnd K 0, e ≫ consEnd K 1, W.homSpaceCell a, Fin.zero_le _, key 0, key 1⟩

variable {X : NUpleSimplicialSpace.{u} (1 + 1)} {x y : X.Obj}
  {p : ((X.curry _⦋1⦌).obj (op (zeroIndex 1))) _⦋0⦌ → Prop}

/-- A property of 1-morphisms that the 2-morphisms carry from their sources to their targets holds
for all 1-morphisms equivalent to one with the property. -/
theorem of_isEquivalentObj_homSpace (hp : ∀ a b, SSet.π₀.mk a = SSet.π₀.mk b → p a → p b)
    (hc : ∀ (L : Fin 1 → SimplexCategory) (α β : zeroIndex 1 ⟶ L)
      (c : ((X.curry _⦋1⦌).obj (op L)) _⦋0⦌), (α 0).toOrderHom 0 ≤ (β 0).toOrderHom 0 →
        p (((X.curry _⦋1⦌).map α.op).app _ c) → p (((X.curry _⦋1⦌).map β.op).app _ c))
    {f g : (X.homSpace x y).Obj} (h : IsEquivalentObj (X.homSpace x y) f g)
    (hf : p (arrowVertex f)) : p (arrowVertex g) := by
  obtain ⟨u, -, -⟩ := h
  obtain ⟨a, -⟩ := Quot.exists_rep u
  obtain ⟨L, α, β, c, hαβ, hα, hβ⟩ := exists_cell_of_homSpace a
  let F : X.homSpace x y ⟶ X.curry _⦋1⦌ := hoPullbackFunctor.fst _ _
  have hF (γ : zeroIndex 1 ⟶ L) (f' : (X.homSpace x y).Obj)
      (h : SSet.π₀.mk (((X.homSpace x y).map γ.op).app _ c) = SSet.π₀.mk f') :
      SSet.π₀.mk (((X.curry _⦋1⦌).map γ.op).app _ ((F.app (op L)).app _ c)) =
        SSet.π₀.mk (arrowVertex f') := by
    refine Eq.trans ?_ (congrArg (SSet.mapπ₀ (F.app (op (zeroIndex 1)))) h)
    exact congrArg (fun φ => SSet.π₀.mk (φ.app (op ⦋0⦌) c)) (F.naturality γ.op).symm
  exact hp _ _ (hF β g hβ) (hc L α β _ hαβ (hp _ _ (hF α f hα).symm hf))

/-- If two objects `x` and `y` are equivalent, some composable pair of 1-morphisms through `y` has a
composite with the same such properties as the identity of `x`. -/
theorem exists_triangle_of_isEquivalentObj (h : IsEquivalentObj X x y) :
    ∃ t : ((X.curry _⦋2⦌).obj (op (zeroIndex 1))) _⦋0⦌,
      SSet.π₀.mk (((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op).app _).app _ t) =
        SSet.π₀.mk ((X.map (toZero ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))).op).app _ y) ∧
      ∀ p : ((X.curry _⦋1⦌).obj (op (zeroIndex 1))) _⦋0⦌ → Prop,
        (∀ a b, SSet.π₀.mk a = SSet.π₀.mk b → p a → p b) →
        (∀ (L : Fin 1 → SimplexCategory) (α β : zeroIndex 1 ⟶ L)
          (c : ((X.curry _⦋1⦌).obj (op L)) _⦋0⦌), (α 0).toOrderHom 0 ≤ (β 0).toOrderHom 0 →
            p (((X.curry _⦋1⦌).map α.op).app _ c) → p (((X.curry _⦋1⦌).map β.op).app _ c)) →
        p (((X.curry.δ 1).app _).app _ t) → p (((X.curry.σ 0).app _).app _
          ((X.map (toZero ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))).op).app _ x)) := by
  obtain ⟨-, -, ⟨t, -, -, ht⟩, -⟩ := h
  refine ⟨witnessVertex t, ?_, fun p hp hc h => ?_⟩
  · refine (congrArg (SSet.mapπ₀ (snd _ _ ≫ fst _ _)) (π₀_mk_app_fst_eq _ _ t)).trans ?_
    exact congrArg SSet.π₀.mk (const_app_vertex
      ((X.map (toZero ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))).op).app (op ⦋0⦌) y)
        ((hoPullback.snd _ _).app (op ⦋0⦌) t))
  · rw [← arrowVertex_compComposite] at h
    have key : p (arrowVertex (X.idHom x)) := by
      have hg := Quot.eqvGen_exact ht
      refine (Equivalence.eqvGen_iff (r := fun f g : (X.homSpace x x).Obj =>
        p (arrowVertex f) ↔ p (arrowVertex g)) ⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩).1
          (hg.mono fun f g hfg => ⟨of_isEquivalentObj_homSpace hp hc hfg, ?_⟩) |>.1 h
      obtain ⟨u, v, h₁, h₂⟩ := hfg
      exact of_isEquivalentObj_homSpace hp hc ⟨v, u, h₂, h₁⟩
    rw [arrowVertex_idHom] at key
    exact (congrArg (fun z => p (((X.curry.σ 0).app _).app _ z)) (const_app_vertex
      ((X.map (toZero ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))).op).app (op ⦋0⦌) x) _)).mp key

end HigherCat
