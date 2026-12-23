import Canon.Lemmas.InfinityCat.CommutativeModuleReading.Basic
import Canon.Lemmas.InfinityCat.CommutativeModules.Values

/-!
# Modules from their values at the semi-inert maps

An object of the infinity-category of modules over a commutative algebra, over the pointed set
`⟨k⟩`, has a value at each semi-inert map out of `⟨k⟩`.  Conversely each diagram on these maps that
takes inert maps to coCartesian edges comes from a module over an algebra, whose values at the null
maps are the algebra.

## Main results

* `InfinityCat.commutativeModulesOver.exists_valuesOver_eq`: a diagram on the semi-inert maps is the
  diagram of values of a module over an algebra.
* `InfinityCat.PrLTensor.exists_valuesDiagram_eq`: the same for the infinity-categories of a module
  in presentable infinity-categories.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace SemiInertFrom

variable {k : ℕ}

/-- A null map is determined by its target. -/
theorem nullMap_obj_right (a : SemiInertFrom.{u} k) (ha : FinPtd.IsNull a.obj.hom) :
    (nullMap.{u} k).obj a.obj.right = a := by
  obtain ⟨⟨l, r, β⟩, p⟩ := a
  obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : β = fun _ => none := funext ha
  rfl

/-- A chain of null maps is determined by its targets. -/
theorem nullMap_target {d : SimplexCategoryᵒᵖ} (y : (nerve (SemiInertFrom.{u} k)).obj d)
    (hy : (nerveMap (SemiInertOver.toArrows _)).app d y ∈ semiInertArrows.null.obj d) :
    (nerveMap (nullMap.{u} k)).app d (semiInertArrows.target.app d
      ((nerveMap (SemiInertOver.toArrows _)).app d y)) = y := by
  let F : ComposableArrows (SemiInertFrom.{u} k) d.unop.len :=
    (nerveMap (nullMap.{u} k)).app d (semiInertArrows.target.app d
      ((nerveMap (SemiInertOver.toArrows _)).app d y))
  have h : ∀ i, F.obj i = y.obj i := fun i => nullMap_obj_right _ (hy i)
  refine CategoryTheory.Functor.ext (F := F) h fun i j f => ?_
  refine (ObjectProperty.ι _).map_injective ?_
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, eqToHom_map, eqToHom_map]
  refine CommaMorphism.ext (Subsingleton.elim _ _) ?_
  rw [Comma.comp_right, Comma.comp_right, Comma.eqToHom_right, Comma.eqToHom_right]
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

end SemiInertFrom

/-- **Modules from values**: a diagram on the semi-inert maps out of `⟨k⟩` that takes inert maps to
coCartesian edges is the diagram of values of a module over an algebra. -/
theorem commutativeModulesOver.exists_valuesOver_eq {C : SSet.{u}} {q : C ⟶ NFin.{u}} {k : ℕ}
    (D : nerve (SemiInertFrom.{u} k) ⟶ C)
    (hD : D ≫ q = nerveMap (SemiInertOver.toArrows _) ≫ semiInertArrows.target)
    (hi : ∀ e : (nerve (SemiInertFrom.{u} k)) _⦋1⦌, NFin.IsInertEdge (q.app _ (D.app _ e)) →
      IsCoCartesianEdge q (D.app _ e)) :
    ∃ (A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌)
      (X : (commutativeModulesOver q A : SSet.{u}) _⦋0⦌)
      (hX : (commutativeModulesOver.proj q A).app _ X = NFin.pt k),
      commutativeModulesOver.valuesOver X (σ := ComposableArrows.mk₀ (FinPtd.of k)) hX = D := by
  have hs : IsOperadMap (𝟙 NFin.{u}) q (nerveMap (SemiInertFrom.nullMap k) ≫ D) := by
    have h : (nerveMap (SemiInertFrom.nullMap k) ≫ D) ≫ q = 𝟙 _ := by
      rw [Category.assoc, hD]
      rfl
    refine ⟨h, fun e he => ?_⟩
    have he' : NFin.IsInertEdge (q.app _ ((nerveMap (SemiInertFrom.nullMap k) ≫ D).app _ e)) :=
      (congrArg (fun φ : NFin.{u} ⟶ NFin.{u} => NFin.IsInertEdge (φ.app _ e)) h).mpr he.1
    exact ⟨he', hi _ he'⟩
  let Ψ : (matchedPairs (SSet.const (NFin.pt.{u} k) : Δ[0] ⟶ NFin.{u}) semiInertArrows.source :
      SSet.{u}) ⟶ C := SemiInertFrom.fromPairs ≫ D
  have hΨ (d) (p : (matchedPairs (SSet.const (NFin.pt.{u} k) : Δ[0] ⟶ NFin.{u})
      semiInertArrows.source : SSet.{u}).obj d) : q.app d (Ψ.app d p) =
        semiInertArrows.target.app d p.1.2 := by
    refine (congrArg (fun φ => φ.app d (SemiInertFrom.fromPairs.app d p)) hD).trans ?_
    exact congrArg (semiInertArrows.target.app d) (SemiInertFrom.arrows_fromPairs p)
  let F := commutativeModules.ofValues hs Ψ
    (by
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_
      exact hΨ d p)
    (fun d p hp => by
      refine congrArg (D.app d) ?_
      rw [← SemiInertFrom.arrows_fromPairs] at hp
      refine (SemiInertFrom.nullMap_target _ hp).symm.trans ?_
      refine congrArg ((nerveMap (SemiInertFrom.nullMap k)).app d) ?_
      exact congrArg (semiInertArrows.target.app d) (SemiInertFrom.arrows_fromPairs p))
    (fun x p _ hp => hi _ (by
      change NFin.IsInertEdge (q.app _ (Ψ.app _ p))
      rw [hΨ]
      exact hp))
  have hF : F ≫ commutativeModulesOver.proj q _ = SSet.const (NFin.pt k) :=
    commutativeModules.ofValues_proj hs Ψ _ _ _
  refine ⟨_, SSet.yonedaEquiv F, ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp, hF]
    exact yonedaEquiv_const _
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_
    let v := (SemiInertOver.toSimplex (ComposableArrows.mk₀ (FinPtd.of.{u} k))).app d y
    let t := (nerveMap (SemiInertOver.toArrows (ComposableArrows.mk₀ (FinPtd.of.{u} k)))).app d y
    have ht : (SSet.const (NFin.pt.{u} k) : Δ[0] ⟶ NFin.{u}).app d v =
        semiInertArrows.source.app d t :=
      CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl
    have hF' : (SSet.yonedaEquiv.symm (SSet.yonedaEquiv F)).app d v = F.app d v := by
      rw [Equiv.symm_apply_apply]
    refine (commutativeModules.value_congr (congrArg Subtype.val hF') rfl _).trans
      ((commutativeModules.value_ofValues hs Ψ _ _ _ v t ht _).trans ?_)
    refine congrArg (D.app d) (SemiInertFrom.eq_of_arrows_eq ?_)
    exact SemiInertFrom.arrows_fromPairs _

/-- The semi-inert maps out of a set are the same in every universe. -/
theorem SemiInertFrom.isIso_liftedNerveMap_changeUniverse (k : ℕ) :
    IsIso (liftedNerveMap (SemiInertOver.changeUniverse.{u + 1, u}
      (ComposableArrows.mk₀ (FinPtd.of.{u} k)))) :=
  isIso_liftedNerveMap _ (SemiInertOver.changeUniverse.{u, u + 1}
    (ComposableArrows.mk₀ (FinPtd.of.{u + 1} k))) rfl rfl

/-- A diagram in `Pr^L` on the semi-inert maps out of `⟨k⟩` that takes inert maps to coCartesian
edges gives the infinity-categories of a module over an algebra of `Pr^L`. -/
theorem PrLTensor.exists_valuesDiagram_eq {k : ℕ}
    (t : SSet.uliftFunctor.{u + 1, u}.obj (nerve (SemiInertFrom.{u} k)) ⟶ PrLTensor.{w, u})
    (ht : t ≫ PrLTensor.proj = SSet.uliftFunctor.{u + 1, u}.map
      (nerveMap (SemiInertOver.toArrows _) ≫ semiInertArrows.target) ≫ NFin.ofULift)
    (hi : ∀ e, NFin.IsInertEdge (PrLTensor.proj.app (op ⦋1⦌) (t.app _ e)) →
      IsCoCartesianEdge PrLTensor.proj.{w, u} (t.app _ e)) :
    ∃ (B : (operadAlgebras (𝟙 NFin.{u + 1}) PrLTensor.proj.{w, u} : SSet.{u + 1}) _⦋0⦌)
      (X : (commutativeModulesOver PrLTensor.proj.{w, u} B : SSet.{u + 1}) _⦋0⦌)
      (hX : (commutativeModulesOver.proj PrLTensor.proj.{w, u} B).app _ X = NFin.pt k),
      PrLTensor.valuesDiagram (σ := ComposableArrows.mk₀ (FinPtd.of k)) X hX =
        t ≫ PrLTensor.inclusion ≫ CatInftyTimes.product := by
  let L : SSet.uliftFunctor.{u + 1, u}.obj (nerve (SemiInertFrom.{u} k)) ⟶
      nerve (SemiInertFrom.{u + 1} k) :=
    liftedNerveMap (SemiInertOver.changeUniverse.{u + 1, u}
      (ComposableArrows.mk₀ (FinPtd.of.{u} k)))
  have : IsIso L := SemiInertFrom.isIso_liftedNerveMap_changeUniverse k
  obtain ⟨B, X, hX, h⟩ := commutativeModulesOver.exists_valuesOver_eq (inv L ≫ t)
    (by rw [Category.assoc, ht, IsIso.inv_comp_eq]; rfl) fun e => hi _
  refine ⟨B, X, hX, ?_⟩
  refine (congrArg (L ≫ · ≫ PrLTensor.inclusion ≫ CatInftyTimes.product) h).trans ?_
  rw [Category.assoc, IsIso.hom_inv_id_assoc]

end InfinityCat
