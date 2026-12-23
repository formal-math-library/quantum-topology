import Canon.Lemmas.InfinityCat.FamiliesFromInitial
import Canon.Lemmas.InfinityCat.Proofs.PresheafOperad.FreeNerve

/-!
# The functor to free families

The end of the homotopy along free morphisms is a functor from families of infinity-categories to
families of presentable ones, which preserves coCartesian edges.

## Main result

* `InfinityCat.FreeFamily.exists_freeFunctor`
-/

universe w u v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet

noncomputable section

namespace InfinityCat.FreeFamily

open PresentableFamily (named subcategoryOf)
open CoherentNerve.FunctorAcross (full)

variable {A J : Type u} {L : A → CatFamily.{u}} {o : J → PresentableObj.{w, u}}

/-- The inclusion of the right side keeps the morphisms of families. -/
theorem underlying_right_map {X Y : (subcategoryOf o).Obj} (g : X ⟶ Y) :
    ((CoherentNerve.underlying (right L o)).map g).1 = g.1 := by
  have h := (congrArg (homEquiv' _ _) (CoherentNerve.underlying_map (right L o) g)).trans
    ((homEquiv' _ _).apply_symm_apply _)
  refine (homEquiv' (PresentableFamily.toCatFamily (named o X))
    (PresentableFamily.toCatFamily (named o Y))).injective ?_
  exact (congrArg Subtype.val ((subcategory L (named o)).homEquiv'_val _)).symm.trans
    ((congrArg Subtype.val h).trans (congrArg Subtype.val ((subcategoryOf o).homEquiv'_val g)))

/-- The pointed finite sets on the right side. -/
def atOne : FinPtd.{u} ⥤ FinPtd.{u} × Fin 2 :=
  Functor.prod' (𝟭 _) ((Functor.const _).obj 1)

/-- The right side lies over the pointed finite sets there. -/
theorem ofRight_comp_proj : ofRight L o ≫ proj L o = PrLTensorOf.proj o ≫ nerveMap atOne := by
  ext d S
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j h => heq_of_eq (Prod.ext ?_
    (Subsingleton.elim _ _))
  let p := CoherentNerve.edgePath (ULift.up.{u} i) (ULift.up j) (leOfHom h : i ≤ j)
  have h₁ := CoherentNerve.underlying_comp_map S (right L o) p
  exact congrArg CatFamily.index ((congrArg Subtype.val h₁).trans (underlying_right_map _))

instance : Mono (ofRight L o) :=
  have (d : SimplexCategoryᵒᵖ) : Mono ((ofRight L o).app d) :=
    (mono_iff_injective _).2 (right_injective d)
  NatTrans.mono_of_mono_app _

/-- An edge on the right side is coCartesian there if it is so among all families. -/
theorem isCoCartesianEdge_of_right {e : (PrLTensorOf o) _⦋1⦌}
    (he : IsCoCartesianEdge (proj L o) ((ofRight L o).app _ e)) :
    IsCoCartesianEdge (PrLTensorOf.proj o) e := by
  intro n σ₀ τ hτ hσ₀
  obtain ⟨σ, hσ, hσp⟩ := he n (σ₀ ≫ ofRight L o) (τ ≫ nerveMap atOne)
    ((congrArg (σ₀ ≫ ·) ofRight_comp_proj).trans (congrArg
      (fun f : (Λ[n + 2, 0] : SSet.{u}) ⟶ nerve FinPtd.{u} => f ≫ nerveMap atOne) hτ))
    (congrArg ((ofRight L o).app _) hσ₀)
  obtain ⟨P, rfl⟩ := exists_factor_right σ fun d b i => congrArg
    (fun f : _ ⟶ nerve (FinPtd.{u} × Fin 2) => ((f.app d b :
      ComposableArrows (FinPtd.{u} × Fin 2) d.unop.len).obj i).2) hσp
  refine ⟨P, ?_, ?_⟩
  · rw [← cancel_mono (ofRight L o), Category.assoc, hσ]
  · exact congrArg (· ≫ nerveMap (CategoryTheory.Prod.fst FinPtd.{u} (Fin 2)))
      ((congrArg (P ≫ ·) ofRight_comp_proj).symm.trans hσp)

variable (P : A → Σ n : ℕ, Fin n → J) (e : ∀ x, onLeft L (named o) x ⟶ onRight L (named o) (P x))

/-- **The free families depend functorially on the families on the left.** -/
theorem exists_freeFunctor
    (he : ∀ x, PresentableFamily.IsFreeHom.{w} (Y := named o (P x)) (e x).1)
    (hb : ∀ x, ComposableArrows.mk₁ ((base L (named o)).map (e x)) =
      ComposableArrows.mk₁ (X₀ := (FinPtd.of.{u} (L x).card, (0 : Fin 2)))
        (X₁ := (FinPtd.of.{u} (L x).card, 1)) (𝟙 _, homOfLE (Fin.zero_le 1))) :
    ∃ (Q : SimplicialNerve (full L).Obj ⟶ PrLTensorOf o)
      (G : SimplicialNerve (full L).Obj ⊗ Δ[1] ⟶ Total L o), Q ≫ PrLTensorOf.proj o = leftProj L o ∧
      G ≫ proj L o = sides (leftProj L o) ∧ ι₀ ≫ G = ofLeft L o ∧ ι₁ ≫ G = Q ≫ ofRight L o ∧
      (∀ x : A, SSet.yonedaEquiv (lift (SSet.const (CoherentNerve.vertexOf (C := (full L).Obj) x))
        (𝟙 Δ[1]) ≫ G) = (CoherentNerve.nerveEdge (e x)).edge) ∧
      ∀ f, IsCoCartesianEdge (proj L o) ((ofLeft L o).app _ f) →
        IsCoCartesianEdge (PrLTensorOf.proj o) (Q.app _ f) := by
  obtain ⟨G, h₀, hp, hG⟩ := exists_free_homotopy P e he hb
  obtain ⟨Q, hQ⟩ := exists_factor_right (ι₁ ≫ G) fun d b i => congrArg
    (fun f : _ ⟶ nerve (FinPtd.{u} × Fin 2) => ((f.app d b :
      ComposableArrows (FinPtd.{u} × Fin 2) d.unop.len).obj i).2) (congrArg (ι₁ ≫ ·) hp)
  refine ⟨Q, G, ?_, hp, h₀, hQ.symm, hG, fun f hf => isCoCartesianEdge_of_right (L := L) ?_⟩
  · have h := ((congrArg (Q ≫ ·) ofRight_comp_proj).symm.trans (congrArg (· ≫ proj L o) hQ)).trans
      (congrArg (ι₁ ≫ ·) hp)
    exact congrArg (· ≫ nerveMap (CategoryTheory.Prod.fst FinPtd.{u} (Fin 2))) h
  · refine (congrArg (fun r => IsCoCartesianEdge (proj L o) (r.app _ f)) hQ).mpr
      (isCoCartesianEdge_app_of_homotopy (p := proj L o) inferInstance G (fun b => ?_) f (h₀ ▸ hf))
    obtain ⟨x, rfl⟩ := CoherentNerve.exists_eq_vertexOf b
    exact (congrArg (IsCoCartesianEdge (proj L o)) (hG x)).mpr
      (isCoCartesianEdge_of_isFreeHom (he x))

end InfinityCat.FreeFamily
