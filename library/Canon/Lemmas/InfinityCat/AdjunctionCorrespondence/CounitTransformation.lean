import Canon.InfinityCat.LeftModules.CartesianAssociatedFunctor
import Canon.Lemmas.InfinityCat.PrLDuality.OppositeFamily
import Canon.Lemmas.InfinityCat.RelativeNerveCartesian

/-!
# The right adjoint associated to a relative nerve

Let a morphism `f : X ⟶ Y` of `I` act on the values of a diagram of quasicategories by a functor
with a right adjoint.  The counit of the adjunction is a transformation in the relative nerve from
the right adjoint to the inclusion of the value at `Y`, and its components are Cartesian, since
the counit arrows are terminal.  So the right adjoint is the functor associated to the relative
nerve as a Cartesian fibration (Lurie, *Higher topos theory*, Proposition 5.2.2.8).

## Main results

* `InfinityCat.Monadicity.exists_counitHom`: the transformation.
* `InfinityCat.Monadicity.isCartesianAssociatedFunctor_of_adjunction`: the associated functor.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.Monadicity

open Export (relativeNerve)

variable {I : Type u} [SmallCategory I] {F : I ⥤ SSet.{u}} {X Y : I} (f : X ⟶ Y)

/-- A transformation `ε` in the value at `Y` from a functor through the value at `X` to the
identity is a transformation in the relative nerve. -/
theorem exists_counitHom (g : F.obj Y ⟶ F.obj X) (ε : F.obj Y ⊗ Δ[1] ⟶ F.obj Y)
    (h₀ : ι₀ ≫ ε = g ≫ F.map f) (h₁ : ι₁ ≫ ε = 𝟙 _) :
    ∃ (L : F.obj Y ⊗ Δ[1] ⟶ relativeNerve F)
      (hL : L ≫ Export.relativeNerve.proj F = snd _ _ ≫ yonedaEquiv.symm (homEdge f)),
      ι₀ ≫ L = g ≫ valueIncl F X ∧ ι₁ ≫ L = valueIncl F Y ∧ pushEdge f (snd _ _) L hL = ε := by
  let v : Fin 2 → (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm
  let B : (F.obj Y ⊗ Δ[1] : SSet.{u}).Subcomplex := fibre (snd (F.obj Y) Δ[1]) (v 0)
  have hB : B.ι ≫ snd _ _ = const (v 0) := fibre_ι_comp _ _
  have hB' : (B.ι ≫ fst _ _) ≫ ι₀ = B.ι := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, ι₀_fst, Category.comp_id]
    · rw [hB, Category.assoc, ι₀_snd, comp_const]
  have hσ : ((B.ι ≫ fst _ _ ≫ g) ≫ valueIncl F X) ≫ Export.relativeNerve.proj F =
      const (v 0) ≫ yonedaEquiv.symm (homEdge f) := by
    rw [Category.assoc, valueIncl_proj, comp_const, const_comp]
    exact congrArg const (ComposableArrows.ext₀ rfl)
  have hpush : B.ι ≫ ε = pushEdge f (B.ι ≫ snd _ _) ((B.ι ≫ fst _ _ ≫ g) ≫ valueIncl F X)
      (hσ.trans (congrArg (· ≫ _) hB.symm)) := by
    refine Eq.trans ?_ ((pushEdge_zero f (B.ι ≫ fst _ _ ≫ g) hσ).symm.trans
      (pushLast_congr _ hB.symm rfl hσ _))
    exact (congrArg (· ≫ ε) hB'.symm).trans (by simp only [Category.assoc, h₀])
  obtain ⟨L, hL, hLB, hLε⟩ := exists_extension_over_last (yonedaEquiv.symm (homEdge f))
    (snd (F.obj Y) Δ[1]) (B := B) (fun k a ha => by
      by_contra h
      refine ha ((Subcomplex.mem_ofSimplex_obj_iff (v 0) _).2
        ⟨SimplexCategory.const _ _ 0, SSet.stdSimplex.ext _ _ fun i => ?_⟩)
      have hi : (stdSimplex.objEquiv a.2).toOrderHom i < Fin.last 1 :=
        ((stdSimplex.objEquiv a.2).toOrderHom.monotone (Fin.le_last i)).trans_lt
          (Fin.lt_last_iff_ne_last.2 h)
      exact ((Fin.lt_one_iff _).1 hi).symm) _ _ ε hpush
  refine ⟨L, hL, ?_, ?_, hLε⟩
  · have hι : Subcomplex.range (ι₀ : F.obj Y ⟶ _) ≤ B := range_le_fibre _ _ _ (ι₀_snd _)
    have h := congrArg (Subcomplex.lift ι₀ hι ≫ ·) hLB
    simpa only [← Category.assoc, Subcomplex.lift_ι, ι₀_fst, Category.id_comp] using h
  · obtain ⟨w, hw⟩ := exists_eq_comp_valueIncl (X := Y) (ι₁ ≫ L) (by
      rw [Category.assoc, hL, ← Category.assoc, ι₁_snd, const_comp]
      exact congrArg const (ComposableArrows.ext₀ rfl))
    have hw' : (w ≫ valueIncl F Y) ≫ Export.relativeNerve.proj F =
        const (v 1) ≫ yonedaEquiv.symm (homEdge f) := by
      rw [hw, Category.assoc, hL, ← Category.assoc, ι₁_snd]
    have hL' : (ι₁ ≫ L) ≫ Export.relativeNerve.proj F =
        (ι₁ ≫ snd _ _) ≫ yonedaEquiv.symm (homEdge f) := by
      rw [Category.assoc, hL, Category.assoc]
    have e : w = 𝟙 _ := (pushEdge_one f w hw').symm.trans
      ((pushLast_congr _ (ι₁_snd _).symm hw hw' hL').trans
        ((comp_pushLast _ ι₁ _ L hL hL').trans ((congrArg (ι₁ ≫ ·) hLε).trans h₁)))
    rw [← hw, e, Category.id_comp]

variable {S : SSet.{u}}

/-- **The right adjoint is associated to the relative nerve** as a Cartesian fibration: the
arrows of the counit are Cartesian edges. -/
theorem isCartesianAssociatedFunctor_of_adjunction (hF : ∀ i, Quasicategory (F.obj i))
    (e : nerve I ⟶ S) [IsIso e] {g : (⟨F.obj Y, hF Y⟩ : SSet.QCat.{u}) ⟶ ⟨F.obj X, hF X⟩}
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk (F.map f) :
      (⟨F.obj X, hF X⟩ : SSet.QCat.{u}) ⟶ ⟨F.obj Y, hF Y⟩) g)
    (E : SSet.Edge (e.app _ (objVertex X)) (e.app _ (objVertex Y)))
    (hE : E.edge = e.app _ (homEdge f)) :
    StatementNotions.IsCartesianAssociatedFunctor (Export.relativeNerve.proj F ≫ e) E g.hom
      (fibreValueIso F e X).hom (fibreValueIso F e Y).hom := by
  obtain ⟨L, hL, hL₀, hL₁, hLε⟩ :=
    exists_counitHom f g.hom adj.counit adj.ι₀_counit adj.ι₁_counit
  have := hF X
  have := hF Y
  refine ⟨isEquivalence_of_isIso _, isEquivalence_of_isIso _, L, ?_, hL₀, hL₁, fun y => ?_⟩
  · rw [← Category.assoc, hL, Category.assoc, hE, yonedaEquiv_symm_comp]
  · let c := yonedaEquiv (lift (const y) (𝟙 Δ[1]) ≫ L)
    have hc : (Export.relativeNerve.proj F).app _ c = homEdge f := by
      rw [← yonedaEquiv_comp, Category.assoc, hL, lift_snd_assoc, Category.id_comp,
        Equiv.apply_symm_apply]
    have hx : (relativeNerve F).δ 1 c = (valueIncl F X).app _ (g.hom.app _ y) := by
      refine (δ_one_component L y).trans ?_
      rw [hL₀]
      rfl
    have ht : pushedEdge f c hc = yonedaEquiv (lift (const y) (𝟙 Δ[1]) ≫ adj.counit) := by
      rw [← hLε]
      refine congrArg yonedaEquiv ?_
      have h : (lift (const y) (𝟙 Δ[1]) ≫ L) ≫ Export.relativeNerve.proj F =
          (lift (const y) (𝟙 Δ[1]) ≫ snd _ _) ≫ yonedaEquiv.symm (homEdge f) := by
        rw [Category.assoc, hL, Category.assoc]
      exact (pushLast_congr _ (lift_snd _ _).symm (SSet.yonedaEquiv.symm_apply_apply _) _ h).trans
        (comp_pushLast _ _ _ L hL h)
    have h := (adj.isHomUniversal_counit y).isTerminalArrow_of_hasTerminalArrows
      (hasTerminalArrows_of_isStronglyFinal adj.exists_isStronglyFinal_overObjects)
    rw [Functor.map_comp]
    exact isCoCartesianEdge_comp_iso _ (isCoCartesianEdge_op_of_isCartesianEdge
      (isCartesianEdge_proj hF f _ c hc hx (ht ▸ h)))

end InfinityCat.Monadicity
