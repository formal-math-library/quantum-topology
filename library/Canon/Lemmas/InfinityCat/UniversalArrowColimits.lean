import Canon.Lemmas.HigherCat.DeltaPowerTruthValues
import Canon.Lemmas.InfinityCat.CommaInitialOverSource
import Canon.Lemmas.InfinityCat.FunctorColimit
import Canon.Lemmas.InfinityCat.PrLDuality.InvertibleExtension
import Canon.Lemmas.InfinityCat.RightAdjointColimit

/-!
# Functors with universal arrows keep colimits

Let `F : A ⟶ D` and `G : D ⟶ C`, and let universal arrows to `G` be a transformation from
`H : A ⟶ C` to `F ≫ G`.  Then `F` keeps the colimits that `H` keeps.  With `H` the identity this
says that left adjoints keep colimits.

See more: Lurie, *Higher topos theory*, Proposition 5.2.3.5.

## Main results

* `InfinityCat.isFinalOver_of_isInvertibleEdge`
* `InfinityCat.IsColimitCocone.of_isUniversalArrow`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Limits

namespace InfinityCat

variable {A C D K : SSet.{u}} [Quasicategory C]

/-- **Invertible arrows are final over their objects** among the arrows into the values of a
map. -/
theorem isFinalOver_of_isInvertibleEdge (G : D ⟶ C) {z : (pullback G (arrowTarget C)) _⦋0⦌}
    (hz : C.IsInvertibleEdge (SSet.yonedaEquiv ((homVertexEquiv Δ[1] C).symm
      ((pullback.snd G (arrowTarget C)).app _ z)))) :
    IsFinalOver (pullback.fst G (arrowTarget C)) z := by
  intro n σ τ hστ hσ
  obtain ⟨l, hl, hl₁⟩ := exists_extension_one_of_invertible (∂Δ[n + 1] : Subcomplex.{u} _)
    (fun b => by simp [boundary_obj_eq_univ]) (uncurry (σ ≫ pullback.snd _ _)) (τ ≫ G)
    (by
      rw [← comp_evalAt, Category.assoc, ← arrowTarget_eq, ← pullback.condition, reassoc_of% hστ])
    fun m b _ hb => by
      have hlast : (Δ[n + 1] : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op b =
            (boundaryVertex.{u} n (Fin.last (n + 1))).1 := by
        have hs : Function.Surjective (stdSimplex.asOrderHom b) := by
          by_contra h
          exact hb h
        obtain ⟨i, hi⟩ := hs (Fin.last (n + 1))
        exact SSet.stdSimplex.ext _ _ fun _ => le_antisymm (Fin.le_last _)
          (hi.symm.le.trans ((stdSimplex.asOrderHom b).monotone (Fin.le_last i)))
      refine (congrArg C.IsInvertibleEdge (congrArg SSet.yonedaEquiv ?_)).mpr hz
      refine (homVertexEquiv_symm_app_eq_lift_comp_uncurry _ _).symm.trans ?_
      refine congrArg (fun v => (homVertexEquiv Δ[1] C).symm
        ((pullback.snd G (arrowTarget C)).app _ v)) ?_
      exact (congrArg (σ.app _) (Subtype.ext hlast)).trans hσ
  refine ⟨pullback.lift τ (curry l) ?_, pullback.hom_ext ?_ ?_, pullback.lift_fst _ _ _⟩
  · rw [arrowTarget_eq, comp_evalAt, uncurry_curry, hl₁]
  · rw [Category.assoc, pullback.lift_fst, hστ]
  · rw [Category.assoc, pullback.lift_snd, ← curry_natural_left, hl, curry_uncurry]

/-- **Functors with universal arrows keep colimits.** Let the components of a transformation from
`H` to `F ≫ G` be universal arrows to `G`.  A cocone that `H` carries to a colimit cocone is carried
to one by `F`. -/
theorem IsColimitCocone.of_isUniversalArrow [Quasicategory D] {F : A ⟶ D} {G : D ⟶ C} {H : A ⟶ C}
    {u : A ⊗ Δ[1] ⟶ C} (h₀ : ι₀ ≫ u = H) (h₁ : ι₁ ≫ u = F ≫ G)
    (hu : ∀ x, ∃ e : Edge (H.app _ x) (G.app _ (F.app _ x)),
      e.edge = SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ u) ∧ IsUniversalArrow G e)
    {h : K ⊗ Δ[1] ⟶ A} {x : A _⦋0⦌} (hx : ι₁ ≫ h = SSet.const x)
    (hh : IsColimitCocone (h ≫ H) (H.app _ x)) : IsColimitCocone (h ≫ F) (F.app _ x) := by
  let swap : Δ[1] ⊗ A ⟶ A ⊗ Δ[1] := lift (snd _ _) (fst _ _)
  have hT : curry (swap ≫ u) ≫ arrowTarget C = F ≫ G := (arrowsFrom.comp_arrowEnd u 1).trans h₁
  let f : A ⟶ pullback G (arrowTarget C) := pullback.lift F (curry (swap ≫ u)) hT.symm
  have hf₀ : f ≫ pullback.snd _ _ ≫ arrowSource C = H := by
    rw [pullback.lift_snd_assoc]
    exact (arrowsFrom.comp_arrowEnd u 0).trans h₀
  have hf₁ : f ≫ pullback.fst _ _ = F := pullback.lift_fst _ _ _
  rw [← hf₁]
  refine .of_correspondence (pullback.snd _ _ ≫ arrowSource C) _ f (fun a => ?_) (fun d => ?_) hx
    (by rwa [hf₀])
  · obtain ⟨e, he, hG⟩ := hu a
    have key : (SSet.const a : (Δ[0] : SSet.{u}) ⟶ A) ≫ f =
        SSet.const (underObjects.ofEdge e) ≫ underToArrowsInto G (H.app _ a) := by
      refine pullback.hom_ext ?_ (uncurry_injective ?_)
      · refine Eq.trans ?_ ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).symm.trans
          (Category.assoc _ _ _).symm)
        rw [Category.assoc, hf₁, const_comp, const_comp, underObjects.base_ofEdge]
      · have hs := congrArg (lift (snd Δ[1] Δ[0]) (fst _ _) ≫ ·)
          (underObjects.homotopy_const_ofEdge e Δ[0])
        refine Eq.trans ?_ ((hs.symm.trans ?_).trans (congrArg uncurry
          ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).symm.trans (Category.assoc _ _ _).symm)))
        · rw [Category.assoc, pullback.lift_snd, uncurry_natural_left, uncurry_curry, he,
            Equiv.symm_apply_apply]
          rfl
        · rw [underObjects.homotopy, ← Category.assoc, comp_lift, lift_fst, lift_snd, lift_fst_snd,
            Category.id_comp]
    rw [const_comp, const_comp] at key
    rw [← yonedaEquiv_const (f.app _ a), key, yonedaEquiv_const]
    exact isInitialOver_source_of_isStronglyInitial G
      (underObjects.isStronglyInitial_of_isUniversalArrow hG)
  · refine ⟨(pullback.lift (𝟙 D) (G ≫ constantArrows C) (by simp)).app _ d, ?_, ?_⟩
    · exact congrArg (fun φ : D ⟶ D => φ.app _ d) (pullback.lift_fst _ _ _)
    · refine isFinalOver_of_isInvertibleEdge G ?_
      have h : (homVertexEquiv Δ[1] C).symm ((G ≫ constantArrows C).app _ d) =
          SSet.const (G.app _ d) := by
        rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, constantArrows, uncurry_natural_left,
          uncurry_curry, whiskerLeft_snd, lift_snd_assoc, const_comp]
      refine (congrArg (fun φ => C.IsInvertibleEdge (SSet.yonedaEquiv φ))
        ((congrArg (fun φ : D ⟶ _ => (homVertexEquiv Δ[1] C).symm (φ.app _ d))
          (pullback.lift_snd _ _ _)).trans h)).mpr ?_
      rw [yonedaEquiv_const_one]
      exact ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩

end InfinityCat
