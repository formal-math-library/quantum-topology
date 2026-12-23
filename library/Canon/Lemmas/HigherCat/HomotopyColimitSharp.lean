import Canon.Lemmas.AdditionalLemmas.PBordSegal.SharpPullback
import Canon.Lemmas.HigherCat.HomotopyColimitFinal
import Canon.Lemmas.HigherCat.HomotopyColimitResolution
import Canon.Lemmas.HigherCat.HomotopyLanPaths
import Canon.Lemmas.HigherCat.HomotopyPullbackPasting
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.TheoremB

/-!
# The fibres of a homotopy colimit over the nerve

Let `F` be a diagram of simplicial sets that carries all arrows to weak equivalences.  Then the
values of `F` are the homotopy fibres of its homotopy colimit over the nerve of the index category.

## Main results

* `HigherCat.homotopyColimit.isSharp_toNerve`
* `HigherCat.homotopyColimit.isHomotopyPullback_ι`
-/

universe u

open CategoryTheory Simplicial Opposite Limits
open Published2.SharpMap (IsSharp)

namespace HigherCat.homotopyColimit

variable {J : Type u} [SmallCategory J] (F : J ⥤ SSet.{u})

section Chain

variable {n : ℕ} (s : Fin (n + 1) ⥤ J)

/-- The restriction of a diagram to a chain of objects. -/
abbrev onChain : AsSmall.{u} (Fin (n + 1)) ⥤ SSet.{u} :=
  (AsSmall.down ⋙ s) ⋙ F

/-- The simplex below a chain of elements over a chain of objects. -/
def simplexBelow : (homotopyColimit (AsSmall.{u} (Fin (n + 1)))).obj (onChain F s) ⟶
    (Δ[n] : SSet.{u}) where
  app _ := ↾fun c => SSet.stdSimplex.objMk
    ⟨((c : ComposableArrows _ _) ⋙ CategoryOfElements.π _ ⋙ AsSmall.down).obj,
      ((c : ComposableArrows _ _) ⋙ CategoryOfElements.π _ ⋙ AsSmall.down).monotone⟩
  naturality _ _ _ := rfl

variable {s} {σ : (Δ[n] : SSet.{u}) ⟶ nerve J}

/-- An element over an object. -/
theorem exists_eq_mk {P : J ⥤ Type u} (e : P.Elements) {j : J} (h : e.1 = j) :
    ∃ x : P.obj j, e = ⟨j, x⟩ := by
  subst h
  exact ⟨e.2, rfl⟩

/-- The homotopy colimit over a chain of objects is a base change. -/
theorem isPullback_pre (h : ∀ (l : SimplexCategoryᵒᵖ) (φ : (Δ[n] : SSet.{u}).obj l),
    σ.app l φ = (SSet.stdSimplex.asOrderHom φ).monotone.functor ⋙ s) :
    IsPullback (pre (AsSmall.down ⋙ s) F) (simplexBelow F s) (toNerve F) σ := by
  refine IsPullback.of_forall_isPullback_app fun l => ?_
  rw [Types.isPullback_iff]
  refine ⟨?_, fun x y e => ?_, fun y φ hy => ?_⟩
  · ext x
    refine Eq.trans ?_ (h l ((simplexBelow F s).app l x)).symm
    rfl
  · let P := (onChain F s).flip.obj l
    let x₁ : Fin (l.unop.len + 1) ⥤ P.Elements := x
    let y₁ : Fin (l.unop.len + 1) ⥤ P.Elements := y
    have ho (i) : (x₁.obj i).1 = (y₁.obj i).1 :=
      ULift.ext _ _ (DFunLike.congr_fun (congrArg SSet.stdSimplex.asOrderHom e.2) i)
    have h₁ : x₁ ⋙ CategoryOfElements.π P = y₁ ⋙ CategoryOfElements.π P :=
      CategoryTheory.Functor.ext ho fun _ _ _ => ULift.ext _ _ (Subsingleton.elim _ _)
    exact elements_chain_ext x₁ y₁ h₁ (Sigma.ext (ho 0)
      (Sigma.mk.inj (Functor.congr_obj e.1 (0 : Fin (l.unop.len + 1)))).2)
  · let y₁ : Fin (l.unop.len + 1) ⥤ (F.flip.obj l).Elements := y
    have hy₁ : y₁ ⋙ CategoryOfElements.π _ = (SSet.stdSimplex.asOrderHom φ).monotone.functor ⋙ s :=
      hy.trans (h l φ)
    let τ : ComposableArrows (AsSmall.{u} (Fin (n + 1))) l.unop.len :=
      (SSet.stdSimplex.asOrderHom φ).monotone.functor ⋙ AsSmall.up
    obtain ⟨x, hx⟩ := exists_eq_mk (y₁.obj 0) (Functor.congr_obj hy₁ 0)
    refine ⟨pushChain (onChain F s) τ l x, ?_, ?_⟩
    · exact elements_chain_ext _ y₁ (Eq.trans rfl hy₁.symm) ((congrArg
        (Functor.Elements.precomp (AsSmall.down ⋙ s) (F.flip.obj l)).obj
          (pushChain_obj_of_eq_zero (onChain F s) τ x rfl)).trans hx.symm)
    · refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ ?_)
      exact OrderHom.ext _ _ rfl

variable (s) in
/-- The inclusions of the values over a chain of weak equivalences are weak equivalences. -/
theorem isWeakEquivalence_ι_onChain (h : ∀ ⦃i j : Fin (n + 1)⦄ (f : i ⟶ j),
    IsWeakEquivalence (F.map (s.map f))) (i : AsSmall.{u} (Fin (n + 1))) :
    IsWeakEquivalence (ι (onChain F s) i) := by
  have ht : IsTerminal (AsSmall.up.obj (⊤ : Fin (n + 1)) : AsSmall.{u} (Fin (n + 1))) :=
    IsTerminal.isTerminalObj AsSmall.equiv.functor _ isTerminalTop
  exact ((h (ht.from i).down).comp (isWeakEquivalence_ι_of_isTerminal
    (F := onChain F s) ht)).of_homotopyClass_eq
    (homotopyClass_map_ι (onChain F s) (ht.from i))

end Chain

/-- **The homotopy colimit of a diagram of weak equivalences is sharp over the nerve.** -/
theorem isSharp_toNerve (hF : ∀ ⦃i j : J⦄ (f : i ⟶ j), IsWeakEquivalence (F.map f)) :
    IsSharp (toNerve F) := by
  refine AdditionalLemmas.PBordSegal.isSharp_of_vertex fun n σ v P T t ρ k r sq sq' => ?_
  obtain ⟨θ, rfl⟩ := SSet.stdSimplex.map_surjective v
  obtain ⟨s, h₀⟩ : ∃ s : Fin (n + 1) ⥤ J, ∀ l φ,
      σ.app l φ = (SSet.stdSimplex.asOrderHom φ).monotone.functor ⋙ s :=
    ⟨_, FurtherProofs.MultifusionClassification.app_eq_comp σ⟩
  let φ : Fin (0 + 1) ⥤ Fin (n + 1) := θ.toOrderHom.monotone.functor
  let Ψ : AsSmall.{u} (Fin (0 + 1)) ⥤ AsSmall.{u} (Fin (n + 1)) := AsSmall.down ⋙ φ ⋙ AsSmall.up
  have h₁ (l : SimplexCategoryᵒᵖ) (ψ : (Δ[0] : SSet.{u}).obj l) :
      (SSet.stdSimplex.map θ ≫ σ).app l ψ =
        (SSet.stdSimplex.asOrderHom ψ).monotone.functor ⋙ φ ⋙ s :=
    h₀ l ((SSet.stdSimplex.map θ).app l ψ)
  have hs (m : ℕ) (r : Fin (m + 1) ⥤ J) :=
    isWeakEquivalence_ι_onChain F r fun _ _ f => hF (r.map f)
  let q : (homotopyColimit _).obj (onChain F (φ ⋙ s)) ⟶ (homotopyColimit _).obj (onChain F s) :=
    pre Ψ (onChain F s)
  have hq : IsWeakEquivalence q :=
    (hs 0 (φ ⋙ s) (AsSmall.up.obj 0)).of_comp_left (hs n s (Ψ.obj (AsSmall.up.obj 0)))
  let e₀ := (isPullback_pre F h₀).isoIsPullback _ _ sq
  let e₁ := (isPullback_pre F h₁).isoIsPullback _ _ (sq'.paste_horiz sq)
  have he : e₁.hom ≫ k = q ≫ e₀.hom := by
    refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, IsPullback.isoIsPullback_hom_fst,
        IsPullback.isoIsPullback_hom_fst]
      rfl
    · rw [Category.assoc, Category.assoc, IsPullback.isoIsPullback_hom_snd, sq'.w,
        IsPullback.isoIsPullback_hom_snd_assoc]
      rfl
  exact (isWeakEquivalence_of_isIso e₁.hom).of_comp_left
    (he ▸ hq.comp (isWeakEquivalence_of_isIso e₀.hom))

/-- The value at an object is the fibre over it. -/
theorem isPullback_ι (j : J) : IsPullback (ι F j) (SSet.stdSimplex.isTerminalObj₀.from _)
    (toNerve F) (SSet.const (ComposableArrows.mk₀ j)) := by
  refine IsPullback.of_forall_isPullback_app fun l => ?_
  rw [Types.isPullback_iff]
  refine ⟨rfl, fun x y e => ?_, fun y φ hy => ?_⟩
  · exact eq_of_heq (Sigma.mk.inj (Functor.congr_obj e.1 (0 : Fin (l.unop.len + 1)))).2
  · let y₁ : Fin (l.unop.len + 1) ⥤ (F.flip.obj l).Elements := y
    have hy₁ : y₁ ⋙ CategoryOfElements.π _ = (Functor.const _).obj j := hy
    obtain ⟨x, hx⟩ := exists_eq_mk (y₁.obj 0) (Functor.congr_obj hy₁ 0)
    exact ⟨x, elements_chain_ext _ y₁ (Eq.trans rfl hy₁.symm) hx.symm,
      SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)⟩

/-- **The values of a diagram of weak equivalences are the homotopy fibres of its homotopy colimit
over the nerve.** -/
theorem isHomotopyPullback_ι (hF : ∀ ⦃i j : J⦄ (f : i ⟶ j), IsWeakEquivalence (F.map f)) (j : J) :
    IsHomotopyPullback (ι F j) (SSet.stdSimplex.isTerminalObj₀.from _) (toNerve F)
      (SSet.const (ComposableArrows.mk₀ j)) :=
  (CobordismSingularities.Pullback.isHomotopyPullback_flip_iff _ _ _ _).1
    (AdditionalLemmas.PBordSegal.isHomotopyPullback_of_isSharp (isSharp_toNerve F hF)
      (isPullback_ι F j).flip)

end HigherCat.homotopyColimit
