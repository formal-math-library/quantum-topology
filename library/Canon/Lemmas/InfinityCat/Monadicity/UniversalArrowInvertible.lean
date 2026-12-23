import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.StronglyInitialInvariant
import Canon.Lemmas.InfinityCat.UniversalArrowInitial

/-!
# Universal arrows along invertible edges

A universal arrow followed by the image of an invertible edge is a universal arrow.

## Main results

* `InfinityCat.IsUniversalArrow.of_isInvertibleEdge`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C D : SSet.{u}}

/-- A universal arrow followed by the image of an invertible edge is a universal arrow. -/
theorem IsUniversalArrow.of_isInvertibleEdge [Quasicategory C] [Quasicategory D] {G : D ⟶ C}
    {c : C _⦋0⦌} {d d' : D _⦋0⦌} {e : Edge c (G.app _ d)} {e' : Edge c (G.app _ d')}
    (he : IsUniversalArrow G e) (g : Edge d d') (hg : IsInvertibleEdge g)
    (s : Edge.CompStruct e (g.map G) e') : IsUniversalArrow G e' := by
  apply underObjects.isUniversalArrow_of_isStronglyInitial
  have := underObjects.quasicategory G c
  let τ : Δ[2] ⟶ C := SSet.yonedaEquiv.symm s.simplex
  let H : Δ[1] ⊗ Δ[1] ⟶ C := MapSpace.collapse ≫ τ
  have hτ : ∀ (i : Fin 3) (v : C _⦋1⦌), C.δ i s.simplex = v →
      SSet.stdSimplex.δ i ≫ τ = SSet.yonedaEquiv.symm v := fun i v hv =>
    SSet.yonedaEquiv.injective ((yonedaEquiv_δ_comp i τ).trans
      ((congrArg (C.δ i) (SSet.yonedaEquiv.apply_symm_apply _)).trans
        (hv.trans (SSet.yonedaEquiv.apply_symm_apply _).symm)))
  have h₀ : ι₀ ≫ H = SSet.const c := by
    rw [show (ι₀ : Δ[1] ⟶ Δ[1] ⊗ Δ[1]) ≫ H = SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫
      SSet.stdSimplex.δ 2 ≫ τ from ?_, hτ 2 _ s.d₂, const_comp]
    · exact congrArg SSet.const ((yonedaEquiv_symm_app_zero _).trans e.src_eq)
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ τ) ?_
    ext m w
    exact SSet.stdSimplex.ext _ _ fun i => rfl
  have h₁ : ι₁ ≫ H = SSet.yonedaEquiv.symm g.edge ≫ G := by
    rw [show (ι₁ : Δ[1] ⟶ Δ[1] ⊗ Δ[1]) ≫ H = SSet.stdSimplex.δ 0 ≫ τ from ?_, hτ 0 _ s.d₀]
    · exact SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans
        ((congrArg (G.app _) (SSet.yonedaEquiv.apply_symm_apply g.edge)).symm.trans
          (SSet.yonedaEquiv_comp _ _).symm))
    rw [← Category.assoc]
    refine congrArg (· ≫ τ) ?_
    ext m w
    exact SSet.stdSimplex.ext _ _ fun i => rfl
  let W : Δ[1] ⟶ underObjects G c := underObjects.mk (SSet.yonedaEquiv.symm g.edge) H h₀ h₁
  have hv : ∀ (j : Fin 2) (k : Fin 3) (dv : D _⦋0⦌) (ev : Edge c (G.app _ dv)),
      (SSet.yonedaEquiv.symm g.edge).app _ (stdSimplex.obj₀Equiv.symm j) = dv →
      C.δ k s.simplex = ev.edge →
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm j)) (𝟙 Δ[1]) ≫ MapSpace.collapse :
        Δ[1] ⟶ Δ[2]) = SSet.stdSimplex.δ k →
      W.app _ (stdSimplex.obj₀Equiv.symm j) = underObjects.ofEdge ev := by
    intro j k dv ev hj hk hc
    have hW : SSet.yonedaEquiv.symm (W.app _ (stdSimplex.obj₀Equiv.symm j)) =
        SSet.const (stdSimplex.obj₀Equiv.symm j) ≫ W := by
      rw [SSet.yonedaEquiv_symm_zero, const_comp]
    refine SSet.yonedaEquiv.symm.injective ?_
    rw [hW, underObjects.ofEdge, Equiv.symm_apply_apply]
    refine underObjects.hom_ext ?_ ?_
    · rw [Category.assoc, underObjects.mk_base, underObjects.mk_base, const_comp, hj]
    · rw [underObjects.homotopy_comp, underObjects.homotopy_mk, underObjects.homotopy_mk,
        ← hτ k _ hk, ← hc, Category.assoc]
      ext m ⟨a, b⟩
      rfl
  have hb : IsInvertibleEdge ((edgeOfHom W).map (underObjects.base G c)) := by
    refine isInvertibleEdge_of_edge_eq ?_ hg
    change g.edge = (underObjects.base G c).app _ (SSet.yonedaEquiv W)
    rw [← SSet.yonedaEquiv_comp, underObjects.mk_base, Equiv.apply_symm_apply]
  have hW := (underObjects.leftFibrations_base G c).isInvertibleEdge_of_map
    (e := (edgeOfHom W).edge) ((isInvertibleEdge_iff_edge _).1 hb)
  obtain ⟨I⟩ := ((isInvertibleEdge_iff_edge (edgeOfHom W)).2 hW).nonempty_invStruct
  have hd : W.app _ (stdSimplex.obj₀Equiv.symm 1) = underObjects.ofEdge e' :=
    hv 1 1 d' e' ((yonedaEquiv_symm_app_one _).trans g.tgt_eq) s.d₁ (by
      ext m w
      exact SSet.stdSimplex.ext _ _ fun i =>
        (by decide : ∀ a : Fin 2, (if a = 0 then (0 : Fin 3) else (1 : Fin 2).succ) =
          (1 : Fin 3).succAbove a) _)
  have h0 : W.app _ (stdSimplex.obj₀Equiv.symm 0) = underObjects.ofEdge e :=
    hv 0 2 d e ((yonedaEquiv_symm_app_zero _).trans g.src_eq) s.d₂ (by
      ext m w
      exact SSet.stdSimplex.ext _ _ fun i =>
        (by decide : ∀ a : Fin 2, (if a = 0 then (0 : Fin 3) else (0 : Fin 2).succ) =
          (2 : Fin 3).succAbove a) _)
  have hi : IsStronglyInitial (W.app _ (stdSimplex.obj₀Equiv.symm 0)) :=
    h0 ▸ underObjects.isStronglyInitial_of_isUniversalArrow he
  exact hd ▸ hi.of_invStruct I

end InfinityCat
