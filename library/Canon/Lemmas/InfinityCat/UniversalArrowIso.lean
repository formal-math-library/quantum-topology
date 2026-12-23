import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.StronglyInitialInvariant
import Canon.Lemmas.InfinityCat.SubcomplexGlue
import Canon.Lemmas.InfinityCat.UniversalArrowEdges
import Canon.Lemmas.InfinityCat.UniversalArrowInitial

/-!
# Universal arrows and isomorphisms

Two universal arrows out of one vertex differ by an isomorphism of the homotopy category, and the
composite of a universal arrow with the image of an invertible edge is universal: it is the end of
an invertible edge in the objects under the vertex.

## Main results

* `InfinityCat.IsUniversalArrow.exists_iso`: uniqueness.
* `InfinityCat.IsUniversalArrow.of_homMk_eq`: invariance under isomorphisms.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

variable {C D : SSet.{u}} [C.Quasicategory] {G : D ⟶ C} {c : C _⦋0⦌} {d d' : D _⦋0⦌}

omit [C.Quasicategory] in
/-- A factorisation gives an edge in the objects under the vertex, over the factoring edge. -/
theorem underObjects.exists_edge_ofEdge {e : Edge c (G.app _ d)} {γ : Edge d d'}
    {e' : Edge c (G.app _ d')} (s : Edge.CompStruct e (γ.map G) e') :
    ∃ E : Edge (ofEdge e) (ofEdge e'), (base G c).app _ E.edge = γ.edge := by
  -- the square: the side at the start is constant
  let m : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2] := mapOfPair
    ⟨fun a => if a.2 = 0 then 0 else a.1.succ, by decide⟩
  let b : Δ[1] ⟶ D := SSet.yonedaEquiv.symm γ.edge
  let H : Δ[1] ⊗ Δ[1] ⟶ C := m ≫ SSet.yonedaEquiv.symm s.simplex
  have h₀ : ι₀ ≫ H = SSet.const c := by
    have hm : ι₀ ≫ m = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) := by
      ext k x
      exact SSet.stdSimplex.ext _ _ fun j => rfl
    rw [← Category.assoc, hm, const_comp]
    refine congrArg SSet.const (Eq.trans ?_ e.src_eq)
    rw [← s.d₂]
    refine Eq.trans ?_ (Functor.map_comp_apply C _ _ s.simplex)
    exact congrArg (fun t => C.map t s.simplex) (Quiver.Hom.unop_inj (by
      ext j
      fin_cases j
      rfl))
  have h₁ : ι₁ ≫ H = b ≫ G := by
    have hm : ι₁ ≫ m = stdSimplex.δ (0 : Fin 3) := by
      ext k x
      exact SSet.stdSimplex.ext _ _ fun j => rfl
    rw [← Category.assoc, hm, stdSimplex.δ_comp_yonedaEquiv_symm, s.d₀]
    exact (SSet.yonedaEquiv_symm_comp _ _).symm
  let M : Δ[1] ⟶ underObjects G c := mk b H h₀ h₁
  have hends : ∀ (i : Fin 2) (j : Fin 3) (x : D _⦋0⦌) (ε : Edge c (G.app _ x)),
      (stdSimplex.δ i ▷ Δ[1]) ≫ m = snd Δ[0] Δ[1] ≫ stdSimplex.δ j →
      D.δ i γ.edge = x → C.δ j s.simplex = ε.edge →
        SSet.yonedaEquiv (stdSimplex.δ i ≫ M) = ofEdge ε := by
    intro i j x ε hm hx hε
    refine congrArg SSet.yonedaEquiv (hom_ext ?_ ?_)
    · rw [Category.assoc, mk_base, stdSimplex.δ_comp_yonedaEquiv_symm, hx, mk_base,
        SSet.yonedaEquiv_symm_zero]
    · rw [homotopy_comp, homotopy_mk, homotopy_mk, reassoc_of% hm,
        stdSimplex.δ_comp_yonedaEquiv_symm, hε]
  refine ⟨Edge.mk (SSet.yonedaEquiv M) ?_ ?_, ?_⟩
  · rw [← yonedaEquiv_δ_comp]
    refine hends 1 2 d e ?_ γ.src_eq s.d₂
    ext k x
    refine SSet.stdSimplex.ext _ _ fun j => ?_
    change (if stdSimplex.asOrderHom x.2 j = 0 then 0 else
      Fin.succ (Fin.succAbove 1 (stdSimplex.asOrderHom x.1 j))) =
        Fin.succAbove 2 (stdSimplex.asOrderHom x.2 j)
    generalize stdSimplex.asOrderHom x.2 j = y
    generalize stdSimplex.asOrderHom x.1 j = z
    revert y z
    decide
  · rw [← yonedaEquiv_δ_comp]
    refine hends 0 1 d' e' ?_ γ.tgt_eq s.d₁
    ext k x
    refine SSet.stdSimplex.ext _ _ fun j => ?_
    change (if stdSimplex.asOrderHom x.2 j = 0 then 0 else
      Fin.succ (Fin.succAbove 0 (stdSimplex.asOrderHom x.1 j))) =
        Fin.succAbove 1 (stdSimplex.asOrderHom x.2 j)
    generalize stdSimplex.asOrderHom x.2 j = y
    generalize stdSimplex.asOrderHom x.1 j = z
    revert y z
    decide
  · change (base G c).app _ (SSet.yonedaEquiv M) = _
    rw [← SSet.yonedaEquiv_comp, mk_base, Equiv.apply_symm_apply]

variable [D.Quasicategory]

/-- Two universal arrows out of one vertex differ by an isomorphism. -/
theorem IsUniversalArrow.exists_iso {e : Edge c (G.app _ d)} {e' : Edge c (G.app _ d')}
    (he : IsUniversalArrow G e) (he' : IsUniversalArrow G e') :
    ∃ γ : Edge d d', IsIso (HomotopyCategory.homMk γ.toTruncated) ∧
      HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk (γ.map G).toTruncated =
        HomotopyCategory.homMk e'.toTruncated := by
  have key : ∀ {a b : D _⦋0⦌} {u : Edge c (G.app _ a)} {v : Edge c (G.app _ b)} (g : Edge a b)
      (h : Edge b a), IsUniversalArrow G u →
      Nonempty (Edge.CompStruct u (g.map G) v) → Nonempty (Edge.CompStruct v (h.map G) u) →
        HomotopyCategory.homMk g.toTruncated ≫ HomotopyCategory.homMk h.toTruncated = 𝟙 _ := by
    intro a b u v g h hu sg sh
    obtain ⟨k, hk⟩ := TwoCells.exists_homMk_eq
      (HomotopyCategory.homMk g.toTruncated ≫ HomotopyCategory.homMk h.toTruncated)
    obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff g h k).2 hk.symm
    have hc := HomotopyCategory.homMk_comp_homMk (s.map G).toTruncated
    refine hk.symm.trans ((hu.homotopic (g₁ := k) (g₂ := Edge.id a) (f := u)
      ((TwoCells.nonempty_compStruct_iff _ _ _).2 ?_)
      ((TwoCells.nonempty_compStruct_iff _ _ _).2 ?_)).trans (HomotopyCategory.homMk_id _))
    · rw [← hc, ← Category.assoc, (TwoCells.nonempty_compStruct_iff _ _ _).1 sg,
        (TwoCells.nonempty_compStruct_iff _ _ _).1 sh]
    · rw [Edge.map_id]
      exact (congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)
  obtain ⟨g, sg⟩ := he.exists_compStruct e'
  obtain ⟨h, sh⟩ := he'.exists_compStruct e
  exact ⟨g, ⟨_, key g h he sg sh, key h g he' sh sg⟩, (TwoCells.nonempty_compStruct_iff _ _ _).1 sg⟩

/-- The composite of a universal arrow with the image of an isomorphism is universal. -/
theorem IsUniversalArrow.of_homMk_eq {e : Edge c (G.app _ d)} {e' : Edge c (G.app _ d')}
    (he : IsUniversalArrow G e) (γ : Edge d d') [IsIso (HomotopyCategory.homMk γ.toTruncated)]
    (h : HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk (γ.map G).toTruncated =
      HomotopyCategory.homMk e'.toTruncated) : IsUniversalArrow G e' := by
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff _ _ _).2 h
  obtain ⟨E, hE⟩ := underObjects.exists_edge_ofEdge s
  have := underObjects.quasicategory G c
  obtain ⟨I⟩ := (underObjects.leftFibrations_base G c).isInvertibleEdge_of_map (e := E.edge)
    (hE ▸ (isInvertibleEdge_iff_isIso_homMk γ).2 inferInstance)
  exact underObjects.isUniversalArrow_of_isStronglyInitial
    (IsStronglyInitial.of_invStruct (underObjects.isStronglyInitial_of_isUniversalArrow he)
      (e := E) (I.ofEq rfl))

end InfinityCat
