import Canon.Lemmas.InfinityCat.EquivalencePrecomp
import Canon.Lemmas.InfinityCat.LocalFibrewise

/-!
# Fibrewise equivalences along invertible edges

A map of left fibrations over a quasicategory is a weak homotopy equivalence on the fibre over
one end of an invertible edge if and only if it is one on the fibre over the other end.

## Main results

* `SSet.overFibreMap`: the map of fibres over a vertex given by a map over the base.
* `SSet.isWeakEquivalence_fibre_iff_of_isInvertibleEdge`.
-/

universe u

open CategoryTheory SSet MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet (ι₀ ι₁)

noncomputable section

namespace InfinityCat.mapOver

variable {S S' T X X' : SSet.{u}} {q : X ⟶ T} {q' : X' ⟶ T}

/-- If restriction along `j` is an equivalence of maps over the base into both fibrations, a map
of fibrations is a weak equivalence on maps from the one source iff it is one on maps from the
other. -/
theorem isWeakEquivalence_postcomp_iff_of_precomp (j : S ⟶ S') {p : S ⟶ T} {p' : S' ⟶ T}
    (hj : j ≫ p' = p) (hq : leftFibrations q) (hq' : leftFibrations q') (f : X ⟶ X')
    (hf : f ≫ q' = q) (h : IsEquivalence (precomp j hj q))
    (h' : IsEquivalence (precomp j hj q')) :
    HigherCat.IsWeakEquivalence (postcomp p f hf) ↔
      HigherCat.IsWeakEquivalence (postcomp p' f hf) := by
  have := hq.kanComplex_mapOver p
  have := hq.kanComplex_mapOver p'
  have := hq'.kanComplex_mapOver p
  have := hq'.kanComplex_mapOver p'
  rw [SSet.isEquivalence_iff_isWeakEquivalence] at h h'
  constructor
  · intro hp
    refine HigherCat.IsWeakEquivalence.of_comp_right h' ?_
    rw [postcomp_precomp j hj f hf]
    exact h.comp hp
  · intro hp
    refine HigherCat.IsWeakEquivalence.of_comp_left h ?_
    rw [← postcomp_precomp j hj f hf]
    exact hp.comp h'

/-- On the fibre over a vertex and on maps over the base from it, a map of fibrations is a weak
equivalence at the same time. -/
theorem isWeakEquivalence_postcomp_const_iff (t : T _⦋0⦌) (f : X ⟶ X') (hf : f ≫ q' = q) :
    HigherCat.IsWeakEquivalence (postcomp (SSet.const t : Δ[0] ⟶ T) f hf) ↔
      HigherCat.IsWeakEquivalence
        (pullback.map q (SSet.const (X := Δ[0]) t) q' (SSet.const t) f (𝟙 _) (𝟙 _)
          ((Category.comp_id _).trans hf.symm)
          ((Category.comp_id _).trans (Category.id_comp _).symm)) := by
  have e := pointIso_hom_naturality (q := q) (q' := q') t f hf
  constructor
  · intro h
    refine HigherCat.IsWeakEquivalence.of_comp_left
      (HigherCat.isWeakEquivalence_of_isIso (pointIso q t).hom) ?_
    rw [← e]
    exact h.comp (HigherCat.isWeakEquivalence_of_isIso _)
  · intro h
    refine HigherCat.IsWeakEquivalence.of_comp_right
      (HigherCat.isWeakEquivalence_of_isIso (pointIso q' t).hom) ?_
    rw [e]
    exact (HigherCat.isWeakEquivalence_of_isIso _).comp h

end InfinityCat.mapOver

namespace SSet

open InfinityCat

variable {B W W' : SSet.{u}} {q : W ⟶ B} {q' : W' ⟶ B}

/-- The map of fibres over a vertex given by a map over the base. -/
abbrev overFibreMap {X Y : Over B} (f : X ⟶ Y) (b : B _⦋0⦌) :
    pullback X.hom (SSet.const (X := Δ[0]) b) ⟶ pullback Y.hom (SSet.const (X := Δ[0]) b) :=
  pullback.map X.hom (SSet.const b) Y.hom (SSet.const b) f.left (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans (Over.w f).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The vertices of the map of an edge are its ends. -/
theorem yonedaEquiv_symm_edge_app {x y : B _⦋0⦌} (e : Edge x y) :
    (yonedaEquiv.symm e.edge).app _ (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) = x ∧
      (yonedaEquiv.symm e.edge).app _ (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) = y := by
  constructor
  · refine Eq.trans ?_ e.src_eq
    refine congrArg (fun g : ⦋0⦌ ⟶ ⦋1⦌ => B.map g.op e.edge) ?_
    ext i
    fin_cases i
    rfl
  · refine Eq.trans ?_ e.tgt_eq
    refine congrArg (fun g : ⦋0⦌ ⟶ ⦋1⦌ => B.map g.op e.edge) ?_
    ext i
    fin_cases i
    rfl

/-- A map of left fibrations over a quasicategory is a weak equivalence on the fibre over the
source of an invertible edge iff it is one on the fibre over its target. -/
theorem isWeakEquivalence_fibre_iff_of_isInvertibleEdge [Quasicategory B] (hq : leftFibrations q)
    (hq' : leftFibrations q') (f : W ⟶ W') (hf : f ≫ q' = q) {x y : B _⦋0⦌} (e : Edge x y)
    (he : InfinityCat.IsInvertibleEdge e) :
    HigherCat.IsWeakEquivalence
        (pullback.map q (SSet.const (X := Δ[0]) x) q' (SSet.const x) f (𝟙 _) (𝟙 _)
          ((Category.comp_id _).trans hf.symm)
          ((Category.comp_id _).trans (Category.id_comp _).symm)) ↔
      HigherCat.IsWeakEquivalence
        (pullback.map q (SSet.const (X := Δ[0]) y) q' (SSet.const y) f (𝟙 _) (𝟙 _)
          ((Category.comp_id _).trans hf.symm)
          ((Category.comp_id _).trans (Category.id_comp _).symm)) := by
  let K : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ B := snd _ _ ≫ yonedaEquiv.symm e.edge
  have h₀ : ι₀ ≫ K = SSet.const x := by
    rw [← Category.assoc, ι₀_snd, SSet.const_comp, (yonedaEquiv_symm_edge_app e).1]
  have h₁ : ι₁ ≫ K = SSet.const y := by
    rw [← Category.assoc, ι₁_snd, SSet.const_comp, (yonedaEquiv_symm_edge_app e).2]
  have hK : IsInvertibleTransformation K := fun z =>
    InfinityCat.isInvertibleEdge_of_edge_eq (f := e)
      (by simp [K, ← Category.assoc]) he
  rw [← mapOver.isWeakEquivalence_postcomp_const_iff x f hf,
    ← mapOver.isWeakEquivalence_postcomp_const_iff y f hf,
    mapOver.isWeakEquivalence_postcomp_iff_of_precomp ι₀ h₀ hq hq' f hf
      (isEquivalence_precomp_cylinder_zero hq K h₀)
      (isEquivalence_precomp_cylinder_zero hq' K h₀),
    mapOver.isWeakEquivalence_postcomp_iff_of_precomp ι₁ h₁ hq hq' f hf
      (isEquivalence_precomp_cylinder_one hq K hK h₁)
      (isEquivalence_precomp_cylinder_one hq' K hK h₁)]

end SSet
