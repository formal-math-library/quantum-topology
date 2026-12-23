import Canon.Lemmas.CategoryTheory.LocalizationRepresents
import Canon.Lemmas.HigherCat.PathSpace
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Components of function spaces as maps of a homotopy category

Let `L ⊣ S` be an adjunction whose counit consists of weak equivalences, and let `P` be a
contravariant functor to simplicial sets whose components do not change along weak equivalences.
Suppose that the maps from every simplicial set `K` to the values of `P` are represented by an
object `T K`, and that an object `U` with a vertex of `P U` is weakly equivalent to the objects of
the point and the interval. Then the components of `P ∘ S` are the maps of the homotopy category
into any object with which `U` is weakly equivalent.

## Main statements

* `HigherCat.bijective_pull_of_represents`
-/

universe w v u v' u'

open CategoryTheory Simplicial Opposite Localization.Construction

namespace HigherCat

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {W : MorphismProperty C}
  {L : D ⥤ C} {S : C ⥤ D} (P : D ⥤ SSet.{w}ᵒᵖ) (T : SSet.{w} → D)
  (e : ∀ K E, (E ⟶ T K) ≃ (K ⟶ (P.obj E).unop))

/-- The vertex of `P` that a map to the representing object of the point gives. -/
def representedVertex {E : D} (g : E ⟶ T Δ[0]) : (P.obj E).unop _⦋0⦌ :=
  SSet.yonedaEquiv (e Δ[0] E g)

variable (he : ∀ K {E E'} (f : E ⟶ E') (g : E' ⟶ T K), e K E (f ≫ g) = e K E' g ≫ (P.map f).unop)
  {U : D} (ι : (P.obj U).unop _⦋0⦌)

include he in
/-- The vertex of a composite. -/
theorem representedVertex_comp {E E' : D} (f : E ⟶ E') (g : E' ⟶ T Δ[0]) :
    representedVertex P T e (f ≫ g) = (P.map f).unop.app _ (representedVertex P T e g) := by
  rw [representedVertex, he]
  rfl

include he in
/-- Localization identifies two maps to the representing object of the point that give vertices
joined by an edge. -/
theorem map_eq_of_edge (hU : W (L.map ((e Δ[1] U).symm (SSet.const ι)))) {E : D}
    {g g' : E ⟶ T Δ[0]}
    (a : (P.obj E).unop.Edge (representedVertex P T e g) (representedVertex P T e g')) :
    W.Q.map (L.map g) = W.Q.map (L.map g') := by
  let d : Fin 2 → (T Δ[1] ⟶ T Δ[0]) := fun i =>
    (e Δ[0] _).symm (intervalVertex i ≫ e Δ[1] _ (𝟙 _))
  have hd : ∀ i {E' : D} (f : E' ⟶ T Δ[1]), e Δ[0] _ (f ≫ d i) = intervalVertex i ≫ e Δ[1] _ f :=
    fun i E' f => by
      rw [he, Equiv.apply_symm_apply, Category.assoc, ← he, Category.comp_id]
  let h : E ⟶ T Δ[1] := (e Δ[1] E).symm (SSet.yonedaEquiv.symm a.edge)
  have hvertex : ∀ f : E ⟶ T Δ[0], SSet.const (representedVertex P T e f) = e Δ[0] E f := fun f =>
    (SSet.yonedaEquiv_symm_zero _).symm.trans (SSet.yonedaEquiv.symm_apply_apply _)
  have h₀ : h ≫ d 0 = g := (e Δ[0] E).injective (by
    rw [hd, Equiv.apply_symm_apply, intervalVertex_zero_comp_edge, hvertex])
  have h₁ : h ≫ d 1 = g' := (e Δ[0] E).injective (by
    rw [hd, Equiv.apply_symm_apply, intervalVertex_one_comp_edge, hvertex])
  have hsame : W.Q.map (L.map (d 0)) = W.Q.map (L.map (d 1)) := by
    have : IsIso (W.Q.map (L.map ((e Δ[1] U).symm (SSet.const ι)))) := W.Q_inverts _ hU
    rw [← cancel_epi (W.Q.map (L.map ((e Δ[1] U).symm (SSet.const ι)))), ← W.Q.map_comp,
      ← W.Q.map_comp, ← L.map_comp, ← L.map_comp]
    refine congrArg (fun f => W.Q.map (L.map f)) ((e Δ[0] U).injective ?_)
    rw [hd, hd, Equiv.apply_symm_apply, SSet.comp_const, SSet.comp_const]
  rw [← h₀, ← h₁, L.map_comp, L.map_comp, W.Q.map_comp, W.Q.map_comp, hsame]

/-- The components of a contravariant functor to simplicial sets. -/
abbrev components : D ⥤ (Type w)ᵒᵖ :=
  P ⋙ SSet.π₀Functor.op

variable (adj : L ⊣ S) (hε : ∀ X, W (adj.counit.app X)) (hPS : W.IsInvertedBy (S ⋙ components P))
  (hη : ∀ E, IsIso ((components P).map (adj.unit.app E)))
  (hU : W (L.map ((e Δ[1] U).symm (SSet.const ι))))

include he adj hε hη hU in
/-- **Components as maps of the homotopy category.** The restriction of the vertex `ι` along a map
`j : S Z ⟶ U` that becomes a weak equivalence is universal: every component of `P ∘ S` is its
pullback along exactly one map of the localized category. -/
theorem bijective_pull_of_represents {Z : C} (j : S.obj Z ⟶ U)
    (hj : W (L.map (j ≫ (e Δ[0] U).symm (SSet.const ι)))) (X : C) :
    Function.Bijective fun φ : W.Q.obj X ⟶ W.Q.obj Z =>
      pull (lift (S ⋙ components P) hPS) φ (SSet.π₀.mk ((P.map j).unop.app _ ι)) := by
  have hid : ∀ {E : D} (g : E ⟶ T Δ[0]), ((components P).map g).unop
      (SSet.π₀.mk (representedVertex P T e (𝟙 _))) = SSet.π₀.mk (representedVertex P T e g) :=
    fun g => congrArg SSet.π₀.mk ((representedVertex_comp P T e he g (𝟙 _)).symm.trans
      (congrArg (representedVertex P T e) (Category.comp_id g)))
  have h := bijective_of_adjunction adj hε (components P) hPS hη
    (T := T Δ[0]) (SSet.π₀.mk (representedVertex P T e (𝟙 _))) (fun E c => ?_)
    (fun E g g' hg => ?_) _ hj X
  · have hι : representedVertex P T e ((e Δ[0] U).symm (SSet.const ι)) = ι := by
      rw [representedVertex, Equiv.apply_symm_apply, ← SSet.yonedaEquiv_symm_zero,
        Equiv.apply_symm_apply]
    rw [hid, representedVertex_comp P T e he, hι] at h
    exact h
  · obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective (X := (P.obj E).unop) c
    refine ⟨(e Δ[0] E).symm (SSet.yonedaEquiv.symm v), (hid _).trans (congrArg SSet.π₀.mk ?_)⟩
    rw [representedVertex, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · have hv : ∀ v : (P.obj E).unop _⦋0⦌,
        representedVertex P T e ((e Δ[0] E).symm (SSet.yonedaEquiv.symm v)) = v := fun v => by
      rw [representedVertex, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    let ψ : SSet.π₀ (P.obj E).unop → (W.Q.obj (L.obj E) ⟶ W.Q.obj (L.obj (T Δ[0]))) :=
      SSet.π₀.lift (fun v => W.Q.map (L.map ((e Δ[0] E).symm (SSet.yonedaEquiv.symm v))))
        fun v v' a => map_eq_of_edge P T e he ι hU (a.ofEq (hv v).symm (hv v').symm)
    have hψ : ∀ f : E ⟶ T Δ[0],
        ψ (SSet.π₀.mk (representedVertex P T e f)) = W.Q.map (L.map f) := fun f =>
      congrArg (fun a => W.Q.map (L.map a)) ((congrArg (e Δ[0] E).symm
        (SSet.yonedaEquiv.symm_apply_apply _)).trans ((e Δ[0] E).symm_apply_apply f))
    exact (hψ g).symm.trans ((congrArg ψ ((hid g).symm.trans (hg.trans (hid g')))).trans (hψ g'))

end HigherCat
