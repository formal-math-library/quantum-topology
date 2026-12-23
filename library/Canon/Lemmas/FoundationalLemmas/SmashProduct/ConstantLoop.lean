import Canon.CategoryTheory.InfinityTwo.Basic
import Canon.Lemmas.InfinityTwo.HoVertex
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.ZMod.Defs

/-!
# A constant map that is essentially surjective and not fully faithful

When a constant map is a categorical equivalence, its value has no endomorphism but the identity
in the homotopy category. So a map that is constant at the vertex of the nerve of the group of
order two is no categorical equivalence, although it meets every isomorphism class of vertices:
a monoidal identification is more than essential surjectivity.

## Main results

* `FoundationalLemmas.SmashProduct.eq_id_of_isCategoricalEquivalence_const`
* `FoundationalLemmas.SmashProduct.not_isCategoricalEquivalence_const_loop`
* `FoundationalLemmas.SmashProduct.forall_vertexIso_const_loop`
-/

universe u

open CategoryTheory Simplicial Limits Opposite SSet SimplicialCategory

noncomputable section

namespace FoundationalLemmas.SmashProduct

/-- A categorical equivalence that is constant leaves no loop at its value but the identity. -/
theorem eq_id_of_isCategoricalEquivalence_const {C X : SSet.{u}} {v : X _⦋0⦌}
    (h : IsCategoricalEquivalence (const v : C ⟶ X))
    (g : (hoFunctor.obj.equiv X).symm v ⟶ (hoFunctor.obj.equiv X).symm v) : g = 𝟙 _ := by
  have hr : eHomWhiskerLeft SSet Δ[0] (const v : C ⟶ X) ≫ X.fromEHomStdSimplexZero =
      stdSimplex.isTerminalObj₀.from _ ≫ yonedaEquiv.symm v := by
    ext n φ
    rfl
  have hs : X.toEHomStdSimplexZero ≫ X.fromEHomStdSimplexZero = 𝟙 X :=
    toEHomStdSimplexZero_fromEHomStdSimplexZero X
  let F := (hoFunctor.map (eHomWhiskerLeft SSet Δ[0] (const v : C ⟶ X))).toFunctor
  let R := (hoFunctor.map X.fromEHomStdSimplexZero).toFunctor
  let S := (hoFunctor.map X.toEHomStdSimplexZero).toFunctor
  have hSR : S ⋙ R = 𝟭 _ := by
    have := congrArg (fun f => (hoFunctor.map f).toFunctor) hs
    simpa [S, R] using this
  have : F.IsEquivalence := h Δ[0]
  have hFR : ∀ {a b} (m : a ⟶ b), ∃ p, (F ⋙ R).map m = eqToHom p := by
    have e : F ⋙ R =
      (hoFunctor.map (stdSimplex.isTerminalObj₀.from (sHom Δ[0] C))).toFunctor ⋙
        (hoFunctor.map (yonedaEquiv.symm v)).toFunctor := by
      have := congrArg (fun f => (hoFunctor.map f).toFunctor) hr
      simp only [Functor.map_comp, Cat.Hom.comp_toFunctor] at this
      exact this
    intro a b m
    let Q := (hoFunctor.map (stdSimplex.isTerminalObj₀.from (sHom Δ[0] C))).toFunctor
    have p : Q.obj a = Q.obj b :=
      Subsingleton.elim (α := ((truncation 2).obj Δ[0]).HomotopyCategory) _ _
    have q : Q.map m = eqToHom p :=
      @Subsingleton.elim _
        (IsDiscrete.subsingleton (C := ((truncation 2).obj Δ[0]).HomotopyCategory) _ _) _ _
    refine ⟨?_, ?_⟩
    · rw [e]
      simp only [Functor.comp_obj]
      exact congrArg _ p
    · rw [Functor.congr_hom e m, Functor.comp_map, q]
      simp [eqToHom_map]
  obtain ⟨i⟩ : Nonempty (F.obj (F.objPreimage (S.obj ((hoFunctor.obj.equiv X).symm v))) ≅
      S.obj ((hoFunctor.obj.equiv X).symm v)) := ⟨F.objObjPreimageIso _⟩
  obtain ⟨p, hp⟩ := hFR (F.preimage (i.hom ≫ S.map g ≫ i.inv))
  have h1 : R.map (S.map g) = 𝟙 _ := by
    simp only [Functor.comp_map, Functor.map_preimage, Functor.map_comp, eqToHom_refl] at hp
    have := congrArg (fun x => R.map i.inv ≫ x ≫ R.map i.hom) hp
    simpa [← Functor.map_comp, ← Functor.map_comp_assoc] using this
  have h2 := Functor.congr_hom hSR g
  simp only [Functor.comp_map, h1, Functor.id_map] at h2
  let q := Functor.congr_obj hSR ((hoFunctor.obj.equiv X).symm v)
  have := congrArg (fun x => eqToHom q.symm ≫ x ≫ eqToHom q) h2
  simpa using this.symm

/-- A map that is constant at the vertex of the nerve of the group of order two is no categorical
equivalence. -/
theorem not_isCategoricalEquivalence_const_loop {C : SSet.{0}} :
    ¬ IsCategoricalEquivalence
      (const (nerveEquiv.symm (SingleObj.star (Multiplicative (ZMod 2)))) :
        C ⟶ nerve (SingleObj (Multiplicative (ZMod 2)))) := fun h => by
  let P := SingleObj (Multiplicative (ZMod 2))
  let i := nerveFunctorCompHoFunctorIso.{0}.app (Cat.of P)
  let G := (Cat.equivOfIso i).functor
  let o := (hoFunctor.obj.equiv (nerve P)).symm
    (nerveEquiv.symm (SingleObj.star (Multiplicative (ZMod 2))))
  let m : G.obj o ⟶ G.obj o := Multiplicative.ofAdd (1 : ZMod 2)
  have hm : m = 𝟙 _ :=
    (G.map_preimage m).symm.trans ((congrArg G.map
      (eq_id_of_isCategoricalEquivalence_const h (G.preimage m))).trans (G.map_id o))
  exact absurd (congrArg Multiplicative.toAdd hm) (show (1 : ZMod 2) ≠ 0 by decide)

/-- That map meets every isomorphism class of vertices, so it fails only to be fully faithful. -/
theorem forall_vertexIso_const_loop {C : SSet.{0}} (x : C _⦋0⦌)
    (y : (nerve (SingleObj (Multiplicative (ZMod 2)))) _⦋0⦌) :
    VertexIso _ ((const (nerveEquiv.symm (SingleObj.star (Multiplicative (ZMod 2)))) :
      C ⟶ nerve (SingleObj (Multiplicative (ZMod 2)))).app _ x) y := by
  have h : ((const (nerveEquiv.symm (SingleObj.star (Multiplicative (ZMod 2)))) :
      C ⟶ nerve (SingleObj (Multiplicative (ZMod 2)))).app _ x) = y :=
    nerveEquiv.injective (Subsingleton.elim (α := PUnit) _ _)
  exact h ▸ ⟨Iso.refl _⟩

end FoundationalLemmas.SmashProduct
