import Canon.Lemmas.DerivedGeometry.Postnikov.DiscreteFibres
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.InitialTorsors
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.DiagramFamilies

/-!
# Restrictions of diagrams over ordinary algebras

Over an ordinary algebra the maps out of a diagram of classical points into a classifying stack
are the diagrams of torsors.  So restriction to a part is a weak equivalence when one family of
torsors gives all diagrams of torsors on the whole and on the part, as for a diagram with an
initial vertex whose value is the fibre product of the values at two vertices over a common one.

## Main results

* `LanglandsSpectral.isWeakEquivalence_fibre_diagramRestrict_of_curried`
* `LanglandsSpectral.isWeakEquivalence_fibre_diagramRestrict_of_square`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry DerivedGeometry InfinityCat InfinityCat.mappingFibration

noncomputable section

namespace LanglandsSpectral

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} {J J' : Type (u + 1)} [Category.{u} J] [Category.{u} J']
  {F : J ⥤ ReductionPoint X} {F' : J' ⥤ ReductionPoint X} {BG : DerivedGeometry.Prestack k}
  (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj)
  (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
    (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
      (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
      (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
      ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
      ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))

include hψ in
/-- **Restriction over an algebra is a weak equivalence when one family of torsors gives the
diagrams of torsors on the whole and on the part.** -/
theorem isWeakEquivalence_fibre_diagramRestrict_of_curried {C C' : Type (u + 1)}
    [Category.{u} C] [Category.{u} C'] {r : C ⥤ CommAlgCat.{u} k}
    {Φ : C × J ⥤ LocallyTrivialTorsor k H}
    (hΦ : Φ ⋙ LocallyTrivialTorsor.forget k H =
      r.prod (F ⋙ ReductionPoint.forget X) ⋙ MonoidalCategory.tensor (CommAlgCat.{u} k))
    (R : CommAlgCat.{u} k) (x : C' ⥤ C) (hx : x ⋙ r = (Functor.const C').obj R)
    (G : J' ⥤ J) (h : G ⋙ F = F')
    (hΦ' : ((𝟭 C).prod G ⋙ Φ) ⋙ LocallyTrivialTorsor.forget k H =
      r.prod (F' ⋙ ReductionPoint.forget X) ⋙ MonoidalCategory.tensor (CommAlgCat.{u} k))
    (hS : (TorsorValues.curried
      (torsorsAt_forget r (F ⋙ ReductionPoint.forget X) hΦ R x hx)).IsEquivalence)
    (hS' : (TorsorValues.curried
      (torsorsAt_forget r (F' ⋙ ReductionPoint.forget X) hΦ' R x hx)).IsEquivalence) :
    HigherCat.IsWeakEquivalence (SSet.overFibreMap (diagramRestrict BG G h)
      ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm R))) := by
  obtain ⟨f, hf⟩ := exists_isDiagramFamily F r ψ Φ hΦ
  refine HigherCat.IsWeakEquivalence.of_comp_left (hf.isWeakEquivalence_familyAt hΦ hψ R x hx hS) ?_
  exact (congrArg HigherCat.IsWeakEquivalence
    (DeRhamLine.LinePoint.fibreFamily_comp R r x f (nerveMap_comp_eq_const r R x hx)
      (diagramRestrict BG G h))).mpr
      ((hf.diagramRestrict hΦ G h).isWeakEquivalence_familyAt hΦ' hψ R x hx hS')

variable [Algebra.Smooth k H] [Quiver.IsThin J] [Quiver.IsThin J']

include hψ in
/-- **A vertex that is the fibre product of two others can be left out over ordinary algebras.** -/
theorem isWeakEquivalence_fibre_diagramRestrict_of_square {j₀ : J} (hj : IsInitial j₀)
    (G : J' ⥤ J) (h : G ⋙ F = F') {a b m : J'} (ha : a ⟶ m) (hb : b ⟶ m)
    (hcov : ∀ w, Nonempty (a ⟶ w) ∨ Nonempty (b ⟶ w))
    (hm : ∀ w, Nonempty (a ⟶ w) → Nonempty (b ⟶ w) → Nonempty (m ⟶ w))
    (hsq : ∀ R : CommAlgCat.{u} k,
      let v := valuesAt (F ⋙ ReductionPoint.forget X) R
      (∀ x y, (v.map (hj.to (G.obj a))).hom x = (v.map (hj.to (G.obj a))).hom y →
        (v.map (hj.to (G.obj b))).hom x = (v.map (hj.to (G.obj b))).hom y → x = y) ∧
      (∀ x₁ x₂, (v.map (G.map ha)).hom x₁ = (v.map (G.map hb)).hom x₂ →
        ∃ x, (v.map (hj.to (G.obj a))).hom x = x₁ ∧ (v.map (hj.to (G.obj b))).hom x = x₂) ∧
      (∃ σ, σ ≫ v.map (hj.to (G.obj b)) = 𝟙 _) ∧
      Function.Surjective (v.map (G.map ha)).hom ∧
      IsNilpotent (RingHom.ker (v.map (G.map ha)).hom.toRingHom))
    {B : CommDGAlgCat.{u} k} (hB : ∀ i ≠ 0, B.obj.deg i = ⊥) :
    HigherCat.IsWeakEquivalence (SSet.overFibreMap (diagramRestrict BG G h) (resolvedPoint B)) := by
  have := animatedAlgebras.quasicategory k
  refine isWeakEquivalence_fibre_resolvedPoint_of_discrete (diagramStack F BG).property
    (diagramStack F' BG).property _ (fun R => ?_) hB
  obtain ⟨hinj, hglue, hsec, hsurj, hker⟩ := hsq R
  let v := valuesAt (F ⋙ ReductionPoint.forget X) R
  have hid : v.map (hj.to j₀) = 𝟙 _ := (congrArg v.map (hj.hom_ext _ (𝟙 _))).trans (v.map_id _)
  have hid' : v.map ((𝟭 J).map (𝟙 j₀)) = 𝟙 _ := v.map_id _
  refine isWeakEquivalence_fibre_diagramRestrict_of_curried ψ hψ
    (initialTorsors_restrict_forget (H := H) hj R (G := 𝟭 J) (Functor.id_comp _)) R
    (𝟭 (InitialFamily H (F ⋙ ReductionPoint.forget X) j₀ R)) rfl G h
    (initialTorsors_restrict_forget hj R (congrArg (· ⋙ ReductionPoint.forget X) h)) ?_ ?_
  · refine isEquivalence_curried_initialTorsors hj R (Functor.id_comp _) (a := j₀) (b := j₀)
      (m := j₀) (𝟙 _) (𝟙 _) (fun w => Or.inl ⟨hj.to w⟩) (fun w _ _ => ⟨hj.to w⟩)
      (fun x y e _ => ?_) (fun x₁ x₂ e => ?_) ⟨𝟙 _, ?_⟩ (fun x => ?_) ⟨1, ?_⟩
    · change (v.map (hj.to j₀)).hom x = (v.map (hj.to j₀)).hom y at e
      rwa [hid] at e
    · change (v.map ((𝟭 J).map (𝟙 j₀))).hom x₁ = (v.map ((𝟭 J).map (𝟙 j₀))).hom x₂ at e
      rw [hid'] at e
      obtain rfl : x₁ = x₂ := e
      refine ⟨x₁, ?_, ?_⟩ <;>
      · change (v.map (hj.to j₀)).hom x₁ = x₁
        rw [hid]
        rfl
    · exact (Category.id_comp _).trans hid
    · refine ⟨x, ?_⟩
      change (v.map ((𝟭 J).map (𝟙 j₀))).hom x = x
      rw [hid']
      rfl
    · rw [pow_one]
      refine (RingHom.injective_iff_ker_eq_bot _).1 ?_
      change Function.Injective (v.map ((𝟭 J).map (𝟙 j₀))).hom
      rw [hid']
      exact fun _ _ e => e
  · exact isEquivalence_curried_initialTorsors hj R
      (congrArg (· ⋙ ReductionPoint.forget X) h) ha hb hcov hm hinj hglue hsec hsurj hker

end LanglandsSpectral

end
