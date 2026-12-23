import Canon.Lemmas.LanglandsTheory.Translations.Cocharacters
import Canon.Lemmas.LanglandsTheory.Translations.Proofs.SlicePoints
import Canon.Lemmas.LanglandsTheory.Translations.Proofs.StepSlice

/-!
# Translation chains as sections of the chains of steps over a translation point

Over a point of the curve with values in an algebra and a function invertible on its punctured
disc, a cocharacter `c` gives the translation point of the whole, and cocharacters of the steps
with sum `c` give chains of steps over it, with the same algebra: sections of the prestack of
chains of steps over that point.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main definitions

* `LanglandsTheory.Translations.translationPoint`: the point of the whole.
* `LanglandsTheory.Translations.translationChain`: the chains of steps.
* `LanglandsTheory.Translations.translationHom`: the morphism from a chain of steps to the point.

## Main results

* `LanglandsTheory.Translations.exists_translationSection`: the sections.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsSpectral DerivedGeometry FactorisationOperation
open LanglandsTheory.Hecke

namespace LanglandsTheory.Translations

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : HopfAlgebra.BorelTorus k H Λ) {p : ℕ} {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X}
  (v : (PuncturedDiscData.functionsFunctor.obj
    ((offNode (isHecke_outputPart p)).disc fun _ => x) : Type u)ˣ)

omit [IsAlgClosed k] [CharZero k] [IsSmoothProjectiveCurve X.hom] in
/-- A point is its own pullback along the identity. -/
theorem eq_testHom_id_comp : x = testHom (𝟙 R) ≫ x :=
  ((congrArg (· ≫ x) (PuncturedDiscData.testHom_id _)).trans (Category.id_comp _)).symm

/-- **The translation point of the whole.** -/
def translationPoint (c : Λ →+ ℤ) : ChainFibre k H X (outputPart (stepsOperation p)) :=
  ⟨loopsChain (isHecke_outputPart p) x (cocharacterLoops P (fun _ => c) v), rfl⟩

/-- The unit on the disc for the steps. -/
def stepsUnit :
    (PuncturedDiscData.functionsFunctor.obj
      ((offNode (isHecke_stepsOperation p)).disc fun _ => x) : Type u)ˣ :=
  Units.map (PuncturedDiscData.functionsFunctor.map
    (offHom (isHecke_outputPart p) (isHecke_stepsOperation p) (𝟙 R)
      eq_testHom_id_comp)).hom.toRingHom.toMonoidHom v

/-- **The chain of steps by given cocharacters.** -/
def translationChain (l : Fin (p + 1) → (Λ →+ ℤ)) : ChainFibre k H X (stepsOperation p) :=
  ⟨loopsChain (isHecke_stepsOperation p) x (cocharacterLoops P l (stepsUnit v)), rfl⟩

omit [IsAlgClosed k] [CharZero k] in
/-- The unit goes back to itself. -/
theorem map_stepsUnit :
    Units.map (PuncturedDiscData.functionsFunctor.map
      (offHom (isHecke_stepsOperation p) (isHecke_outputPart p) (𝟙 R)
        eq_testHom_id_comp)).hom.toRingHom.toMonoidHom (stepsUnit v) = v := by
  refine Units.ext ?_
  have e : offHom (isHecke_outputPart p) (isHecke_stepsOperation p) (𝟙 R)
        (x := x) eq_testHom_id_comp ≫
      offHom (isHecke_stepsOperation p) (isHecke_outputPart p) (𝟙 R) eq_testHom_id_comp = 𝟙 _ :=
    PuncturedDiscData.Hom.ext (Category.id_comp _)
  have h := congrArg (fun f => (PuncturedDiscData.functionsFunctor.map f).hom v.val) e
  simp only [Functor.map_comp, CategoryTheory.Functor.map_id] at h
  exact h

/-- Steps lifted from the whole: none or all. -/
theorem lift_inputs_toOutputPart (n : ChainNode (outputPart (stepsOperation.{u} p))) :
    (n.lift (toOutputPart (stepsOperation p))).inputs =
      {_a : Fin (p + 1) | (0 : Fin 1) ∈ n.inputs} := by
  have hb : ∀ a : Fin (p + 1), a ∈ inputsBelow (toOutputPart (stepsOperation.{u} p)) := fun a =>
    ⟨rfl, (0 : Fin 1), trivial, rfl, rfl⟩
  refine Set.ext fun a => ⟨?_, fun h => Or.inl ⟨rfl, (0 : Fin 1), h, rfl, rfl⟩⟩
  rintro (⟨-, b, hb', -, -⟩ | ⟨h, -⟩)
  · exact Subsingleton.elim (α := Fin 1) b 0 ▸ hb'
  · exact absurd (hb a) h

omit [IsAlgClosed k] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] in
/-- The sums over lifted steps. -/
theorem stepsSum_lift (l : Fin (p + 1) → (Λ →+ ℤ))
    (n : ChainNode (outputPart (stepsOperation.{u} p))) :
    stepsSum l (n.lift (toOutputPart (stepsOperation p))).inputs =
      stepsSum (fun _ : Fin 1 => ∑ a : Fin (p + 1), l a) n.inputs := by
  rw [lift_inputs_toOutputPart]
  classical
  by_cases h : (0 : Fin 1) ∈ n.inputs
  · have e : n.inputs = Set.univ := Set.eq_univ_of_forall fun b =>
      Subsingleton.elim (α := Fin 1) 0 b ▸ h
    rw [show {_a : Fin (p + 1) | (0 : Fin 1) ∈ n.inputs} = Set.univ from
      Set.eq_univ_of_forall fun _ => h, e, stepsSum_univ, stepsSum_univ]
    exact (Fin.sum_univ_one (fun _ => ∑ a : Fin (p + 1), l a)).symm
  · have e : n.inputs = ∅ := Set.eq_empty_of_forall_notMem fun b hb =>
      h (Subsingleton.elim (α := Fin 1) b 0 ▸ hb)
    rw [show {_a : Fin (p + 1) | (0 : Fin 1) ∈ n.inputs} = ∅ from
      Set.eq_empty_of_forall_notMem fun _ => h, e, stepsSum_empty, stepsSum_empty]

/-- **The morphism from a chain of steps to the point of their sum**, over the map to the whole and
the identity of algebras, with the trivial maps of bundles. -/
def translationHom (l : Fin (p + 1) → (Λ →+ ℤ)) {c : Λ →+ ℤ} (hl : ∑ a, l a = c) :
    (translationChain P v l).1 ⟶ (translationPoint P v c).1 :=
  loopsChainHom (toOutputPart (stepsOperation p)) (𝟙 R) eq_testHom_id_comp _ _
    (comp_cocharacterLoops P (map_stepsUnit v) fun n => hl ▸ stepsSum_lift l n)

omit [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- **Translation chains are sections** of the chains of steps over the point of their sum. -/
theorem exists_translationSection (l : Fin (p + 1) → (Λ →+ ℤ)) {c : Λ →+ ℤ}
    (hl : ∑ a, l a = c) :
    ∃ w : (stepSlice p (translationPoint P v c)).obj,
      ∃ h : w.1 = translationChain P v l,
        ClassicalPrestack.valueAt (stepSliceParams p (translationPoint P v c)) w =
            eqToHom (congrArg (fun z : ChainFibre k H X (stepsOperation p) => z.1.algebra)
              h.symm) ∧
          eqToHom (congrArg Subtype.val h) ≫ translationHom P v l hl ≫ w.2.1 =
            transportHom (chainBase k H X) chainBase_exists_lift
              (toOutputPart (stepsOperation p)) w.1 := by
  obtain ⟨w, h, hw, hc⟩ := exists_slicePoint (chainBase k H X) chainBase_exists_lift
    chainBase_existsUnique_factor (toOutputPart (stepsOperation p))
    (translationPoint P v c) (translationChain P v l) (translationHom P v l hl) rfl
    (Prod.ext ((Category.id_comp _).trans (Category.comp_id _)).symm rfl)
  refine ⟨w, h, (valueAt_sliceParams _ _ _ _ _ w).trans ?_, hc⟩
  change ((chainBase k H X).map w.2.1).2 ≫ eqToHom _ = _
  rw [hw]
  exact eqToHom_trans _ _

end LanglandsTheory.Translations

end
