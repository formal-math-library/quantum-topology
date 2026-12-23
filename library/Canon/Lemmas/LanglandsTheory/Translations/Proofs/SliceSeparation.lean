import Canon.Lemmas.LanglandsTheory.Translations.Proofs.StepPoints
import Canon.Lemmas.LanglandsTheory.Translations.Proofs.StepSeparation
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SliceDGPoints

/-!
# Translation sections differ at every point

At a coordinate, translation sections of the chains of steps over a translation point with
different cocharacters have no morphism between their values at any point with non-trivial algebra:
such a morphism gives two translation chains over the point with one image.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main results

* `LanglandsTheory.Translations.eq_of_sliceHom`: one image, one family of cocharacters.
* `LanglandsTheory.Translations.exists_separated_translationSections`: the sections, separated, with
  edges to them from the points under translation chains.
-/

noncomputable section

universe u

open CategoryTheory Simplicial AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsSpectral DerivedGeometry FactorisationOperation
open LanglandsTheory.Hecke

namespace LanglandsTheory.Translations

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {p : ℕ} {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X}
  {ϖ : discRing ((offNode (isHecke_stepsOperation p)).disc fun _ => x).tuple}
  {v : (PuncturedDiscData.functionsFunctor.obj
    ((offNode (isHecke_outputPart p)).disc fun _ => x) : Type u)ˣ}
  (hgen : ∀ i, pointDiscIdeal ((offNode (isHecke_stepsOperation p)).disc fun _ => x).tuple i =
    Ideal.span {ϖ})
  (hv : (stepsUnit v).val = (toPuncturedAt
    ((offNode (isHecke_stepsOperation p)).disc fun _ => x).tuple
    ((offNode (isHecke_stepsOperation p)).disc fun _ => x).puncturedLabels).hom ϖ)

omit [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [IsAlgClosed k] [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom] in
/-- A morphism of the slice, read on chains. -/
theorem comp_snd_of_sliceHom {vt : ChainFibre k H X (outputPart (stepsOperation p))}
    {w z : (stepSlice p vt).obj} (φ : w ⟶ z) {ψ : w.1.1 ⟶ vt.1}
    (hw : ψ ≫ w.2.1 = transportHom (chainBase k H X) chainBase_exists_lift
      (toOutputPart (stepsOperation p)) w.1) :
    ψ ≫ z.2.1 = φ.1.1 ≫ transportHom (chainBase k H X)
      chainBase_exists_lift (toOutputPart (stepsOperation p)) z.1 := by
  have h : w.2.1 ≫ ((operationTransport (chainBase k H X) chainBase_exists_lift
      chainBase_existsUnique_factor (toOutputPart (stepsOperation p))).map φ.1).1 = z.2.1 :=
    congrArg Subtype.val φ.2
  refine (congrArg (ψ ≫ ·) h.symm).trans ((Category.assoc _ _ _).symm.trans ?_)
  exact (congrArg (· ≫ ((operationTransport (chainBase k H X) chainBase_exists_lift
      chainBase_existsUnique_factor (toOutputPart (stepsOperation p))).map φ.1).1) hw).trans
    ((transportTransformation (chainBase k H X) chainBase_exists_lift
      chainBase_existsUnique_factor (toOutputPart (stepsOperation p))).naturality φ.1).symm

omit [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
include hgen hv in
/-- **Translation chains with one image in the slice have the same cocharacters.** -/
theorem eq_of_sliceHom {l l' : Fin (p + 1) → (Λ →+ ℤ)} {c : Λ →+ ℤ} (hl : ∑ a, l a = c)
    (hl' : ∑ a, l' a = c) {z : (stepSlice p (translationPoint P v c)).obj}
    [Nontrivial (z.1.1.algebra : Type u)]
    {w w' : (stepSlice p (translationPoint P v c)).obj} (e : w.1 = translationChain P v l)
    (e' : w'.1 = translationChain P v l')
    (hw : eqToHom (congrArg Subtype.val e) ≫ translationHom P v l hl ≫ w.2.1 =
      transportHom (chainBase k H X) chainBase_exists_lift
        (toOutputPart (stepsOperation p)) w.1)
    (hw' : eqToHom (congrArg Subtype.val e') ≫ translationHom P v l' hl' ≫ w'.2.1 =
      transportHom (chainBase k H X) chainBase_exists_lift
        (toOutputPart (stepsOperation p)) w'.1)
    (φ : w ⟶ z) (φ' : w' ⟶ z) : l = l' := by
  obtain ⟨y, γ⟩ := w
  obtain ⟨y', γ'⟩ := w'
  obtain rfl : y = translationChain P v l := e
  obtain rfl : y' = translationChain P v l' := e'
  simp only [eqToHom_refl, Category.id_comp] at hw hw'
  let K := transportHom (chainBase k H X) chainBase_exists_lift
    (toOutputPart (stepsOperation p)) z.1
  let T := transportObj (chainBase k H X) chainBase_exists_lift
    (toOutputPart (stepsOperation p)) z.1
  have h := comp_snd_of_sliceHom φ hw
  have h' := comp_snd_of_sliceHom φ' hw'
  have hK : K.map = eqToHom (transportObj_snd (chainBase k H X) chainBase_exists_lift
      (toOutputPart (stepsOperation p)) z.1) :=
    congrArg Prod.snd (map_transportHom (chainBase k H X) chainBase_exists_lift _ z.1)
  have : IsIso K.map := by
    rw [hK]
    exact ⟨eqToHom (transportObj_snd (chainBase k H X) chainBase_exists_lift
      (toOutputPart (stepsOperation p)) z.1).symm, eqToHom_trans _ _, eqToHom_trans _ _⟩
  have m : @Eq (R ⟶ T.1.algebra) (φ.1.1.map ≫ K.map) z.2.1.map :=
    (congrArg ChainPoint.Hom.map h).symm.trans (Category.id_comp _)
  have m' : @Eq (R ⟶ T.1.algebra) (φ'.1.1.map ≫ K.map) z.2.1.map :=
    (congrArg ChainPoint.Hom.map h').symm.trans (Category.id_comp _)
  have mm : ∀ a b : R ⟶ z.1.1.algebra, a ≫ K.map = z.2.1.map → b ≫ K.map = z.2.1.map → a = b :=
    fun a b ha hb => (cancel_mono K.map).1 (ha.trans hb.symm)
  refine eq_of_chainHom hgen hv hl hl' z.1.2 T.2 φ.1.1 φ'.1.1
    (mm φ.1.1.map φ'.1.1.map m m')
    (fiber_map_fst (chainBase k H X) φ.1) (fiber_map_fst (chainBase k H X) φ'.1) K
    (congrArg Prod.fst (map_transportHom (chainBase k H X) chainBase_exists_lift _ z.1)) z.2.1
    (fiber_map_fst (chainBase k H X) z.2) h h'

omit [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
include hgen hv in
/-- **Translation sections differ at every point**: sections through translation chains with
distinct cocharacters have no morphisms between their values over non-trivial algebras, and every
point under one of the chains is joined to its section by an edge over an identity of algebras. -/
theorem exists_separated_translationSections {ι : Type} {c : Λ →+ ℤ}
    (l : ι → Fin (p + 1) → (Λ →+ ℤ)) (hl : ∀ i, ∑ a, l i a = c) (hinj : Function.Injective l) :
    ∃ G : ι → ((ClassicalPrestack.ofFunctor (coyoneda.obj
          (Opposite.op (translationPoint P v c).1.algebra))).toBasedCategory ⥤ᵇ
        (stepSlice p (translationPoint P v c)).toBasedCategory),
      (∀ i, (G i).comp (stepSliceParams p (translationPoint P v c)) = BasedFunctor.id _) ∧
      (∀ i a, ∃ w : (stepSlice p (translationPoint P v c)).obj,
        w.1 = translationChain P v (l i) ∧ Nonempty (w ⟶ (G i).obj a)) ∧
      (∀ i j, i ≠ j → ∀ a : (coyoneda.obj (Opposite.op
          (translationPoint P v c).1.algebra)).Elements,
        Nontrivial (a.1 : Type u) → IsEmpty ((G i).obj a ⟶ (G j).obj a)) ∧
      ∀ i (q : (Prestack.dgPoints (stepSlice p (translationPoint P v c)).deRham :
            SSet.{u + 1}) _⦋0⦌)
        {z : (stepSlice p (translationPoint P v c)).obj}
        (_ : ClassicalPrestack.classicalPointAt q = z) (ψ : translationChain P v (l i) ⟶ z.1),
        translationHom P v (l i) (hl i) ≫ z.2.1 = ψ.1 ≫ transportHom (chainBase k H X)
          chainBase_exists_lift (toOutputPart (stepsOperation p)) z.1 →
        ∃ e : SSet.Edge q ((Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (G i))).app _
            ((Prestack.dgPointsMap (ClassicalPrestack.deRhamMap
              (stepSliceParams p (translationPoint P v c)))).app _ q)),
          (Prestack.dgPoints.algebra (stepSlice p (translationPoint P v c)).deRham).app _ e.edge =
            (DGAlgebra k).σ 0
              ((Prestack.dgPoints.algebra (stepSlice p (translationPoint P v c)).deRham).app _
                q) := by
  choose w e hw hcw using fun i => exists_translationSection P v (l i) (hl i)
  choose G hG hφ using fun i => exists_section_of_point
    (stepSliceParams p (translationPoint P v c)) (w i)
    (eqToIso (congrArg (fun z : ChainFibre k H X (stepsOperation p) => z.1.algebra) (e i).symm))
    (hw i)
  refine ⟨G, hG, fun i a => ⟨w i, e i, ⟨(hφ i a).choose⟩⟩, fun i j hij a ha => ⟨fun θ => ?_⟩,
    fun i q z hq ψ hψ => ?_⟩
  · obtain ⟨φ, hφa, -⟩ := hφ i a
    obtain ⟨φ', hφb, -⟩ := hφ j a
    have : Nontrivial (((G j).obj a).1.1.algebra : Type u) :=
      (congrArg (fun A : CommAlgCat.{u} k => Nontrivial (A : Type u)) hφb).mpr ha
    exact hij (hinj (eq_of_sliceHom hgen hv (hl i) (hl j) (e i) (e j) (hcw i) (hcw j)
      (φ ≫ θ) φ'))
  · subst hq
    have : IsIso (ClassicalPrestack.valueAt (stepSliceParams p (translationPoint P v c)) (w i)) :=
      (hw i).symm ▸ (eqToIso (congrArg (fun z : ChainFibre k H X (stepsOperation p) =>
        z.1.algebra) (e i).symm)).isIso_hom
    have : Epi ((chainBase k H X).map
        (eqToHom (congrArg Subtype.val (e i)) ≫ translationHom P v (l i) (hl i))).2 := by
      rw [(chainBase k H X).map_comp]
      have : IsIso ((chainBase k H X).map (eqToHom (congrArg Subtype.val (e i)))).2 :=
        ((CategoryTheory.Prod.snd _ _).mapIso ((chainBase k H X).mapIso
          (eqToIso (congrArg Subtype.val (e i))))).isIso_hom
      have : Epi ((chainBase k H X).map (translationHom P v (l i) (hl i))).2 :=
        inferInstanceAs (Epi (𝟙 R))
      exact epi_comp _ _
    obtain ⟨χ, -⟩ := exists_sliceHom_of_comp (p := chainBase k H X) chainBase_exists_lift
      chainBase_existsUnique_factor (toOutputPart (stepsOperation p)) (v := translationPoint P v c)
      (w := w i) (u := ClassicalPrestack.classicalPointAt q)
      (eqToHom (congrArg Subtype.val (e i)) ≫ translationHom P v (l i) (hl i))
      ((Category.assoc _ _ _).trans (hcw i)) (eqToHom (e i) ≫ ψ) (by
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hψ).trans
          ((Category.assoc _ _ _).symm.trans ?_))
        refine congrArg (· ≫ _) (congrArg (· ≫ ψ.1) ?_)
        exact (eqToHom_map Functor.Fiber.fiberInclusion (e i)).symm)
    exact exists_edge_sectionPoint _ (hG i) q (hφ i _).choose χ

end LanglandsTheory.Translations

end
