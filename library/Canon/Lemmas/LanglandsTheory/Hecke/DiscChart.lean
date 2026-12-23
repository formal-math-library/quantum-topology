import Canon.Lemmas.LanglandsTheory.Hecke.DiscOfTuple
import Canon.Lemmas.LanglandsTheory.Hecke.PuncturingIdeal
import Canon.Lemmas.LanglandsTheory.PointsDescend.NodeHoms

/-!
# The charts of the discs of a node by the discs of a tuple

For a tuple that runs over the points of a disc without punctures, the disc of the tuple is a chart
of the disc and the punctured disc of the tuple one of the disc with all points punctured, naturally
in changes of parameters.  Between them lie the discs with some of the points punctured, each with
one ideal of functions for its punctures over all parameters.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main definitions

* `LanglandsTheory.Hecke.discChart`, `LanglandsTheory.Hecke.puncturedChart`

## Main results

* `LanglandsTheory.Hecke.discChart_natural`, `LanglandsTheory.Hecke.puncturedChart_natural`
* `LanglandsTheory.Hecke.exists_chartPuncturingIdeal`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
open LanglandsTheory.PointsDescend

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Hecke

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {D : PuncturedDiscData X}
  {z : I → ((Spec (.of D.algebra)).asOver (Spec (.of k)) ⟶ X)}

omit [IsAlgClosed k] in
/-- An isomorphism of algebras is an isomorphism of spectra. -/
theorem isIso_algHomEquivSpec {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    {φ : A →ₐ[k] B} (h : Function.Bijective φ) : IsIso (algHomEquivSpec φ) := by
  let E := AlgEquiv.ofBijective φ h
  refine ⟨algHomEquivSpec E.symm.toAlgHom, ?_, ?_⟩ <;>
    rw [← algHomEquivSpec_comp, ← algHomEquivSpec_id]
  · exact congrArg _ (AlgHom.ext fun a => E.apply_symm_apply a)
  · exact congrArg _ (AlgHom.ext fun a => E.symm_apply_apply a)

variable (hD : D.punctured = ∅) (hmem : ∀ i, z i ∈ D.points)
  (hall : ∀ p ∈ D.points, ∃ i, z i = p)

/-- The functions on a disc as those on the disc of the tuple. -/
def discIso : discFunctions D →ₐ[k] discRing z :=
  (exists_discFunctions_iso_of_covers hD hmem hall).choose

/-- The functions on the punctured disc as those on the punctured disc of the tuple. -/
def puncturedIso : discFunctions (punctureAll D) →ₐ[k] puncturedRing z :=
  (exists_discFunctions_iso_of_covers hD hmem hall).choose_spec.choose

theorem bijective_discIso : Function.Bijective (discIso hD hmem hall) :=
  (exists_discFunctions_iso_of_covers hD hmem hall).choose_spec.choose_spec.1

theorem bijective_puncturedIso : Function.Bijective (puncturedIso hD hmem hall) :=
  (exists_discFunctions_iso_of_covers hD hmem hall).choose_spec.choose_spec.2.1

/-- The identifications respect restriction to the punctured disc. -/
theorem puncturedIso_map (g : D ⟶ punctureAll D) (hg : g.map = 𝟙 D.algebra) (s : discFunctions D) :
    puncturedIso hD hmem hall (discFunctionsMap g s) =
      algebraMap (discRing z) (puncturedRing z) (discIso hD hmem hall s) := by
  obtain rfl : g = toPunctureAll D := PuncturedDiscData.Hom.ext hg
  exact (exists_discFunctions_iso_of_covers hD hmem hall).choose_spec.choose_spec.2.2.1 s

/-- The disc of the tuple as the disc. -/
def discChart : (Spec (.of (discRing z))).asOver (Spec (.of k)) ⟶
    testScheme (PuncturedDiscData.functionsFunctor.obj D) :=
  algHomEquivSpec (discIso hD hmem hall) ≫ discPoint D

/-- The punctured disc of the tuple as the disc with all points punctured. -/
def puncturedChart : (Spec (.of (puncturedRing z))).asOver (Spec (.of k)) ⟶
    testScheme (PuncturedDiscData.functionsFunctor.obj (punctureAll D)) :=
  algHomEquivSpec (puncturedIso hD hmem hall) ≫ discPoint (punctureAll D)

instance : IsIso (discChart hD hmem hall) :=
  have := isIso_algHomEquivSpec (bijective_discIso hD hmem hall)
  inferInstanceAs (IsIso (_ ≫ _))

instance : IsIso (puncturedChart hD hmem hall) :=
  have := isIso_algHomEquivSpec (bijective_puncturedIso hD hmem hall)
  inferInstanceAs (IsIso (_ ≫ _))

/-- The charts respect restriction to the punctured disc. -/
theorem discChart_map (g : D ⟶ punctureAll D) (hg : g.map = 𝟙 D.algebra) :
    algHomEquivSpec (IsScalarTower.toAlgHom k (discRing z) (puncturedRing z)) ≫
        discChart hD hmem hall =
      puncturedChart hD hmem hall ≫ functionsTestHom X g := by
  show _ ≫ _ ≫ _ = (_ ≫ _) ≫ _
  rw [Category.assoc, ← discPoint_comp g, ← Category.assoc, ← Category.assoc,
    ← algHomEquivSpec_comp, ← algHomEquivSpec_comp]
  exact congrArg (fun m => algHomEquivSpec m ≫ discPoint D)
    (AlgHom.ext fun s => (puncturedIso_map hD hmem hall g hg s).symm)

include hD hmem hall in
/-- **A disc around points embeds in the punctured one.** -/
theorem injective_algebraMap_discRing :
    Function.Injective (algebraMap (discRing z) (puncturedRing z)) := by
  intro a b e
  obtain ⟨a, rfl⟩ := (bijective_discIso hD hmem hall).2 a
  obtain ⟨b, rfl⟩ := (bijective_discIso hD hmem hall).2 b
  rw [← puncturedIso_map hD hmem hall (toPunctureAll D) rfl,
    ← puncturedIso_map hD hmem hall (toPunctureAll D) rfl] at e
  refine congrArg _ (injective_discFunctionsMap_punctured (D := D) (p := D.punctured)
    (hp := D.punctured_subset) hD (𝟙 D) rfl (toPunctureAll D) rfl
    ((bijective_puncturedIso hD hmem hall).1 e))

section Natural

variable {D' : PuncturedDiscData X} {y : I → ((Spec (.of D'.algebra)).asOver (Spec (.of k)) ⟶ X)}
  (hD' : D'.punctured = ∅) (hmem' : ∀ i, y i ∈ D'.points)
  (hall' : ∀ p ∈ D'.points, ∃ i, y i = p) (f : D ⟶ D')
  (hy : ∀ j, y j = algHomEquivSpec f.map.hom ≫ z j)

/-- The identifications respect changes of parameters. -/
theorem discIso_natural (s : discFunctions D) :
    discIso hD' hmem' hall' (discFunctionsMap f s) = discHom hy (discIso hD hmem hall s) :=
  discFunctions_natural_of_covers hall hmem' hall'
    (exists_discFunctions_iso_of_covers hD hmem hall).choose_spec.choose_spec.2.2.2
    (bijective_discIso hD hmem hall)
    (exists_discFunctions_iso_of_covers hD' hmem' hall').choose_spec.choose_spec.2.2.2 f hy s

/-- **The charts of discs are natural.** -/
theorem discChart_natural :
    algHomEquivSpec (discHom hy) ≫ discChart hD hmem hall =
      discChart hD' hmem' hall' ≫ functionsTestHom X f := by
  show _ ≫ _ ≫ _ = (_ ≫ _) ≫ _
  rw [Category.assoc, ← discPoint_comp f, ← Category.assoc, ← Category.assoc,
    ← algHomEquivSpec_comp, ← algHomEquivSpec_comp]
  exact congrArg (fun m => algHomEquivSpec m ≫ discPoint D)
    (AlgHom.ext fun s => (discIso_natural hD hmem hall hD' hmem' hall' f hy s).symm)

/-- **The charts of punctured discs are natural.** -/
theorem puncturedChart_natural (f' : punctureAll D ⟶ punctureAll D') (hf : f'.map = f.map) :
    algHomEquivSpec (puncturedHom hy) ≫ puncturedChart hD hmem hall =
      puncturedChart hD' hmem' hall' ≫ functionsTestHom X f' := by
  show _ ≫ _ ≫ _ = (_ ≫ _) ≫ _
  rw [Category.assoc, ← discPoint_comp f', ← Category.assoc, ← Category.assoc,
    ← algHomEquivSpec_comp, ← algHomEquivSpec_comp]
  refine congrArg (fun m => algHomEquivSpec m ≫ discPoint (punctureAll D)) (AlgHom.ext fun s => ?_)
  exact (puncturedFunctions_natural (D := D) (D' := D') (bijective_discIso hD hmem hall)
    (bijective_puncturedIso hD hmem hall) (puncturedIso_map hD hmem hall _ rfl)
    (puncturedIso_map hD' hmem' hall' _ rfl) f' hf hy
    (discIso_natural hD hmem hall hD' hmem' hall' f hy) s).symm

end Natural

section Partial

variable {p : Finset (testScheme D.algebra ⟶ X)} {hp : p ⊆ D.points}
  (v : D ⟶ puncture D p hp) (w : puncture D p hp ⟶ punctureAll D)

/-- The functions on the disc of the tuple on a partly punctured disc. -/
def discToPartial : discRing z →ₐ[k] discFunctions (puncture D p hp) :=
  (discFunctionsMap v).comp
    (AlgEquiv.ofBijective (discIso hD hmem hall) (bijective_discIso hD hmem hall)).symm.toAlgHom

/-- The functions on a partly punctured disc on the punctured disc of the tuple. -/
def partialToPunctured : discFunctions (puncture D p hp) →ₐ[k] puncturedRing z :=
  (puncturedIso hD hmem hall).comp (discFunctionsMap w)

theorem discToPartial_discIso (s : discFunctions D) :
    discToPartial hD hmem hall v (discIso hD hmem hall s) = discFunctionsMap v s :=
  congrArg (discFunctionsMap v) ((AlgEquiv.ofBijective (discIso hD hmem hall)
    (bijective_discIso hD hmem hall)).symm_apply_apply s)

/-- The partly punctured disc lies between. -/
theorem partialToPunctured_discToPartial (hv : v.map = 𝟙 D.algebra) (hw : w.map = 𝟙 D.algebra)
    (a : discRing z) :
    partialToPunctured hD hmem hall w (discToPartial hD hmem hall v a) =
      algebraMap (discRing z) (puncturedRing z) a := by
  obtain ⟨s, rfl⟩ := (bijective_discIso hD hmem hall).2 a
  rw [discToPartial_discIso]
  refine (congrArg (puncturedIso hD hmem hall) (discFunctionsMap_comp v w (v ≫ w) rfl s)).trans
    (puncturedIso_map hD hmem hall _ ?_ s)
  show v.map ≫ w.map = _
  rw [hv, hw]
  exact Category.id_comp _

/-- Its functions are functions on the punctured disc. -/
theorem injective_partialToPunctured (hv : v.map = 𝟙 D.algebra) (hw : w.map = 𝟙 D.algebra) :
    Function.Injective (partialToPunctured hD hmem hall w) :=
  (bijective_puncturedIso hD hmem hall).1.comp
    (injective_discFunctionsMap_punctured hD v hv w hw)

/-- The chart of the disc on a partly punctured disc. -/
theorem discToPartial_chart :
    algHomEquivSpec (discToPartial hD hmem hall v) ≫ discChart hD hmem hall =
      discPoint (puncture D p hp) ≫ functionsTestHom X v := by
  show _ ≫ _ ≫ _ = _
  rw [← discPoint_comp v, ← Category.assoc, ← algHomEquivSpec_comp]
  exact congrArg (fun m => algHomEquivSpec m ≫ discPoint D)
    (AlgHom.ext (discToPartial_discIso hD hmem hall v))

/-- The chart of the punctured disc on a partly punctured disc. -/
theorem partialToPunctured_chart :
    algHomEquivSpec (partialToPunctured hD hmem hall w) ≫ discPoint (puncture D p hp) =
      puncturedChart hD hmem hall ≫ functionsTestHom X w := by
  show _ = (_ ≫ _) ≫ _
  rw [Category.assoc, ← discPoint_comp w, ← Category.assoc, ← algHomEquivSpec_comp]
  rfl

end Partial

include hD hmem hall in
/-- **An ideal on the disc of the tuple for some punctures, over all parameters.** -/
theorem exists_chartPuncturingIdeal {p : Finset (testScheme D.algebra ⟶ X)} {hp : p ⊆ D.points}
    (v : D ⟶ puncture D p hp) (hv : v.map = 𝟙 D.algebra) :
    ∃ J : Ideal (discRing z), J.FG ∧
      ∀ (D' : PuncturedDiscData X) (f : D ⟶ D') (hD' : D'.punctured = ∅)
        (y : I → ((Spec (.of D'.algebra)).asOver (Spec (.of k)) ⟶ X))
        (hmem' : ∀ i, y i ∈ D'.points) (hall' : ∀ q ∈ D'.points, ∃ i, y i = q)
        (hy : ∀ j, y j = algHomEquivSpec f.map.hom ≫ z j)
        (p' : Finset (testScheme D'.algebra ⟶ X)) (hp' : p' ⊆ D'.points),
        (∀ q' ∈ p', ∃ q ∈ p, testHom f.map ≫ q = q') →
        ∀ (fp : puncture D p hp ⟶ puncture D' p' hp'), fp.map = f.map →
        ∀ (v' : D' ⟶ puncture D' p' hp'), v'.map = 𝟙 D'.algebra →
          (J.map (discHom hy)).FG ∧
          (J.map (discHom hy)).map (discToPartial hD' hmem' hall' v') = ⊤ ∧
          ∀ t ∈ J.map (discHom hy), ∀ b : discFunctions (puncture D' p' hp'),
            ∃ (N : ℕ) (a : discRing y), discToPartial hD' hmem' hall' v' t ^ N * b =
              discToPartial hD' hmem' hall' v' a := by
  obtain ⟨J, hJ, h⟩ := exists_puncturingIdeal v hv
  refine ⟨J.map (discIso hD hmem hall), hJ.map _, fun D' f hD' y hmem' hall' hy p' hp' hpp fp hfp
    v' hv' => ?_⟩
  obtain ⟨htop, hpow⟩ := h D' f p' hp' hD' hpp fp hfp v' hv'
  have e : (J.map (discIso hD hmem hall)).map (discHom hy) =
      (J.map (discFunctionsMap f)).map (discIso hD' hmem' hall') := by
    rw [Ideal.map_mapₐ, Ideal.map_mapₐ]
    exact congrArg (fun φ : discFunctions D →ₐ[k] discRing y => J.map φ)
      (AlgHom.ext fun s => (discIso_natural hD hmem hall hD' hmem' hall' f hy s).symm)
  have hid : (discToPartial hD' hmem' hall' v').comp (discIso hD' hmem' hall') =
      discFunctionsMap v' := AlgHom.ext (discToPartial_discIso hD' hmem' hall' v')
  refine ⟨(hJ.map _).map _, ?_, fun t ht b => ?_⟩
  · rw [e, Ideal.map_mapₐ, hid]
    exact htop
  · rw [e] at ht
    obtain ⟨s, hs, rfl⟩ := (Ideal.mem_map_iff_of_surjective _
      (bijective_discIso hD' hmem' hall').2).1 ht
    obtain ⟨N, a, ha⟩ := hpow s hs b
    refine ⟨N, discIso hD' hmem' hall' a, ?_⟩
    rw [discToPartial_discIso, discToPartial_discIso]
    exact ha

end LanglandsTheory.Hecke
