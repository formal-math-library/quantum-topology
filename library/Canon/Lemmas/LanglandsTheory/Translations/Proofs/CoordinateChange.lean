import Canon.Lemmas.LanglandsTheory.Translations.CoordinatePush
import Canon.Lemmas.LanglandsTheory.Translations.LoopsTwist
import Canon.Lemmas.LanglandsTheory.Translations.Proofs.StepPoints
import Canon.Lemmas.LanglandsTheory.Tori.ModelSections.DiscPuncture

/-!
# Translation chains at two coordinates

Two coordinates at a point differ by a unit of its disc.  So over a map of parameters the
translation points and chains at a coordinate map to those at any coordinate at the image, and
these morphisms commute with composing the steps.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 2.1.

## Main results

* `LanglandsTheory.Translations.exists_unit_disc_mul`: two coordinates differ by a unit of the disc.
* `LanglandsTheory.Translations.exists_translationHoms`: the morphisms.

The units of the steps differ as those of the whole (`map_stepsUnit_mul`).
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  InfinityCat LanglandsStatement LanglandsSpectral FactorisationOperation
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open LanglandsTheory.Hecke
open scoped MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Translations

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {ρ : FactorisationOperation.{u + 1}}
  {hρ : (colour ρ).isHecke = true} [Subsingleton (Label ρ)]

/-- A function on the punctured disc of a point is a coordinate: it comes from a generator of the
ideal of the point. -/
abbrev IsCoordinate {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X}
    (v : (functionsFunctor.obj ((offNode hρ).disc fun _ => x) : Type u)ˣ) : Prop :=
  ∃ ϖ : discRing ((offNode hρ).disc fun _ => x).tuple,
    (∀ i, pointDiscIdeal ((offNode hρ).disc fun _ => x).tuple i = Ideal.span {ϖ}) ∧
      v.val = (toPuncturedAt ((offNode hρ).disc fun _ => x).tuple
        ((offNode hρ).disc fun _ => x).puncturedLabels).hom ϖ

omit [IsAlgClosed k] [Subsingleton (Label ρ)] in
/-- A coordinate comes from a generator of the ideal of the graph on the disc. -/
theorem exists_generator_of_isCoordinate {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X}
    {v : (functionsFunctor.obj ((offNode hρ).disc fun _ => x) : Type u)ˣ} (hv : IsCoordinate v) :
    ∃ a : (functionsFunctor.obj (pointDisc (ρ := ρ) x) : Type u),
      graphsFunctionsIdeal (pointDisc (ρ := ρ) x) = Ideal.span {a} ∧
        (functionsFunctor.map (aroundHom x (ρ'' := ρ) (offNode hρ))).hom a = v.val := by
  obtain ⟨ϖ, hgen, hv⟩ := hv
  let D₀ : PuncturedDiscData X := pointDisc (ρ := ρ) x
  refine ⟨(toPuncturedAt D₀.tuple D₀.puncturedLabels).hom ϖ, ?_, ?_⟩
  · obtain ⟨q, hq⟩ := Finset.card_pos.1 ((card_pointDisc (ρ := ρ) x).symm ▸ Nat.one_pos)
    exact (congrArg (Ideal.map _) ((pointDiscIdeal_eq_discKer_of_card (card_pointDisc x)
      ⟨q, hq⟩).symm.trans (hgen ⟨q, hq⟩))).trans
        ((Ideal.map_span _ _).trans (congrArg Ideal.span Set.image_singleton))
  · exact (map_toPuncturedAt_of_map_eq_id (D := D₀) (aroundHom x (ρ'' := ρ) (offNode hρ)) rfl
      ϖ).trans hv.symm

omit [Subsingleton (Label ρ)] in
/-- **Two coordinates at a point differ by a unit of the disc**, also the image of one and one at
the image. -/
theorem exists_unit_disc_mul {R S : CommAlgCat.{u} k} {x : testScheme R ⟶ X}
    {y : testScheme S ⟶ X} (φ : R ⟶ S) (hy : y = testHom φ ≫ x)
    {v : (functionsFunctor.obj ((offNode hρ).disc fun _ => x) : Type u)ˣ} (hv : IsCoordinate v)
    {v' : (functionsFunctor.obj ((offNode hρ).disc fun _ => y) : Type u)ˣ}
    (hv' : IsCoordinate v') :
    ∃ u : (functionsFunctor.obj (pointDisc (ρ := ρ) y) : Type u)ˣ,
      Units.map (functionsFunctor.map (offHom hρ hρ φ hy)).hom.toRingHom.toMonoidHom v *
        Units.map (functionsFunctor.map
          (aroundHom y (ρ'' := ρ) (offNode hρ))).hom.toRingHom.toMonoidHom u = v' := by
  obtain ⟨a, ha, hav⟩ := exists_generator_of_isCoordinate hv
  obtain ⟨b, hb, hbv⟩ := exists_generator_of_isCoordinate hv'
  let d : pointDisc (ρ := ρ) x ⟶ pointDisc (ρ := ρ) y :=
    ⟨φ, fun q hq => by
      obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
      exact ⟨x, (ChainNode.mem_pointsAt _).2 ⟨0, trivial, rfl⟩, hy.symm⟩,
      fun q hq => absurd hq (Finset.notMem_empty q)⟩
  let r := (functionsFunctor.map (aroundHom y (ρ'' := ρ) (offNode hρ))).hom
  let a' := (functionsFunctor.map d).hom a
  have ha' : graphsFunctionsIdeal (pointDisc (ρ := ρ) y) = Ideal.span {a'} := by
    rw [← map_graphsFunctionsIdeal d (card_pointDisc x) (card_pointDisc y), ha]
    exact (Ideal.map_span _ _).trans (congrArg Ideal.span Set.image_singleton)
  have hr : r a' = (functionsFunctor.map (offHom hρ hρ φ hy)).hom v.val := by
    have e : d ≫ aroundHom y (ρ'' := ρ) (offNode hρ) =
        aroundHom x (ρ'' := ρ) (offNode hρ) ≫ offHom hρ hρ φ hy :=
      PuncturedDiscData.Hom.ext ((Category.comp_id φ).trans (Category.id_comp φ).symm)
    rw [← hav]
    have e' := congrArg (fun m => m.hom a) (((functionsFunctor.map_comp _ _).symm.trans
      (congrArg functionsFunctor.map e)).trans (functionsFunctor.map_comp _ _))
    exact e'
  have hinj : Function.Injective r := pierce_injective (pointDisc (ρ := ρ) y)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (ha' ▸ hb ▸ Ideal.mem_span_singleton_self b)
  obtain ⟨c', hc'⟩ := Ideal.mem_span_singleton.1 (hb ▸ ha' ▸ Ideal.mem_span_singleton_self a')
  let w := Units.map (functionsFunctor.map (offHom hρ hρ φ hy)).hom.toRingHom.toMonoidHom v
  have e₁ : v'.val = w.val * r c := by
    rw [← hbv, show w.val = r a' from hr.symm]
    exact (congrArg r hc).trans (map_mul r _ _)
  have e₂ : w.val = v'.val * r c' := by
    rw [← hbv, show w.val = r a' from hr.symm]
    exact (congrArg r hc').trans (map_mul r _ _)
  have e₃ : c * c' = 1 := hinj (by
    refine w.isUnit.mul_right_injective ?_
    change w.val * r (c * c') = w.val * r 1
    rw [map_mul, ← mul_assoc, ← e₁, ← e₂, map_one, mul_one])
  exact ⟨⟨c, c', e₃, (mul_comm c' c).trans e₃⟩, Units.ext e₁.symm⟩

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [CharZero k] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : HopfAlgebra.BorelTorus k H Λ) {p : ℕ} {R S : CommAlgCat.{u} k} {x : testScheme R ⟶ X}
  {y : testScheme S ⟶ X}
  {v : (functionsFunctor.obj ((offNode (isHecke_outputPart p)).disc fun _ => x) : Type u)ˣ}
  {v' : (functionsFunctor.obj ((offNode (isHecke_outputPart p)).disc fun _ => y) : Type u)ˣ}

omit [IsAlgClosed k] [Algebra.FiniteType k H] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom] in
/-- The units of the steps differ as those of the whole. -/
theorem map_stepsUnit_mul (φ : R ⟶ S) (hy : y = testHom φ ≫ x)
    {u : (functionsFunctor.obj (pointDisc (ρ := outputPart (stepsOperation.{u} p)) y) : Type u)ˣ}
    (hu : Units.map (functionsFunctor.map
          (offHom (isHecke_outputPart p) (isHecke_outputPart p) φ hy)).hom.toRingHom.toMonoidHom v *
        Units.map (functionsFunctor.map (aroundHom y
          (offNode (isHecke_outputPart p)))).hom.toRingHom.toMonoidHom u = v') :
    Units.map (functionsFunctor.map (offHom (isHecke_stepsOperation p) (isHecke_stepsOperation p)
          φ hy)).hom.toRingHom.toMonoidHom (stepsUnit v) *
        Units.map (functionsFunctor.map (aroundHom y
          (offNode (isHecke_stepsOperation p)))).hom.toRingHom.toMonoidHom u = stepsUnit v' := by
  rw [stepsUnit, stepsUnit, ← hu, map_mul]
  refine congrArg₂ (· * ·) (Units.ext ?_) (Units.ext ?_)
  · have e : offHom (isHecke_outputPart p) (isHecke_stepsOperation p) (𝟙 R) eq_testHom_id_comp ≫
        offHom (isHecke_stepsOperation p) (isHecke_stepsOperation p) φ hy =
        offHom (isHecke_outputPart p) (isHecke_outputPart p) φ hy ≫
          offHom (isHecke_outputPart p) (isHecke_stepsOperation p) (𝟙 S) eq_testHom_id_comp :=
      PuncturedDiscData.Hom.ext ((Category.id_comp φ).trans (Category.comp_id φ).symm)
    have e' := congrArg (fun m => m.hom v.val) (((functionsFunctor.map_comp _ _).symm.trans
      (congrArg functionsFunctor.map e)).trans (functionsFunctor.map_comp _ _))
    exact e'
  · have e : aroundHom y (ρ'' := outputPart (stepsOperation.{u} p))
          (offNode (isHecke_stepsOperation p)) =
        aroundHom y (offNode (isHecke_outputPart p)) ≫
          offHom (isHecke_outputPart p) (isHecke_stepsOperation p) (𝟙 S) eq_testHom_id_comp :=
      PuncturedDiscData.Hom.ext (Category.id_comp (𝟙 S)).symm
    exact congrArg (fun m => m.hom u.val)
      ((congrArg functionsFunctor.map e).trans (functionsFunctor.map_comp _ _))

variable {φ : R ⟶ S} {hy : y = testHom φ ≫ x}
  {u : (functionsFunctor.obj (pointDisc (ρ := outputPart (stepsOperation.{u} p)) y) : Type u)ˣ}
  (hu : Units.map (functionsFunctor.map
        (offHom (isHecke_outputPart p) (isHecke_outputPart p) φ hy)).hom.toRingHom.toMonoidHom v *
      Units.map (functionsFunctor.map (aroundHom y
        (offNode (isHecke_outputPart p)))).hom.toRingHom.toMonoidHom u = v')

/-- The morphism of translation points at units that differ by a unit of the disc. -/
def pointTwistHom (c : Λ →+ ℤ) :
    ChainPoint.Hom (translationPoint P v c).1 (translationPoint P v' c).1 :=
  cocharacterTwistHom P (f := 𝟙 _) u hu fun n => by rw [ChainNode.lift_id]

/-- The morphism of translation chains at units that differ by a unit of the disc. -/
def chainTwistHom (l : Fin (p + 1) → (Λ →+ ℤ)) :
    ChainPoint.Hom (translationChain P v l).1 (translationChain P v' l).1 :=
  cocharacterTwistHom P (f := 𝟙 _) u (map_stepsUnit_mul φ hy hu) fun n => by
    rw [ChainNode.lift_id]

omit [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- The morphisms commute with composing the steps. -/
theorem comp_twistHom (l : Fin (p + 1) → (Λ →+ ℤ)) {c : Λ →+ ℤ} (hl : ∑ a, l a = c) :
    ChainPoint.Hom.comp (translationHom P v l hl) (pointTwistHom P hu c) =
      ChainPoint.Hom.comp (chainTwistHom P hu l) (translationHom P v' l hl) := by
  unfold pointTwistHom chainTwistHom cocharacterTwistHom translationHom
  refine loopsChainHom_comp_loopsTwistHom (hy₀ := eq_testHom_id_comp) _ _ _ _ fun n => ?_
  rw [cocharacterTwist, cocharacterPoint_comp, map_aroundHom _ rfl u, stepsSum_lift, hl]
  rfl

omit [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- **Translation points and chains over a map of parameters**: those at a coordinate map to those
at a coordinate at the image, compatibly with composing the steps. -/
theorem exists_translationHoms (φ : R ⟶ S) (hy : y = testHom φ ≫ x) (hv : IsCoordinate v)
    (hv' : IsCoordinate v') :
    ∃ (g : ∀ c, ChainPoint.Hom (translationPoint P v c).1 (translationPoint P v' c).1)
      (g' : ∀ l, ChainPoint.Hom (translationChain P v l).1 (translationChain P v' l).1),
      (∀ c, (g c).operation = 𝟙 (outputPart (stepsOperation p)) ∧ (g c).map = φ) ∧
      (∀ l, (g' l).operation = 𝟙 (stepsOperation p) ∧ (g' l).map = φ) ∧
      ∀ l c, ∀ hl : ∑ a, l a = c, ChainPoint.Hom.comp (translationHom P v l hl) (g c) =
        ChainPoint.Hom.comp (g' l) (translationHom P v' l hl) := by
  obtain ⟨u, hu⟩ := exists_unit_disc_mul φ hy hv hv'
  exact ⟨pointTwistHom P hu, chainTwistHom P hu, fun c => ⟨rfl, rfl⟩, fun l => ⟨rfl, rfl⟩,
    fun l c hl => comp_twistHom P hu l hl⟩

end LanglandsTheory.Translations

end
