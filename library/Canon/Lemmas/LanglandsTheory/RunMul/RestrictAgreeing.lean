import Canon.Lemmas.LanglandsTheory.RunMul.ExtensionStages
import Canon.Lemmas.LanglandsTheory.RunMul.LatticeRestriction
import Canon.Lemmas.LanglandsTheory.RunMul.RestrictFunctions

/-!
# Agreeing sections of a run on a larger disc

When two nodes differ only by inputs that reach no labels outside a set, their adjoint sections
around more labels agree off the points exactly when their restrictions to the set do: on the disc
punctured only at the set the two bundles are one, and there poles are bounded by the ideal of the
graphs of the set.  So restriction to the set satisfies the hypotheses for extending relative
determinants.

## Main results

* `LanglandsTheory.RunMul.isStageRestriction_sectionsRestrict`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
open LanglandsStatement.ChainPoint LanglandsStatement.RankedDet HopfAlgebra

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.RunMul

section Node

variable {ρ : FactorisationOperation.{w}} {L L' : Set (FactorisationOperation.Label ρ)}

/-- The node with the same inputs around some labels, punctured at some of them. -/
abbrev puncturedNode (n : ChainNode ρ) (hL : L' ⊆ L) : ChainNode ρ where
  support := L
  punctured := L'
  inputs := n.inputs
  isHecke := n.isHecke
  punctured_subset := hL
  inputs_subset := n.inputs_subset
  mem_of_precedes := n.mem_of_precedes

end Node

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (A : ChainPoint.{u, w} X (hopfGroup k H)) {L L' : Set (FactorisationOperation.Label A.operation)}
  (hL : L' ⊆ L)

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Restriction of sections to fewer labels takes multiples by the ideal of the graphs to
multiples by that of the fewer labels. -/
theorem sectionsRestrict_mem_smul_top {m n : ChainNode A.operation}
    (h : m.around L ≤ n.around L') (e : ℕ) {v : A.SectionsOn L m}
    (hv : v ∈ A.graphsSumIdeal L ^ e •
      (⊤ : Submodule (PuncturedDiscData.functionsFunctor.obj (A.discOn L)) (A.SectionsOn L m))) :
    A.sectionsRestrict hL h v ∈ A.graphsSumIdeal L' ^ e •
      (⊤ : Submodule (PuncturedDiscData.functionsFunctor.obj (A.discOn L'))
        (A.SectionsOn L' n)) := by
  refine Submodule.smul_induction_on hv (fun t ht z _ => ?_) fun y z hy hz => ?_
  · have e₁ : A.sectionsRestrict hL h (t • z) =
        (PuncturedDiscData.functionsFunctor.map (A.discOnHom hL)).hom t •
          A.sectionsRestrict hL h z :=
      (DiscSections.pullback (A.discOnHom hL) (A.restrict h)).map_smulₛₗ t z
    rw [e₁]
    refine Submodule.smul_mem_smul ?_ Submodule.mem_top
    refine Ideal.pow_right_mono (map_graphsFunctionsIdeal_le (A.discOnHom hL)) e ?_
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ ht
  · rw [map_add]
    exact add_mem hy hz

include hH in
/-- Restriction of sections to fewer labels is surjective modulo powers of the ideal of their
graphs, and reflects them. -/
theorem sectionsRestrict_modulo {m n : ChainNode A.operation} (h : m.around L ≤ n.around L')
    (E : ℕ) :
    (∀ z : A.SectionsOn L' n, ∃ y, A.sectionsRestrict hL h y - z ∈ A.graphsSumIdeal L' ^ E •
      (⊤ : Submodule (PuncturedDiscData.functionsFunctor.obj (A.discOn L'))
        (A.SectionsOn L' n))) ∧
    ∀ w, A.sectionsRestrict hL h w ∈ A.graphsSumIdeal L' ^ E •
        (⊤ : Submodule (PuncturedDiscData.functionsFunctor.obj (A.discOn L'))
          (A.SectionsOn L' n)) →
      w ∈ (A.graphsSumIdeal L').comap
        (PuncturedDiscData.functionsFunctor.map (A.discOnHom hL)).hom.toRingHom ^ E •
        (⊤ : Submodule (PuncturedDiscData.functionsFunctor.obj (A.discOn L))
          (A.SectionsOn L m)) := by
  let := (PuncturedDiscData.functionsFunctor.map (A.discOnHom hL)).hom.toRingHom.toAlgebra
  let b := Module.finBasis k (adjointComodule k H)
  have hr := isLatticeMap_pullback _ b (hH.det_coeff_adjointComodule b)
    (f := A.discOnHom hL) (A.restrict h)
  refine ⟨fun z => exists_map_sub_mem_smul_top hr
    (exists_map_sub_mem_graphsSumIdeal_pow A hL E) z, fun w hw => ?_⟩
  rw [← comap_graphsSumIdeal_pow]
  exact mem_comap_smul_top_of_map_mem hr hw

include hH in
/-- On the disc punctured at the fewer labels agreeing pairs are those with equal restrictions. -/
theorem mem_agreeing_iff {m m' : ChainNode A.operation} (hm : ChainNode.AgreesOff m m' L)
    (h₀ : m.around L ≤ puncturedNode m' hL) (h₁ : m'.around L ≤ puncturedNode m' hL)
    (p : A.SectionsOn L m × A.SectionsOn L m') :
    p ∈ A.agreeing hm ↔
      DiscSections.pullback (ChainNode.discHom A.disjoint h₁ : A.discOn L ⟶ _)
          (A.restrict h₀) p.1 =
        DiscSections.pullback (ChainNode.discHom A.disjoint h₁ : A.discOn L ⟶ _)
          (A.restrict h₁) p.2 := by
  have hMB : puncturedNode m' hL ≤ m'.offPoints L :=
    ⟨subset_rfl, fun _ hj _ => hL hj, fun _ h => absurd Iff.rfl h⟩
  let f : A.discOn L ⟶ (puncturedNode m' hL).disc A.points := ChainNode.discHom A.disjoint h₁
  let g : (puncturedNode m' hL).disc A.points ⟶ (m'.offPoints L).disc A.points :=
    ChainNode.discHom A.disjoint hMB
  let fB : A.discOn L ⟶ (m'.offPoints L).disc A.points :=
    ChainNode.discHom A.disjoint (m'.around_le_offPoints L)
  let b := Module.finBasis k (adjointComodule k H)
  let := (PuncturedDiscData.functionsFunctor.map g).hom.toRingHom.toAlgebra
  have hinj : Function.Injective (DiscSections.pullback g (A.restrict hMB)) := by
    refine (isLatticeMap_pullback _ b (hH.det_coeff_adjointComodule b) (f := g)
      (A.restrict hMB)).injective (injective_of_injective_comp
        (PuncturedDiscData.functionsFunctor.map f).hom.toRingHom _ ?_
        (map_comap_graphsSumIdeal_eq_top A hL f rfl) (exists_pow_mul_mem_range A hL f rfl))
    have e : (PuncturedDiscData.functionsFunctor.map g).hom.toRingHom.comp
        (PuncturedDiscData.functionsFunctor.map f).hom.toRingHom =
        (PuncturedDiscData.functionsFunctor.map fB).hom.toRingHom := by
      rw [show fB = f ≫ g from PuncturedDiscData.Hom.ext (Category.comp_id _).symm,
        Functor.map_comp]
      rfl
    rw [RingHom.algebraMap_toAlgebra, e]
    let := (PuncturedDiscData.functionsFunctor.map fB).hom.toRingHom.toAlgebra
    have hband := isBandIdeal_graphs (D := A.discOn L) (discOn_punctured A) fB rfl
    exact hband.injective
  refine Iff.trans ?_ hinj.eq_iff
  exact iff_of_eq (congrArg₂ Eq
    (DiscSections.pullback_pullback (f := f) (g := g) (h := fB) (A.restrict h₀) (A.restrict hMB)
      (A.restrict hm.around_le) (A.restrict_trans h₀ hMB) p.1).symm
    (DiscSections.pullback_pullback (f := f) (g := g) (h := fB) (A.restrict h₁) (A.restrict hMB)
      (A.restrict (m'.around_le_offPoints L)) (A.restrict_trans h₁ hMB) p.2).symm)

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Pairs with equal restrictions to a disc over the punctured disc of fewer labels restrict to
agreeing pairs. -/
theorem restrict_mem_agreeing {m m' n n' M : ChainNode A.operation}
    (hn : ChainNode.AgreesOff n n' L')
    (hb : m.around L ≤ n.around L') (ha : m'.around L ≤ n'.around L')
    (h₀ : m.around L ≤ M) (h₁ : m'.around L ≤ M) (hM : M ≤ n'.offPoints L')
    (u : A.SectionsOn L m) (v : A.SectionsOn L m')
    (huv : DiscSections.pullback (ChainNode.discHom A.disjoint h₁ : A.discOn L ⟶ _)
        (A.restrict h₀) u =
      DiscSections.pullback (ChainNode.discHom A.disjoint h₁ : A.discOn L ⟶ _)
        (A.restrict h₁) v) :
    (A.sectionsRestrict hL hb u, A.sectionsRestrict hL ha v) ∈ A.agreeing hn := by
  let f : A.discOn L ⟶ M.disc A.points := ChainNode.discHom A.disjoint h₁
  let fB' : A.discOn L' ⟶ (n'.offPoints L').disc A.points :=
    ChainNode.discHom A.disjoint (n'.around_le_offPoints L')
  let g' : M.disc A.points ⟶ (n'.offPoints L').disc A.points :=
    ChainNode.discHom A.disjoint hM
  let fd : A.discOn L ⟶ (n'.offPoints L').disc A.points :=
    ChainNode.discHom A.disjoint (h₁.trans hM)
  show DiscSections.pullback fB' (A.restrict hn.around_le)
      (DiscSections.pullback (A.discOnHom hL) (A.restrict hb) u) =
    DiscSections.pullback fB' (A.restrict (n'.around_le_offPoints L'))
      (DiscSections.pullback (A.discOnHom hL) (A.restrict ha) v)
  exact ((DiscSections.pullback_pullback (f := A.discOnHom hL) (g := fB') (h := fd)
      (A.restrict hb) (A.restrict hn.around_le) (A.restrict (h₀.trans hM))
      (A.restrict_trans _ _) u).trans (DiscSections.pullback_pullback (f := f) (g := g') (h := fd)
      (A.restrict h₀) (A.restrict hM) (A.restrict (h₀.trans hM))
      (A.restrict_trans _ _) u).symm).trans ((congrArg _ huv).trans
    ((DiscSections.pullback_pullback (f := f) (g := g') (h := fd) (A.restrict h₁)
      (A.restrict hM) (A.restrict (h₁.trans hM)) (A.restrict_trans _ _) v).trans
    (DiscSections.pullback_pullback (f := A.discOnHom hL) (g := fB') (h := fd)
      (A.restrict ha) (A.restrict (n'.around_le_offPoints L')) (A.restrict (h₁.trans hM))
      (A.restrict_trans _ _) v).symm))

include hH in
set_option maxHeartbeats 800000 in -- torsors on three discs
/-- **Agreement around more labels is checked around fewer**: an element whose restriction is the
first member of an agreeing pair is one. -/
theorem exists_fst_agreeing {m m' n n' : ChainNode A.operation}
    (hm : ChainNode.AgreesOff m m' L) (hn : ChainNode.AgreesOff n n' L')
    (hb : m.around L ≤ n.around L') (ha : m'.around L ≤ n'.around L')
    (h₀ : m.around L ≤ puncturedNode m' hL) (h₁ : m'.around L ≤ puncturedNode m' hL)
    (hM : puncturedNode m' hL ≤ n'.offPoints L')
    {u : A.SectionsOn L m} {q : A.SectionsOn L' n × A.SectionsOn L' n'} (hq : q ∈ A.agreeing hn)
    (hqu : q.1 = A.sectionsRestrict hL hb u) : ∃ p ∈ A.agreeing hm, p.1 = u := by
  let f : A.discOn L ⟶ (puncturedNode m' hL).disc A.points := ChainNode.discHom A.disjoint h₁
  let := (PuncturedDiscData.functionsFunctor.map (A.discOnHom hL)).hom.toRingHom.toAlgebra
  let := (PuncturedDiscData.functionsFunctor.map f).hom.toRingHom.toAlgebra
  let b := Module.finBasis k (adjointComodule k H)
  let hdet := hH.det_coeff_adjointComodule b
  exact (exists_eq_of_restrict_mem (r₀ := DiscSections.pullback f (A.restrict h₀))
      (r₁ := DiscSections.pullback f (A.restrict h₁))
      (π₀ := DiscSections.pullback (A.discOnHom hL) (A.restrict hb))
      (π₁ := DiscSections.pullback (A.discOnHom hL) (A.restrict ha))
      (map_comap_graphsSumIdeal_eq_top A hL f rfl) (exists_pow_mul_mem_range A hL f rfl)
      (isLatticeMap_pullback _ b hdet (f := f) (A.restrict h₁)).span_range_eq_top
      (A.graphsSumIdeal L') (fun E => (sectionsRestrict_modulo hH A hL ha E).1)
      (fun E => (sectionsRestrict_modulo hH A hL ha E).2) (A.agreeing hn)
      (eq_zero_of_mem_agreeing hH A hn).1
      (restrict_mem_agreeing A hL hn hb ha h₀ h₁ hM) hq hqu).elim fun v hv =>
    ⟨(u, v), (mem_agreeing_iff hH A hL hm h₀ h₁ (u, v)).2 hv, rfl⟩

include hH in
set_option maxHeartbeats 800000 in -- torsors on three discs
/-- An element whose restriction is the second member of an agreeing pair is one. -/
theorem exists_snd_agreeing {m m' n n' : ChainNode A.operation}
    (hm : ChainNode.AgreesOff m m' L) (hn : ChainNode.AgreesOff n n' L')
    (hb : m.around L ≤ n.around L') (ha : m'.around L ≤ n'.around L')
    (h₀ : m.around L ≤ puncturedNode m' hL) (h₁ : m'.around L ≤ puncturedNode m' hL)
    (hM : puncturedNode m' hL ≤ n'.offPoints L')
    {u : A.SectionsOn L m'} {q : A.SectionsOn L' n × A.SectionsOn L' n'} (hq : q ∈ A.agreeing hn)
    (hqu : q.2 = A.sectionsRestrict hL ha u) : ∃ p ∈ A.agreeing hm, p.2 = u := by
  let f : A.discOn L ⟶ (puncturedNode m' hL).disc A.points := ChainNode.discHom A.disjoint h₁
  let := (PuncturedDiscData.functionsFunctor.map (A.discOnHom hL)).hom.toRingHom.toAlgebra
  let := (PuncturedDiscData.functionsFunctor.map f).hom.toRingHom.toAlgebra
  let b := Module.finBasis k (adjointComodule k H)
  let hdet := hH.det_coeff_adjointComodule b
  exact (exists_eq_of_restrict_mem_snd (r₀ := DiscSections.pullback f (A.restrict h₁))
      (r₁ := DiscSections.pullback f (A.restrict h₀))
      (π₀ := DiscSections.pullback (A.discOnHom hL) (A.restrict ha))
      (π₁ := DiscSections.pullback (A.discOnHom hL) (A.restrict hb))
      (map_comap_graphsSumIdeal_eq_top A hL f rfl) (exists_pow_mul_mem_range A hL f rfl)
      (isLatticeMap_pullback _ b hdet (f := f) (A.restrict h₀)).span_range_eq_top
      (A.graphsSumIdeal L') (fun E => (sectionsRestrict_modulo hH A hL hb E).1)
      (fun E => (sectionsRestrict_modulo hH A hL hb E).2) (A.agreeing hn)
      (eq_zero_of_mem_agreeing hH A hn).2
      (restrict_mem_agreeing A hL hn hb ha h₀ h₁ hM) hq hqu).elim fun v hv =>
    ⟨(v, u), (mem_agreeing_iff hH A hL hm h₀ h₁ (v, u)).2 hv, rfl⟩

include hH in
/-- **Restriction to the labels of the differing inputs extends relative determinants.** -/
theorem isStageRestriction_sectionsRestrict {m m' n n' : ChainNode A.operation}
    (hm : ChainNode.AgreesOff m m' L) (hn : ChainNode.AgreesOff n n' L')
    (hb : m.around L ≤ n.around L') (ha : m'.around L ≤ n'.around L')
    (hdiff : ∀ a, ¬ (a ∈ m.inputs ↔ a ∈ m'.inputs) →
      ∀ j, FactorisationOperation.Reaches A.operation a j → j ∈ L') :
    IsStageRestriction (A.sectionsRestrict hL hb) (A.sectionsRestrict hL ha)
      (A.graphsSumIdeal L') (A.agreeing hn) (A.graphsSumIdeal L) (A.agreeing hm) := by
  have h₀ : m.around L ≤ puncturedNode m' hL :=
    ⟨subset_rfl, fun _ hj => hj.elim, fun a h j hj _ => hdiff a h j hj⟩
  have h₁ : m'.around L ≤ puncturedNode m' hL :=
    ⟨subset_rfl, fun _ hj => hj.elim, fun _ h => absurd Iff.rfl h⟩
  have hM : puncturedNode m' hL ≤ n'.offPoints L' :=
    ⟨hL, fun _ hj _ => hj, fun a h j hj hn => (ha.2.2 a h j hj hn).elim⟩
  have hres : ∀ p ∈ A.agreeing hm,
      (A.sectionsRestrict hL hb p.1, A.sectionsRestrict hL ha p.2) ∈ A.agreeing hn := fun p hp =>
    restrict_mem_agreeing A hL hn hb ha h₀ h₁ hM _ _ ((mem_agreeing_iff hH A hL hm h₀ h₁ p).1 hp)
  obtain ⟨e₀, he₀⟩ := exists_isStage_agreeing hH A hm
  obtain ⟨e₀', he₀'⟩ := exists_isStage_agreeing hH A hn
  exact
    { restrict_mem := hres
      exists_fst := fun _ hu => hu.elim fun _ hq =>
        exists_fst_agreeing hH A hL hm hn hb ha h₀ h₁ hM hq.1 hq.2
      exists_snd := fun _ hu => hu.elim fun _ hq =>
        exists_snd_agreeing hH A hL hm hn hb ha h₀ h₁ hM hq.1 hq.2
      eq_zero_fst := (eq_zero_of_mem_agreeing hH A hn).1
      eq_zero_snd := (eq_zero_of_mem_agreeing hH A hn).2
      eq_zero_fst' := (eq_zero_of_mem_agreeing hH A hm).1
      eq_zero_snd' := (eq_zero_of_mem_agreeing hH A hm).2
      surjective_fst := fun s z => by
        obtain ⟨N, hN, -⟩ := s.2.2.2.2
        obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
        obtain ⟨y, hy⟩ := (sectionsRestrict_modulo hH A hL hb N).1 z
        exact ⟨y, (Submodule.Quotient.eq _).2 (hN hy)⟩
      surjective_snd := fun s z => by
        obtain ⟨N, -, hN⟩ := s.2.2.2.2
        obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
        obtain ⟨y, hy⟩ := (sectionsRestrict_modulo hH A hL ha N).1 z
        exact ⟨y, (Submodule.Quotient.eq _).2 (hN hy)⟩
      directed := exists_stage_le_agreeing hH A hn
      directed' := exists_stage_le_agreeing hH A hm
      nonempty := ⟨⟨(_, _), (he₀' e₀' le_rfl).1⟩⟩
      nonempty' := ⟨⟨(_, _), (he₀ e₀ le_rfl).1⟩⟩
      exists_restrict := fun s t => by
        obtain ⟨es, hes⟩ := powerStage_le_of_isStage hH A hn s
        obtain ⟨et, het⟩ := powerStage_le_of_isStage hH A hm t
        refine ⟨⟨(_, _), (he₀ (e₀ + es + et) (by omega)).1⟩, het _ (by omega), fun p hp => ?_⟩
        exact hes _ (by omega) ⟨hres p hp.1, sectionsRestrict_mem_smul_top A hL hb _ hp.2⟩ }

end LanglandsTheory.RunMul

end
