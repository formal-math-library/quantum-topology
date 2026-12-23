import Canon.Lemmas.LanglandsTheory.RunMul.CompositeFamilies
import Canon.Lemmas.LanglandsTheory.RunMul.CompositeSwap
import Canon.Lemmas.SatakeTheory.Factorisation.DiscCover

/-!
# Composites of two runs neither of which is before the other do not depend on the order

Two runs that split a third in both orders reach labels in different clusters, so their points
have disjoint graphs.  Hence on the disc of the third the ideals of their graphs generate the
unit ideal, sections with prescribed restrictions modulo stages exist, and stages of rank the sum
of the two ranks restrict into stages of the two runs.  So the composite of their relative
determinants is the same in the two orders.

## Main results

* `LanglandsTheory.RunMul.isRunComposite_swap`
-/

noncomputable section

universe u v w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
open LanglandsStatement.ChainPoint LanglandsStatement.RankedDet HopfAlgebra
open Scheme (IdealSheafData)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.RunMul

/-- Five numbers have an upper bound. -/
theorem exists_le_five (a b c d f : ℕ) : ∃ e, a ≤ e ∧ b ≤ e ∧ c ≤ e ∧ d ≤ e ∧ f ≤ e :=
  ⟨a + b + c + d + f, by omega, by omega, by omega, by omega, by omega⟩

section Subtuples

variable {B : Scheme.{u}} {X S : Over B} {ι : Type v} [Fintype ι] {κ κ' : Type w} [Fintype κ]
  [Fintype κ'] [IsProper X.hom] [IsAffine S.left] {x : ι → (S ⟶ X)} {x' : κ → (S ⟶ X)}
  {x'' : κ' → (S ⟶ X)} {a a' : S ⟶ S}

/-- Subtuples with disjoint graphs cut out ideals on the disc generating the unit ideal. -/
theorem subtupleIdeal_sup_eq_top (h : IsSubtuple a x x') (ha : a = 𝟙 S)
    (h' : IsSubtuple a' x x'') (ha' : a' = 𝟙 S) (hco : graphsIdeal x' ⊔ graphsIdeal x'' = ⊤) :
    subtupleIdeal h ⊔ subtupleIdeal h' = ⊤ := by
  have e : (subtupleIdeal h ⊔ subtupleIdeal h').map (discRestrict x 0) = ⊤ := by
    rw [Ideal.map_sup, map_subtupleIdeal h ha 0, map_subtupleIdeal h' ha' 0, ← Pi.sup_apply,
      ← IdealSheafData.ideal_sup, ← IdealSheafData.comap_sup, hco, IdealSheafData.comap_top,
      IdealSheafData.ideal_top, Pi.top_apply]
  have hker : (⊥ : Ideal _).comap (discRestrict x 0) ≤ subtupleIdeal h := fun r hr =>
    discKer_le_subtupleIdeal h ((mem_discKer x).2 hr)
  have := Ideal.comap_map_of_surjective (discRestrict x 0) (surjective_discRestrict x 0)
    (subtupleIdeal h ⊔ subtupleIdeal h')
  rw [e, Ideal.comap_top, sup_eq_left.2 (hker.trans le_sup_left)] at this
  exact this.symm

end Subtuples

section Clusters

variable {ρ : FactorisationOperation.{w}} {D₁ D₂ D₃ : RootSet ρ}

/-- Runs that split one in both orders reach different clusters. -/
theorem not_cluster_of_isSplit (h : RootSet.IsSplit D₁ D₂ D₃) (h' : RootSet.IsSplit D₂ D₁ D₃)
    {i j : FactorisationOperation.Label ρ} (hi : i ∈ D₁.labels) (hj : j ∈ D₂.labels) :
    ¬ (FactorisationOperation.colour ρ).cluster i j := by
  intro hc
  obtain ⟨a, ha, hρa, i, rfl⟩ := hi
  obtain ⟨b, hb, hρb, i', rfl⟩ := hj
  rcases ρ.hom.before_total ρ.root (ρ.hom.label a ρ.root hρa i) a b
      ⟨(D₁.subset_heckeInputs ha).1, hρa, i, (FactorisationOperation.colour ρ).cluster.refl _⟩
      ⟨(D₂.subset_heckeInputs hb).1, hρb, i',
        (FactorisationOperation.colour ρ).cluster.symm hc⟩
      (fun e => Set.disjoint_left.1 h.disjoint ha (e ▸ hb)) with h₁ | h₁
  · exact h'.not_precedes hb ha ⟨_, h₁⟩
  · exact h.not_precedes ha hb ⟨_, h₁⟩

/-- The labels of a split run are those of its two parts. -/
theorem labels_eq_union (h : RootSet.IsSplit D₁ D₂ D₃) : D₃.labels = D₁.labels ∪ D₂.labels := by
  refine Set.Subset.antisymm ?_ (Set.union_subset h.labels_left h.labels_right)
  rintro j ⟨a, ha, hj⟩
  exact (h.mem_or_mem ha).imp (fun ha => ⟨a, ha, hj⟩) fun ha => ⟨a, ha, hj⟩

end Clusters

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (A : ChainPoint.{u, w} X (hopfGroup k H))
  {L L₁ L₂ : Set (FactorisationOperation.Label A.operation)}
  (hoff : ∀ i ∈ L₁, ∀ j ∈ L₂, ¬ (FactorisationOperation.colour A.operation).cluster i j)

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
include hoff in
/-- Labels in different clusters have different points. -/
theorem card_points_union [Nontrivial A.algebra] (hL : L = L₁ ∪ L₂) :
    (A.discOn L).points.card = (A.discOn L₁).points.card + (A.discOn L₂).points.card := by
  classical
  rw [← Finset.card_union_of_disjoint]
  · refine congrArg Finset.card (Finset.ext fun q => ?_)
    subst hL
    simp only [Finset.mem_union, ChainNode.mem_pointsAt]
    exact ⟨fun ⟨i, hi, e⟩ => hi.imp (fun h => ⟨i, h, e⟩) fun h => ⟨i, h, e⟩,
      fun h => h.elim (fun ⟨i, hi, e⟩ => ⟨i, Or.inl hi, e⟩) fun ⟨i, hi, e⟩ => ⟨i, Or.inr hi, e⟩⟩
  · rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    obtain ⟨i, hi, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq₁
    obtain ⟨j, hj, e⟩ := (ChainNode.mem_pointsAt _).1 hq₂
    obtain ⟨t⟩ : Nonempty (testScheme A.algebra).left :=
      inferInstanceAs (Nonempty (PrimeSpectrum A.algebra))
    refine A.disjoint i j (hoff i hi j hj) t PUnit.unit ?_
    rw [e]
    simp

include hoff in
omit [Algebra.FiniteType k H] in
/-- On the disc of a set of labels the ideals of the graphs of two sets of them in different
clusters generate the unit ideal. -/
theorem comap_graphsSumIdeal_sup_eq_top (h₁ : L₁ ⊆ L) (h₂ : L₂ ⊆ L) :
    (A.graphsSumIdeal L₁).comap
        (PuncturedDiscData.functionsFunctor.map (A.discOnHom h₁)).hom.toRingHom ⊔
      (A.graphsSumIdeal L₂).comap
        (PuncturedDiscData.functionsFunctor.map (A.discOnHom h₂)).hom.toRingHom = ⊤ := by
  have e₁ := comap_graphsSumIdeal_pow_eq A h₁ 1
  have e₂ := comap_graphsSumIdeal_pow_eq A h₂ 1
  rw [pow_one, pow_one] at e₁ e₂
  rw [e₁, e₂, ← Ideal.map_sup, subtupleIdeal_sup_eq_top
    (PuncturedDiscData.isSubtuple (A.discOnHom h₁)) (PuncturedDiscData.testHom_id A.algebra)
    (PuncturedDiscData.isSubtuple (A.discOnHom h₂)) (PuncturedDiscData.testHom_id A.algebra) ?_,
    Ideal.map_top]
  refine SatakeTheory.Factorisation.graphsIdeal_sup_eq_top fun p hp q hq => ?_
  obtain ⟨i, hi, rfl⟩ := (ChainNode.mem_pointsAt _).1 hp
  obtain ⟨j, hj, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
  exact A.disjoint i j (hoff i hi j hj)

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)

include hH in
/-- An agreeing pair at nodes with one restriction to some labels restricts to equal sections. -/
theorem sectionsRestrict_eq_of_mem_agreeing {L' : Set (FactorisationOperation.Label A.operation)}
    (hL : L' ⊆ L) (hnear : ∀ j ∈ L, FactorisationOperation.Near A.operation L' j → j ∈ L')
    {m m' n : ChainNode A.operation} (hm : ChainNode.AgreesOff m m' L)
    (hb : m.around L ≤ n.around L') (ha : m'.around L ≤ n.around L')
    {p : A.SectionsOn L m × A.SectionsOn L m'} (hp : p ∈ A.agreeing hm) :
    A.sectionsRestrict hL hb p.1 = A.sectionsRestrict hL ha p.2 := by
  have hn : ChainNode.AgreesOff n n L' := fun a h => absurd Iff.rfl h
  have hM : m'.offPoints L ≤ n.offPoints L' :=
    ⟨hL, fun j hj hn' => hnear j hj hn', fun a h j hj hn' => (ha.2.2 a h j hj hn').elim⟩
  have h₁ := restrict_mem_agreeing A hL hn hb ha hm.around_le (m'.around_le_offPoints L) hM p.1 p.2
    hp
  have h₂ : (A.sectionsRestrict hL hb p.1, A.sectionsRestrict hL hb p.1) ∈ A.agreeing hn := rfl
  exact (sub_eq_zero.1 (congrArg Prod.snd ((eq_zero_of_mem_agreeing hH A hn).1 _ (sub_mem h₁ h₂)
    (sub_self _)))).symm

include hoff hH in
/-- Sections on the disc of two sets of labels in different clusters restrict to any two, modulo
powers of the ideals of their graphs. -/
theorem exists_joint_lift (h₁ : L₁ ⊆ L) (h₂ : L₂ ⊆ L) {m n₁ n₂ : ChainNode A.operation}
    (hb₁ : m.around L ≤ n₁.around L₁) (hb₂ : m.around L ≤ n₂.around L₂) (E₁ E₂ : ℕ)
    (x : A.SectionsOn L₁ n₁) (y : A.SectionsOn L₂ n₂) :
    ∃ v, A.sectionsRestrict h₁ hb₁ v - x ∈ A.graphsSumIdeal L₁ ^ E₁ •
        (⊤ : Submodule (PuncturedDiscData.functionsFunctor.obj (A.discOn L₁))
          (A.SectionsOn L₁ n₁)) ∧
      A.sectionsRestrict h₂ hb₂ v - y ∈ A.graphsSumIdeal L₂ ^ E₂ •
        (⊤ : Submodule (PuncturedDiscData.functionsFunctor.obj (A.discOn L₂))
          (A.SectionsOn L₂ n₂)) := by
  obtain ⟨u, hu⟩ := (sectionsRestrict_modulo hH A h₁ hb₁ E₁).1 x
  obtain ⟨u', hu'⟩ := (sectionsRestrict_modulo hH A h₂ hb₂ E₂).1 y
  set d₁ := (PuncturedDiscData.functionsFunctor.map (A.discOnHom h₁)).hom.toRingHom
  set d₂ := (PuncturedDiscData.functionsFunctor.map (A.discOnHom h₂)).hom.toRingHom
  have hco : (A.graphsSumIdeal L₁).comap d₁ ^ E₁ ⊔ (A.graphsSumIdeal L₂).comap d₂ ^ E₂ = ⊤ :=
    Ideal.pow_sup_pow_eq_top (comap_graphsSumIdeal_sup_eq_top A hoff h₁ h₂)
  rw [← comap_graphsSumIdeal_pow A h₁ E₁, ← comap_graphsSumIdeal_pow A h₂ E₂] at hco
  obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.1 (hco.ge (Submodule.mem_top (x := 1)))
  refine ⟨t • u + s • u', ?_, ?_⟩
  · have e : A.sectionsRestrict h₁ hb₁ (t • u + s • u') - x =
        (A.sectionsRestrict h₁ hb₁ u - x) +
          d₁ s • (A.sectionsRestrict h₁ hb₁ u' - A.sectionsRestrict h₁ hb₁ u) := by
      have et : ∀ (c) (v : A.SectionsOn L m), A.sectionsRestrict h₁ hb₁ (c • v) =
          d₁ c • A.sectionsRestrict h₁ hb₁ v := fun c v =>
        (DiscSections.pullback (A.discOnHom h₁) (A.restrict hb₁)).map_smulₛₗ c v
      have h1 : d₁ t = 1 - d₁ s := by rw [eq_sub_iff_add_eq, ← map_add, add_comm, hst, map_one]
      rw [map_add, et, et, h1, sub_smul, one_smul, smul_sub]
      abel
    rw [e]
    exact add_mem hu (Submodule.smul_mem_smul (Ideal.mem_comap.1 hs) Submodule.mem_top)
  · have e : A.sectionsRestrict h₂ hb₂ (t • u + s • u') - y =
        (A.sectionsRestrict h₂ hb₂ u' - y) +
          d₂ t • (A.sectionsRestrict h₂ hb₂ u - A.sectionsRestrict h₂ hb₂ u') := by
      have et : ∀ (c) (v : A.SectionsOn L m), A.sectionsRestrict h₂ hb₂ (c • v) =
          d₂ c • A.sectionsRestrict h₂ hb₂ v := fun c v =>
        (DiscSections.pullback (A.discOnHom h₂) (A.restrict hb₂)).map_smulₛₗ c v
      have h1 : d₂ s = 1 - d₂ t := by rw [eq_sub_iff_add_eq, ← map_add, hst, map_one]
      rw [map_add, et, et, h1, sub_smul, one_smul, smul_sub]
      abel
    rw [e]
    exact add_mem hu' (Submodule.smul_mem_smul (Ideal.mem_comap.1 ht) Submodule.mem_top)

include hoff hH in
set_option linter.unusedSectionVars false in -- the linter takes minutes on this proof term
set_option maxHeartbeats 400000 in -- lines of relative determinants on three discs
/-- **Changes near labels in different clusters compose in either order**: around the labels of
both, extensions of an element near the first and of one near the second compose to what their
extensions in the other order compose to. -/
private theorem exists_isComposite_swap [Nontrivial A.algebra] (hL : L = L₁ ∪ L₂) (h₁ : L₁ ⊆ L)
    (h₂ : L₂ ⊆ L) {m₀ ma mb m₃ n₁ n₁' n₂ n₂' : ChainNode A.operation}
    (g₀a : ChainNode.AgreesOff m₀ ma L) (ga₃ : ChainNode.AgreesOff ma m₃ L)
    (g₀b : ChainNode.AgreesOff m₀ mb L) (gb₃ : ChainNode.AgreesOff mb m₃ L)
    (g₀₃ : ChainNode.AgreesOff m₀ m₃ L) (g₁ : ChainNode.AgreesOff n₁ n₁' L₁)
    (g₂ : ChainNode.AgreesOff n₂ n₂' L₂) (p₀ : m₀.around L ≤ n₁.around L₁)
    (pa : ma.around L ≤ n₁'.around L₁) (pb : mb.around L ≤ n₁.around L₁)
    (p₃ : m₃.around L ≤ n₁'.around L₁) (q₀ : m₀.around L ≤ n₂.around L₂)
    (qa : ma.around L ≤ n₂.around L₂) (qb : mb.around L ≤ n₂'.around L₂)
    (q₃ : m₃.around L ≤ n₂'.around L₂)
    (d₀a : ∀ a, ¬ (a ∈ m₀.inputs ↔ a ∈ ma.inputs) →
      ∀ j, FactorisationOperation.Reaches A.operation a j → j ∈ L₁)
    (db₃ : ∀ a, ¬ (a ∈ mb.inputs ↔ a ∈ m₃.inputs) →
      ∀ j, FactorisationOperation.Reaches A.operation a j → j ∈ L₁)
    (d₀b : ∀ a, ¬ (a ∈ m₀.inputs ↔ a ∈ mb.inputs) →
      ∀ j, FactorisationOperation.Reaches A.operation a j → j ∈ L₂)
    (da₃ : ∀ a, ¬ (a ∈ ma.inputs ↔ a ∈ m₃.inputs) →
      ∀ j, FactorisationOperation.Reaches A.operation a j → j ∈ L₂)
    (a₁ : rankedDetLine A.algebra (A.graphsSumIdeal L₁) (A.agreeing g₁))
    (a₂ : rankedDetLine A.algebra (A.graphsSumIdeal L₂) (A.agreeing g₂))
    (a₃ : rankedDetLine A.algebra (A.graphsSumIdeal L) (A.agreeing g₀₃))
    {η₁ : Family A.algebra (A.graphsSumIdeal L) (A.agreeing g₀a)}
    {η₂ : Family A.algebra (A.graphsSumIdeal L) (A.agreeing ga₃)}
    (he : IsExtensionOf (A.sectionsRestrict h₁ p₀) (A.sectionsRestrict h₁ pa) η₁ a₁.1)
    (he' : IsExtensionOf (A.sectionsRestrict h₂ qa) (A.sectionsRestrict h₂ q₃) η₂ a₂.1)
    (hω : IsComposite η₁ η₂ a₃.1) :
    ∃ (η₂' : rankedDetLine A.algebra (A.graphsSumIdeal L) (A.agreeing g₀b))
      (η₁' : rankedDetLine A.algebra (A.graphsSumIdeal L) (A.agreeing gb₃)),
      IsExtensionOf (A.sectionsRestrict h₂ q₀) (A.sectionsRestrict h₂ qb) η₂'.1 a₂.1 ∧
        IsExtensionOf (A.sectionsRestrict h₁ pb) (A.sectionsRestrict h₁ p₃) η₁'.1 a₁.1 ∧
          IsComposite η₂'.1 η₁'.1 a₃.1 := by
  have H₁ := isStageRestriction_sectionsRestrict hH A h₁ g₀a g₁ p₀ pa d₀a
  have H₂ := isStageRestriction_sectionsRestrict hH A h₂ ga₃ g₂ qa q₃ da₃
  have H₁' := isStageRestriction_sectionsRestrict hH A h₁ gb₃ g₁ pb p₃ db₃
  have H₂' := isStageRestriction_sectionsRestrict hH A h₂ g₀b g₂ q₀ qb d₀b
  have H := isComposable_agreeing hH A g₀a ga₃ g₀₃
  have H' := isComposable_agreeing hH A g₀b gb₃ g₀₃
  have E₁ := H₁'.existsUnique_isExtensionOf a₁
  obtain ⟨η₁', hη₁', -⟩ := E₁
  have E₂ := H₂'.existsUnique_isExtensionOf a₂
  obtain ⟨η₂', hη₂', -⟩ := E₂
  refine ⟨η₂', η₁', hη₂', hη₁', ?_⟩
  -- the stages
  have S1 := exists_isStage_agreeing hH A g₀a
  obtain ⟨na, hna⟩ := S1
  have S2 := exists_isStage_agreeing hH A g₀b
  obtain ⟨nb, hnb⟩ := S2
  have S3 := exists_isStage_agreeing hH A g₀₃
  obtain ⟨nc, hnc⟩ := S3
  have S4 := exists_isStage_agreeing hH A g₁
  obtain ⟨n₁e, hn₁⟩ := S4
  have S5 := exists_isStage_agreeing hH A g₂
  obtain ⟨n₂e, hn₂⟩ := S5
  have S6 := exists_le_five na nb nc n₁e n₂e
  obtain ⟨e, hea, heb, hec, he₁', he₂'⟩ := S6
  have S7 := hna e hea
  obtain ⟨ha, fa⟩ := S7
  have S8 := hnb e heb
  obtain ⟨hb, fb⟩ := S8
  have S9 := hnc e hec
  obtain ⟨hc₃, fc⟩ := S9
  have hs₁ := (hn₁ e he₁').1
  have hs₂ := (hn₂ e he₂').1
  rw [card_points_union A hoff hL, mul_add, mul_add] at ha hb hc₃
  have S10 := H.exists_between ha hc₃ (fa.trans fc.symm)
  obtain ⟨Ta, hma, eb, ec⟩ := S10
  have S11 := H'.exists_between hb hc₃ (fb.trans fc.symm)
  obtain ⟨Tb, hmb, eb', ec'⟩ := S11
  have hnear₁ : ∀ j ∈ L, FactorisationOperation.Near A.operation L₁ j → j ∈ L₁ :=
    fun j hj ⟨i, hi, hij⟩ => (hL.le hj).resolve_right fun hj =>
      hoff i hi j hj ((FactorisationOperation.colour A.operation).cluster.symm' hij)
  have hnear₂ : ∀ j ∈ L, FactorisationOperation.Near A.operation L₂ j → j ∈ L₂ :=
    fun j hj ⟨i, hi, hij⟩ => (hL.le hj).resolve_left fun hj => hoff j hj i hi hij
  have S12 := hs₁.2.2.2
  obtain ⟨N₁, hN₁, hN₁'⟩ := S12
  have S13 := hs₂.2.2.2
  obtain ⟨N₂, hN₂, hN₂'⟩ := S13
  have c₀a := fun p (hp : p ∈ A.agreeing g₀a) =>
    sectionsRestrict_eq_of_mem_agreeing A hH h₂ hnear₂ g₀a q₀ qa hp
  have ca₃ := fun p (hp : p ∈ A.agreeing ga₃) =>
    sectionsRestrict_eq_of_mem_agreeing A hH h₁ hnear₁ ga₃ pa p₃ hp
  have c₀b := fun p (hp : p ∈ A.agreeing g₀b) =>
    sectionsRestrict_eq_of_mem_agreeing A hH h₁ hnear₁ g₀b p₀ pb hp
  have cb₃ := fun p (hp : p ∈ A.agreeing gb₃) =>
    sectionsRestrict_eq_of_mem_agreeing A hH h₂ hnear₂ gb₃ qb q₃ hp
  refine isComposite_swap H' H₁ H₂ H₁' H₂' c₀a ca₃ c₀b cb₃ hs₁ hs₂ ha hma hb hmb hc₃
    (fa.trans fc.symm) eb ec (fb.trans fc.symm) eb' ec' ?_ ?_ ?_ ?_ ?_ ?_ ?_ a₃ he he'
    hη₁' hη₂' hω
  · exact fun p hp => ⟨H₁.restrict_mem p hp.1, sectionsRestrict_mem_smul_top A h₁ p₀ e hp.2⟩
  · intro p hp
    obtain ⟨q, hq, hqp⟩ := eb.ge ⟨p, hp, rfl⟩
    refine ⟨H₂.restrict_mem p (hma.1 hp), ?_⟩
    have h := sectionsRestrict_mem_smul_top A h₂ q₀ e hq.2
    rw [LinearMap.fst_apply, c₀a q hq.1, show q.2 = p.1 from hqp] at h
    exact h
  · exact fun p hp => ⟨H₂'.restrict_mem p hp.1, sectionsRestrict_mem_smul_top A h₂ q₀ e hp.2⟩
  · intro p hp
    obtain ⟨q, hq, hqp⟩ := eb'.ge ⟨p, hp, rfl⟩
    refine ⟨H₁'.restrict_mem p (hmb.1 hp), ?_⟩
    have h := sectionsRestrict_mem_smul_top A h₁ p₀ e hq.2
    rw [LinearMap.fst_apply, c₀b q hq.1, show q.2 = p.1 from hqp] at h
    exact h
  · exact fun x y => (exists_joint_lift A hoff hH h₁ h₂ p₀ q₀ N₁ N₂ x y).imp
      fun _ hv => ⟨hN₁ hv.1, hN₂ hv.2⟩
  · exact fun x y => (exists_joint_lift A hoff hH h₁ h₂ pa qa N₁ N₂ x y).imp
      fun _ hv => ⟨hN₁' hv.1, hN₂ hv.2⟩
  · exact fun x y => (exists_joint_lift A hoff hH h₁ h₂ pb qb N₁ N₂ x y).imp
      fun _ hv => ⟨hN₁ hv.1, hN₂' hv.2⟩

include hH in
set_option linter.unusedSectionVars false in -- the linter takes minutes on this proof term
/-- **Composites of runs neither of which is before the other do not depend on their order.** -/
theorem isRunComposite_swap {D₁ D₂ D₃ : RootSet A.operation} (h : RootSet.IsSplit D₁ D₂ D₃)
    (h' : RootSet.IsSplit D₂ D₁ D₃) {a₁ : A.RunDet D₁} {a₂ : A.RunDet D₂} {a₃ : A.RunDet D₃}
    (hc : A.IsRunComposite h a₁ a₂ a₃) : A.IsRunComposite h' a₂ a₁ a₃ := by
  cases subsingleton_or_nontrivial A.algebra
  · obtain ⟨c, hc'⟩ := exists_runCompositeMap hH A h'
    have := Module.subsingleton A.algebra (A.RunDet D₃)
    exact (hc' _ _ _).2 (Subsingleton.elim _ _)
  rw [isRunComposite_iff_family hH] at hc ⊢
  obtain ⟨η₁, η₂, h₁, h₂, hω⟩ := hc
  have key := exists_isComposite_swap A (fun _ hi _ hj => not_cluster_of_isSplit h h' hi hj) hH
    (labels_eq_union h) h.labels_left h.labels_right h.agreesOff_before_middle
    h.agreesOff_middle_after h'.agreesOff_before_middle h'.agreesOff_middle_after
    D₃.agreesOff_before_after D₁.agreesOff_before_after D₂.agreesOff_before_after
    h.before_le_left h.middle_le_left h'.middle_le_right h'.after_le_right h'.before_le_left
    h.middle_le_right h'.middle_le_left h.after_le_right
    (fun a ha _ hj => ⟨a, by_contra fun h'' => ha ⟨Or.inl, fun e => e.resolve_right h''⟩, hj⟩)
    (fun a ha _ hj => ⟨a, by_contra fun h'' => ha ⟨fun e => e.imp id fun h₁ => h'.subset_left h₁,
      fun e => e.imp id fun h₃ => (h'.mem_or_mem h₃).resolve_right h''⟩, hj⟩)
    (fun a ha _ hj => ⟨a, by_contra fun h'' => ha ⟨Or.inl, fun e => e.resolve_right h''⟩, hj⟩)
    (fun a ha _ hj => ⟨a, by_contra fun h'' => ha ⟨fun e => e.imp id fun h₁ => h.subset_left h₁,
      fun e => e.imp id fun h₃ => (h.mem_or_mem h₃).resolve_right h''⟩, hj⟩)
  exact key ⟨_, isCompatible_family hH A a₁⟩ ⟨_, isCompatible_family hH A a₂⟩
    ⟨_, isCompatible_family hH A a₃⟩ h₁ h₂ hω

end LanglandsTheory.RunMul

end
