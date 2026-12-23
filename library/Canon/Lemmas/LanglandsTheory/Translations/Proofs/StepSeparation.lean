import Canon.Lemmas.LanglandsTheory.Translations.CoordinatePush
import Canon.Lemmas.LanglandsTheory.Translations.Proofs.StepPoints
import Canon.Lemmas.LanglandsTheory.Translations.Separation
import Canon.Lemmas.LanglandsTheory.Translations.UnitSections

/-!
# Different translation chains stay different

Two translation chains of steps over one translation point at a coordinate that map, compatibly
with the point, to one chain of steps over a non-trivial algebra by one map of algebras have the
same cocharacters: sections with different steps differ at every point of the parameters.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main results

* `LanglandsTheory.Translations.eq_of_chainHom`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsSpectral FactorisationOperation
open LanglandsTheory.Hecke LanglandsTheory.ChainMoves

open scoped MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Translations

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {p : ℕ} {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X}

instance subsingleton_label_translationPoint
    (v : (PuncturedDiscData.functionsFunctor.obj
      ((offNode (isHecke_outputPart p)).disc fun _ => x) : Type u)ˣ) (c : Λ →+ ℤ) :
    Subsingleton (Label (translationPoint P v c).1.operation) :=
  inferInstanceAs (Subsingleton (Label (outputPart (stepsOperation p))))

instance subsingleton_label_translationChain
    (v : (PuncturedDiscData.functionsFunctor.obj
      ((offNode (isHecke_outputPart p)).disc fun _ => x) : Type u)ˣ)
    (l : Fin (p + 1) → (Λ →+ ℤ)) : Subsingleton (Label (translationChain P v l).1.operation) :=
  inferInstanceAs (Subsingleton (Label (stepsOperation p)))

omit [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  [IsAlgClosed k] in
/-- Sections with one image along equal morphisms are equal. -/
theorem eq_of_comp_eq {A T : ChainPoint.{u, u + 1} X (hopfGroup k H)} {Φ Φ' : A ⟶ T} (h : Φ = Φ')
    {n : ChainNode T.operation}
    (s : ∀ m : ChainNode A.operation, Disc A m ⟶ (A.torsor m).tot)
    {t t' : Disc T n ⟶ (T.torsor n).tot} (ht : t ≫ (T.torsor n).proj = 𝟙 _)
    (ht' : t' ≫ (T.torsor n).proj = 𝟙 _)
    (e : t ≫ (Φ.torsor n).hom = pushMap Φ n ≫ s _)
    (e' : t' ≫ (Φ'.torsor n).hom = pushMap Φ' n ≫ s _) : t = t' := by
  subst h
  exact (Φ.torsor n).isPullback.hom_ext (e.trans e'.symm) (ht.trans ht'.symm)

variable {ϖ : discRing ((offNode (isHecke_stepsOperation p)).disc fun _ => x).tuple}
  {v : (PuncturedDiscData.functionsFunctor.obj
    ((offNode (isHecke_outputPart p)).disc fun _ => x) : Type u)ˣ}

variable {l l' : Fin (p + 1) → (Λ →+ ℤ)} {c : Λ →+ ℤ}

omit [IsAlgClosed k] in
/-- Lifting along an identity keeps the steps. -/
theorem lift_inputs_of_eq_id {ρ : FactorisationOperation.{u + 1}} {f : ρ ⟶ ρ} (hf : f = 𝟙 ρ)
    (n : ChainNode ρ) : (n.lift f).inputs = n.inputs := by
  subst hf
  rw [ChainNode.lift_id]

/-- **The unit section of a translation point is that of the chains of steps above it**: their
inverse images along the two ways to the same chain agree. -/
theorem pushSection_unit_eq (hl : ∑ a, l a = c) {C T : ChainPoint.{u, u + 1} X (hopfGroup k H)}
    (F : (translationChain P v l).1 ⟶ C) (K : C ⟶ T) (ν : (translationPoint P v c).1 ⟶ T)
    (h : translationHom P v l hl ≫ ν = F ≫ K) (n : ChainNode T.operation)
    (e : (n.lift (F ≫ K).operation).inputs = ((n.lift K.operation).lift F.operation).inputs)
    (e' : (n.lift (translationHom P v l hl ≫ ν).operation).inputs =
      ((n.lift ν.operation).lift (translationHom P v l hl).operation).inputs) :
    pushSection K (pushSection_proj F
        (unitSectionAt_proj ((n.lift K.operation).lift F.operation))) =
      pushSection ν (unitSectionAt_proj (n.lift ν.operation)) := by
  refine eq_of_comp_eq h.symm (fun m => unitSectionAt m) (pushSection_proj _ _)
    (pushSection_proj _ _) ?_ ?_
  · exact comp_section F K (pushSection_torsor _ _) (pushSection_torsor _ _)
      (ChainNode.lift_comp_le F.operation K.operation n).1
      (unitSectionAt_restrict_loopsChain _ _ e)
  · exact comp_section (translationHom P v l hl) ν (pushSection_torsor _ _)
      (lift_comp_torsor_loopsChainHom (G := hopfGroup k H) (toOutputPart (stepsOperation p))
        (𝟙 R) eq_testHom_id_comp _ _ (n.lift ν.operation))
      (ChainNode.lift_comp_le (translationHom P v l hl).operation ν.operation n).1
      (unitSectionAt_restrict_loopsChain _ _ e')

/-- **Partial sums agree** for translation chains of steps with one image whose unit sections have
one inverse image at a node before all steps. -/
theorem stepsSum_Iic_eq
    (hgen : ∀ i, pointDiscIdeal ((offNode (isHecke_stepsOperation p)).disc fun _ => x).tuple i =
      Ideal.span {ϖ})
    (hv : (stepsUnit v).val = (toPuncturedAt
      ((offNode (isHecke_stepsOperation p)).disc fun _ => x).tuple
      ((offNode (isHecke_stepsOperation p)).disc fun _ => x).puncturedLabels).hom ϖ)
    {C : ChainPoint.{u, u + 1} X (hopfGroup k H)} (hC : C.operation = stepsOperation p)
    [Nontrivial (C.algebra : Type u)] (F : (translationChain P v l).1 ⟶ C)
    (F' : (translationChain P v l').1 ⟶ C) (hm : @Eq (R ⟶ C.algebra) F.map F'.map)
    (hFo : F.operation = eqToHom hC.symm) (hFo' : F'.operation = eqToHom hC.symm)
    (n₀ : ChainNode C.operation) (hs : ∀ j, j ∈ n₀.support) (hn₀ : n₀.inputs = ∅)
    (hstart : pushSection F (unitSectionAt_proj (n₀.lift F.operation)) =
      pushSection F' (unitSectionAt_proj (n₀.lift F'.operation)))
    (a : Fin (p + 1)) : stepsSum l (Set.Iic a) = stepsSum l' (Set.Iic a) := by
  obtain ⟨ρC, SC, ptsC, disC, torC, resC, reflC, transC⟩ := C
  obtain rfl : ρC = stepsOperation p := hC
  simp only [eqToHom_refl] at hFo hFo'
  let N : ChainNode (stepsOperation.{u} p) := offNode (isHecke_stepsOperation p)
  have hn : n₀ ≤ N := ⟨fun j _ => hs j, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩
  let m : ChainNode (stepsOperation.{u} p) :=
    { support := Set.univ
      punctured := ∅
      inputs := Set.Iic a
      isHecke := isHecke_stepsOperation p
      punctured_subset := Set.empty_subset _
      inputs_subset := fun _ _ => ⟨rfl, rfl⟩
      mem_of_precedes := fun b b' hb hb' => by
        obtain ⟨-, -, -, hlt⟩ := hb
        exact hlt.le.trans hb' }
  have hmN : m ≤ N :=
    ⟨subset_rfl, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩
  let D : PuncturedDiscData X := m.disc ptsC
  have hD : D.punctured = ∅ :=
    Finset.eq_empty_of_forall_notMem fun q hq => by
      obtain ⟨i, hi, -⟩ := (ChainNode.mem_pointsAt _).1 hq
      exact hi.elim
  have hone : D.points.card = 1 := Finset.card_eq_one.2 ⟨ptsC 0, Finset.ext fun q => by
    rw [Finset.mem_singleton]
    exact (ChainNode.mem_pointsAt _).trans
      ⟨fun ⟨i, _, hi⟩ => hi.symm.trans (congrArg ptsC (Subsingleton.elim _ _)),
        fun hq => ⟨0, trivial, hq.symm⟩⟩⟩
  let e : pointDisc (ρ := stepsOperation p) x ⟶ D :=
    ⟨F.map, fun q hq => by
      obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
      exact ⟨x, (ChainNode.mem_pointsAt _).2 ⟨0, trivial, rfl⟩, (F.points_eq i).symm⟩,
      fun q hq => absurd hq (Finset.notMem_empty q)⟩
  let d : (offNode (isHecke_stepsOperation p)).disc (fun _ => x) ⟶ N.disc ptsC :=
    ⟨F.map, fun q hq => by
      obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
      exact ⟨x, (ChainNode.mem_pointsAt _).2 ⟨0, trivial, rfl⟩, (F.points_eq i).symm⟩,
      fun q hq => by
        obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
        exact Or.inl ((ChainNode.mem_pointsAt _).2 ⟨0, trivial, F.points_eq 0⟩)⟩
  obtain ⟨hinj, α, hα, hαv⟩ := exists_coordinate_push hgen hv hD hone e
    (ChainNode.discHom disC hmN) rfl d rfl
  have := stepsSum_eq_of_pushSection_eq F F' hn hmN subset_rfl d rfl hm hinj hα hαv hstart
  rw [lift_inputs_of_eq_id hFo, lift_inputs_of_eq_id hFo, lift_inputs_of_eq_id hFo',
    lift_inputs_of_eq_id hFo', hn₀, stepsSum_empty, stepsSum_empty, sub_zero, sub_zero] at this
  exact this

/-- **Translation chains over one point with one image have the same cocharacters.** -/
theorem eq_of_chainHom
    (hgen : ∀ i, pointDiscIdeal ((offNode (isHecke_stepsOperation p)).disc fun _ => x).tuple i =
      Ideal.span {ϖ})
    (hv : (stepsUnit v).val = (toPuncturedAt
      ((offNode (isHecke_stepsOperation p)).disc fun _ => x).tuple
      ((offNode (isHecke_stepsOperation p)).disc fun _ => x).puncturedLabels).hom ϖ)
    (hl : ∑ a, l a = c) (hl' : ∑ a, l' a = c)
    {C T : ChainPoint.{u, u + 1} X (hopfGroup k H)} (hC : C.operation = stepsOperation p)
    [Nontrivial (C.algebra : Type u)] (hT : T.operation = outputPart (stepsOperation p))
    (F : (translationChain P v l).1 ⟶ C) (F' : (translationChain P v l').1 ⟶ C)
    (hm : @Eq (R ⟶ C.algebra) F.map F'.map) (hFo : F.operation = eqToHom hC.symm)
    (hFo' : F'.operation = eqToHom hC.symm) (K : C ⟶ T)
    (hKo : K.operation = eqToHom hC ≫ toOutputPart (stepsOperation p) ≫ eqToHom hT.symm)
    [IsIso K.map] (ν : (translationPoint P v c).1 ⟶ T) (hνo : ν.operation = eqToHom hT.symm)
    (h : translationHom P v l hl ≫ ν = F ≫ K) (h' : translationHom P v l' hl' ≫ ν = F' ≫ K) :
    l = l' := by
  obtain ⟨ρC, SC, ptsC, disC, torC, resC, reflC, transC⟩ := C
  obtain rfl : ρC = stepsOperation p := hC
  obtain ⟨ρT, ST, ptsT, disT, torT, resT, reflT, transT⟩ := T
  obtain rfl : ρT = outputPart (stepsOperation p) := hT
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hFo hFo' hKo hνo
  -- the nodes
  let n : ChainNode (outputPart (stepsOperation.{u} p)) :=
    { support := Set.univ
      punctured := ∅
      inputs := ∅
      isHecke := isHecke_outputPart p
      punctured_subset := Set.empty_subset _
      inputs_subset := Set.empty_subset _
      mem_of_precedes := fun _ _ _ hb => hb.elim }
  let n₀ : ChainNode (stepsOperation.{u} p) := n.lift K.operation
  have hn₀ : n₀.inputs = ∅ := by
    show (n.lift K.operation).inputs = ∅
    rw [hKo, lift_inputs_toOutputPart]
    exact Set.eq_empty_of_forall_notMem fun _ ha => ha
  -- the inverse images of the unit sections agree
  have hunit : ∀ (l₀ : Fin (p + 1) → (Λ →+ ℤ)) (hl₀ : ∑ a, l₀ a = c)
      (F₀ : (translationChain P v l₀).1 ⟶ ⟨_, SC, ptsC, disC, torC, resC, reflC, transC⟩),
      F₀.operation = 𝟙 _ → translationHom P v l₀ hl₀ ≫ ν = F₀ ≫ K →
      pushSection K (pushSection_proj F₀ (unitSectionAt_proj (n₀.lift F₀.operation))) =
        pushSection ν (unitSectionAt_proj (n.lift ν.operation)) := by
    intro l₀ hl₀ F₀ hFo₀ h₀
    refine pushSection_unit_eq hl₀ F₀ K ν h₀ n ?_ ?_
    · change (n.lift (F₀.operation ≫ K.operation)).inputs =
        ((n.lift K.operation).lift F₀.operation).inputs
      rw [hFo₀, Category.id_comp, ChainNode.lift_id]
    · change (n.lift (toOutputPart (stepsOperation p) ≫ ν.operation)).inputs =
        ((n.lift ν.operation).lift (toOutputPart (stepsOperation p))).inputs
      rw [hνo, Category.comp_id]
      exact congrArg (fun z : ChainNode (outputPart (stepsOperation p)) =>
        (z.lift (toOutputPart (stepsOperation p))).inputs) (ChainNode.lift_id n).symm
  have hK : K.map ≫ inv K.map = 𝟙 SC := IsIso.hom_inv_id _
  have hpts : ∀ i j, ptsC i = testHom (inv K.map) ≫ ptsT j := fun i j => by
    have hj : ptsT j = testHom K.map ≫ ptsC i :=
      (K.points_eq j).trans
        (congrArg (fun q => testHom K.map ≫ ptsC q) (Subsingleton.elim _ _))
    rw [hj, ← Category.assoc, ← PuncturedDiscData.testHom_comp, hK, PuncturedDiscData.testHom_id,
      Category.id_comp]
  let dK : n.disc ptsT ⟶ n₀.disc ptsC :=
    ⟨inv K.map, fun q hq => by
      obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
      exact ⟨ptsT 0, (ChainNode.mem_pointsAt _).2 ⟨0, trivial, rfl⟩, (hpts i 0).symm⟩,
      fun q hq => by
        obtain ⟨i, hi, -⟩ := (ChainNode.mem_pointsAt _).1 hq
        exact hi.elim⟩
  have hstart := eq_of_pushSection_eq K dK hK (pushSection_proj F _) (pushSection_proj F' _)
    ((hunit l hl F hFo h).trans (hunit l' hl' F' hFo' h').symm)
  have hsum : ∀ a : Fin (p + 1), stepsSum l (Set.Iic a) = stepsSum l' (Set.Iic a) :=
    stepsSum_Iic_eq hgen hv rfl F F' hm (by rw [hFo, eqToHom_refl]) (by rw [hFo', eqToHom_refl]) n₀
      (fun j => ⟨(0 : Fin 1), trivial, Subsingleton.elim _ _⟩) hn₀ hstart
  -- hence all steps agree
  refine funext fun a => ?_
  induction a using WellFoundedLT.induction with
  | _ a ih =>
    have key : ∀ g : Fin (p + 1) → (Λ →+ ℤ),
        stepsSum g (Set.Iic a) = g a + stepsSum g (Set.Iio a) := fun g => by
      classical
      simp only [stepsSum, ← Finset.sum_filter, Set.mem_Iic, Set.mem_Iio]
      rw [show Finset.univ.filter (· ≤ a) = insert a (Finset.univ.filter (· < a)) by
        ext b; simp [le_iff_eq_or_lt], Finset.sum_insert (by simp)]
    have e : stepsSum l (Set.Iio a) = stepsSum l' (Set.Iio a) := by
      simp only [stepsSum]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs with hb
      exacts [ih b hb, rfl]
    have := hsum a
    rw [key, key, e] at this
    exact add_right_cancel this

end LanglandsTheory.Translations

end
