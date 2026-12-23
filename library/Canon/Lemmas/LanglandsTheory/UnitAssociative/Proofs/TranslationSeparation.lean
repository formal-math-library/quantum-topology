import Canon.Lemmas.LanglandsTheory.Translations.CoordinatePush
import Canon.Lemmas.LanglandsTheory.Translations.Separation
import Canon.Lemmas.LanglandsTheory.Translations.UnitSections
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.StepTranslations

/-!
# Translation chains over one translation point are separated by their steps

An isomorphism over the translation point of the output carries unit sections at the start to unit
sections, as inverse images determine sections.  So at a coordinate two translation chains of
steps that are isomorphic over it have the same first step; twice a nonzero cocharacter and once
is not once and twice.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 2.1.

## Main results

* `LanglandsTheory.Translations.pushSection_translationsHom`: unit sections go to unit sections.
* `LanglandsTheory.UnitAssociative.eq_of_translationsHom_comp`: the first steps agree.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  ClassicalLanglands InfinityCat LanglandsStatement LanglandsSpectral FactorisationOperation
open LanglandsTheory.ChainMoves

open scoped MonObj


namespace LanglandsTheory.Translations

/-- **Inverse images along a composite are inverse images in turn.** -/
theorem pushSection_comp {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {A A' B : ChainPoint.{u, u + 1} X G} {f : ChainPoint.Hom A A'} {g : ChainPoint.Hom A' B}
    {h : ChainPoint.Hom A B} (e : ChainPoint.Hom.comp f g = h) {n : ChainNode B.operation}
    {s : Disc A ((n.lift g.operation).lift f.operation) ⟶
      (A.torsor ((n.lift g.operation).lift f.operation)).tot}
    (hs : s ≫ (A.torsor _).proj = 𝟙 _)
    {s₁ : Disc A (n.lift h.operation) ⟶ (A.torsor (n.lift h.operation)).tot}
    (hs₁ : s₁ ≫ (A.torsor _).proj = 𝟙 _)
    (hA : ∀ le : n.lift h.operation ≤ (n.lift g.operation).lift f.operation,
      s ≫ (A.restrict le).hom = discMap le ≫ s₁) :
    pushSection g (pushSection_proj f hs) = pushSection h hs₁ := by
  subst e
  apply ((f ≫ g : A ⟶ B).torsor n).isPullback.hom_ext
  · exact (comp_section f g (pushSection_torsor g _) (pushSection_torsor f hs)
      (ChainNode.lift_comp_le f.operation g.operation n).1 (hA _)).trans
      (pushSection_torsor (ChainPoint.Hom.comp f g) hs₁).symm
  · exact (pushSection_proj g _).trans (pushSection_proj (ChainPoint.Hom.comp f g) hs₁).symm

section Loops

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom] {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X}
  {ρ ρ' : FactorisationOperation.{u + 1}} {hρ : (colour ρ).isHecke = true}
  {hρ' : (colour ρ').isHecke = true} [Subsingleton (Label ρ)] [Subsingleton (Label ρ')]

/-- A translation by one carries unit sections to unit sections. -/
theorem lift_translateMap_one {Y Y' : Over (Spec (CommRingCat.of k))} (d : Y' ⟶ Y) :
    lift (𝟙 Y') (1 : Y' ⟶ G) ≫ (SatakeTheory.translateMap d (1 : Y' ⟶ G)).hom =
      d ≫ lift (𝟙 Y) 1 :=
  lift_comp_translate (by rw [mul_one, MonObj.comp_one])

variable (f : ρ ⟶ ρ') (hy : x = testHom (𝟙 R) ≫ x)
  (g : Set (Fin ρ.src.index.card) → Loop (G := G) hρ x)
  (g' : Set (Fin ρ'.src.index.card) → Loop (G := G) hρ' x)
  (hg : ∃ c : Loop (G := G) hρ' x, ∀ n : ChainNode ρ',
    c * g' n.inputs = functionsTestHom X (offHom hρ hρ' (𝟙 R) hy) ≫ g (n.lift f).inputs)

/-- The unit section at a lifted node is what that at the node goes to. -/
theorem unitSectionAt_loopsShiftHom (n : ChainNode ρ') :
    unitSectionAt n ≫ ((loopsShiftHom f (𝟙 R) hy g g' hg).torsor n).hom =
      pushMap (loopsShiftHom f (𝟙 R) hy g g' hg) n ≫ unitSectionAt (n.lift f) := by
  have key := lift_translateMap_one (G := G) (functionsTestHom X (nodeDiscHom f (𝟙 R) hy n))
  dsimp only [loopsShiftHom, nodeMap, loopsChain, unitSectionAt, pushMap, nodeDiscHom,
    ChainPoint.liftDiscHom, SchemeTorsor.trivial] at key ⊢
  with_reducible_and_instances exact key

end Loops

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : HopfAlgebra.BorelTorus k H Λ) {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X}
  {ρ ρ' ρ₀ : FactorisationOperation.{u + 1}} (hρ : (colour ρ).isHecke = true)
  (hρ' : (colour ρ').isHecke = true) {h₀ : (colour ρ₀).isHecke = true}
  [Subsingleton (Label ρ)] [Subsingleton (Label ρ')] [Subsingleton (Label ρ₀)]
  (v : (PuncturedDiscData.functionsFunctor.obj ((offNode h₀).disc fun _ => x) : Type u)ˣ)
  (f : ρ ⟶ ρ') {l : Fin ρ.src.index.card → (Λ →+ ℤ)} {l' : Fin ρ'.src.index.card → (Λ →+ ℤ)}
  (hl : partCocharacters f l = l')

omit [Subsingleton (Label ρ₀)] in
/-- **Unit sections go to unit sections.** -/
theorem pushSection_translationsHom (n : ChainNode ρ') :
    pushSection (translationsHom P hρ hρ' v f hl) (n := n)
        (s := unitSectionAt (n.lift f)) (unitSectionAt_proj _) =
      unitSectionAt n := by
  apply ((translationsHom P hρ hρ' v f hl).torsor n).isPullback.hom_ext
  · exact (pushSection_torsor _ _).trans
      (unitSectionAt_loopsShiftHom f eq_testHom_id _ _ (exists_shift P hρ hρ' v hl eq_testHom_id)
        n).symm
  · exact (pushSection_proj _ _).trans (lift_fst _ _).symm

omit [Subsingleton (Label ρ₀)] in
/-- The identity keeps unit sections. -/
theorem pushSection_id (n : ChainNode ρ) :
    pushSection (ChainPoint.Hom.id (translationsAt P hρ v l)) (n := n)
        (s := unitSectionAt (n.lift (𝟙 ρ))) (unitSectionAt_proj _) = unitSectionAt n := by
  apply ((ChainPoint.Hom.id (translationsAt P hρ v l)).torsor n).isPullback.hom_ext
  · refine (pushSection_torsor _ _).trans (Eq.symm ((unitSectionAt_restrict_loopsChain _
      (ChainNode.lift_id n).le (congrArg ChainNode.inputs (ChainNode.lift_id n))).trans ?_))
    exact congrArg (· ≫ _) (ChainPoint.functionsTestHom_congr (X := X) rfl)
  · exact (pushSection_proj _ _).trans (lift_fst _ _).symm

end LanglandsTheory.Translations

namespace LanglandsTheory.UnitAssociative

open LanglandsTheory.Translations

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {R : CommAlgCat.{u} k} [Nontrivial (R : Type u)]
  {x : testScheme R ⟶ X} {ρ₀ : FactorisationOperation.{u + 1}}
  {h₀ : (colour ρ₀).isHecke = true} [Subsingleton (Label ρ₀)]
  {v : (PuncturedDiscData.functionsFunctor.obj ((offNode h₀).disc fun _ => x) : Type u)ˣ}
  {ϖ : discRing ((offNode h₀).disc fun _ => x).tuple}

omit [Subsingleton (Label ρ₀)] in
/-- **Translation chains of steps isomorphic over their translation point have one first step.** -/
theorem eq_of_translationsHom_comp {q : ℕ}
    (hgen : ∀ i, pointDiscIdeal ((offNode h₀).disc fun _ => x).tuple i = Ideal.span {ϖ})
    (hv : v.val = (toPuncturedAt ((offNode h₀).disc fun _ => x).tuple
      ((offNode h₀).disc fun _ => x).puncturedLabels).hom ϖ)
    {l l' : Fin (q + 1) → (Λ →+ ℤ)} {c : Fin 1 → (Λ →+ ℤ)}
    (hl : partCocharacters (Hecke.toOutputPart (stepsOperation.{u} q)) l = c)
    (hl' : partCocharacters (Hecke.toOutputPart (stepsOperation.{u} q)) l' = c)
    (χ : ChainPoint.Hom (translationsAt P (isHecke_stepsOperation q) v l)
      (translationsAt P (isHecke_stepsOperation q) v l'))
    (hop : χ.operation = 𝟙 (stepsOperation q)) (hmap : χ.map = 𝟙 R)
    (hχ : ChainPoint.Hom.comp χ (translationsHom P (isHecke_stepsOperation q)
        (isHecke_outputPart q) v (Hecke.toOutputPart (stepsOperation q)) hl') =
      translationsHom P (isHecke_stepsOperation q) (isHecke_outputPart q) v
        (Hecke.toOutputPart (stepsOperation q)) hl) :
    l 0 = l' 0 := by
  let hq := isHecke_stepsOperation.{u} q
  let n₀ : ChainNode (Hecke.outputPart (stepsOperation.{u} q)) :=
    ChainPoint.startNode (isHecke_outputPart q)
  let n : ChainNode (stepsOperation.{u} q) := n₀.lift (Hecke.toOutputPart (stepsOperation q))
  have hni : n.inputs = ∅ := (Translations.lift_inputs_toOutputPart n₀).trans
    (Set.eq_empty_of_forall_notMem fun _ h => h)
  let m : ChainNode (stepsOperation.{u} q) :=
    { support := Set.univ
      punctured := ∅
      inputs := {(0 : Fin (q + 1))}
      isHecke := hq
      punctured_subset := Set.empty_subset _
      inputs_subset := fun a _ => ⟨rfl, rfl⟩
      mem_of_precedes := fun (a b : Fin (q + 1)) hab (hb : b = 0) => by
        obtain ⟨_, -, -, hlt⟩ := hab
        subst hb
        exact absurd hlt (Fin.not_lt_zero a) }
  have hn : n ≤ offNode hq :=
    ⟨fun j _ => ⟨(0 : Fin 1), trivial, Subsingleton.elim (α := Fin 1) _ _⟩,
      fun j _ _ => trivial, fun _ _ _ _ _ => trivial⟩
  have hm : m ≤ offNode hq := ⟨fun _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩
  obtain ⟨hinj, ϖ', hϖ', hw⟩ := exists_coordinate_push (D := m.disc fun _ => x) hgen hv
    (Finset.eq_empty_of_forall_notMem fun p hp =>
      ((ChainNode.mem_pointsAt _).1 hp).elim fun _ h => h.1.elim)
    (card_pointDisc (ρ := stepsOperation.{u} q) x)
    ⟨𝟙 R, fun p hp => ⟨x, (ChainNode.mem_pointsAt _).2 ⟨0, trivial, rfl⟩, by
      obtain ⟨-, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hp
      exact eq_testHom_id.symm⟩, fun p hp => absurd hp (Finset.notMem_empty p)⟩
    (ChainNode.discHom (disjoint_point x) hm) rfl (offHom h₀ hq (𝟙 R) eq_testHom_id) rfl
  have hstart : pushSection χ (n := n) (unitSectionAt_proj (n.lift χ.operation)) =
      pushSection (ChainPoint.Hom.id (translationsAt P hq v l')) (n := n)
        (unitSectionAt_proj (n.lift (𝟙 _))) := by
    refine Eq.trans ?_ (pushSection_id P hq v n).symm
    refine eq_of_pushSection_eq (translationsHom P hq (isHecke_outputPart q) v
        (Hecke.toOutputPart (stepsOperation q)) hl') (n := n₀)
      ⟨𝟙 R, fun p hp => ⟨x, (ChainNode.mem_pointsAt _).2 ⟨(0 : Fin 1), trivial, rfl⟩, by
        obtain ⟨-, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hp
        exact eq_testHom_id.symm⟩, fun p hp => by
        obtain ⟨_, h, -⟩ := (ChainNode.mem_pointsAt _).1 hp
        exact h.elim⟩ (Category.comp_id _) (pushSection_proj _ _) (unitSectionAt_proj _) ?_
    refine Eq.trans ?_ (pushSection_translationsHom P hq (isHecke_outputPart q) v _ hl' n₀).symm
    refine Eq.trans (pushSection_comp hχ (unitSectionAt_proj _) (unitSectionAt_proj _)
      fun le => unitSectionAt_restrict_loopsChain _ le ?_)
      (pushSection_translationsHom P hq (isHecke_outputPart q) v _ hl n₀)
    exact (congrArg ChainNode.inputs ((congrArg (fun o => ChainNode.lift o n) hop).trans
      (ChainNode.lift_id n))).symm
  have key := stepsSum_eq_of_pushSection_eq χ (ChainPoint.Hom.id (translationsAt P hq v l'))
    (N := offNode hq) hn hm subset_rfl (𝟙 _) hmap.symm rfl hinj hϖ' (Eq.trans ?_ hw) hstart
  · have e : ∀ L : Fin (q + 1) → (Λ →+ ℤ),
        stepsSum L m.inputs - stepsSum L n.inputs = L 0 := fun L => by
      rw [hni, stepsSum_empty, sub_zero, stepsSum]
      refine (Finset.sum_eq_single (0 : Fin (q + 1)) (fun a _ ha => if_neg ha)
        (fun h => absurd (Finset.mem_univ _) h)).trans (if_pos rfl)
    have h₁ : ∀ (o : stepsOperation.{u} q ⟶ stepsOperation q), o = 𝟙 _ →
        ∀ N : ChainNode (stepsOperation.{u} q), (N.lift o).inputs = N.inputs := fun o ho N =>
      congrArg ChainNode.inputs ((congrArg (fun o => ChainNode.lift o N) ho).trans
        (ChainNode.lift_id N))
    refine (e l).symm.trans (Eq.trans ?_ (key.trans (Eq.trans ?_ (e l'))))
    · exact congrArg₂ (fun U U' => stepsSum l U - stepsSum l U')
        (h₁ χ.operation hop m).symm (h₁ χ.operation hop n).symm
    · exact congrArg₂ (fun U U' => stepsSum l' U - stepsSum l' U')
        (h₁ (𝟙 _) rfl m) (h₁ (𝟙 _) rfl n)
  · exact congrArg
      (fun f => f.hom ((offUnit hq v) : (PuncturedDiscData.functionsFunctor.obj
        ((offNode hq).disc fun _ => x) : Type u)ˣ).val)
      (PuncturedDiscData.functionsFunctor.map_id ((offNode hq).disc fun _ => x))

end LanglandsTheory.UnitAssociative

end
