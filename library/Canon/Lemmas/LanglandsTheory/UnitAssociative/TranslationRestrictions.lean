import Canon.Lemmas.LanglandsTheory.Translations.Cocharacters
import Canon.Lemmas.LanglandsTheory.UnitAssociative.StepParts

/-!
# Restrictions of translation chains to parts

Along any map of operations with one label the chain glued by cocharacters of the steps goes to
the chain glued by their sums over the steps below each input of the part: what happens before the
part translates every bundle by one value, which glues nothing.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main definitions

* `LanglandsTheory.Translations.offUnit`: the unit at the punctured disc for an operation.
* `LanglandsTheory.Translations.partCocharacters`: the sums over the steps below inputs of a part.
* `LanglandsTheory.Translations.translationsAt`: the translation chain over an operation.
* `LanglandsTheory.Translations.translationsHom`: the morphism to the chain of a part.

## Main results

* `LanglandsTheory.Translations.translationsHom_comp`: the morphisms compose.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  ClassicalLanglands InfinityCat LanglandsStatement FactorisationOperation

open scoped MonObj

namespace LanglandsTheory.Translations

section Loops

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom]
  {ρ : FactorisationOperation.{w}} {hρ : (colour ρ).isHecke = true} [Subsingleton (Label ρ)]
  {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X}

omit [IsProper X.hom] in
/-- A point is its own pullback. -/
theorem eq_testHom_id : x = testHom (𝟙 R) ≫ x :=
  ((congrArg (· ≫ x) (PuncturedDiscData.testHom_id _)).trans (Category.id_comp _)).symm

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- A constant factor does not change the transitions. -/
theorem transition_const_mul (c : Loop (G := G) hρ x)
    (g : Set (Fin ρ.src.index.card) → Loop (G := G) hρ x) (n n' : ChainNode ρ) :
    transition (fun U => c * g U) n n' = transition g n n' := by
  by_cases hm : n'.support ⊆ n'.punctured
  · simp only [transition, frameAt, dif_pos hm, MonObj.comp_mul]
    group
  · rw [transition, transition, frameAt_eq_one _ hm, frameAt_eq_one _ hm, frameAt_eq_one _ hm,
      frameAt_eq_one _ hm]

/-- A constant factor glues nothing. -/
theorem loopMap_const_mul (c : Loop (G := G) hρ x)
    (g : Set (Fin ρ.src.index.card) → Loop (G := G) hρ x) {n n' : ChainNode ρ} (h : n ≤ n') :
    loopMap (fun U => c * g U) h = loopMap g h :=
  congrArg (SatakeTheory.translateMap _) (transition_const_mul c g n n')

variable {ρ' : FactorisationOperation.{w}} {hρ' : (colour ρ').isHecke = true}
  [Subsingleton (Label ρ')] {S : CommAlgCat.{u} k} {y : testScheme S ⟶ X}

/-- The trivial maps commute with restriction when the loops correspond up to one left factor. -/
theorem nodeMap_comm_shift (f : ρ ⟶ ρ') (φ : R ⟶ S) (hy : y = testHom φ ≫ x)
    (g : Set (Fin ρ.src.index.card) → Loop (G := G) hρ x)
    (g' : Set (Fin ρ'.src.index.card) → Loop (G := G) hρ' y)
    (hg : ∃ c : Loop (G := G) hρ' y, ∀ n : ChainNode ρ',
      c * g' n.inputs = functionsTestHom X (offHom hρ hρ' φ hy) ≫ g (n.lift f).inputs)
    {n n' : ChainNode ρ'} (h : n ≤ n') :
    (loopMap g' h).hom ≫ (nodeMap (G := G) f φ hy n).hom =
      (nodeMap (G := G) f φ hy n').hom ≫ (loopMap g (ChainNode.lift_monotone f h)).hom := by
  obtain ⟨c, hc⟩ := hg
  have e := nodeMap_comm f φ hy g (fun U => c * g' U) hc h
  rw [show loopMap (fun U => c * g' U) h = loopMap g' h from loopMap_const_mul c g' h] at e
  exact e

/-- **The morphism of chains whose loops correspond up to one left factor**: the trivial maps. -/
def loopsShiftHom (f : ρ ⟶ ρ') (φ : R ⟶ S) (hy : y = testHom φ ≫ x)
    (g : Set (Fin ρ.src.index.card) → Loop (G := G) hρ x)
    (g' : Set (Fin ρ'.src.index.card) → Loop (G := G) hρ' y)
    (hg : ∃ c : Loop (G := G) hρ' y, ∀ n : ChainNode ρ',
      c * g' n.inputs = functionsTestHom X (offHom hρ hρ' φ hy) ≫ g (n.lift f).inputs) :
    ChainPoint.Hom (loopsChain hρ x g) (loopsChain hρ' y g') where
  operation := f
  map := φ
  points_eq _ := hy
  torsor n := nodeMap f φ hy n
  naturality {n n' : ChainNode ρ'} h := by
    dsimp only [loopsChain]
    with_reducible exact nodeMap_comm_shift f φ hy g g' hg h

omit [Subsingleton (Label ρ')] in
/-- Chains glued by loops over one point are over one algebra. -/
theorem loopsChain_algebra (g : Set (Fin ρ.src.index.card) → Loop (G := G) hρ x) :
    (loopsChain hρ x g).algebra = R :=
  rfl

/-- It lies over the map of operations. -/
theorem loopsShiftHom_operation (f : ρ ⟶ ρ') (φ : R ⟶ S) (hy : y = testHom φ ≫ x)
    (g : Set (Fin ρ.src.index.card) → Loop (G := G) hρ x)
    (g' : Set (Fin ρ'.src.index.card) → Loop (G := G) hρ' y)
    (hg : ∃ c : Loop (G := G) hρ' y, ∀ n : ChainNode ρ',
      c * g' n.inputs = functionsTestHom X (offHom hρ hρ' φ hy) ≫ g (n.lift f).inputs) :
    (loopsShiftHom f φ hy g g' hg).operation = f :=
  rfl

/-- Over one algebra it is the identity of the algebras. -/
theorem loopsShiftHom_map (f : ρ ⟶ ρ') {x' : testScheme R ⟶ X} (hy : x' = testHom (𝟙 R) ≫ x)
    (g : Set (Fin ρ.src.index.card) → Loop (G := G) hρ x)
    (g' : Set (Fin ρ'.src.index.card) → Loop (G := G) hρ' x')
    (hg : ∃ c : Loop (G := G) hρ' x', ∀ n : ChainNode ρ',
      c * g' n.inputs = functionsTestHom X (offHom hρ hρ' (𝟙 R) hy) ≫ g (n.lift f).inputs) :
    (loopsShiftHom f (𝟙 R) hy g g' hg).map =
      eqToHom ((loopsChain_algebra g).trans (loopsChain_algebra g').symm) :=
  rfl

omit [IsProper X.hom] in
/-- Three trivial maps of trivial bundles, and one over an identity, compose to the trivial map. -/
theorem comp_translate_one {Y₀ Y₁ Y₂ Y₃ : Over (Spec (CommRingCat.of k))} {c : Y₃ ⟶ Y₂}
    {b : Y₂ ⟶ Y₁} {a : Y₁ ⟶ Y₀} {cb : Y₃ ⟶ Y₁} {cba : Y₃ ⟶ Y₀} (hcb : c ≫ b = cb)
    (hcba : cb ≫ a = cba) {t : Y₁ ⟶ G} (ht : t = 1) {d : Y₀ ⟶ Y₀} (hd : d = 𝟙 Y₀)
    {t' : Y₀ ⟶ G} (ht' : t' = 1) :
    (((SatakeTheory.translateMap c (1 : Y₃ ⟶ G)).hom ≫
        (SatakeTheory.translateMap b (1 : Y₂ ⟶ G)).hom) ≫ (SatakeTheory.translateMap a t).hom) ≫
      (SatakeTheory.translateMap d t').hom = (SatakeTheory.translateMap cba (1 : Y₃ ⟶ G)).hom := by
  subst ht ht' hd hcb hcba
  rw [SatakeTheory.translateMap_self rfl, SatakeTheory.translateMap_comp rfl,
    SatakeTheory.translateMap_comp rfl]
  simp [MonObj.comp_one]

variable {ρ'' : FactorisationOperation.{w}} {hρ'' : (colour ρ'').isHecke = true}
  [Subsingleton (Label ρ'')]

/-- **The trivial morphisms compose**, when lifting in two stages makes the same steps. -/
theorem loopsShiftHom_comp (f : ρ ⟶ ρ') (f' : ρ' ⟶ ρ'') (hy : x = testHom (𝟙 R) ≫ x)
    (g : Set (Fin ρ.src.index.card) → Loop (G := G) hρ x)
    (g' : Set (Fin ρ'.src.index.card) → Loop (G := G) hρ' x)
    (g'' : Set (Fin ρ''.src.index.card) → Loop (G := G) hρ'' x)
    (h₁ : ∃ c : Loop (G := G) hρ' x, ∀ n : ChainNode ρ',
      c * g' n.inputs = functionsTestHom X (offHom hρ hρ' (𝟙 R) hy) ≫ g (n.lift f).inputs)
    (h₂ : ∃ c : Loop (G := G) hρ'' x, ∀ n : ChainNode ρ'',
      c * g'' n.inputs = functionsTestHom X (offHom hρ' hρ'' (𝟙 R) hy) ≫ g' (n.lift f').inputs)
    (h₃ : ∃ c : Loop (G := G) hρ'' x, ∀ n : ChainNode ρ'',
      c * g'' n.inputs =
        functionsTestHom X (offHom hρ hρ'' (𝟙 R) hy) ≫ g (n.lift (f ≫ f')).inputs)
    (hi : ∀ n : ChainNode ρ'', (n.lift (f ≫ f')).inputs = ((n.lift f').lift f).inputs) :
    ChainPoint.Hom.comp (loopsShiftHom f (𝟙 R) hy g g' h₁) (loopsShiftHom f' (𝟙 R) hy g' g'' h₂) =
      loopsShiftHom (f ≫ f') (𝟙 R) hy g g'' h₃ := by
  refine ChainPoint.Hom.ext' rfl (Category.id_comp (𝟙 R)) fun n => ?_
  dsimp only [ChainPoint.Hom.comp, loopsShiftHom, loopsChain, SchemeTorsor.MapOver.compOver,
    nodeMap, loopMap]
  have key := comp_translate_one (G := G)
    (ChainPoint.functionsTestHom_comp (X := X) (nodeDiscHom f (𝟙 R) hy (n.lift f'))
      (nodeDiscHom f' (𝟙 R) hy n)
      (nodeDiscHom f (𝟙 R) hy (n.lift f') ≫ nodeDiscHom f' (𝟙 R) hy n) rfl)
    (ChainPoint.functionsTestHom_comp (X := X)
      (ChainNode.discHom (disjoint_point x) (ChainNode.lift_comp_le f f' n).1)
      (nodeDiscHom f (𝟙 R) hy (n.lift f') ≫ nodeDiscHom f' (𝟙 R) hy n)
      (nodeDiscHom (f ≫ f') (𝟙 R) hy n) ((Category.id_comp _).trans (Category.id_comp _)))
    (t := transition g (n.lift (f ≫ f')) ((n.lift f').lift f))
    (by rw [transition, hi n, inv_mul_cancel])
    (d := functionsTestHom X (ChainNode.discHom (disjoint_point x) (le_refl (n.lift (f ≫ f')))))
    (ChainPoint.Sanity.functionsTestHom_eq_id _ rfl)
    (t' := transition g (n.lift (f ≫ f')) (n.lift (f ≫ f')))
    (by rw [transition, inv_mul_cancel])
  dsimp only [SatakeTheory.translateMap, SchemeTorsor.trivial] at key ⊢
  with_reducible_and_instances exact key

end Loops

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : HopfAlgebra.BorelTorus k H Λ) {X : Over (Spec (CommRingCat.of k))}
  {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X} {ρ ρ' : FactorisationOperation.{w}}

section Sums

open scoped Classical

variable (f : ρ ⟶ ρ') (l : Fin ρ.src.index.card → (Λ →+ ℤ))

/-- **The cocharacters of the inputs of a part**: the sums over the steps below them. -/
def partCocharacters (b : Fin ρ'.src.index.card) : Λ →+ ℤ :=
  stepsSum l (inputsOver f {b})

omit [IsAlgClosed k] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] in
/-- They sum to the sum over the steps below. -/
theorem stepsSum_inputsOver (U : Set (Fin ρ'.src.index.card)) :
    stepsSum l (inputsOver f U) = stepsSum (partCocharacters f l) U := by
  have h : ∀ a, (if a ∈ inputsOver f U then l a else 0) =
      ∑ b, if b ∈ U then (if a ∈ inputsOver f {b} then l a else 0) else 0 := by
    intro a
    by_cases ha : a ∈ inputsOver f U
    · obtain ⟨hk, b, hb, hab, hr⟩ := ha
      rw [if_pos ⟨hk, b, hb, hab, hr⟩, Finset.sum_eq_single b, if_pos hb,
        if_pos ⟨hk, b, rfl, hab, hr⟩]
      · exact fun b' _ hne => ite_eq_right_iff.2 fun _ => ite_eq_right_iff.2
          fun ⟨_, _, (e : _ = b'), hab', _⟩ =>
            absurd (Option.some_injective _ ((e ▸ hab').symm.trans hab)) hne
      · exact fun hb' => absurd (Finset.mem_univ b) hb'
    · rw [if_neg ha, Finset.sum_eq_zero]
      exact fun b _ => ite_eq_right_iff.2 fun hb => ite_eq_right_iff.2
        fun ⟨hk, _, (e : _ = b), hab, hr⟩ => absurd ⟨hk, b, hb, e ▸ hab, e ▸ hr⟩ ha
  simp only [stepsSum, partCocharacters, h]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => by by_cases hb : b ∈ U <;> simp [hb]

omit [IsAlgClosed k] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] in
/-- Lifted steps sum to those of the part and those before it. -/
theorem stepsSum_lift_part (n : ChainNode ρ') :
    stepsSum l (n.lift f).inputs =
      stepsSum l (predecessors ρ (inputsBelow f)) + stepsSum (partCocharacters f l) n.inputs := by
  rw [← stepsSum_inputsOver, show (n.lift f).inputs =
    inputsOver f n.inputs ∪ predecessors ρ (inputsBelow f) from rfl, stepsSum, stepsSum, stepsSum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h₁ : a ∈ inputsOver f n.inputs
  · have h₂ : a ∉ predecessors ρ (inputsBelow f) := fun h => h.1 (mem_inputsBelow h₁)
    simp [h₁, h₂]
  · by_cases h₂ : a ∈ predecessors ρ (inputsBelow f) <;> simp [h₁, h₂]

end Sums

variable [IsProper X.hom] (hρ : (colour ρ).isHecke = true) (hρ' : (colour ρ').isHecke = true)
  {ρ₀ : FactorisationOperation.{w}} {h₀ : (colour ρ₀).isHecke = true}
  (v : (PuncturedDiscData.functionsFunctor.obj ((offNode h₀).disc fun _ => x) : Type u)ˣ)

variable [Subsingleton (Label ρ)] [Subsingleton (Label ρ')] [Subsingleton (Label ρ₀)]

/-- **The unit for an operation**: the unit carried to its punctured disc. -/
def offUnit : (PuncturedDiscData.functionsFunctor.obj ((offNode hρ).disc fun _ => x) : Type u)ˣ :=
  Units.map (PuncturedDiscData.functionsFunctor.map
    (offHom h₀ hρ (𝟙 R) (((congrArg (· ≫ x) (PuncturedDiscData.testHom_id _)).trans
      (Category.id_comp _)).symm))).hom.toRingHom.toMonoidHom v

omit [IsAlgClosed k] [Subsingleton (Label ρ)] [Subsingleton (Label ρ')] [Subsingleton (Label ρ₀)] in
/-- The units of two operations correspond. -/
theorem map_offUnit (hy : x = testHom (𝟙 R) ≫ x) :
    Units.map (PuncturedDiscData.functionsFunctor.map
      (offHom hρ hρ' (𝟙 R) hy)).hom.toRingHom.toMonoidHom (offUnit hρ v) = offUnit hρ' v := by
  refine Units.ext ?_
  have e : offHom h₀ hρ (𝟙 R) hy ≫ offHom hρ hρ' (𝟙 R) hy = offHom h₀ hρ' (𝟙 R) hy :=
    PuncturedDiscData.Hom.ext (Category.id_comp _)
  have h := congrArg (fun f => (PuncturedDiscData.functionsFunctor.map f).hom v.val) e
  simp only [Functor.map_comp] at h
  exact h

omit [IsAlgClosed k] [Subsingleton (Label ρ)] [Subsingleton (Label ρ')] [Subsingleton (Label ρ₀)] in
/-- Over its own operation it is the unit. -/
theorem offUnit_self : offUnit h₀ v = v := by
  refine Units.ext ?_
  have e : offHom h₀ h₀ (𝟙 R) (x := x) eq_testHom_id = 𝟙 _ := PuncturedDiscData.Hom.ext rfl
  have h := congrArg (fun f => (PuncturedDiscData.functionsFunctor.map f).hom v.val) e
  simp only [CategoryTheory.Functor.map_id] at h
  exact h

variable [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom]

/-- **The translation chain over an operation.** -/
abbrev translationsAt (l : Fin ρ.src.index.card → (Λ →+ ℤ)) :
    ChainPoint.{u, w} X (hopfGroup k H) :=
  loopsChain hρ x (cocharacterLoops P l (offUnit hρ v))

omit [Subsingleton (Label ρ)] [Subsingleton (Label ρ')] [Subsingleton (Label ρ₀)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom] in
/-- The loops of the sums below correspond up to the value of the steps before. -/
theorem exists_shift {f : ρ ⟶ ρ'} {l : Fin ρ.src.index.card → (Λ →+ ℤ)}
    {l' : Fin ρ'.src.index.card → (Λ →+ ℤ)} (hl : partCocharacters f l = l')
    (hy : x = testHom (𝟙 R) ≫ x) :
    ∃ c : Loop (G := hopfGroup k H) hρ' x, ∀ n : ChainNode ρ',
      c * cocharacterLoops P l' (offUnit hρ' v) n.inputs =
        functionsTestHom X (offHom hρ hρ' (𝟙 R) hy) ≫
          cocharacterLoops P l (offUnit hρ v) (n.lift f).inputs := by
  refine ⟨GrassmannianPoint.cocharacterPoint P (stepsSum l (predecessors ρ (inputsBelow f)))
    (offUnit hρ' v), fun n => Eq.trans ?_ (cocharacterPoint_comp _ _ _).symm⟩
  rw [map_offUnit hρ hρ' v hy, stepsSum_lift_part, hl, cocharacterPoint_add]
  rfl

/-- **Translation chains restrict to translation chains** of the sums over the steps below. -/
def translationsHom (f : ρ ⟶ ρ') {l : Fin ρ.src.index.card → (Λ →+ ℤ)}
    {l' : Fin ρ'.src.index.card → (Λ →+ ℤ)} (hl : partCocharacters f l = l') :
    ChainPoint.Hom (translationsAt P hρ v l) (translationsAt P hρ' v l') :=
  loopsShiftHom f (𝟙 R) eq_testHom_id _ _ (exists_shift P hρ hρ' v hl eq_testHom_id)

omit [Subsingleton (Label ρ₀)] in
/-- The translation chains are over one algebra. -/
theorem translationsAt_algebra (l : Fin ρ.src.index.card → (Λ →+ ℤ)) :
    (translationsAt P hρ v l).algebra = R :=
  loopsChain_algebra _

omit [Subsingleton (Label ρ₀)] in
/-- The restriction lies over the map of operations. -/
theorem translationsHom_operation (f : ρ ⟶ ρ') {l : Fin ρ.src.index.card → (Λ →+ ℤ)}
    {l' : Fin ρ'.src.index.card → (Λ →+ ℤ)} (hl : partCocharacters f l = l') :
    (translationsHom P hρ hρ' v f hl).operation = f :=
  loopsShiftHom_operation f (𝟙 R) eq_testHom_id _ _ _

omit [Subsingleton (Label ρ₀)] in
/-- The restriction keeps the algebra. -/
theorem translationsHom_map (f : ρ ⟶ ρ') {l : Fin ρ.src.index.card → (Λ →+ ℤ)}
    {l' : Fin ρ'.src.index.card → (Λ →+ ℤ)} (hl : partCocharacters f l = l') :
    (translationsHom P hρ hρ' v f hl).map =
      eqToHom ((translationsAt_algebra P hρ v l).trans (translationsAt_algebra P hρ' v l').symm) :=
  loopsShiftHom_map f eq_testHom_id _ _ _

variable {ρ'' : FactorisationOperation.{w}} [Subsingleton (Label ρ'')]
  (hρ'' : (colour ρ'').isHecke = true)

omit [Subsingleton (Label ρ₀)] in
/-- **The morphisms compose**, when lifting in two stages makes the same steps. -/
theorem translationsHom_comp (f : ρ ⟶ ρ') (g : ρ' ⟶ ρ'') {l : Fin ρ.src.index.card → (Λ →+ ℤ)}
    {l' : Fin ρ'.src.index.card → (Λ →+ ℤ)} {l'' : Fin ρ''.src.index.card → (Λ →+ ℤ)}
    (hl : partCocharacters f l = l') (hl' : partCocharacters g l' = l'')
    (hl'' : partCocharacters (f ≫ g) l = l'')
    (hi : ∀ n : ChainNode ρ'', (n.lift (f ≫ g)).inputs = ((n.lift g).lift f).inputs) :
    ChainPoint.Hom.comp (translationsHom P hρ hρ' v f hl) (translationsHom P hρ' hρ'' v g hl') =
      translationsHom P hρ hρ'' v (f ≫ g) hl'' :=
  loopsShiftHom_comp f g eq_testHom_id _ _ _ _ _ _ hi

end LanglandsTheory.Translations

end
