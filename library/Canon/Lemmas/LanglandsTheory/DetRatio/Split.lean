import Canon.Lemmas.LanglandsTheory.DetRatio.RatioMatching
import Canon.Lemmas.LanglandsTheory.DetRatio.RunRatio
import Canon.Lemmas.LanglandsTheory.RunMul.CompositeFamilies

/-!
# Ratios along a split run compose

On the disc square of the union of an earlier and a later run, with the node before the union as
reference and lattice side, the ratios of maps of values between the three nodes compose, and they
extend the ratios on the squares of the two runs.  So elements of relative determinants that are
ratios of corresponding maps of values have that of the composite map as composite.

## Main results

* `LanglandsTheory.isExtensionOf_of_extendsAt`
* `LanglandsTheory.isRunComposite_of_isRunRatio`
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra LanglandsStatement LanglandsStatement.RankedDet LanglandsSpectral
open Module exteriorPower

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
-- The check for unused section variables walks the shared proof terms as trees: minutes per lemma.
set_option linter.unusedSectionVars false

namespace LanglandsTheory

section Extends

variable {R A B : Type u} [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
  {N₀ N₁ P₀ P₁ : Type u} [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀]
  [AddCommGroup N₁] [Module A N₁] [Module R N₁] [IsScalarTower R A N₁] [AddCommGroup P₀]
  [Module B P₀] [Module R P₀] [IsScalarTower R B P₀] [AddCommGroup P₁] [Module B P₁] [Module R P₁]
  [IsScalarTower R B P₁] {J : Ideal A} {Γ : Submodule A (N₀ × N₁)} {JB : Ideal B}
  {ΓB : Submodule B (P₀ × P₁)} {π₀ : P₀ →ₗ[R] N₀} {π₁ : P₁ →ₗ[R] N₁}

/-- Extending at one pair of stages is extending. -/
theorem isExtensionOf_of_extendsAt (hres : RunMul.IsStageRestriction π₀ π₁ J Γ JB ΓB)
    {η : rankedDetLine R JB ΓB} {ω : Family R J Γ} (hω : IsCompatible ω) {s : Stage R J Γ}
    {t : Stage R JB ΓB} (ht : ∀ p ∈ t.1.1, (π₀ p.1, π₁ p.2) ∈ s.1.1)
    (h : ExtendsAt π₀ π₁ η.1 ω s t) : IsExtensionOf π₀ π₁ η.1 ω := by
  obtain ⟨η', hη', -⟩ := hres.existsUnique_isExtensionOf ⟨ω, hω⟩
  suffices h' : ExtendsAt π₀ π₁ η'.1 ω s t by
    obtain rfl : η = η' := (hres.existsUnique_extendsAt ω ht).unique h h'
    exact hη'
  obtain ⟨⟨K, l⟩, hK⟩ := t
  intro m hm w hw x y Z W hZ hW hxy
  obtain rfl : s.1.2 + m = l := hm
  obtain rfl := Subtype.ext hZ
  obtain rfl := Subtype.ext hW
  exact hη' s m K hK ht w hw x y hxy

end Extends

section Composite

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] {P₀ P₁ P₂ : Type u}
  [AddCommGroup P₀] [Module B P₀] [Module R P₀] [IsScalarTower R B P₀] [AddCommGroup P₁]
  [Module B P₁] [Module R P₁] [IsScalarTower R B P₁] [AddCommGroup P₂] [Module B P₂] [Module R P₂]
  [IsScalarTower R B P₂] {J : Ideal B} {Γ₀₁ : Submodule B (P₀ × P₁)} {Γ₁₂ : Submodule B (P₁ × P₂)}
  {Γ₀₂ : Submodule B (P₀ × P₂)}

/-- Composing at one triple of stages with the same sublattices is composing. -/
theorem isComposite_of_relates (hc : RunMul.IsComposable R J Γ₀₁ Γ₁₂ Γ₀₂) {l : ℕ}
    {T₀₁ : Submodule B (P₀ × P₁)} {T₁₂ : Submodule B (P₁ × P₂)} {T₀₂ : Submodule B (P₀ × P₂)}
    (h₀₁ : IsStage R J Γ₀₁ T₀₁ l) (h₁₂ : IsStage R J Γ₁₂ T₁₂ l) (h₀₂ : IsStage R J Γ₀₂ T₀₂ l)
    (ea : T₀₁.map (LinearMap.fst B P₀ P₁) = T₀₂.map (LinearMap.fst B P₀ P₂))
    (eb : T₀₁.map (LinearMap.snd B P₀ P₁) = T₁₂.map (LinearMap.fst B P₁ P₂))
    (ec : T₁₂.map (LinearMap.snd B P₁ P₂) = T₀₂.map (LinearMap.snd B P₀ P₂))
    {η₁ : rankedDetLine R J Γ₀₁} {η₂ : rankedDetLine R J Γ₁₂} {η₃ : Family R J Γ₀₂}
    (hη₃ : IsCompatible η₃) (h : ∀ (x : ⋀[R]^l P₀) (y : ⋀[R]^l P₁) (z : ⋀[R]^l P₂),
      η₁.1 ⟨(T₀₁, l), h₀₁⟩
          (exteriorPower.map l ((T₀₁.map (LinearMap.fst B P₀ P₁)).mkQ.restrictScalars R) x) =
        exteriorPower.map l ((T₀₁.map (LinearMap.snd B P₀ P₁)).mkQ.restrictScalars R) y →
      η₂.1 ⟨(T₁₂, l), h₁₂⟩
          (exteriorPower.map l ((T₁₂.map (LinearMap.fst B P₁ P₂)).mkQ.restrictScalars R) y) =
        exteriorPower.map l ((T₁₂.map (LinearMap.snd B P₁ P₂)).mkQ.restrictScalars R) z →
      η₃ ⟨(T₀₂, l), h₀₂⟩
          (exteriorPower.map l ((T₀₂.map (LinearMap.fst B P₀ P₂)).mkQ.restrictScalars R) x) =
        exteriorPower.map l ((T₀₂.map (LinearMap.snd B P₀ P₂)).mkQ.restrictScalars R) z) :
    IsComposite η₁.1 η₂.1 η₃ := by
  cases subsingleton_or_nontrivial R
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact (Module.subsingleton R _).elim _ _
  exact (hc.isComposite_iff_relates h₀₁ h₁₂ h₀₂ ea eb ec η₁ η₂ ⟨η₃, hη₃⟩).2 h

end Composite

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {A : GlobalChain.{u, w} X (hopfGroup k H)}
  {B : ColourChain.{u, w} X (hopfGroup k H)} (f : CrossChain A B)
  {L : Set (FactorisationOperation.Label B.chain.operation)}
  {n n₀ m p : ChainNode B.chain.operation} (hL : L.Nonempty)
  (h : ChainNode.AgreesOff n n₀ L)
  {Lb : StackLine (bunStack X (hopfGroup k H))} {U₀ U₁ : X.left.affineOpens}
  (hcov : U₀.1 ⊔ U₁.1 = ⊤) (ev : DetEval Lb U₀ U₁)
  [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)

include hH

/-- On one side the class vanishes on the multiples by the power of the ideal alone. -/
theorem runClass_self_eq_zero_iff (e : ℕ) (z : B.chain.SectionsOn L n) :
    runClass f hL h h e z = 0 ↔ z ∈ B.chain.graphsSumIdeal L ^ e • (⊤ : Submodule
      (PuncturedDiscData.functionsFunctor.obj (B.chain.discOn L) : Type u)
      (B.chain.SectionsOn L n)) := by
  refine (runClass_eq_zero f (hL := hL) h h (agreesOff_refl n L) e z).trans ⟨?_, fun hz => ?_⟩
  · rintro ⟨w, hw, rfl⟩
    have hd : ((w.1 - w.2, 0) : B.chain.SectionsOn L n × B.chain.SectionsOn L n) ∈
        B.chain.agreeing (agreesOff_refl n L) := by
      have e₁ := Submodule.sub_mem _ hw.1
        (show (w.2, w.2) ∈ B.chain.agreeing (agreesOff_refl n L) from rfl)
      rwa [show w - (w.2, w.2) = (w.1 - w.2, 0) from Prod.ext rfl (sub_self _)] at e₁
    have he : w.1 = w.2 := sub_eq_zero.1 (congrArg Prod.fst
      ((eq_zero_of_mem_agreeing hH B.chain (agreesOff_refl n L)).2 _ hd rfl))
    show w.2 ∈ _
    rw [← he]
    exact hw.2
  · exact ⟨(z, z), ⟨rfl, hz⟩, rfl⟩

variable (h₀ : ChainNode.AgreesOff m n₀ L) (h₁ : ChainNode.AgreesOff p n₀ L)

/-- **At a stage the ratio of a map of values is the value of one element.** -/
private theorem exists_relativeDet_squareRatio {hmp : ChainNode.AgreesOff m p L} {e l : ℕ}
    {T : Submodule (PuncturedDiscData.functionsFunctor.obj (B.chain.discOn L) : Type u)
      (B.chain.SectionsOn L m × B.chain.SectionsOn L p)}
    (hT : IsStage B.chain.algebra (B.chain.graphsSumIdeal L) (B.chain.agreeing hmp) T l)
    (hT₀ : ∀ z, runClass f hL h h₀ e z = 0 ↔ z ∈ T.map (LinearMap.fst _ _ _))
    (hT₁ : ∀ z, runClass f hL h h₁ e z = 0 ↔ z ∈ T.map (LinearMap.snd _ _ _))
    {M₀ M₁ : ℕ} (hF : (runSide f hL h).IsLattice (runSide f hL h₀) (adjointComodule k H) e M₀)
    (hG : (runSide f hL h).IsLattice (runSide f hL h₁) (adjointComodule k H) e M₁)
    (a : Lb.module (sideObj (runSide f hL h₀)) →ₗ[B.chain.algebra]
      Lb.module (sideObj (runSide f hL h₁))) :
    ∃ η : rankedDetLine B.chain.algebra (B.chain.graphsSumIdeal L) (B.chain.agreeing hmp),
      IsSquareRatio hcov ev hF hG (classReading f hL h h₀ fun z hz => (hT₀ z).2 hz)
        (classReading f hL h h₁ fun z hz => (hT₁ z).2 hz) l a (η.1 ⟨(T, l), hT⟩) := by
  have := hT.2.1.1
  have := hT.2.1.2.1
  have := hT.2.2.1.1
  have := hT.2.2.1.2.1
  have hΓ := eq_zero_of_mem_agreeing hH B.chain hmp
  refine (existsUnique_squareRatio (hF := hF) (hG := hG) hcov ev
    (isClassReading_classReading f hL h h₀ hT₀) (isClassReading_classReading f hL h h₁ hT₁)
    hT.2.1.2.2 hT.2.2.1.2.2 a).exists.elim fun φ hφ => ?_
  refine ((bijective_atStage hΓ.1 hΓ.2 (exists_stage_le_agreeing hH B.chain hmp)
    ⟨(T, l), hT⟩).2 φ).elim fun η hη => ⟨η, ?_⟩
  exact (show η.1 ⟨(T, l), hT⟩ = φ from hη) ▸ hφ

omit h
omit hL

variable {D₁ D₂ D₃ : RootSet B.chain.operation} (hD : RootSet.IsSplit D₁ D₂ D₃)
  {e r r₁ e' r₂ : ℕ}
  (hT₀₁ : IsStage B.chain.algebra (B.chain.graphsSumIdeal D₃.labels)
    (B.chain.agreeing hD.agreesOff_before_middle)
    (powerStage (B.chain.graphsSumIdeal D₃.labels)
      (B.chain.agreeing hD.agreesOff_before_middle) e) r)
  {T : Submodule (PuncturedDiscData.functionsFunctor.obj (B.chain.discOn D₃.labels) : Type u)
    (B.chain.SectionsOn D₃.labels hD.middle × B.chain.SectionsOn D₃.labels D₃.after)}

set_option maxHeartbeats 400000 in -- classes and stages of two discs
/-- **The ratio on the square of the union extends that of the earlier run.** -/
private theorem isExtensionOf_left
    (hf : (powerStage (B.chain.graphsSumIdeal D₃.labels)
        (B.chain.agreeing hD.agreesOff_before_middle) e).map (LinearMap.fst _ _ _) =
      B.chain.graphsSumIdeal D₃.labels ^ e • ⊤)
    (hs : IsStage B.chain.algebra (B.chain.graphsSumIdeal D₁.labels)
      (B.chain.agreeing D₁.agreesOff_before_after)
      (powerStage (B.chain.graphsSumIdeal D₁.labels)
        (B.chain.agreeing D₁.agreesOff_before_after) e) r₁)
    (hfs : (powerStage (B.chain.graphsSumIdeal D₁.labels)
        (B.chain.agreeing D₁.agreesOff_before_after) e).map (LinearMap.fst _ _ _) =
      B.chain.graphsSumIdeal D₁.labels ^ e • ⊤)
    {hsq : DiscSquare.Hom (testHom (𝟙 B.chain.algebra))
      (runDiscSquare f D₃.labels D₃.before) (runDiscSquare f D₁.labels D₁.before)}
    (σ₀ : DiscSquare.Side.Hom hsq
      (runSide f D₃.labels_nonempty (agreesOff_refl D₃.before D₃.labels))
      (runSide f D₁.labels_nonempty (agreesOff_refl D₁.before D₁.labels)))
    (σ₁ : DiscSquare.Side.Hom hsq
      (runSide f D₃.labels_nonempty (agreesOff_symm hD.agreesOff_before_middle))
      (runSide f D₁.labels_nonempty (agreesOff_symm D₁.agreesOff_before_after)))
    (hback : ReflectsPartners σ₀ σ₁)
    (hσ₀ : ∀ z, discSections σ₀
        (runBaseSection f D₃.labels_nonempty (agreesOff_refl D₃.before D₃.labels) z) =
      runBaseSection f D₁.labels_nonempty (agreesOff_refl D₁.before D₁.labels)
        (B.chain.sectionsRestrict (n := D₃.before) (n' := D₁.before) hD.labels_left
          hD.before_le_left z))
    (hσ₁ : ∀ z, discSections σ₁
        (runBaseSection f D₃.labels_nonempty (agreesOff_symm hD.agreesOff_before_middle) z) =
      runBaseSection f D₁.labels_nonempty (agreesOff_symm D₁.agreesOff_before_after)
        (B.chain.sectionsRestrict (n := hD.middle) (n' := D₁.after) hD.labels_left
          hD.middle_le_left z))
    {a : Lb.module (sideObj (runSide f (n₀ := D₃.before) D₃.labels_nonempty
          (agreesOff_refl D₃.before D₃.labels))) →ₗ[B.chain.algebra]
      Lb.module (sideObj (runSide f D₃.labels_nonempty
        (agreesOff_symm hD.agreesOff_before_middle)))}
    {a' : Lb.module (sideObj (runSide f (n₀ := D₁.before) D₁.labels_nonempty
          (agreesOff_refl D₁.before D₁.labels))) →ₗ[B.chain.algebra]
      Lb.module (sideObj (runSide f D₁.labels_nonempty
        (agreesOff_symm D₁.agreesOff_before_after)))}
    (hcar : Lb.Carries (sideMap σ₀) (sideMap σ₁) a a') {M₁ M₁' : ℕ}
    (hl : (runSide f (n₀ := D₃.before) D₃.labels_nonempty
        (agreesOff_refl D₃.before D₃.labels)).IsLattice
      (runSide f D₃.labels_nonempty (agreesOff_symm hD.agreesOff_before_middle))
      (adjointComodule k H) e M₁)
    (hl' : (runSide f (n₀ := D₁.before) D₁.labels_nonempty
        (agreesOff_refl D₁.before D₁.labels)).IsLattice
      (runSide f D₁.labels_nonempty (agreesOff_symm D₁.agreesOff_before_after))
      (adjointComodule k H) e M₁')
    {η : rankedDetLine B.chain.algebra (B.chain.graphsSumIdeal D₃.labels)
      (B.chain.agreeing hD.agreesOff_before_middle)}
    {ω : B.chain.RunDet D₁}
    (hη : IsSquareRatio hcov ev
      (isLattice_self (runSide f D₃.labels_nonempty (agreesOff_refl D₃.before D₃.labels))
        (adjointComodule k H) e) hl
      (runReadingFst f D₃.labels_nonempty (agreesOff_refl D₃.before D₃.labels)
        hD.agreesOff_before_middle e)
      (runReading f D₃.labels_nonempty (agreesOff_refl D₃.before D₃.labels)
        (agreesOff_symm hD.agreesOff_before_middle) hD.agreesOff_before_middle e) r a
      (η.1 ⟨(_, r), hT₀₁⟩))
    (hω : IsSquareRatio hcov ev
      (isLattice_self (runSide f D₁.labels_nonempty (agreesOff_refl D₁.before D₁.labels))
        (adjointComodule k H) e) hl'
      (runReadingFst f D₁.labels_nonempty (agreesOff_refl D₁.before D₁.labels)
        D₁.agreesOff_before_after e)
      (runReading f D₁.labels_nonempty (agreesOff_refl D₁.before D₁.labels)
        (agreesOff_symm D₁.agreesOff_before_after) D₁.agreesOff_before_after e) r₁ a'
      (ChainPoint.RunDet.family ω ⟨(_, r₁), hs⟩)) :
    IsExtensionOf
      (B.chain.sectionsRestrict (n := D₃.before) (n' := D₁.before) hD.labels_left hD.before_le_left)
      (B.chain.sectionsRestrict (n := hD.middle) (n' := D₁.after) hD.labels_left hD.middle_le_left)
      η.1 (ChainPoint.RunDet.family ω) := by
  have hdiff : ∀ a, ¬ (a ∈ D₃.before.inputs ↔ a ∈ hD.middle.inputs) →
      ∀ j, FactorisationOperation.Reaches B.chain.operation a j → j ∈ D₁.labels := fun a ha j hj =>
    ⟨a, by_contra fun h' => ha ⟨Or.inl, fun h'' => h''.resolve_right h'⟩, hj⟩
  have hres := RunMul.isStageRestriction_sectionsRestrict hH B.chain hD.labels_left
    hD.agreesOff_before_middle D₁.agreesOff_before_after hD.before_le_left hD.middle_le_left hdiff
  have hTs : ∀ z ∈ powerStage (B.chain.graphsSumIdeal D₃.labels)
      (B.chain.agreeing hD.agreesOff_before_middle) e,
      (B.chain.sectionsRestrict (n := D₃.before) (n' := D₁.before) hD.labels_left hD.before_le_left
          z.1,
        B.chain.sectionsRestrict (n := hD.middle) (n' := D₁.after) hD.labels_left hD.middle_le_left
          z.2) ∈ powerStage (B.chain.graphsSumIdeal D₁.labels)
        (B.chain.agreeing D₁.agreesOff_before_after) e := fun z hz =>
    ⟨hres.restrict_mem z hz.1, RunMul.sectionsRestrict_mem_smul_top B.chain hD.labels_left _ e hz.2⟩
  refine isExtensionOf_of_extendsAt hres (isCompatible_family hH B.chain ω) (s := ⟨(_, r₁), hs⟩) (t := ⟨(_, r), hT₀₁⟩) hTs ?_
  exact extendsAt_of_isSquareRatio (η := η.1) (ω := ChainPoint.RunDet.family ω)
    (hK := hs) (T := powerStage (B.chain.graphsSumIdeal D₃.labels)
      (B.chain.agreeing hD.agreesOff_before_middle) e) (a := a) (a' := a') (e := e) (e' := e)
    (hmp := hD.agreesOff_before_middle) (hmp' := D₁.agreesOff_before_after)
    f D₃.labels_nonempty (agreesOff_refl D₃.before D₃.labels)
    (agreesOff_refl D₃.before D₃.labels) D₁.labels_nonempty
    (agreesOff_refl D₁.before D₁.labels) (agreesOff_refl D₁.before D₁.labels)
    (agreesOff_symm hD.agreesOff_before_middle) (agreesOff_symm D₁.agreesOff_before_after)
    hcov ev hD.labels_left hD.before_le_left hD.middle_le_left hres σ₀ σ₁ hback hσ₀ hσ₁ hcar
    hT₀₁ hTs
    (fun z => (runClass_self_eq_zero_iff f D₃.labels_nonempty _ hH e z).trans
      (iff_of_eq (congrArg (z ∈ ·) hf.symm)))
    (fun z => runClass_eq_zero f (hL := D₃.labels_nonempty) _ _ hD.agreesOff_before_middle e z)
    (fun z => (runClass_self_eq_zero_iff f D₁.labels_nonempty _ hH e z).trans
      (iff_of_eq (congrArg (z ∈ ·) hfs.symm)))
    (fun z => runClass_eq_zero f (hL := D₁.labels_nonempty) _ _ D₁.agreesOff_before_after e z)
    hη hω

set_option maxHeartbeats 400000 in -- classes and stages of two discs
/-- **The ratio on the square of the union extends that of the later run.** -/
private theorem isExtensionOf_right
    (hT₁₂ : IsStage B.chain.algebra (B.chain.graphsSumIdeal D₃.labels)
      (B.chain.agreeing hD.agreesOff_middle_after) T r)
    (hT₀ : ∀ z, runClass f D₃.labels_nonempty (agreesOff_refl D₃.before D₃.labels)
        (agreesOff_symm hD.agreesOff_before_middle) e z = 0 ↔ z ∈ T.map (LinearMap.fst _ _ _))
    (hT₁ : ∀ z, runClass f D₃.labels_nonempty (agreesOff_refl D₃.before D₃.labels)
        (agreesOff_symm D₃.agreesOff_before_after) e z = 0 ↔ z ∈ T.map (LinearMap.snd _ _ _))
    (hTe : ∀ z ∈ T, z.1 ∈ B.chain.graphsSumIdeal D₃.labels ^ e' •
      (⊤ : Submodule (PuncturedDiscData.functionsFunctor.obj (B.chain.discOn D₃.labels) : Type u)
        (B.chain.SectionsOn D₃.labels hD.middle)))
    (hs : IsStage B.chain.algebra (B.chain.graphsSumIdeal D₂.labels)
      (B.chain.agreeing D₂.agreesOff_before_after)
      (powerStage (B.chain.graphsSumIdeal D₂.labels)
        (B.chain.agreeing D₂.agreesOff_before_after) e') r₂)
    (hfs : (powerStage (B.chain.graphsSumIdeal D₂.labels)
        (B.chain.agreeing D₂.agreesOff_before_after) e').map (LinearMap.fst _ _ _) =
      B.chain.graphsSumIdeal D₂.labels ^ e' • ⊤)
    {hsq : DiscSquare.Hom (testHom (𝟙 B.chain.algebra))
      (runDiscSquare f D₃.labels D₃.before) (runDiscSquare f D₂.labels D₂.before)}
    (τ₀ : DiscSquare.Side.Hom hsq
      (runSide f D₃.labels_nonempty (agreesOff_symm hD.agreesOff_before_middle))
      (runSide f D₂.labels_nonempty (agreesOff_refl D₂.before D₂.labels)))
    (τ₁ : DiscSquare.Side.Hom hsq
      (runSide f D₃.labels_nonempty (agreesOff_symm D₃.agreesOff_before_after))
      (runSide f D₂.labels_nonempty (agreesOff_symm D₂.agreesOff_before_after)))
    (hback : ReflectsPartners τ₀ τ₁)
    (hτ₀ : ∀ z, discSections τ₀
        (runBaseSection f D₃.labels_nonempty (agreesOff_symm hD.agreesOff_before_middle) z) =
      runBaseSection f D₂.labels_nonempty (agreesOff_refl D₂.before D₂.labels)
        (B.chain.sectionsRestrict (n := hD.middle) (n' := D₂.before) hD.labels_right
          hD.middle_le_right z))
    (hτ₁ : ∀ z, discSections τ₁
        (runBaseSection f D₃.labels_nonempty (agreesOff_symm D₃.agreesOff_before_after) z) =
      runBaseSection f D₂.labels_nonempty (agreesOff_symm D₂.agreesOff_before_after)
        (B.chain.sectionsRestrict (n := D₃.after) (n' := D₂.after) hD.labels_right
          hD.after_le_right z))
    {b : Lb.module (sideObj (runSide f D₃.labels_nonempty
          (agreesOff_symm hD.agreesOff_before_middle))) →ₗ[B.chain.algebra]
      Lb.module (sideObj (runSide f D₃.labels_nonempty
        (agreesOff_symm D₃.agreesOff_before_after)))}
    {b' : Lb.module (sideObj (runSide f (n₀ := D₂.before) D₂.labels_nonempty
          (agreesOff_refl D₂.before D₂.labels))) →ₗ[B.chain.algebra]
      Lb.module (sideObj (runSide f D₂.labels_nonempty
        (agreesOff_symm D₂.agreesOff_before_after)))}
    (hcar : Lb.Carries (sideMap τ₀) (sideMap τ₁) b b') {M₁ M₂ M₂' : ℕ}
    (hlF : (runSide f D₃.labels_nonempty (agreesOff_refl D₃.before D₃.labels)).IsLattice
      (runSide f D₃.labels_nonempty (agreesOff_symm hD.agreesOff_before_middle))
      (adjointComodule k H) e M₁)
    (hlG : (runSide f D₃.labels_nonempty (agreesOff_refl D₃.before D₃.labels)).IsLattice
      (runSide f D₃.labels_nonempty (agreesOff_symm D₃.agreesOff_before_after))
      (adjointComodule k H) e M₂)
    (hl' : (runSide f (n₀ := D₂.before) D₂.labels_nonempty
        (agreesOff_refl D₂.before D₂.labels)).IsLattice
      (runSide f D₂.labels_nonempty (agreesOff_symm D₂.agreesOff_before_after))
      (adjointComodule k H) e' M₂')
    {η : rankedDetLine B.chain.algebra (B.chain.graphsSumIdeal D₃.labels)
      (B.chain.agreeing hD.agreesOff_middle_after)}
    {ω : B.chain.RunDet D₂}
    (hη : IsSquareRatio hcov ev hlF hlG
      (classReading f D₃.labels_nonempty _ _ fun z hz => (hT₀ z).2 hz)
      (classReading f D₃.labels_nonempty _ _ fun z hz => (hT₁ z).2 hz) r b
      (η.1 ⟨(T, r), hT₁₂⟩))
    (hω : IsSquareRatio hcov ev
      (isLattice_self (runSide f D₂.labels_nonempty (agreesOff_refl D₂.before D₂.labels))
        (adjointComodule k H) e') hl'
      (runReadingFst f D₂.labels_nonempty (agreesOff_refl D₂.before D₂.labels)
        D₂.agreesOff_before_after e')
      (runReading f D₂.labels_nonempty (agreesOff_refl D₂.before D₂.labels)
        (agreesOff_symm D₂.agreesOff_before_after) D₂.agreesOff_before_after e') r₂ b'
      (ChainPoint.RunDet.family ω ⟨(_, r₂), hs⟩)) :
    IsExtensionOf
      (B.chain.sectionsRestrict (n := hD.middle) (n' := D₂.before) hD.labels_right
        hD.middle_le_right)
      (B.chain.sectionsRestrict (n := D₃.after) (n' := D₂.after) hD.labels_right hD.after_le_right)
      η.1 (ChainPoint.RunDet.family ω) := by
  have hdiff : ∀ a, ¬ (a ∈ hD.middle.inputs ↔ a ∈ D₃.after.inputs) →
      ∀ j, FactorisationOperation.Reaches B.chain.operation a j → j ∈ D₂.labels := fun a ha j hj =>
    ⟨a, by_contra fun h' => ha ⟨fun h'' => h''.imp id fun h₁ => hD.subset_left h₁,
      fun h'' => h''.imp id fun h₃ => (hD.mem_or_mem h₃).resolve_right h'⟩, hj⟩
  have hres := RunMul.isStageRestriction_sectionsRestrict hH B.chain hD.labels_right
    hD.agreesOff_middle_after D₂.agreesOff_before_after hD.middle_le_right hD.after_le_right hdiff
  have hTs : ∀ z ∈ T,
      (B.chain.sectionsRestrict (n := hD.middle) (n' := D₂.before) hD.labels_right
          hD.middle_le_right z.1,
        B.chain.sectionsRestrict (n := D₃.after) (n' := D₂.after) hD.labels_right hD.after_le_right
          z.2) ∈ powerStage (B.chain.graphsSumIdeal D₂.labels)
        (B.chain.agreeing D₂.agreesOff_before_after) e' := fun z hz =>
    ⟨hres.restrict_mem z (hT₁₂.1 hz),
      RunMul.sectionsRestrict_mem_smul_top B.chain hD.labels_right _ e' (hTe z hz)⟩
  refine isExtensionOf_of_extendsAt hres (isCompatible_family hH B.chain ω) (s := ⟨(_, r₂), hs⟩) (t := ⟨(T, r), hT₁₂⟩) hTs ?_
  exact extendsAt_of_isSquareRatio (η := η.1) (ω := ChainPoint.RunDet.family ω)
    (hK := hs) (T := T) (a := b) (a' := b') (e := e) (e' := e')
    (hmp := hD.agreesOff_middle_after) (hmp' := D₂.agreesOff_before_after)
    f D₃.labels_nonempty (agreesOff_refl D₃.before D₃.labels)
    (agreesOff_symm hD.agreesOff_before_middle) D₂.labels_nonempty
    (agreesOff_refl D₂.before D₂.labels) (agreesOff_refl D₂.before D₂.labels)
    (agreesOff_symm D₃.agreesOff_before_after) (agreesOff_symm D₂.agreesOff_before_after)
    hcov ev hD.labels_right hD.middle_le_right hD.after_le_right hres τ₀ τ₁ hback hτ₀ hτ₁ hcar
    hT₁₂ hTs hT₀ hT₁
    (fun z => (runClass_self_eq_zero_iff f D₂.labels_nonempty _ hH e' z).trans
      (iff_of_eq (congrArg (z ∈ ·) hfs.symm)))
    (fun z => runClass_eq_zero f (hL := D₂.labels_nonempty) _ _ D₂.agreesOff_before_after e' z)
    hη hω

set_option maxHeartbeats 800000 in -- classes and stages of three nodes
/-- **The ratios on the square of the union compose.** -/
private theorem isComposite_middle
    (hcomp : RunMul.IsComposable B.chain.algebra (B.chain.graphsSumIdeal D₃.labels)
      (B.chain.agreeing hD.agreesOff_before_middle) (B.chain.agreeing hD.agreesOff_middle_after)
      (B.chain.agreeing D₃.agreesOff_before_after))
    (hT₀₁ : IsStage B.chain.algebra (B.chain.graphsSumIdeal D₃.labels)
      (B.chain.agreeing hD.agreesOff_before_middle)
      (powerStage (B.chain.graphsSumIdeal D₃.labels)
        (B.chain.agreeing hD.agreesOff_before_middle) e) r)
    (hT₁₂ : IsStage B.chain.algebra (B.chain.graphsSumIdeal D₃.labels)
      (B.chain.agreeing hD.agreesOff_middle_after) T r)
    (hT₀₂ : IsStage B.chain.algebra (B.chain.graphsSumIdeal D₃.labels)
      (B.chain.agreeing D₃.agreesOff_before_after)
      (powerStage (B.chain.graphsSumIdeal D₃.labels)
        (B.chain.agreeing D₃.agreesOff_before_after) e) r)
    (hf : (powerStage (B.chain.graphsSumIdeal D₃.labels)
        (B.chain.agreeing hD.agreesOff_before_middle) e).map (LinearMap.fst _ _ _) =
      B.chain.graphsSumIdeal D₃.labels ^ e • ⊤)
    (hf₂ : (powerStage (B.chain.graphsSumIdeal D₃.labels)
        (B.chain.agreeing D₃.agreesOff_before_after) e).map (LinearMap.fst _ _ _) =
      B.chain.graphsSumIdeal D₃.labels ^ e • ⊤)
    (eb : T.map (LinearMap.fst _ _ _) = (powerStage (B.chain.graphsSumIdeal D₃.labels)
        (B.chain.agreeing hD.agreesOff_before_middle) e).map (LinearMap.snd _ _ _))
    (ec : T.map (LinearMap.snd _ _ _) = (powerStage (B.chain.graphsSumIdeal D₃.labels)
        (B.chain.agreeing D₃.agreesOff_before_after) e).map (LinearMap.snd _ _ _))
    (hT₁ : ∀ z, runClass f D₃.labels_nonempty (agreesOff_refl D₃.before D₃.labels)
      (agreesOff_symm D₃.agreesOff_before_after) e z = 0 ↔ z ∈ T.map (LinearMap.snd _ _ _))
    {M₁ M₂ : ℕ}
    (hlF : (beforeSide f D₃).IsLattice
      (runSide f D₃.labels_nonempty (agreesOff_symm hD.agreesOff_before_middle))
      (adjointComodule k H) e M₁)
    (hlG : (beforeSide f D₃).IsLattice (afterSide f D₃) (adjointComodule k H) e M₂)
    {a : Lb.module (baseCutPoint f D₃.before rfl) →ₗ[B.chain.algebra]
      Lb.module (baseCutPoint f hD.middle rfl)}
    {b : Lb.module (baseCutPoint f hD.middle rfl) →ₗ[B.chain.algebra]
      Lb.module (baseCutPoint f D₃.after rfl)}
    {η₁ : rankedDetLine B.chain.algebra (B.chain.graphsSumIdeal D₃.labels)
      (B.chain.agreeing hD.agreesOff_before_middle)}
    {η₂ : rankedDetLine B.chain.algebra (B.chain.graphsSumIdeal D₃.labels)
      (B.chain.agreeing hD.agreesOff_middle_after)}
    {ω : B.chain.RunDet D₃}
    (hη₁ : IsSquareRatio hcov ev (isLattice_self (beforeSide f D₃) (adjointComodule k H) e) hlF
      (runReadingFst f D₃.labels_nonempty (agreesOff_refl D₃.before D₃.labels)
        hD.agreesOff_before_middle e)
      (runReading f D₃.labels_nonempty (agreesOff_refl D₃.before D₃.labels)
        (agreesOff_symm hD.agreesOff_before_middle) hD.agreesOff_before_middle e) r a
      (η₁.1 ⟨(_, r), hT₀₁⟩))
    (hη₂ : IsSquareRatio hcov ev hlF hlG
      (classReading f D₃.labels_nonempty (agreesOff_refl D₃.before D₃.labels)
        (agreesOff_symm hD.agreesOff_before_middle) fun z hz =>
          (runClass_eq_zero f (hL := D₃.labels_nonempty) _ _ hD.agreesOff_before_middle e z).2
            (eb ▸ hz))
      (classReading f D₃.labels_nonempty (agreesOff_refl D₃.before D₃.labels)
        (agreesOff_symm D₃.agreesOff_before_after) fun z hz => (hT₁ z).2 hz) r b
      (η₂.1 ⟨(T, r), hT₁₂⟩))
    (hω : IsSquareRatio hcov ev (isLattice_self (beforeSide f D₃) (adjointComodule k H) e) hlG
      (runReadingFst f D₃.labels_nonempty (agreesOff_refl D₃.before D₃.labels)
        D₃.agreesOff_before_after e)
      (runReading f D₃.labels_nonempty (agreesOff_refl D₃.before D₃.labels)
        (agreesOff_symm D₃.agreesOff_before_after) D₃.agreesOff_before_after e) r (b ∘ₗ a)
      (ChainPoint.RunDet.family ω ⟨(_, r), hT₀₂⟩)) :
    IsComposite η₁.1 η₂.1 (ChainPoint.RunDet.family ω) := by
  refine isComposite_of_relates hcomp hT₀₁ hT₁₂ hT₀₂ (hf.trans hf₂.symm) eb.symm ec
    (isCompatible_family hH B.chain ω) ?_
  intro x y z hxy hyz
  have := hT₀₁.2.1.1
  have := hT₀₁.2.1.2.1
  have := hT₀₁.2.2.1.1
  have := hT₀₁.2.2.1.2.1
  have := hT₁₂.2.2.1.1
  have := hT₁₂.2.2.1.2.1
  exact eq_of_isSquareRatio_comp f D₃.labels_nonempty (agreesOff_refl D₃.before D₃.labels) hcov
    ev (agreesOff_refl D₃.before D₃.labels) (agreesOff_symm hD.agreesOff_before_middle)
    (agreesOff_symm D₃.agreesOff_before_after) (hf₂.trans hf.symm) eb ec.symm
    (fun v => (runClass_self_eq_zero_iff f D₃.labels_nonempty _ hH e v).trans
      (iff_of_eq (congrArg (v ∈ ·) hf.symm)))
    (fun v => runClass_eq_zero f (hL := D₃.labels_nonempty) _ _ hD.agreesOff_before_middle e v)
    hT₁ hT₀₁.2.1.2.2 hT₀₁.2.2.1.2.2 hT₁₂.2.2.1.2.2 hη₁ hη₂ hω x y z hxy hyz

omit hcov ev in
set_option maxHeartbeats 1600000 in -- classes and stages of three discs
/-- **Ratios of corresponding maps of values along a split run compose.** -/
theorem isRunComposite_of_isRunRatio (hcov : U₀.1 ⊔ U₁.1 = ⊤) (ev : DetEval Lb U₀ U₁)
    {hsq₁ : DiscSquare.Hom (testHom (𝟙 B.chain.algebra))
      (runDiscSquare f D₃.labels D₃.before) (runDiscSquare f D₁.labels D₁.before)}
    {hsq₂ : DiscSquare.Hom (testHom (𝟙 B.chain.algebra))
      (runDiscSquare f D₃.labels D₃.before) (runDiscSquare f D₂.labels D₂.before)}
    (σ₀ : DiscSquare.Side.Hom hsq₁ (beforeSide f D₃) (beforeSide f D₁))
    (σ₁ : DiscSquare.Side.Hom hsq₁
      (runSide f D₃.labels_nonempty (agreesOff_symm hD.agreesOff_before_middle)) (afterSide f D₁))
    (hσ : ReflectsPartners σ₀ σ₁)
    (hσ₀ : ∀ z, discSections σ₀
        (runBaseSection f D₃.labels_nonempty (agreesOff_refl D₃.before D₃.labels) z) =
      runBaseSection f D₁.labels_nonempty (agreesOff_refl D₁.before D₁.labels)
        (B.chain.sectionsRestrict (n := D₃.before) (n' := D₁.before) hD.labels_left
          hD.before_le_left z))
    (hσ₁ : ∀ z, discSections σ₁
        (runBaseSection f D₃.labels_nonempty (agreesOff_symm hD.agreesOff_before_middle) z) =
      runBaseSection f D₁.labels_nonempty (agreesOff_symm D₁.agreesOff_before_after)
        (B.chain.sectionsRestrict (n := hD.middle) (n' := D₁.after) hD.labels_left
          hD.middle_le_left z))
    (τ₀ : DiscSquare.Side.Hom hsq₂
      (runSide f D₃.labels_nonempty (agreesOff_symm hD.agreesOff_before_middle)) (beforeSide f D₂))
    (τ₁ : DiscSquare.Side.Hom hsq₂ (afterSide f D₃) (afterSide f D₂))
    (hτ : ReflectsPartners τ₀ τ₁)
    (hτ₀ : ∀ z, discSections τ₀
        (runBaseSection f D₃.labels_nonempty (agreesOff_symm hD.agreesOff_before_middle) z) =
      runBaseSection f D₂.labels_nonempty (agreesOff_refl D₂.before D₂.labels)
        (B.chain.sectionsRestrict (n := hD.middle) (n' := D₂.before) hD.labels_right
          hD.middle_le_right z))
    (hτ₁ : ∀ z, discSections τ₁
        (runBaseSection f D₃.labels_nonempty (agreesOff_symm D₃.agreesOff_before_after) z) =
      runBaseSection f D₂.labels_nonempty (agreesOff_symm D₂.agreesOff_before_after)
        (B.chain.sectionsRestrict (n := D₃.after) (n' := D₂.after) hD.labels_right
          hD.after_le_right z))
    {a₀ : Lb.module (baseCutPoint f D₃.before rfl) →ₗ[B.chain.algebra]
      Lb.module (baseCutPoint f hD.middle rfl)}
    {b₀ : Lb.module (baseCutPoint f hD.middle rfl) →ₗ[B.chain.algebra]
      Lb.module (baseCutPoint f D₃.after rfl)}
    {a₁ : Lb.module (baseCutPoint f D₁.before rfl) →ₗ[B.chain.algebra]
      Lb.module (baseCutPoint f D₁.after rfl)}
    {b₂ : Lb.module (baseCutPoint f D₂.before rfl) →ₗ[B.chain.algebra]
      Lb.module (baseCutPoint f D₂.after rfl)}
    (hca : Lb.Carries (sideMap σ₀) (sideMap σ₁) a₀ a₁)
    (hcb : Lb.Carries (sideMap τ₀) (sideMap τ₁) b₀ b₂)
    {ω₁ : B.chain.RunDet D₁} {ω₂ : B.chain.RunDet D₂} {ω₃ : B.chain.RunDet D₃}
    (h₁ : IsRunRatio hcov ev f D₁ a₁ ω₁) (h₂ : IsRunRatio hcov ev f D₂ b₂ ω₂)
    (h₃ : IsRunRatio hcov ev f D₃ (b₀ ∘ₗ a₀) ω₃) :
    B.chain.IsRunComposite hD ω₁ ω₂ ω₃ := by
  obtain ⟨c₁, hc₁⟩ := h₁
  obtain ⟨c₂, hc₂⟩ := h₂
  obtain ⟨c₃, hc₃⟩ := h₃
  obtain ⟨u₁, hu₁⟩ := exists_isStage_agreeing hH B.chain D₁.agreesOff_before_after
  obtain ⟨u₂, hu₂⟩ := exists_isStage_agreeing hH B.chain D₂.agreesOff_before_after
  obtain ⟨u₃, hu₃⟩ := exists_isStage_agreeing hH B.chain D₃.agreesOff_before_after
  obtain ⟨u, hu⟩ := exists_isStage_agreeing hH B.chain hD.agreesOff_before_middle
  obtain ⟨v₁, hv₁⟩ := exists_isLattice_runSide f (hL := D₁.labels_nonempty)
    (agreesOff_refl D₁.before D₁.labels) (agreesOff_symm D₁.agreesOff_before_after) hH
    D₁.agreesOff_before_after
  obtain ⟨v₂, hv₂⟩ := exists_isLattice_runSide f (hL := D₂.labels_nonempty)
    (agreesOff_refl D₂.before D₂.labels) (agreesOff_symm D₂.agreesOff_before_after) hH
    D₂.agreesOff_before_after
  obtain ⟨v₃, hv₃⟩ := exists_isLattice_runSide f (hL := D₃.labels_nonempty)
    (agreesOff_refl D₃.before D₃.labels) (agreesOff_symm D₃.agreesOff_before_after) hH
    D₃.agreesOff_before_after
  obtain ⟨v, hv⟩ := exists_isLattice_runSide f (hL := D₃.labels_nonempty)
    (agreesOff_refl D₃.before D₃.labels) (agreesOff_symm hD.agreesOff_before_middle) hH
    hD.agreesOff_before_middle
  obtain ⟨e', he'⟩ : ∃ e', c₂ + u₂ + v₂ ≤ e' := ⟨_, le_rfl⟩
  obtain ⟨e, he⟩ : ∃ e, c₁ + c₃ + u₁ + u₃ + v₁ + v₃ + v + (e' + u) ≤ e := ⟨_, le_rfl⟩
  obtain ⟨hs₁, hfs₁⟩ := hu₁ e (by omega)
  obtain ⟨hs₂, hfs₂⟩ := hu₂ e' (by omega)
  obtain ⟨hs₃, hfs₃⟩ := hu₃ e (by omega)
  obtain ⟨hs, hfs⟩ := hu e (by omega)
  obtain ⟨-, l₁, hl₁⟩ := hv₁ e (by omega)
  obtain ⟨-, l₂, hl₂⟩ := hv₂ e' (by omega)
  obtain ⟨-, l₃, hl₃⟩ := hv₃ e (by omega)
  obtain ⟨-, l, hl⟩ := hv e (by omega)
  have hcomp := RunMul.isComposable_agreeing hH B.chain hD.agreesOff_before_middle
    hD.agreesOff_middle_after D₃.agreesOff_before_after
  refine (exists_middleStage hcomp hs hfs hs₃ hfs₃).elim fun T hT => ?_
  have hT₀ : ∀ z, runClass f D₃.labels_nonempty (agreesOff_refl D₃.before D₃.labels)
      (agreesOff_symm hD.agreesOff_before_middle) e z = 0 ↔ z ∈ T.map (LinearMap.fst _ _ _) :=
    fun z => (runClass_eq_zero f (hL := D₃.labels_nonempty) _ _ hD.agreesOff_before_middle e
      z).trans
      (iff_of_eq (congrArg (z ∈ ·) hT.2.1.symm))
  have hT₁ : ∀ z, runClass f D₃.labels_nonempty (agreesOff_refl D₃.before D₃.labels)
      (agreesOff_symm D₃.agreesOff_before_after) e z = 0 ↔ z ∈ T.map (LinearMap.snd _ _ _) :=
    fun z => (runClass_eq_zero f (hL := D₃.labels_nonempty) _ _ D₃.agreesOff_before_after e z).trans
      (iff_of_eq (congrArg (z ∈ ·) hT.2.2.symm))
  have hS₀ : ∀ z, runClass f D₃.labels_nonempty (agreesOff_refl D₃.before D₃.labels)
      (agreesOff_refl D₃.before D₃.labels) e z = 0 ↔ z ∈
        (powerStage (B.chain.graphsSumIdeal D₃.labels)
          (B.chain.agreeing hD.agreesOff_before_middle) e).map (LinearMap.fst _ _ _) :=
    fun z => (runClass_self_eq_zero_iff f D₃.labels_nonempty _ hH e z).trans
      (iff_of_eq (congrArg (z ∈ ·) hfs.symm))
  refine (exists_relativeDet_squareRatio f D₃.labels_nonempty
    (agreesOff_refl D₃.before D₃.labels) hcov ev hH (agreesOff_refl D₃.before D₃.labels)
    (agreesOff_symm hD.agreesOff_before_middle) hs hS₀
    (fun z => runClass_eq_zero f (hL := D₃.labels_nonempty) _ _ hD.agreesOff_before_middle e z)
    (isLattice_self _ _ e) hl a₀).elim fun η₁ hη₁ => ?_
  refine (exists_relativeDet_squareRatio f D₃.labels_nonempty
    (agreesOff_refl D₃.before D₃.labels) hcov ev hH (agreesOff_symm hD.agreesOff_before_middle)
    (agreesOff_symm D₃.agreesOff_before_after) hT.1 hT₀ hT₁ hl hl₃ b₀).elim fun η₂ hη₂ => ?_
  refine (RunMul.isRunComposite_iff_family hH hD).2 ⟨η₁, η₂, isExtensionOf_left f hcov ev hH hD hs hfs hs₁ hfs₁ σ₀ σ₁ hσ hσ₀ hσ₁ hca hl hl₁
    hη₁ (hc₁ e (by omega) _ _ hs₁ hl₁), isExtensionOf_right f hcov ev hH hD hT.1 hT₀ hT₁
    (fun z hz => ?_) hs₂ hfs₂ τ₀ τ₁ hτ hτ₀ hτ₁ hcb hl hl₃ hl₂ hη₂
    (hc₂ e' (by omega) _ _ hs₂ hl₂), ?_⟩
  · refine (hT.2.1.le (Submodule.mem_map_of_mem hz)).elim fun p hp => ?_
    have hp₂ : p.2 = z.1 := hp.2
    rw [← hp₂]
    exact RunMul.snd_mem_of_fst_mem hcomp.eq_zero₀₁
      ((hu u le_rfl).2.ge.trans (Submodule.map_mono inf_le_left)) hp.1.1
      (Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega : e' + u ≤ e)) hp.1.2)
  · exact isComposite_middle f hcov ev hH hD hcomp hs hT.1 hs₃ hfs hfs₃ hT.2.1 hT.2.2 hT₁ hl hl₃
      hη₁ hη₂ (hc₃ e (by omega) _ _ hs₃ hl₃)

end LanglandsTheory

end
