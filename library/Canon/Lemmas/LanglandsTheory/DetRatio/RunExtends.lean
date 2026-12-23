import Canon.Lemmas.LanglandsTheory.DetRatio.NestedRatio
import Canon.Lemmas.LanglandsTheory.DetRatio.RunReadingBijective
import Canon.Lemmas.LanglandsTheory.RunMul.RestrictAgreeing

/-!
# Ratios of a sub-run extend to the disc of the run

The quotients of the sections at a node by the kernel of the class are read in classes, and
restriction to fewer labels is a map of these readings.  So maps at a stage around more labels and
at a stage around fewer that are ratios of corresponding maps of values extend one another.

## Main definitions

* `LanglandsTheory.classReading`

## Main results

* `LanglandsTheory.extendsAt_of_forall_wedge`
* `LanglandsTheory.extendsAt_of_isSquareRatio`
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

namespace LanglandsTheory

section Abstract

variable {R A B : Type u} [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
  {N₀ N₁ P₀ P₁ : Type u} [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀]
  [AddCommGroup N₁] [Module A N₁] [Module R N₁] [IsScalarTower R A N₁] [AddCommGroup P₀]
  [Module B P₀] [Module R P₀] [IsScalarTower R B P₀] [AddCommGroup P₁] [Module B P₁] [Module R P₁]
  [IsScalarTower R B P₁] {J : Ideal A} {Γ : Submodule A (N₀ × N₁)} {JB : Ideal B}
  {ΓB : Submodule B (P₀ × P₁)} {π₀ : P₀ →ₗ[R] N₀} {π₁ : P₁ →ₗ[R] N₁}

/-- An element extends another at two stages when it has a property under which, on the quotients
by the stages, it takes products with agreeing vectors in the kernels to such products. -/
theorem extendsAt_of_forall_wedge {η : Family R JB ΓB} {ω : Family R J Γ} {s : Stage R J Γ}
    {T : Submodule B (P₀ × P₁)} {l : ℕ} (hT : IsStage R JB ΓB T l)
    {q₀ : (P₀ ⧸ T.map (LinearMap.fst B P₀ P₁)) →ₗ[R] N₀ ⧸ s.1.1.map (LinearMap.fst A N₀ N₁)}
    {q₁ : (P₁ ⧸ T.map (LinearMap.snd B P₀ P₁)) →ₗ[R] N₁ ⧸ s.1.1.map (LinearMap.snd A N₀ N₁)}
    (hq₀ : ∀ z, q₀ (Submodule.Quotient.mk z) = Submodule.Quotient.mk (π₀ z))
    (hq₁ : ∀ z, q₁ (Submodule.Quotient.mk z) = Submodule.Quotient.mk (π₁ z))
    (Q : ∀ n, (⋀[R]^n (P₀ ⧸ T.map (LinearMap.fst B P₀ P₁)) →ₗ[R]
      ⋀[R]^n (P₁ ⧸ T.map (LinearMap.snd B P₀ P₁))) → Prop) (hQ : Q l (η ⟨(T, l), hT⟩))
    (h : ∀ m, IsStage R JB ΓB T (s.1.2 + m) → ∀ φ, Q (s.1.2 + m) φ → ∀ w : Fin m → P₀ × P₁,
      (∀ i, w i ∈ ΓB) → (∀ i, q₀ (Submodule.Quotient.mk (w i).1) = 0) → ∀ x y,
        ω s (exteriorPower.map _ q₀ x) = exteriorPower.map _ q₁ y →
          φ (wedgeRight s.1.2 (fun i => Submodule.Quotient.mk (w i).1) x) =
            wedgeRight s.1.2 (fun i => Submodule.Quotient.mk (w i).2) y) :
    ExtendsAt π₀ π₁ η ω s ⟨(T, l), hT⟩ := by
  intro m hm w hw x y X Y hX hY hxy
  obtain rfl : s.1.2 + m = l := hm
  obtain rfl := Subtype.ext hX
  obtain rfl := Subtype.ext hY
  have e₀ : (s.1.1.map (LinearMap.fst A N₀ N₁)).mkQ.restrictScalars R ∘ₗ π₀ =
      q₀ ∘ₗ (T.map (LinearMap.fst B P₀ P₁)).mkQ.restrictScalars R :=
    LinearMap.ext fun z => (hq₀ z).symm
  have e₁ : (s.1.1.map (LinearMap.snd A N₀ N₁)).mkQ.restrictScalars R ∘ₗ π₁ =
      q₁ ∘ₗ (T.map (LinearMap.snd B P₀ P₁)).mkQ.restrictScalars R :=
    LinearMap.ext fun z => (hq₁ z).symm
  unfold Relates at hxy
  rw [map_map_apply, map_map_apply, e₀, e₁, ← map_map_apply, ← map_map_apply] at hxy
  have key := h m hT _ hQ w (fun i => (hw i).1)
    (fun i => (hq₀ _).trans ((Submodule.Quotient.mk_eq_zero _).2 ⟨_, (hw i).2, rfl⟩)) _ _ hxy
  unfold Relates
  rw [map_wedgeRight, map_wedgeRight]
  exact key

end Abstract

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {A : GlobalChain.{u, w} X (hopfGroup k H)}
  {B : ColourChain.{u, w} X (hopfGroup k H)} (f : CrossChain A B)
  {L : Set (FactorisationOperation.Label B.chain.operation)}
  {n m n₀ : ChainNode B.chain.operation} (hL : L.Nonempty)
  (h : ChainNode.AgreesOff n n₀ L) (h' : ChainNode.AgreesOff m n₀ L) {e : ℕ}

/-- The sections at a node modulo a submodule on which the class vanishes, read in classes. -/
def classReading
    {S : Submodule (PuncturedDiscData.functionsFunctor.obj (B.chain.discOn L) : Type u)
      (B.chain.SectionsOn L m)} (hS : ∀ z ∈ S, runClass f hL h h' e z = 0)
    (W : (testScheme B.chain.algebra).left.affineOpens) :
    (B.chain.SectionsOn L m ⧸ S) →ₛₗ[openParam B.chain.algebra W]
      ClassModule (runDiscSquare f L n₀) (runSide f hL h) (runSide f hL h') (adjointComodule k H) e
        W :=
  quotientReading S (runClassOn f hL h h' e W) fun z hz => by
    show classRes (runSide f hL h) (runSide f hL h') e (W := runBase B) (W' := W) le_top
      (runClassLinear f hL h h' e z) = 0
    rw [runClassLinear_apply, hS z hz, map_zero]

variable {S : Submodule (PuncturedDiscData.functionsFunctor.obj (B.chain.discOn L) : Type u)
  (B.chain.SectionsOn L m)}

/-- Modulo the kernel of the class the sections are read in classes. -/
theorem isClassReading_classReading (hS : ∀ z, runClass f hL h h' e z = 0 ↔ z ∈ S) :
    IsClassReading (classReading f hL h h' fun z hz => (hS z).2 hz) where
  bijective := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun t ht => ?_, fun y => ?_⟩
    · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ t
      exact (Submodule.Quotient.mk_eq_zero _).2
        ((hS z).1 ((classRes_self (W := runBase B) le_top _).symm.trans ht))
    · obtain ⟨z, hz⟩ := surjective_runClass f (hL := hL) h h' e y
      exact ⟨Submodule.Quotient.mk z, (classRes_self (W := runBase B) le_top _).trans hz⟩
  classRes_apply {W W'} hW t := by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ t
    exact classRes_classRes (W := runBase B) (W' := W) (W'' := W') le_top hW
      (runClassLinear f hL h h' e z)

/-- Over the whole base a class is that of the section on the disc. -/
theorem classReading_top (hS : ∀ z ∈ S, runClass f hL h h' e z = 0)
    (z : B.chain.SectionsOn L m) :
    classReading f hL h h' hS (runBase B) (Submodule.Quotient.mk z) =
      classMk (runDiscSquare f L n₀) (runSide f hL h) (runSide f hL h') (adjointComodule k H) e
        (runBase B) (runBaseSection f hL h' z) := by
  show classRes (runSide f hL h) (runSide f hL h') e (W := runBase B) (W' := runBase B) le_top
    (runClassLinear f hL h h' e z) = _
  rw [classRes_self]
  rfl

variable {L' : Set (FactorisationOperation.Label B.chain.operation)}
  {n' m' n₀' : ChainNode B.chain.operation} (hL' : L'.Nonempty)
  (g : ChainNode.AgreesOff n' n₀' L') (g' : ChainNode.AgreesOff m' n₀' L') {e' : ℕ}
  {S' : Submodule (PuncturedDiscData.functionsFunctor.obj (B.chain.discOn L') : Type u)
    (B.chain.SectionsOn L' m')}
  {hsq : DiscSquare.Hom (testHom (𝟙 B.chain.algebra)) (runDiscSquare f L n₀)
    (runDiscSquare f L' n₀')}

/-- **Restriction to fewer labels is a map of readings.** -/
theorem isReadingMap_classReading (hsub : L' ⊆ L) (hm : m.around L ≤ m'.around L')
    (σ : DiscSquare.Side.Hom hsq (runSide f hL h') (runSide f hL' g'))
    (hσ : ∀ z, discSections σ (runBaseSection f hL h' z) =
      runBaseSection f hL' g' (B.chain.sectionsRestrict hsub hm z))
    (hS : ∀ z, runClass f hL h h' e z = 0 ↔ z ∈ S)
    (hS' : ∀ z ∈ S', runClass f hL' g g' e' z = 0)
    {π : (B.chain.SectionsOn L m ⧸ S) →ₗ[B.chain.algebra] B.chain.SectionsOn L' m' ⧸ S'}
    (hπ : ∀ z, π (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (B.chain.sectionsRestrict hsub hm z)) :
    IsReadingMap σ (classReading f hL h h' fun z hz => (hS z).2 hz)
      (classReading f hL' g g' hS') π := by
  intro t x hx
  obtain ⟨z, rfl⟩ : ∃ z, runBaseSection f hL h' z = x := surjective_runGlobal f (hL := hL) h' x
  have ht : t = Submodule.Quotient.mk z :=
    (isClassReading_classReading f hL h h' hS).bijective.1
      (hx.trans (classReading_top f hL h h' (fun z hz => (hS z).2 hz) z).symm)
  rw [hσ, ht, hπ]
  exact classReading_top f hL' g g' hS' _

variable {p m₁ : ChainNode B.chain.operation} (k₁ : ChainNode.AgreesOff p n₀ L)
  (k₁' : ChainNode.AgreesOff m₁ n₀' L') {Lb : StackLine (bunStack X (hopfGroup k H))}
  {U₀ U₁ : X.left.affineOpens}

/-- Two sections that agree off the labels are read in partners. -/
theorem exists_partners_classReading (hmp : ChainNode.AgreesOff m p L)
    {S₁ : Submodule (PuncturedDiscData.functionsFunctor.obj (B.chain.discOn L) : Type u)
      (B.chain.SectionsOn L p)} (hS : ∀ z ∈ S, runClass f hL h h' e z = 0)
    (hS₁ : ∀ z ∈ S₁, runClass f hL h k₁ e z = 0)
    {w : B.chain.SectionsOn L m × B.chain.SectionsOn L p} (hw : w ∈ B.chain.agreeing hmp) :
    ∃ u v, (u, v) ∈ partners (runSide f hL h').d (runSide f hL k₁).d (adjointComodule k H)
        (discBase (runDiscSquare f L n₀) (runBase B)).1 ∧
      classReading f hL h h' hS (runBase B) (Submodule.Quotient.mk w.1) =
        classMk (runDiscSquare f L n₀) (runSide f hL h) (runSide f hL h') (adjointComodule k H) e
          (runBase B) u ∧
      classReading f hL h k₁ hS₁ (runBase B) (Submodule.Quotient.mk w.2) =
        classMk (runDiscSquare f L n₀) (runSide f hL h) (runSide f hL k₁) (adjointComodule k H) e
          (runBase B) v :=
  ⟨runBaseSection f hL h' w.1, runBaseSection f hL k₁ w.2,
    (runGlobal_mem_partners_iff f (hL := hL) h' k₁ hmp w.1 w.2).2 hw,
    classReading_top f hL h h' hS _, classReading_top f hL h k₁ hS₁ _⟩

variable (hcov : U₀.1 ⊔ U₁.1 = ⊤) (ev : DetEval Lb U₀ U₁)

/-- **Ratios of corresponding maps of values extend one another.** -/
theorem extendsAt_of_isSquareRatio (hsub : L' ⊆ L) {hmp : ChainNode.AgreesOff m p L}
    {hmp' : ChainNode.AgreesOff m' m₁ L'} (hb : m.around L ≤ m'.around L')
    (ha : p.around L ≤ m₁.around L')
    (hres : RunMul.IsStageRestriction (B.chain.sectionsRestrict hsub hb)
      (B.chain.sectionsRestrict hsub ha) (B.chain.graphsSumIdeal L') (B.chain.agreeing hmp')
      (B.chain.graphsSumIdeal L) (B.chain.agreeing hmp))
    (σ₀ : DiscSquare.Side.Hom hsq (runSide f hL h') (runSide f hL' g'))
    (σ₁ : DiscSquare.Side.Hom hsq (runSide f hL k₁) (runSide f hL' k₁'))
    (hback : ReflectsPartners σ₀ σ₁)
    (hσ₀ : ∀ z, discSections σ₀ (runBaseSection f hL h' z) =
      runBaseSection f hL' g' (B.chain.sectionsRestrict hsub hb z))
    (hσ₁ : ∀ z, discSections σ₁ (runBaseSection f hL k₁ z) =
      runBaseSection f hL' k₁' (B.chain.sectionsRestrict hsub ha z))
    {a : Lb.module (sideObj (runSide f hL h')) →ₗ[B.chain.algebra]
      Lb.module (sideObj (runSide f hL k₁))}
    {a' : Lb.module (sideObj (runSide f hL' g')) →ₗ[B.chain.algebra]
      Lb.module (sideObj (runSide f hL' k₁'))}
    (hcar : Lb.Carries (sideMap σ₀) (sideMap σ₁) a a')
    {η : Family B.chain.algebra (B.chain.graphsSumIdeal L) (B.chain.agreeing hmp)}
    {ω : Family B.chain.algebra (B.chain.graphsSumIdeal L') (B.chain.agreeing hmp')}
    {K : Submodule (PuncturedDiscData.functionsFunctor.obj (B.chain.discOn L') : Type u)
      (B.chain.SectionsOn L' m' × B.chain.SectionsOn L' m₁)}
    {r : ℕ} (hK : IsStage B.chain.algebra (B.chain.graphsSumIdeal L') (B.chain.agreeing hmp') K r)
    {T : Submodule (PuncturedDiscData.functionsFunctor.obj (B.chain.discOn L) : Type u)
      (B.chain.SectionsOn L m × B.chain.SectionsOn L p)}
    {l : ℕ} (hT : IsStage B.chain.algebra (B.chain.graphsSumIdeal L) (B.chain.agreeing hmp) T l)
    (hTs : ∀ z ∈ T, (B.chain.sectionsRestrict hsub hb z.1, B.chain.sectionsRestrict hsub ha z.2)
      ∈ K)
    (hT₀ : ∀ z, runClass f hL h h' e z = 0 ↔ z ∈ T.map (LinearMap.fst _ _ _))
    (hT₁ : ∀ z, runClass f hL h k₁ e z = 0 ↔ z ∈ T.map (LinearMap.snd _ _ _))
    (hs₀ : ∀ z, runClass f hL' g g' e' z = 0 ↔ z ∈ K.map (LinearMap.fst _ _ _))
    (hs₁ : ∀ z, runClass f hL' g k₁' e' z = 0 ↔ z ∈ K.map (LinearMap.snd _ _ _))
    {M₁ M₂ M₁' M₂' : ℕ}
    {hF : (runSide f hL h).IsLattice (runSide f hL h') (adjointComodule k H) e M₁}
    {hG : (runSide f hL h).IsLattice (runSide f hL k₁) (adjointComodule k H) e M₂}
    {hF' : (runSide f hL' g).IsLattice (runSide f hL' g') (adjointComodule k H) e' M₁'}
    {hG' : (runSide f hL' g).IsLattice (runSide f hL' k₁') (adjointComodule k H) e' M₂'}
    (hη : IsSquareRatio hcov ev hF hG (classReading f hL h h' fun z hz => (hT₀ z).2 hz)
      (classReading f hL h k₁ fun z hz => (hT₁ z).2 hz) l a (η ⟨(T, l), hT⟩))
    (hω : IsSquareRatio hcov ev hF' hG' (classReading f hL' g g' fun z hz => (hs₀ z).2 hz)
      (classReading f hL' g k₁' fun z hz => (hs₁ z).2 hz) r a' (ω ⟨(K, r), hK⟩)) :
    ExtendsAt (B.chain.sectionsRestrict hsub hb) (B.chain.sectionsRestrict hsub ha) η ω ⟨(K, r), hK⟩
      ⟨(T, l), hT⟩ := by
  have := hT.2.1.1
  have := hT.2.1.2.1
  have := hT.2.2.1.1
  have := hT.2.2.1.2.1
  have := hK.2.1.1
  have := hK.2.1.2.1
  have := hK.2.2.1.1
  have := hK.2.2.1.2.1
  refine (RunMul.exists_quotientMap_of_surjective_comp (T.map (LinearMap.fst _ _ _))
    (K.map (LinearMap.fst _ _ _)) (hres.surjective_fst ⟨(K, r), hK⟩)
    fun _ ⟨z, hz, hzu⟩ =>
      ⟨_, hTs z hz, congrArg (B.chain.sectionsRestrict hsub hb) hzu⟩).elim fun q₀ hq₀ => ?_
  refine (RunMul.exists_quotientMap_of_surjective_comp (T.map (LinearMap.snd _ _ _))
    (K.map (LinearMap.snd _ _ _)) (hres.surjective_snd ⟨(K, r), hK⟩)
    fun _ ⟨z, hz, hzu⟩ =>
      ⟨_, hTs z hz, congrArg (B.chain.sectionsRestrict hsub ha) hzu⟩).elim fun q₁ hq₁ => ?_
  refine extendsAt_of_forall_wedge (η := η) (ω := ω) (s := ⟨(K, r), hK⟩) (T := T)
    (π₀ := B.chain.sectionsRestrict hsub hb) (π₁ := B.chain.sectionsRestrict hsub ha) hT
    (q₀ := q₀) (q₁ := q₁) hq₀.2 hq₁.2
    (fun d φ => IsSquareRatio hcov ev hF hG (classReading f hL h h' fun z hz => (hT₀ z).2 hz)
      (classReading f hL h k₁ fun z hz => (hT₁ z).2 hz) d a φ) hη ?_
  intro j hj φ hφ w hw hw₀ x y hxy
  exact IsSquareRatio.wedgeRight_eq hcov ev hback
    (isClassReading_classReading f hL h h' hT₀) (isClassReading_classReading f hL h k₁ hT₁)
    (isClassReading_classReading f hL' g g' hs₀) (isClassReading_classReading f hL' g k₁' hs₁)
    hj.2.1.2.2 hj.2.2.1.2.2 hK.2.1.2.2 hK.2.2.1.2.2 hq₀.1 hq₁.1
    (isReadingMap_classReading f hL h h' hL' g g' hsub hb σ₀ hσ₀ hT₀ _ hq₀.2)
    (isReadingMap_classReading f hL h k₁ hL' g k₁' hsub ha σ₁ hσ₁ hT₁ _ hq₁.2)
    hcar hφ hω (fun i => (Submodule.Quotient.mk (w i).1, Submodule.Quotient.mk (w i).2)) hw₀
    (fun i => exists_partners_classReading f hL h h' k₁ hmp _ _ (hw i)) x y hxy

end LanglandsTheory

end
