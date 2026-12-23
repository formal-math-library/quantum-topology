import Canon.Lemmas.CategoryTheory.PositivitySpanSquares
import Canon.Lemmas.FurtherNotions.ReflectionComparison
import Canon.Lemmas.FurtherNotions.TheorySpaces.SpaceInvariance
import Canon.Lemmas.StableHomotopy.LoopSuspensionAdjunction
import Canon.Lemmas.StableHomotopy.SpanTheories
import Mathlib.CategoryTheory.Localization.Equivalence

/-!
# Smashing spans with `S^{σ-1}` is an equivalence

The spans `B ← C → Ω^σ P` of (8.1) and the spans `B ← C → P` with the trivial action on `P` have
equivalent homotopy categories: smashing with `S^{σ-1}` has the inverse
`(B ← C → P) ↦ (B^γ ← C^γ → Ω^σ (P ∧ S¹))`.  The span of a target `X` goes to the constant span on
`X`, so the classes of maps of spans into the span of a target are classes of maps into a constant
span.

## Main results

* `FurtherNotions.TheorySpaces.hoDeltaSpan`: smashing with `S^{σ-1}` on the homotopy categories, an
  equivalence.
* `FurtherNotions.TheorySpaces.deltaClassesEquiv`: the classes from `S` to the span of a target `X` are
  the classes from `S ∧ S^{σ-1}` to the constant span on `X`.
-/

open CategoryTheory GSpectrum

noncomputable section

namespace FurtherNotions.TheorySpaces

open SymmetryType.Stabilization (gammaTwistToSignLoop borelWeakEquivalences_gammaTwistToSignLoop
  targetSpan)
open ReflectionComparison

/-- The map `P^γ → Ω^σ (P ∧ S¹)` for the trivial action on `P`. -/
def gammaEval (P : SequentialSpectrum.{0}) :
    gammaTwistFunctor.obj ((GSpectrum.trivial ℤˣ).obj P) ⟶ signLoopFunctor.obj P.suspension :=
  gammaTwistToSignLoop P

/-- The map `P^γ → Ω^σ (P ∧ S¹)` is natural in `P`. -/
theorem gammaEval_naturality {P P' : SequentialSpectrum.{0}} (f : P ⟶ P') :
    gammaEval P ≫ signLoopFunctor.map (SequentialSpectrum.suspensionMap f) =
      gammaTwistFunctor.map ((GSpectrum.trivial ℤˣ).map f) ≫ gammaEval P' :=
  rfl

/-- The inverse of smashing with `S^{σ-1}`: a span `B ← C → P` goes to
`B^γ ← C^γ → Ω^σ (P ∧ S¹)`. -/
def gammaSpan : PositivitySpan (GSpectrum.trivial ℤˣ) ⥤
    PositivitySpan GSpectrum.signLoopFunctor where
  obj D :=
    { bulk := gammaTwistFunctor.obj D.bulk
      boundary := gammaTwistFunctor.obj D.boundary
      positive := D.positive.suspension
      incl := gammaTwistFunctor.map D.incl
      proj := gammaTwistFunctor.map D.proj ≫ gammaEval D.positive }
  map f :=
    { bulk := gammaTwistFunctor.map f.bulk
      boundary := gammaTwistFunctor.map f.boundary
      positive := SequentialSpectrum.suspensionMap f.positive
      incl_comm := by
        rw [← Functor.map_comp, f.incl_comm, Functor.map_comp]
      proj_comm := by
        rw [Category.assoc, gammaEval_naturality, ← Category.assoc, ← Functor.map_comp,
          f.proj_comm, Functor.map_comp, Category.assoc] }
  map_id D := PositivitySpan.Hom.ext (gammaTwistFunctor.map_id _) (gammaTwistFunctor.map_id _)
    (SequentialSpectrum.suspensionFunctor.map_id _)
  map_comp f g := PositivitySpan.Hom.ext (gammaTwistFunctor.map_comp _ _)
    (gammaTwistFunctor.map_comp _ _) (SequentialSpectrum.suspensionFunctor.map_comp _ _)

/-- Smashing with `S^{σ-1}` preserves weak equivalences of spans. -/
theorem deltaSpan_map_mem {S S' : PositivitySpan signLoopFunctor} (f : S ⟶ S')
    (hf : spanWeakEquivalences _ f) : spanWeakEquivalences _ (deltaSpan.map f) :=
  ⟨borelWeakEquivalences_deltaTwist_map _ hf.1, borelWeakEquivalences_deltaTwist_map _ hf.2.1,
    (SequentialSpectrum.weakEquivalences_loopMap_iff _).2 hf.2.2⟩

/-- The inverse preserves weak equivalences of spans. -/
theorem gammaSpan_map_mem {D D' : PositivitySpan (GSpectrum.trivial ℤˣ)} (f : D ⟶ D')
    (hf : spanWeakEquivalences _ f) : spanWeakEquivalences _ (gammaSpan.map f) :=
  ⟨borelWeakEquivalences_gammaTwist_map _ hf.1, borelWeakEquivalences_gammaTwist_map _ hf.2.1,
    SequentialSpectrum.weakEquivalences_suspensionMap _ hf.2.2⟩

/-- Smashing with `S^{σ-1}` on the homotopy categories of spans. -/
def hoDeltaSpan : (spanWeakEquivalences signLoopFunctor).Localization ⥤
    (spanWeakEquivalences (GSpectrum.trivial ℤˣ)).Localization :=
  Localization.Construction.lift (deltaSpan ⋙ (spanWeakEquivalences _).Q)
    fun _ _ f hf => (spanWeakEquivalences _).Q_inverts _ (deltaSpan_map_mem f hf)

/-- The inverse on the homotopy categories of spans. -/
def hoGammaSpan : (spanWeakEquivalences (GSpectrum.trivial ℤˣ)).Localization ⥤
    (spanWeakEquivalences signLoopFunctor).Localization :=
  Localization.Construction.lift (gammaSpan ⋙ (spanWeakEquivalences _).Q)
    fun _ _ f hf => (spanWeakEquivalences _).Q_inverts _ (gammaSpan_map_mem f hf)

/-- A natural isomorphism of functors to a localization from a natural zigzag `A → M ← B` of weak
equivalences. -/
def isoOfSpanZigzag {C C' : Type*} [Category C] [Category C'] (W : MorphismProperty C')
    {A B : C ⥤ C'} {M : C → C'} (a : ∀ X, A.obj X ⟶ M X) (b : ∀ X, B.obj X ⟶ M X)
    (ha : ∀ X, W (a X)) (hb : ∀ X, W (b X))
    (h : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), ∃ g : M X ⟶ M Y, A.map f ≫ a Y = a X ≫ g ∧
      B.map f ≫ b Y = b X ≫ g) :
    A ⋙ W.Q ≅ B ⋙ W.Q :=
  let i X := Localization.Construction.wIso (a X) (ha X)
  let j X := Localization.Construction.wIso (b X) (hb X)
  NatIso.ofComponents (fun X => i X ≪≫ (j X).symm) fun {X Y} f => by
    obtain ⟨g, h₁, h₂⟩ := h f
    have k₁ : W.Q.map (A.map f) ≫ (i Y).hom = (i X).hom ≫ W.Q.map g :=
      (W.Q.map_comp _ _).symm.trans ((congrArg W.Q.map h₁).trans (W.Q.map_comp _ _))
    have k₂ : W.Q.map (B.map f) ≫ (j Y).hom = (j X).hom ≫ W.Q.map g :=
      (W.Q.map_comp _ _).symm.trans ((congrArg W.Q.map h₂).trans (W.Q.map_comp _ _))
    change W.Q.map (A.map f) ≫ (i Y).hom ≫ (j Y).inv = ((i X).hom ≫ (j X).inv) ≫ W.Q.map (B.map f)
    rw [← Category.assoc, k₁, Category.assoc, Category.assoc, cancel_epi, Iso.eq_inv_comp,
      ← Category.assoc, ← k₂, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Loops in the suspension of a spectrum with the trivial action have the trivial action. -/
def trivialSuspensionLoop (P : SequentialSpectrum.{0}) :
    ((GSpectrum.trivial ℤˣ).obj P).suspension.loop ⟶
      (GSpectrum.trivial ℤˣ).obj P.suspension.loop :=
  have h : ∀ n g z, ((GSpectrum.trivial ℤˣ).obj P).suspension.act n g z = z := fun _ _ =>
    Quot.ind fun _ => rfl
  ⟨𝟙 _, fun n g _ => Path.ext (funext fun _ => h n g _)⟩

/-- The span `Ω (B ∧ S¹) ← Ω (C ∧ S¹) → Ω (P ∧ S¹)` of a span `B ← C → P`. -/
def loopSuspensionSpan (D : PositivitySpan (GSpectrum.trivial ℤˣ)) :
    PositivitySpan (GSpectrum.trivial ℤˣ) where
  bulk := D.bulk.suspension.loop
  boundary := D.boundary.suspension.loop
  positive := D.positive.suspension.loop
  incl := loopMap (suspensionMap D.incl)
  proj := loopMap (suspensionMap D.proj) ≫ trivialSuspensionLoop D.positive

/-- The map of spans that it induces. -/
def loopSuspensionSpanMap {D D' : PositivitySpan (GSpectrum.trivial ℤˣ)} (f : D ⟶ D') :
    loopSuspensionSpan D ⟶ loopSuspensionSpan D' where
  bulk := loopMap (suspensionMap f.bulk)
  boundary := loopMap (suspensionMap f.boundary)
  positive := SequentialSpectrum.loopMap (SequentialSpectrum.suspensionMap f.positive)
  incl_comm := by
    have h : ∀ n z, SequentialSpectrum.Hom.app (SequentialSpectrum.suspensionMap f.bulk.hom) n
        (SequentialSpectrum.Hom.app (SequentialSpectrum.suspensionMap D.incl.hom) n z) =
        SequentialSpectrum.Hom.app (SequentialSpectrum.suspensionMap D'.incl.hom) n
        (SequentialSpectrum.Hom.app (SequentialSpectrum.suspensionMap f.boundary.hom) n z) :=
      fun n => Quot.ind fun p => congrArg (Quot.mk _) (Prod.ext
        (congrArg (fun k : D.boundary ⟶ D'.bulk => SequentialSpectrum.Hom.app k.hom n p.1)
          f.incl_comm) rfl)
    exact GSpectrum.hom_ext (SequentialSpectrum.hom_ext fun n _ => Path.ext (funext fun _ => h n _))
  proj_comm := by
    have h : ∀ n z, SequentialSpectrum.Hom.app (SequentialSpectrum.suspensionMap f.positive) n
        (SequentialSpectrum.Hom.app (SequentialSpectrum.suspensionMap D.proj.hom) n z) =
        SequentialSpectrum.Hom.app (SequentialSpectrum.suspensionMap D'.proj.hom) n
        (SequentialSpectrum.Hom.app (SequentialSpectrum.suspensionMap f.boundary.hom) n z) :=
      fun n => Quot.ind fun p => congrArg (Quot.mk _) (Prod.ext
        (congrArg (fun k : D.boundary ⟶ (GSpectrum.trivial ℤˣ).obj D'.positive =>
          SequentialSpectrum.Hom.app k.hom n p.1) f.proj_comm) rfl)
    exact GSpectrum.hom_ext (SequentialSpectrum.hom_ext fun n _ => Path.ext (funext fun _ => h n _))

/-- The unit `D → Ω (D ∧ S¹)` of spans. -/
def spanLoopUnit (D : PositivitySpan (GSpectrum.trivial ℤˣ)) : D ⟶ loopSuspensionSpan D where
  bulk := loopUnit D.bulk
  boundary := loopUnit D.boundary
  positive := D.positive.loopUnit
  incl_comm := rfl
  proj_comm := rfl

/-- The evaluation `(D^γ)^δ → Ω (D ∧ S¹)` of spans. -/
def spanSignEval (D : PositivitySpan (GSpectrum.trivial ℤˣ)) :
    deltaSpan.obj (gammaSpan.obj D) ⟶ loopSuspensionSpan D where
  bulk := loopMap (signSphereEval D.bulk.suspension)
  boundary := loopMap (signSphereEval D.boundary.suspension)
  positive := 𝟙 _
  incl_comm := hom_ext (SequentialSpectrum.hom_ext fun n _ =>
    Path.ext (funext fun _ => signSphereEval_suspension_naturality D.incl n _))
  proj_comm := by
    have h : ∀ n z, SequentialSpectrum.Hom.app
        (signSphereEval ((GSpectrum.trivial ℤˣ).obj D.positive.suspension)).hom n
        (SequentialSpectrum.Hom.app (smashSignMap (gammaSpan.obj D).proj).hom n z) =
      SequentialSpectrum.Hom.app (suspensionMap D.proj).hom n
        (SequentialSpectrum.Hom.app (signSphereEval D.boundary.suspension).hom n z) :=
      fun n => Quot.ind fun _ => rfl
    exact hom_ext (SequentialSpectrum.hom_ext fun n _ => Path.ext (funext fun _ => h n _))

/-- The equivalence `D ≅ (D^γ)^δ`, natural in the span `D`. -/
def toDeltaGammaSpan : 𝟭 (PositivitySpan (GSpectrum.trivial ℤˣ)) ⋙ (spanWeakEquivalences _).Q ≅
    (gammaSpan ⋙ deltaSpan) ⋙ (spanWeakEquivalences _).Q :=
  isoOfSpanZigzag _ spanLoopUnit spanSignEval
    (fun D => ⟨D.bulk.toSequentialSpectrum.weakEquivalences_loopUnit,
      D.boundary.toSequentialSpectrum.weakEquivalences_loopUnit,
      D.positive.weakEquivalences_loopUnit⟩)
    (fun _ => ⟨(SequentialSpectrum.weakEquivalences_loopMap_iff _).2
        (SequentialSpectrum.weakEquivalences_loopCounit _),
      (SequentialSpectrum.weakEquivalences_loopMap_iff _).2
        (SequentialSpectrum.weakEquivalences_loopCounit _),
      SequentialSpectrum.weakEquivalences.id_mem _⟩)
    fun _ _ f => ⟨loopSuspensionSpanMap f, PositivitySpan.Hom.ext rfl rfl rfl,
      PositivitySpan.Hom.ext
        (hom_ext (SequentialSpectrum.hom_ext fun n _ => Path.ext (funext fun _ =>
          signSphereEval_suspension_naturality f.bulk n _)))
        (hom_ext (SequentialSpectrum.hom_ext fun n _ => Path.ext (funext fun _ =>
          signSphereEval_suspension_naturality f.boundary n _))) rfl⟩

/-- The span `Ω^σ (B ∧ S^σ) ← Ω^σ (C ∧ S^σ) → Ω^σ P` of a span `B ← C → Ω^σ P`. -/
def signLoopSmashSpan (S : PositivitySpan signLoopFunctor) : PositivitySpan signLoopFunctor where
  bulk := S.bulk.smashSign.signLoop
  boundary := S.boundary.smashSign.signLoop
  positive := S.positive
  incl := signLoopMap (smashSignMap S.incl)
  proj := signLoopMap (smashSignMap S.proj ≫ signSphereEval ((GSpectrum.trivial ℤˣ).obj S.positive))

/-- The map of spans that it induces. -/
def signLoopSmashSpanMap {S S' : PositivitySpan signLoopFunctor} (f : S ⟶ S') :
    signLoopSmashSpan S ⟶ signLoopSmashSpan S' where
  bulk := signLoopMap (smashSignMap f.bulk)
  boundary := signLoopMap (smashSignMap f.boundary)
  positive := f.positive
  incl_comm := by
    have h : ∀ n z, SequentialSpectrum.Hom.app (smashSignMap f.bulk).hom n
        (SequentialSpectrum.Hom.app (smashSignMap S.incl).hom n z) =
        SequentialSpectrum.Hom.app (smashSignMap S'.incl).hom n
        (SequentialSpectrum.Hom.app (smashSignMap f.boundary).hom n z) :=
      fun n => Quot.ind fun p => congrArg (Quot.mk _) (Prod.ext
        (congrArg (fun k : S.boundary ⟶ S'.bulk => SequentialSpectrum.Hom.app k.hom n p.1)
          f.incl_comm) rfl)
    exact GSpectrum.hom_ext (SequentialSpectrum.hom_ext fun n _ => Path.ext (funext fun _ => h n _))
  proj_comm := by
    have h : ∀ n z, SequentialSpectrum.Hom.app f.positive n
        (SequentialSpectrum.Hom.app (signSphereEval ((GSpectrum.trivial ℤˣ).obj S.positive)).hom n
          (SequentialSpectrum.Hom.app (smashSignMap S.proj).hom n z)) =
        SequentialSpectrum.Hom.app (signSphereEval ((GSpectrum.trivial ℤˣ).obj S'.positive)).hom n
          (SequentialSpectrum.Hom.app (smashSignMap S'.proj).hom n
            (SequentialSpectrum.Hom.app (smashSignMap f.boundary).hom n z)) :=
      fun n => Quot.ind fun p => congrArg (fun k : S.boundary ⟶ signLoopFunctor.obj S'.positive =>
        (show Path _ _ from SequentialSpectrum.Hom.app k.hom n p.1) p.2) f.proj_comm
    exact GSpectrum.hom_ext (SequentialSpectrum.hom_ext fun n _ => Path.ext (funext fun _ => h n _))

/-- The unit `S → Ω^σ (S ∧ S^σ)` of spans. -/
def spanSignUnit (S : PositivitySpan signLoopFunctor) : S ⟶ signLoopSmashSpan S where
  bulk := signUnit S.bulk
  boundary := signUnit S.boundary
  positive := 𝟙 _
  incl_comm := rfl
  proj_comm := rfl

/-- The evaluation `(S^δ)^γ → Ω^σ (S ∧ S^σ)` of spans. -/
def spanCircleEval (S : PositivitySpan signLoopFunctor) :
    gammaSpan.obj (deltaSpan.obj S) ⟶ signLoopSmashSpan S where
  bulk := signLoopMap (circleEval S.bulk.smashSign)
  boundary := signLoopMap (circleEval S.boundary.smashSign)
  positive := S.positive.loopCounit
  incl_comm := hom_ext (SequentialSpectrum.hom_ext fun n _ =>
    Path.ext (funext fun _ => circleEval_smashSign_naturality S.incl n _))
  proj_comm := by
    have h : ∀ n z, SequentialSpectrum.Hom.app S.positive.loopCounit n
        (SequentialSpectrum.Hom.app (suspensionMap (deltaSpan.obj S).proj).hom n z) =
      SequentialSpectrum.Hom.app (signSphereEval ((GSpectrum.trivial ℤˣ).obj S.positive)).hom n
        (SequentialSpectrum.Hom.app (smashSignMap S.proj).hom n
          (SequentialSpectrum.Hom.app (circleEval S.boundary.smashSign).hom n z)) :=
      fun n => Quot.ind fun _ => rfl
    exact hom_ext (SequentialSpectrum.hom_ext fun n _ => Path.ext (funext fun _ => h n _))

/-- The equivalence `S ≅ (S^δ)^γ`, natural in the span `S`. -/
def toGammaDeltaSpan : 𝟭 (PositivitySpan signLoopFunctor) ⋙ (spanWeakEquivalences _).Q ≅
    (deltaSpan ⋙ gammaSpan) ⋙ (spanWeakEquivalences _).Q :=
  isoOfSpanZigzag _ spanSignUnit spanCircleEval
    (fun S => ⟨S.bulk.toSequentialSpectrum.weakEquivalences_loopUnit,
      S.boundary.toSequentialSpectrum.weakEquivalences_loopUnit,
      SequentialSpectrum.weakEquivalences.id_mem _⟩)
    (fun S => ⟨(SequentialSpectrum.weakEquivalences_loopMap_iff _).2
        (SequentialSpectrum.weakEquivalences_loopCounit _),
      (SequentialSpectrum.weakEquivalences_loopMap_iff _).2
        (SequentialSpectrum.weakEquivalences_loopCounit _),
      S.positive.weakEquivalences_loopCounit⟩)
    fun _ _ f => ⟨signLoopSmashSpanMap f, PositivitySpan.Hom.ext rfl rfl rfl,
      PositivitySpan.Hom.ext
        (hom_ext (SequentialSpectrum.hom_ext fun n _ => Path.ext (funext fun _ =>
          circleEval_smashSign_naturality f.bulk n _)))
        (hom_ext (SequentialSpectrum.hom_ext fun n _ => Path.ext (funext fun _ =>
          circleEval_smashSign_naturality f.boundary n _)))
        (SequentialSpectrum.loopCounit_naturality f.positive)⟩

/-- **Smashing spans with `S^{σ-1}` is an equivalence of homotopy categories.** -/
instance : hoDeltaSpan.IsEquivalence :=
  letI : Localization.Lifting (spanWeakEquivalences signLoopFunctor).Q
    (spanWeakEquivalences signLoopFunctor) (deltaSpan ⋙ (spanWeakEquivalences _).Q) hoDeltaSpan :=
    ⟨Iso.refl _⟩
  letI : Localization.Lifting (spanWeakEquivalences (GSpectrum.trivial ℤˣ)).Q
    (spanWeakEquivalences _) (gammaSpan ⋙ (spanWeakEquivalences _).Q) hoGammaSpan :=
    ⟨Iso.refl _⟩
  Localization.isEquivalence (spanWeakEquivalences signLoopFunctor).Q
    (spanWeakEquivalences signLoopFunctor) (spanWeakEquivalences (GSpectrum.trivial ℤˣ)).Q
    (spanWeakEquivalences _) (deltaSpan ⋙ (spanWeakEquivalences _).Q) hoDeltaSpan
    (gammaSpan ⋙ (spanWeakEquivalences _).Q) hoGammaSpan toGammaDeltaSpan.symm toDeltaGammaSpan.symm

/-- The evaluation `(Ω^σ P)^δ → Ω P` is a weak equivalence. -/
theorem borelWeakEquivalences_deltaEval (P : SequentialSpectrum.{0}) :
    borelWeakEquivalences ℤˣ (deltaEval P) :=
  (SequentialSpectrum.weakEquivalences_loopMap_iff _).2
    (SequentialSpectrum.weakEquivalences_loopCounit _)

/-- The map from the span of a target `X`, smashed with `S^{σ-1}`, to the constant span on
`Ω (X ∧ S¹)`. -/
def targetEval (X : SequentialSpectrum.{0}) :
    deltaSpan.obj (targetSpan X) ⟶ PositivitySpan.constant (GSpectrum.trivial ℤˣ) X.suspension.loop
    where
  bulk := (deltaSpan.obj (targetSpan X)).proj
  boundary := (deltaSpan.obj (targetSpan X)).proj
  positive := 𝟙 _
  incl_comm := (congrArg (· ≫ _) (deltaTwistFunctor.map_id _)).trans
    ((Category.id_comp _).trans (Category.comp_id _).symm)
  proj_comm := congrArg (_ ≫ ·) ((GSpectrum.trivial ℤˣ).map_id _)

/-- It is a weak equivalence. -/
theorem targetEval_mem (X : SequentialSpectrum.{0}) : spanWeakEquivalences _ (targetEval X) :=
  have h : borelWeakEquivalences ℤˣ (deltaSpan.obj (targetSpan X)).proj :=
    MorphismProperty.comp_mem _ _ _
      (borelWeakEquivalences_deltaTwist_map _ (borelWeakEquivalences_gammaTwistToSignLoop X))
      (borelWeakEquivalences_deltaEval _)
  ⟨h, h, SequentialSpectrum.weakEquivalences.id_mem _⟩

/-- In the homotopy category of spans the span of a target `X`, smashed with `S^{σ-1}`, is the
constant span on `X`. -/
def deltaTargetIso (X : SequentialSpectrum.{0}) :
    (spanWeakEquivalences _).Q.obj (deltaSpan.obj (targetSpan X)) ≅
      (spanWeakEquivalences _).Q.obj (PositivitySpan.constant (GSpectrum.trivial ℤˣ) X) :=
  Localization.Construction.wIso (targetEval X) (targetEval_mem X) ≪≫
    (Localization.Construction.wIso
      ((PositivitySpan.constantFunctor (GSpectrum.trivial ℤˣ)).map X.loopUnit)
      ⟨X.weakEquivalences_loopUnit, X.weakEquivalences_loopUnit, X.weakEquivalences_loopUnit⟩).symm

/-- **The classes of maps of spans into the span of a target `X` are classes of maps into the
constant span on `X`**, after smashing with `S^{σ-1}`. -/
def deltaClassesEquiv (S : PositivitySpan signLoopFunctor) (X : SequentialSpectrum.{0}) :
    PositivitySpan.Classes (borelWeakEquivalences ℤˣ) SequentialSpectrum.weakEquivalences S
        (targetSpan X) ≃
      PositivitySpan.Classes (borelWeakEquivalences ℤˣ) SequentialSpectrum.weakEquivalences
        (deltaSpan.obj S) (PositivitySpan.constant (GSpectrum.trivial ℤˣ) X) :=
  (Functor.FullyFaithful.ofFullyFaithful hoDeltaSpan).homEquiv.trans
    ((Iso.refl _).homCongr (deltaTargetIso X))

theorem deltaClassesEquiv_apply {S : PositivitySpan signLoopFunctor} {X : SequentialSpectrum.{0}}
    (x : PositivitySpan.Classes (borelWeakEquivalences ℤˣ) SequentialSpectrum.weakEquivalences S
      (targetSpan X)) : deltaClassesEquiv S X x = hoDeltaSpan.map x ≫ (deltaTargetIso X).hom :=
  Category.id_comp (hoDeltaSpan.map x ≫ (deltaTargetIso X).hom)

/-- The identification of classes is compatible with the restriction along maps of spans. -/
theorem deltaClassesEquiv_restrict {S S' : PositivitySpan signLoopFunctor} (r : S' ⟶ S)
    {X : SequentialSpectrum.{0}} (x : PositivitySpan.Classes (borelWeakEquivalences ℤˣ)
      SequentialSpectrum.weakEquivalences S (targetSpan X)) :
    deltaClassesEquiv S' X (PositivitySpan.restrict r x) =
      PositivitySpan.restrict (deltaSpan.map r) (deltaClassesEquiv S X x) := by
  rw [deltaClassesEquiv_apply, deltaClassesEquiv_apply]
  exact (congrArg (· ≫ _) (hoDeltaSpan.map_comp _ x)).trans (Category.assoc _ _ _)

theorem deltaTargetIso_hom_comp (X : SequentialSpectrum.{0}) :
    (deltaTargetIso X).hom ≫ (spanWeakEquivalences _).Q.map
        ((PositivitySpan.constantFunctor (GSpectrum.trivial ℤˣ)).map X.loopUnit) =
      (spanWeakEquivalences _).Q.map (targetEval X) :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _))

/-- The identification of classes, read through a functor on the homotopy category of spans. -/
theorem map_deltaClassesEquiv_comp {C : Type*} [Category C]
    (P : (spanWeakEquivalences (GSpectrum.trivial ℤˣ)).Localization ⥤ C)
    {S : PositivitySpan signLoopFunctor} {X : SequentialSpectrum.{0}}
    (x : PositivitySpan.Classes (borelWeakEquivalences ℤˣ) SequentialSpectrum.weakEquivalences S
      (targetSpan X)) :
    P.map (deltaClassesEquiv S X x) ≫ P.map ((spanWeakEquivalences _).Q.map
        ((PositivitySpan.constantFunctor (GSpectrum.trivial ℤˣ)).map X.loopUnit)) =
      P.map (hoDeltaSpan.map x) ≫ P.map ((spanWeakEquivalences _).Q.map (targetEval X)) := by
  refine (P.map_comp _ _).symm.trans (Eq.trans (congrArg P.map ?_) (P.map_comp _ _))
  rw [deltaClassesEquiv_apply]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (deltaTargetIso_hom_comp X))

/-- The positive part of a class after smashing with `S^{σ-1}` is its loop class. -/
theorem toPositive_deltaClassesEquiv {S : PositivitySpan signLoopFunctor}
    {X : SequentialSpectrum.{0}} (x : PositivitySpan.Classes (borelWeakEquivalences ℤˣ)
      SequentialSpectrum.weakEquivalences S (targetSpan X)) :
    PositivitySpan.toPositive (deltaClassesEquiv S X x) ≫
        SequentialSpectrum.toHomotopyCategory.map X.loopUnit =
      SequentialSpectrum.hoLoop.map (PositivitySpan.toPositive x) := by
  let P : (spanWeakEquivalences (GSpectrum.trivial ℤˣ)).Localization ⥤ _ :=
    PositivitySpan.positiveLift
  have h := Functor.congr_hom (Localization.Construction.uniq (hoDeltaSpan ⋙ P)
    (PositivitySpan.positiveLift ⋙ SequentialSpectrum.hoLoop) rfl) x
  refine (congrArg (P.map (deltaClassesEquiv S X x) ≫ ·) (PositivitySpan.toPositive_map
    ((PositivitySpan.constantFunctor (GSpectrum.trivial ℤˣ)).map X.loopUnit)).symm).trans
      ((map_deltaClassesEquiv_comp P x).trans ((congrArg (_ ≫ ·)
        ((PositivitySpan.toPositive_map (targetEval X)).trans
          (CategoryTheory.Functor.map_id _ _))).trans ((Category.comp_id _).trans ?_)))
  exact h.trans ((Category.id_comp _).trans (Category.comp_id _))

/-- The canonical class `X → (X^γ)^δ` is inverse to the evaluation. -/
theorem barStarClass_targetEval (X : SequentialSpectrum.{0}) :
    barStarClass X ≫ (toBorelHomotopyCategory ℤˣ).map (targetEval X).bulk =
      (toBorelHomotopyCategory ℤˣ).map ((GSpectrum.trivial ℤˣ).map X.loopUnit) := by
  have h : (targetEval X).bulk =
      loopMap (signSphereEval ((GSpectrum.trivial ℤˣ).obj X).suspension) ≫
        trivialSuspensionLoop X := by
    have h : ∀ n z, SequentialSpectrum.Hom.app
        (signSphereEval ((GSpectrum.trivial ℤˣ).obj X.suspension)).hom n
        (SequentialSpectrum.Hom.app (smashSignMap (targetSpan X).proj).hom n z) =
      SequentialSpectrum.Hom.app
        (signSphereEval ((GSpectrum.trivial ℤˣ).obj X).suspension).hom n z :=
      fun n => Quot.ind fun _ => rfl
    exact hom_ext (SequentialSpectrum.hom_ext fun n _ => Path.ext (funext fun _ => h n _))
  refine (congrArg (fun k => barStarClass X ≫ (toBorelHomotopyCategory ℤˣ).map k) h).trans ?_
  refine (congrArg (barStarClass X ≫ ·) (Functor.map_comp _ _ _)).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _)).trans ?_)
  exact (Functor.map_comp _ _ _).symm

/-- The bulk part of a class after smashing with `S^{σ-1}` is its twist. -/
theorem toBulk_deltaClassesEquiv {S : PositivitySpan signLoopFunctor}
    {X : SequentialSpectrum.{0}} (x : PositivitySpan.Classes (borelWeakEquivalences ℤˣ)
      SequentialSpectrum.weakEquivalences S (targetSpan X)) :
    PositivitySpan.toBulk (deltaClassesEquiv S X x) ≫ barStarClass X =
      hoDelta.map (PositivitySpan.toBulk x) := by
  let P : (spanWeakEquivalences (GSpectrum.trivial ℤˣ)).Localization ⥤ _ :=
    PositivitySpan.bulkLift
  have h := Functor.congr_hom (Localization.Construction.uniq (hoDeltaSpan ⋙ P)
    (PositivitySpan.bulkLift ⋙ hoDelta) rfl) x
  have hi : IsIso ((toBorelHomotopyCategory ℤˣ).map (targetEval X).bulk) :=
    (borelWeakEquivalences ℤˣ).Q_inverts _ (targetEval_mem X).1
  refine (cancel_mono ((toBorelHomotopyCategory ℤˣ).map (targetEval X).bulk)).1 ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (barStarClass_targetEval X)).trans ?_)
  refine (congrArg (P.map (deltaClassesEquiv S X x) ≫ ·) (PositivitySpan.toBulk_map
    ((PositivitySpan.constantFunctor (GSpectrum.trivial ℤˣ)).map X.loopUnit)).symm).trans
      ((map_deltaClassesEquiv_comp P x).trans (congrArg₂ (· ≫ ·) ?_
        (PositivitySpan.toBulk_map (targetEval X))))
  exact h.trans ((Category.id_comp _).trans (Category.comp_id _))

end FurtherNotions.TheorySpaces
