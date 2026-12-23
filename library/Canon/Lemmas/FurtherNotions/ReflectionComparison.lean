import Canon.AlgebraicTopology.StableHomotopy.ReflectionComparison
import Canon.AlgebraicTopology.StableHomotopy.SuperLine
import Canon.Lemmas.StableHomotopy.SignLoopAdditive

/-!
# Hermitian and positive theories on the lower dimension

The twists `X ↦ X^γ` and `X ↦ X^δ` of `ℤ/2`-spectra preserve Borel weak equivalences, and on the
homotopy category `ho Sh_{ℤ/2}` each is inverse to the other, by the natural equivalences
`X → Ω (X ∧ S¹) ← Ω (Ω^σ (X ∧ S¹) ∧ S^σ) = (X^γ)^δ` and
`X → Ω^σ (X ∧ S^σ) ← Ω^σ (Ω (X ∧ S^σ) ∧ S¹) = (X^δ)^γ`.

So for spectra `X` and `Y` and a spectrum `F = Y_H` of Hermitian lines of `Y`, as in (6.43) of
Freed–Hopkins, the equivariant classes `X^γ → Y^γ` are the classes `X → F`. Under this bijection
the twist `u ↦ u^γ` of classes `u : X → Y` is the composition with the pullback map `Y → F` of
(6.44), the inclusion of the positive definite lines.

## Main results

* `FurtherNotions.ReflectionComparison.twistEquivalence`: the twists are inverse to each other.
* `FurtherNotions.ReflectionComparison.hermitianEquiv`: `[X^γ, Y^γ]^{hℤ/2} ≃ [X, Y_H]`.
* `FurtherNotions.ReflectionComparison.hermitianEquiv_twist`,
  `FurtherNotions.ReflectionComparison.hermitianEquiv_eq_comp`: on twists it is composition with (6.44).
-/

open CategoryTheory GSpectrum

noncomputable section

namespace FurtherNotions.ReflectionComparison

/-! ### The twists are inverse equivalences -/

/-- The twist by `γ` preserves Borel weak equivalences. -/
theorem borelWeakEquivalences_gammaTwist_map {X Y : GSpectrum.{0} ℤˣ} (f : X ⟶ Y)
    (hf : borelWeakEquivalences ℤˣ f) : borelWeakEquivalences ℤˣ (gammaTwistFunctor.map f) :=
  (SequentialSpectrum.weakEquivalences_loopMap_iff _).2
    (SequentialSpectrum.weakEquivalences_suspensionMap f.hom hf)

/-- The twist by `δ` preserves Borel weak equivalences. -/
theorem borelWeakEquivalences_deltaTwist_map {X Y : GSpectrum.{0} ℤˣ} (f : X ⟶ Y)
    (hf : borelWeakEquivalences ℤˣ f) : borelWeakEquivalences ℤˣ (deltaTwistFunctor.map f) :=
  (SequentialSpectrum.weakEquivalences_loopMap_iff _).2
    (SequentialSpectrum.weakEquivalences_suspensionMap f.hom hf)

/-- The twist `X ↦ X^γ` on the homotopy category of Borel `ℤ/2`-spectra. -/
def hoGamma : BorelHomotopyCategory.{0} ℤˣ ⥤ BorelHomotopyCategory.{0} ℤˣ :=
  Localization.Construction.lift (gammaTwistFunctor ⋙ toBorelHomotopyCategory ℤˣ)
    fun _ _ f hf => MorphismProperty.Q_inverts (borelWeakEquivalences ℤˣ) _
      (borelWeakEquivalences_gammaTwist_map f hf)

/-- The twist `X ↦ X^δ` on the homotopy category of Borel `ℤ/2`-spectra. -/
def hoDelta : BorelHomotopyCategory.{0} ℤˣ ⥤ BorelHomotopyCategory.{0} ℤˣ :=
  Localization.Construction.lift (deltaTwistFunctor ⋙ toBorelHomotopyCategory ℤˣ)
    fun _ _ f hf => MorphismProperty.Q_inverts (borelWeakEquivalences ℤˣ) _
      (borelWeakEquivalences_deltaTwist_map f hf)

/-- A natural isomorphism of functors to `ho Sh_{ℤ/2}` from a natural zigzag `A → M ← B` of Borel
weak equivalences. -/
def isoOfZigzag {A B : GSpectrum.{0} ℤˣ ⥤ GSpectrum.{0} ℤˣ}
    {M : GSpectrum.{0} ℤˣ → GSpectrum.{0} ℤˣ} (a : ∀ X, A.obj X ⟶ M X) (b : ∀ X, B.obj X ⟶ M X)
    (ha : ∀ X, borelWeakEquivalences ℤˣ (a X)) (hb : ∀ X, borelWeakEquivalences ℤˣ (b X))
    (h : ∀ ⦃X Y : GSpectrum.{0} ℤˣ⦄ (f : X ⟶ Y), ∃ g : M X ⟶ M Y,
      A.map f ≫ a Y = a X ≫ g ∧ B.map f ≫ b Y = b X ≫ g) :
    A ⋙ toBorelHomotopyCategory ℤˣ ≅ B ⋙ toBorelHomotopyCategory ℤˣ :=
  let i X := Localization.isoOfHom (toBorelHomotopyCategory ℤˣ) (borelWeakEquivalences ℤˣ) _ (ha X)
  let j X := Localization.isoOfHom (toBorelHomotopyCategory ℤˣ) (borelWeakEquivalences ℤˣ) _ (hb X)
  NatIso.ofComponents (fun X => i X ≪≫ (j X).symm) fun {X Y} f => by
    let Q := toBorelHomotopyCategory.{0} ℤˣ
    obtain ⟨g, h₁, h₂⟩ := h f
    have k₁ : Q.map (A.map f) ≫ (i Y).hom = (i X).hom ≫ Q.map g :=
      (Q.map_comp _ _).symm.trans ((congrArg Q.map h₁).trans (Q.map_comp _ _))
    have k₂ : Q.map (B.map f) ≫ (j Y).hom = (j X).hom ≫ Q.map g :=
      (Q.map_comp _ _).symm.trans ((congrArg Q.map h₂).trans (Q.map_comp _ _))
    change Q.map (A.map f) ≫ (i Y).hom ≫ (j Y).inv = ((i X).hom ≫ (j X).inv) ≫ Q.map (B.map f)
    rw [← Category.assoc, k₁, Category.assoc, Category.assoc, cancel_epi, Iso.eq_inv_comp,
      ← Category.assoc, ← k₂, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The evaluation `Ω^σ (X ∧ S¹) ∧ S^σ → X ∧ S¹` is natural, point by point. -/
theorem signSphereEval_suspension_naturality {X Y : GSpectrum.{0} ℤˣ} (f : X ⟶ Y) (n : ℕ) :
    ∀ z, SequentialSpectrum.Hom.app (signSphereEval Y.suspension).hom n
        (SequentialSpectrum.Hom.app (smashSignMap (gammaTwistFunctor.map f)).hom n z) =
      SequentialSpectrum.Hom.app (suspensionMap f).hom n
        (SequentialSpectrum.Hom.app (signSphereEval X.suspension).hom n z) :=
  Quot.ind fun _ => rfl

/-- The equivalence `X ≅ (X^γ)^δ`, natural in the `ℤ/2`-spectrum `X`. -/
def toDeltaGamma : 𝟭 (GSpectrum.{0} ℤˣ) ⋙ toBorelHomotopyCategory ℤˣ ≅
    (gammaTwistFunctor ⋙ deltaTwistFunctor) ⋙ toBorelHomotopyCategory ℤˣ :=
  isoOfZigzag (M := fun X => X.suspension.loop) loopUnit
    (fun X => loopMap (signSphereEval X.suspension))
    (fun X => X.toSequentialSpectrum.weakEquivalences_loopUnit)
    (fun _ => (SequentialSpectrum.weakEquivalences_loopMap_iff _).2
      (SequentialSpectrum.weakEquivalences_loopCounit _))
    fun _ _ f => ⟨loopMap (suspensionMap f), rfl, hom_ext (SequentialSpectrum.hom_ext fun n _ =>
      Path.ext (funext fun _ => signSphereEval_suspension_naturality f n _))⟩

/-- The map `X → Ω^σ (X ∧ S^σ)`, `x ↦ (t ↦ [x, t])`. -/
def signUnit (X : GSpectrum.{0} ℤˣ) : X ⟶ X.smashSign.signLoop :=
  Hom.mk (X := X) (Y := X.smashSign.signLoop) X.toSequentialSpectrum.loopUnit fun n g x =>
    Path.ext (funext fun t =>
      (congrArg (fun s => X.toSequentialSpectrum.suspensionMk n (X.act n g x, s))
        (signReflection_signReflection g t)).symm)

/-- The evaluation `Ω Y ∧ S¹ → Y`, `[p, t] ↦ p t`. -/
def circleEval (Y : GSpectrum.{0} ℤˣ) : Y.loop.suspension ⟶ Y :=
  Hom.mk (X := Y.loop.suspension) (Y := Y) Y.toSequentialSpectrum.loopCounit fun _ _ =>
    Quot.ind fun _ => rfl

/-- The evaluation `Ω (X ∧ S^σ) ∧ S¹ → X ∧ S^σ` is natural, point by point. -/
theorem circleEval_smashSign_naturality {X Y : GSpectrum.{0} ℤˣ} (f : X ⟶ Y) (n : ℕ) :
    ∀ z, SequentialSpectrum.Hom.app (circleEval Y.smashSign).hom n
        (SequentialSpectrum.Hom.app (suspensionMap (deltaTwistFunctor.map f)).hom n z) =
      SequentialSpectrum.Hom.app (smashSignMap f).hom n
        (SequentialSpectrum.Hom.app (circleEval X.smashSign).hom n z) :=
  Quot.ind fun _ => rfl

/-- The equivalence `X ≅ (X^δ)^γ`, natural in the `ℤ/2`-spectrum `X`. -/
def toGammaDelta : 𝟭 (GSpectrum.{0} ℤˣ) ⋙ toBorelHomotopyCategory ℤˣ ≅
    (deltaTwistFunctor ⋙ gammaTwistFunctor) ⋙ toBorelHomotopyCategory ℤˣ :=
  isoOfZigzag (M := fun X => X.smashSign.signLoop) signUnit
    (fun X => signLoopMap (circleEval X.smashSign))
    (fun X => X.toSequentialSpectrum.weakEquivalences_loopUnit)
    (fun _ => (SequentialSpectrum.weakEquivalences_loopMap_iff _).2
      (SequentialSpectrum.weakEquivalences_loopCounit _))
    fun _ _ f => ⟨signLoopMap (smashSignMap f), rfl, hom_ext (SequentialSpectrum.hom_ext fun n _ =>
      Path.ext (funext fun _ => circleEval_smashSign_naturality f n _))⟩

/-- A functor `F` on `ho Sh_{ℤ/2}` is isomorphic to the identity if this holds on `ℤ/2`-spectra. -/
def liftIso {F : BorelHomotopyCategory.{0} ℤˣ ⥤ BorelHomotopyCategory.{0} ℤˣ}
    (e : toBorelHomotopyCategory.{0} ℤˣ ≅ toBorelHomotopyCategory ℤˣ ⋙ F) : 𝟭 _ ≅ F :=
  letI : Localization.Lifting (toBorelHomotopyCategory.{0} ℤˣ) (borelWeakEquivalences ℤˣ)
    (toBorelHomotopyCategory ℤˣ) (𝟭 _) := ⟨Iso.refl _⟩
  letI : Localization.Lifting (toBorelHomotopyCategory.{0} ℤˣ) (borelWeakEquivalences ℤˣ)
    (toBorelHomotopyCategory ℤˣ ⋙ F) F := ⟨Iso.refl _⟩
  Localization.liftNatIso (toBorelHomotopyCategory.{0} ℤˣ) (borelWeakEquivalences ℤˣ) _ _ _ _ e

/-- The lifted isomorphism on the class of a `ℤ/2`-spectrum. -/
theorem liftIso_hom_app {F : BorelHomotopyCategory.{0} ℤˣ ⥤ BorelHomotopyCategory.{0} ℤˣ}
    (e : toBorelHomotopyCategory.{0} ℤˣ ≅ toBorelHomotopyCategory ℤˣ ⋙ F) (X : GSpectrum.{0} ℤˣ) :
    (liftIso e).hom.app ((toBorelHomotopyCategory ℤˣ).obj X) = e.hom.app X := by
  let : Localization.Lifting (toBorelHomotopyCategory.{0} ℤˣ) (borelWeakEquivalences ℤˣ)
    (toBorelHomotopyCategory ℤˣ) (𝟭 _) := ⟨Iso.refl _⟩
  let : Localization.Lifting (toBorelHomotopyCategory.{0} ℤˣ) (borelWeakEquivalences ℤˣ)
    (toBorelHomotopyCategory ℤˣ ⋙ F) F := ⟨Iso.refl _⟩
  exact (Localization.liftNatTrans_app _ _ _ _ _ _ e.hom X).trans
    ((Category.id_comp _).trans (Category.comp_id _))

/-- **The twists are inverse to each other** on `ho Sh_{ℤ/2}`. -/
def twistEquivalence : BorelHomotopyCategory.{0} ℤˣ ≌ BorelHomotopyCategory.{0} ℤˣ :=
  CategoryTheory.Equivalence.mk hoGamma hoDelta (liftIso (F := hoGamma ⋙ hoDelta) toDeltaGamma)
    (liftIso (F := hoDelta ⋙ hoGamma) toGammaDelta).symm

instance : hoGamma.IsEquivalence := twistEquivalence.isEquivalence_functor

instance : hoDelta.IsEquivalence := twistEquivalence.isEquivalence_inverse

/-! ### Hermitian theories -/

/-- The canonical class `Y → (Y^γ)^δ` is natural in the spectrum `Y`, for all maps of the homotopy
category. -/
theorem barStarClass_naturality {X Y : SequentialSpectrum.{0}}
    (u : SequentialSpectrum.HomotopyClasses X Y) :
    (Action.trivialHomotopyFunctor ℤˣ).map u ≫ barStarClass Y =
      barStarClass X ≫ hoDelta.map (hoGamma.map ((Action.trivialHomotopyFunctor ℤˣ).map u)) := by
  have h := (liftIso (F := hoGamma ⋙ hoDelta) toDeltaGamma).hom.naturality
    ((Action.trivialHomotopyFunctor ℤˣ).map u)
  have hX := liftIso_hom_app (F := hoGamma ⋙ hoDelta) toDeltaGamma ((trivial ℤˣ).obj X)
  have hY := liftIso_hom_app (F := hoGamma ⋙ hoDelta) toDeltaGamma ((trivial ℤˣ).obj Y)
  exact (congrArg (_ ≫ ·) hY.symm).trans (h.trans (congrArg (· ≫ _) hX))

variable {X Y F : SequentialSpectrum.{0}}
  {ev : BorelHomotopyClasses ((trivial ℤˣ).obj F) (deltaTwist (gammaTwist ((trivial ℤˣ).obj Y)))}

/-- **Hermitian theories are maps to the Hermitian lines**: the equivariant classes `X^γ → Y^γ` are
the classes `X → F`, for a class `ev` that exhibits `F` as `(Y^γ ∧ S^{σ-1})^{hℤ/2}`. -/
def hermitianEquiv (h : IsHomotopyFixedPointSpectrum ev) :
    BorelHomotopyClasses (gammaTwist ((trivial ℤˣ).obj X)) (gammaTwist ((trivial ℤˣ).obj Y)) ≃
      SequentialSpectrum.HomotopyClasses X F :=
  ((Functor.FullyFaithful.ofFullyFaithful hoDelta).homEquiv.trans
    ((toDeltaGamma.app ((trivial ℤˣ).obj X)).symm.homCongr (Iso.refl _))).trans
    (Equiv.ofBijective _ (h X)).symm

/-- The Hermitian theory of an equivariant class, under the adjunction of the fixed points. -/
theorem map_hermitianEquiv_comp (h : IsHomotopyFixedPointSpectrum ev)
    (a : BorelHomotopyClasses (gammaTwist ((trivial ℤˣ).obj X))
      (gammaTwist ((trivial ℤˣ).obj Y))) :
    (Action.trivialHomotopyFunctor ℤˣ).map (hermitianEquiv h a) ≫ ev =
      barStarClass X ≫ hoDelta.map a :=
  ((Equiv.ofBijective _ (h X)).apply_symm_apply _).trans (congrArg (fun b => barStarClass X ≫ b)
    (Category.comp_id (hoDelta.map a)))

/-- **A positive theory among the Hermitian ones**: the twist of a class `u : X → Y` is the
Hermitian theory `X → Y → Y_H`, the composite of `u` with the pullback map (6.44). -/
theorem hermitianEquiv_twist {f : SequentialSpectrum.HomotopyClasses Y F}
    (h : IsPullbackToHermitian ev f) (u : SequentialSpectrum.HomotopyClasses X Y) :
    hermitianEquiv h.1 (hoGamma.map ((Action.trivialHomotopyFunctor ℤˣ).map u)) = u ≫ f := by
  refine (h.1 X).1 ((map_hermitianEquiv_comp h.1 _).trans ?_)
  refine (barStarClass_naturality u).symm.trans ?_
  exact ((congrArg (· ≫ ev) ((Action.trivialHomotopyFunctor ℤˣ).map_comp u f)).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h.2))).symm

open SymmetryType.Stabilization (gammaTwistToSignLoop borelWeakEquivalences_gammaTwistToSignLoop)

/-- The equivalence `X^γ → Ω^σ (X ∧ S¹)` is natural in the spectrum `X`, for all maps of the
homotopy category. -/
theorem gammaTwistToSignLoop_naturality (u : SequentialSpectrum.HomotopyClasses X Y) :
    hoGamma.map ((Action.trivialHomotopyFunctor ℤˣ).map u) ≫
        (toBorelHomotopyCategory ℤˣ).map (gammaTwistToSignLoop Y) =
      (toBorelHomotopyCategory ℤˣ).map (gammaTwistToSignLoop X) ≫
        hoSignLoop.map (SequentialSpectrum.hoSuspension.map u) := by
  let Q := toBorelHomotopyCategory.{0} ℤˣ
  let τ : Action.trivialHomotopyFunctor ℤˣ ⋙ hoGamma ⟶
      SequentialSpectrum.hoSuspension.{0} ⋙ hoSignLoop :=
    Localization.Construction.natTransExtension
      { app := fun X => Q.map (gammaTwistToSignLoop X)
        naturality := fun X Y f => (Q.map_comp _ _).symm.trans ((congrArg Q.map
          (show gammaTwistFunctor.map ((trivial ℤˣ).map f) ≫ gammaTwistToSignLoop Y =
            gammaTwistToSignLoop X ≫ signLoopFunctor.map (SequentialSpectrum.suspensionMap f)
            from rfl)).trans (Q.map_comp _ _)) }
  have hτ : ∀ Z, τ.app (SequentialSpectrum.toHomotopyCategory.obj Z) =
      Q.map (gammaTwistToSignLoop Z) := fun Z =>
    congr_app (Localization.Construction.whiskerLeft_natTransExtension _) Z
  exact (congrArg (_ ≫ ·) (hτ Y).symm).trans ((τ.naturality u).trans (congrArg (· ≫ _) (hτ X)))

/-- An equivariant class `X^γ → Y^γ` that is the loops of the suspension of a class `u : X → Y` is
the Hermitian theory `X → Y → Y_H`, the composite of `u` with the pullback map (6.44). -/
theorem hermitianEquiv_eq_comp {f : SequentialSpectrum.HomotopyClasses Y F}
    (h : IsPullbackToHermitian ev f) (u : SequentialSpectrum.HomotopyClasses X Y)
    (a : BorelHomotopyClasses (gammaTwist ((trivial ℤˣ).obj X)) (gammaTwist ((trivial ℤˣ).obj Y)))
    (ha : a ≫ (toBorelHomotopyCategory ℤˣ).map (gammaTwistToSignLoop Y) =
      (toBorelHomotopyCategory ℤˣ).map (gammaTwistToSignLoop X) ≫
        hoSignLoop.map (SequentialSpectrum.hoSuspension.map u)) :
    hermitianEquiv h.1 a = u ≫ f := by
  have := MorphismProperty.Q_inverts _ _ (borelWeakEquivalences_gammaTwistToSignLoop Y)
  rw [← hermitianEquiv_twist h u]
  exact congrArg _ ((cancel_mono _).1 (ha.trans (gammaTwistToSignLoop_naturality u).symm))

end FurtherNotions.ReflectionComparison
