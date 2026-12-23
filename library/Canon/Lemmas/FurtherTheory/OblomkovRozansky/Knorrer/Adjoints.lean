import Canon.FurtherTheory.OblomkovRozansky.Shift
import Canon.Lemmas.MatrixFactorization.EquivariantConstantIso
import Canon.Lemmas.OblomkovRozansky.ConvolutionMonoidalAssociator
import Canon.Lemmas.OblomkovRozansky.LocusSpace
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Maps of spaces with twisted adjoints

The pullback of factorizations along the inclusion of a subspace of the right kind has a right
adjoint, and that has one too: the pullback again, twisted by a character and shifted.  Such maps
can be composed.

## Main definitions

* `FurtherTheory.HasTwistedAdjoints i χ p`: both adjunctions.

## Main results

* `FurtherTheory.HasTwistedAdjoints.comp`: the composite of two such maps.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace

namespace FurtherTheory

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {Z S U : BorelSpace G R₀ n ℓ}

/-- The pullback along `i` has a right adjoint, whose right adjoint is the pullback twisted by `χ`
and shifted `p` times; this for all regular potentials of weight `μ²`. -/
def HasTwistedAdjoints (i : Morphism Z S) (χ : EquivGroup G n ℓ →* ℂˣ) (p : ℕ) : Prop :=
  ∃ hχ : (fun h => (χ h : ℂ)) ∈ equivGroupRing R₀ n ℓ, ∀ F ∈ S.ring,
    (∀ (h : EquivGroup G n ℓ) z, F (h • z) = (h.2.2.2 : ℂ) ^ 2 * F z) →
      ∃ R : LargeHomotopyCategory Z (fun z => F (i.toFun z)) (split := false) ⥤
          LargeHomotopyCategory S F (split := false),
        Nonempty (i.pullbackHomotopy ⊣ R) ∧ Nonempty (R ⊣ i.pullbackHomotopy ⋙
          characterTwistHomotopy χ hχ ⋙ shiftParityHomotopy p)

theorem restrictHom_copies (i : Morphism Z S) (h : EquivGroup G n ℓ) :
    restrictHom G n i.copies h = h :=
  Prod.ext rfl (Prod.ext (funext fun _ => congrArg h.2.1 i.copies.strictMono.apply_eq) rfl)

/-- The total of a pullback on a constant. -/
theorem total_pullbackObj {F : S.Point → ℂ} (i : Morphism Z S) (X : MixedFactorization S F)
    (v : X.carrier) : (i.pullbackObj X).total (Forms.single ∅ fun _ => v) =
      i.comap (X.total (Forms.single ∅ fun _ => v)) :=
  (congrArg (i.pullbackObj X).total (i.comap_single_empty v).symm).trans
    (i.comap_totalOp X.rational _ _ (const_mem_cochains v))

/-- Functors up to homotopy whose values are isomorphic with constant coefficients. -/
def homotopyNatIso {F : S.Point → ℂ} {F' : Z.Point → ℂ}
    {A B : MixedFactorization S F ⥤ MixedFactorization Z F'}
    (e : ∀ X, ConstantIso (A.obj X) (B.obj X))
    (h : ∀ {X Y} (f : X ⟶ Y), (e X).Natural (e Y) (A.map f) (B.map f)) :
    A ⋙ CategoryTheory.Quotient.functor EquivariantFactorization.homotopic ≅
      B ⋙ CategoryTheory.Quotient.functor _ :=
  NatIso.ofComponents (fun X => (CategoryTheory.Quotient.functor _).mapIso (e X).iso) fun f => by
    simp only [Functor.comp_map, Functor.mapIso_hom, ← Functor.map_comp, (h f).iso_comm]

variable {F : U.Point → ℂ} (i : Morphism Z S) (j : Morphism S U)

/-- Two pullbacks in succession are one. -/
def pullbackHomotopyComp : j.pullbackHomotopy (F := F) ⋙ i.pullbackHomotopy ≅
    (i.comp j).pullbackHomotopy :=
  CategoryTheory.Quotient.natIsoLift _ (homotopyNatIso (A := j.pullback ⋙ i.pullback)
    (B := (i.comp j).pullback)
    (fun X => ConstantIso.pullbackPullback X i j (i.comp j) (fun _ => rfl) fun _ => rfl)
    fun f => ConstantIso.natural_pullbackPullback i j (i.comp j) _ _ f)

variable {χ ψ : EquivGroup G n ℓ →* ℂˣ} {hχ : (fun h => (χ h : ℂ)) ∈ equivGroupRing R₀ n ℓ}
  {hψ : (fun h => (ψ h : ℂ)) ∈ equivGroupRing R₀ n ℓ} {p q : ℕ}

theorem total_twistShift {F : S.Point → ℂ} (X : MixedFactorization S F)
    (m : Finset (Root n ℓ) → S.Point → X.carrier) :
    ((shiftParity p).obj ((characterTwist χ hχ).obj X)).total m = X.total m :=
  congrFun (totalOp_pow_smul p X.diff) m |>.trans
    (EquivariantFactorization.twist_total (twistCharacter χ hχ) m)

theorem mul_character_mem (hχ : (fun h => (χ h : ℂ)) ∈ equivGroupRing R₀ n ℓ)
    (hψ : (fun h => (ψ h : ℂ)) ∈ equivGroupRing R₀ n ℓ) :
    (fun h => ((χ * ψ) h : ℂ)) ∈ equivGroupRing R₀ n ℓ :=
  mul_mem hχ hψ

/-- Two pullbacks in succession, each twisted and shifted, are one. -/
def twistedPullbackComp (X : MixedFactorization U F) :
    ConstantIso ((shiftParity p).obj ((characterTwist χ hχ).obj (i.pullbackObj
        ((shiftParity q).obj ((characterTwist ψ hψ).obj (j.pullbackObj X))))))
      ((shiftParity (p + q)).obj ((characterTwist (χ * ψ) (mul_character_mem hχ hψ)).obj
        ((i.comp j).pullbackObj X))) where
  toEquiv := LinearEquiv.refl ℂ X.carrier
  isConstant :=
    { map_rep := fun h v => by
        show (χ h : ℂ) • (ψ (restrictHom G n i.copies h) : ℂ) • X.rep (restrictHom G n j.copies
          (restrictHom G n i.copies h)) v = ((χ h * ψ h : ℂˣ) : ℂ) • X.rep (restrictHom G n
            (i.comp j).copies h) v
        rw [restrictHom_copies, restrictHom_copies, restrictHom_copies, smul_smul, Units.val_mul]
      map_sign := fun v => by
        show (-1 : ℂ) ^ p • (-1 : ℂ) ^ q • X.sign v = (-1 : ℂ) ^ (p + q) • X.sign v
        rw [smul_smul, pow_add]
      map_total := fun v T z => by
        have h := (ConstantIso.pullbackPullback X i j (i.comp j) (fun _ => rfl)
          fun _ => rfl).isConstant.map_total v T z
        have e := (total_pullbackObj i ((shiftParity q).obj ((characterTwist ψ hψ).obj
          (j.pullbackObj X))) v).trans ((congrArg i.comap (total_twistShift _ _)).trans
            (total_pullbackObj i (j.pullbackObj X) v).symm)
        exact (congrFun (congrFun ((total_twistShift _ _).trans e) T) z).trans
          (h.trans (congrFun (congrFun (total_twistShift _ _) T) z).symm) }

/-- Two twisted pullbacks in succession are one, up to homotopy. -/
def twistedPullbackHomotopyComp :
    (j.pullbackHomotopy (F := F) ⋙ characterTwistHomotopy ψ hψ ⋙ shiftParityHomotopy q) ⋙
        i.pullbackHomotopy ⋙ characterTwistHomotopy χ hχ ⋙ shiftParityHomotopy p ≅
      (i.comp j).pullbackHomotopy ⋙ characterTwistHomotopy (χ * ψ) (mul_character_mem hχ hψ) ⋙
        shiftParityHomotopy (p + q) :=
  CategoryTheory.Quotient.natIsoLift _ (homotopyNatIso
    (A := (j.pullback ⋙ characterTwist ψ hψ ⋙ shiftParity q) ⋙ i.pullback ⋙
      characterTwist χ hχ ⋙ shiftParity p)
    (B := (i.comp j).pullback ⋙ characterTwist (χ * ψ) (mul_character_mem hχ hψ) ⋙
      shiftParity (p + q))
    (fun X => twistedPullbackComp i j X)
    fun f => ConstantIso.natural_pullbackPullback i j (i.comp j) (fun _ => rfl) (fun _ => rfl) f)

variable {i j}

theorem HasTwistedAdjoints.comp (hi : HasTwistedAdjoints i χ p) (hj : HasTwistedAdjoints j ψ q) :
    HasTwistedAdjoints (i.comp j) (χ * ψ) (p + q) := by
  obtain ⟨hχ, hi⟩ := hi
  obtain ⟨hψ, hj⟩ := hj
  refine ⟨mul_character_mem hχ hψ, fun F hF hs => ?_⟩
  obtain ⟨Rj, ⟨aj⟩, ⟨bj⟩⟩ := hj F hF hs
  obtain ⟨Ri, ⟨ai⟩, ⟨bi⟩⟩ := hi (fun z => F (j.toFun z)) (j.regular F hF) fun h z => by
    rw [j.map_smul, restrictHom_copies, hs]
  exact ⟨Ri ⋙ Rj, ⟨(aj.comp ai).ofNatIsoLeft (pullbackHomotopyComp i j)⟩,
    ⟨(bi.comp bj).ofNatIsoRight (twistedPullbackHomotopyComp i j)⟩⟩

theorem comap_apply {W : Type*} [AddCommGroup W] [Module ℂ W] (i : Morphism Z S)
    (m : Finset (Root n ℓ) → S.Point → W) (T : Finset (Root n ℓ)) (z : Z.Point) :
    i.comap m T z = m T (i.toFun z) := by
  have h : Root.mapCopy (n := n) i.copies = Function.Embedding.refl _ :=
    Function.Embedding.ext fun a => Root.ext i.copies.strictMono.apply_eq rfl rfl
  conv_lhs => rw [← Finset.map_refl (s := T), ← h]
  rw [Morphism.comap, Forms.comap_apply_map]

/-- The pullback along a map that fixes all points. -/
def pullbackSelf {F : S.Point → ℂ} (i : Morphism S S) (h : ∀ z, i.toFun z = z)
    (X : MixedFactorization S F) : ConstantIso (i.pullbackObj X) X where
  toEquiv := LinearEquiv.refl ℂ X.carrier
  isConstant :=
    { map_rep := fun g v => by
        show X.rep (restrictHom G n i.copies g) v = X.rep g v
        rw [restrictHom_copies]
      map_sign := fun _ => rfl
      map_total := fun v T z => (congrFun (congrFun (total_pullbackObj i X v) T) z).trans
        ((comap_apply (W := X.carrier) i _ T z).trans (congrArg _ (h z))) }

theorem natural_pullbackSelf {F : S.Point → ℂ} (i : Morphism S S) (h : ∀ z, i.toFun z = z)
    {X Y : MixedFactorization S F} (f : X ⟶ Y) :
    (pullbackSelf i h X).Natural (pullbackSelf i h Y) (i.pullbackMap f) f := fun T z v =>
  congrArg (fun k : X.carrier →ₗ[ℂ] Y.carrier => k v) ((comap_apply i f.field T z).trans
    (congrArg _ (h z)))

section Whole

variable (S) {V : SubMulAction (EquivGroup G n ℓ) S.Point} [Fact (S.IsClosedLocus V)]
  (hV : ∀ z, z ∈ V)

/-- The map from a space to the subspace of all its points. -/
def toWhole : Morphism S (S.restrictSpace V) where
  toFun z := ⟨z, hV z⟩
  copies := RelEmbedding.refl _
  regular := by
    rintro _ ⟨a, ha, rfl⟩
    exact ha
  map_smul _ _ := rfl

/-- The pullback to the subspace of all points is an equivalence. -/
def wholeEquivalence (F : S.Point → ℂ) : LargeHomotopyCategory S F (split := false) ≌
    LargeHomotopyCategory (split := false) (S.restrictSpace V) fun z => F z.1 :=
  CategoryTheory.Equivalence.mk (S.inclusion V).pullbackHomotopy
    ((toWhole S hV).pullbackHomotopy (F := fun z => F z.1))
    (CategoryTheory.Quotient.natIsoLift _ (homotopyNatIso (A := 𝟭 _)
      (B := (S.inclusion V).pullback ⋙ (toWhole S hV).pullback (F := fun z => F z.1))
      (fun X => ((ConstantIso.pullbackPullback X (toWhole S hV) (S.inclusion V)
        ((toWhole S hV).comp (S.inclusion V)) (fun _ => rfl) fun _ => rfl).trans
          (pullbackSelf _ (fun _ => rfl) X)).symm)
      fun f => ((ConstantIso.natural_pullbackPullback (toWhole S hV) (S.inclusion V)
        ((toWhole S hV).comp (S.inclusion V)) (fun _ => rfl) (fun _ => rfl) f).trans
          (natural_pullbackSelf _ (fun _ => rfl) f)).symm))
    (CategoryTheory.Quotient.natIsoLift _ (homotopyNatIso
      (A := (toWhole S hV).pullback (F := fun z => F z.1) ⋙ (S.inclusion V).pullback) (B := 𝟭 _)
      (fun X => (ConstantIso.pullbackPullback X (S.inclusion V) (toWhole S hV)
        ((S.inclusion V).comp (toWhole S hV)) (fun _ => rfl) fun _ => rfl).trans
          (pullbackSelf _ (fun _ => rfl) X))
      fun f => (ConstantIso.natural_pullbackPullback (S.inclusion V) (toWhole S hV)
        ((S.inclusion V).comp (toWhole S hV)) (fun _ => rfl) (fun _ => rfl) f).trans
          (natural_pullbackSelf _ (fun _ => rfl) f)))

/-- The twist by the trivial character, not shifted. -/
def twistOne {F : S.Point → ℂ}
    (h : (fun h => ((1 : EquivGroup G n ℓ →* ℂˣ) h : ℂ)) ∈ equivGroupRing R₀ n ℓ)
    (X : MixedFactorization S F) :
    ConstantIso X ((shiftParity 0).obj ((characterTwist 1 h).obj X)) where
  toEquiv := LinearEquiv.refl ℂ X.carrier
  isConstant :=
    { map_rep := fun g v => (one_smul ℂ (X.rep g v)).symm
      map_sign := fun v => (one_smul ℂ (X.sign v)).symm
      map_total := fun _ T z => (congrFun (congrFun (total_twistShift X _) T) z).symm }

include hV in
/-- The subspace of all points. -/
theorem hasTwistedAdjoints_inclusion : HasTwistedAdjoints (S.inclusion V) 1 0 := by
  refine ⟨Subalgebra.one_mem _, fun F _ _ => ⟨(wholeEquivalence S hV F).inverse,
    ⟨(wholeEquivalence S hV F).toAdjunction⟩,
    ⟨(wholeEquivalence S hV F).symm.toAdjunction.ofNatIsoRight
      (CategoryTheory.Quotient.natIsoLift _ (homotopyNatIso (A := (S.inclusion V).pullback)
        (B := (S.inclusion V).pullback ⋙ characterTwist 1 _ ⋙ shiftParity 0)
        (fun X => twistOne _ _ ((S.inclusion V).pullbackObj X)) fun f => ?_))⟩⟩⟩
  exact ConstantIso.natural_refl ((S.inclusion V).pullbackMap f)

end Whole

/-- The inclusions of equal subspaces have the same adjoints. -/
theorem HasTwistedAdjoints.of_eq {V V' : SubMulAction (EquivGroup G n ℓ) S.Point}
    [Fact (S.IsClosedLocus V)] [Fact (S.IsClosedLocus V')]
    (h : HasTwistedAdjoints (S.inclusion V) χ p) (hV : V = V') :
    HasTwistedAdjoints (S.inclusion V') χ p := by
  subst hV
  exact h

end FurtherTheory
