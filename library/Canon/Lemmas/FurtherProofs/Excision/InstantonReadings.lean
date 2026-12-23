/-
Instantons over an excision cobordism as solutions over its orbifold.
-/
import Canon.Lemmas.GaugeAnalysis.TwistedUntwisted
import Canon.Lemmas.FurtherProofs.Excision.CarriedInstantons
import Canon.Lemmas.FurtherProofs.Excision.ExistsGood
import Canon.Lemmas.FurtherProofs.Excision.InstantonSigns
import Canon.Lemmas.FurtherProofs.Excision.InstantonSolutions
import Canon.Lemmas.FurtherProofs.Excision.OneBundle
import Canon.Lemmas.FurtherProofs.Excision.ReadSymmetry

/-!
# Instantons over an excision cobordism as solutions over its orbifold

The marked connections over the cobordism of an excision live on one bundle.  Read over the orbifold
of the cobordism, an instanton of index zero is a regular solution of the equation there, and its
sign is that of the solution.

## Main results

* `FarTopology.Excision.CobordismData.exists_isReadAs`: **instantons are solutions.**
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonWeb GaugeAnalysis GaugeAnalysis.BifoldConnection GaugeAnalysis.Marking
open FarTopology.Excision.FrameHolonomy (carries_star isBundleIso_star)
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FarTopology.Excision

/-- **Carried framed points** have the same class and the same sign. -/
theorem TwistedFloerData.OrientedPoint.IsCarried.eq_of_isFramed {X : TwistedLink} [Nonempty X.Y]
    {φ : AddSubgroup (signClasses X.Y)} {a : TwistedFloerData X φ}
    {hA : ∀ i, Convex ℝ (a.atlas.domain i)} {c : MarkedConnection a.atlas univ X.curve}
    {S : SliceTerm (a.bundleSlice hA c).quaternions} {O : Set (a.bundleSlice hA c).Slice} {ι : Type}
    {D : BifoldSlice.Division a.field S O ι} {hS : IsTerm S} {B : {B // S.IsCritical B}}
    {p p' : a.OrientedPoint} {τ : FrameZeroForm a.atlas} {s : ℤ} {C : Type*}
    {cls : a.OrientedPoint → C} {σ : a.OrientedPoint → ℤ} (hσ : IsSignedBy SamePoint cls σ)
    (hp : p.IsCarried p' τ) (hp' : IsFramed D hS p' B s) : cls p = cls p' ∧ σ p = σ p' := by
  obtain ⟨r, hr, h1⟩ := exists_isUnit_isFramed D hp'.1
  have h2 := (hσ.iff (p := p) (q := p') (hr.mul hr)).1 ⟨τ, hp.1, by rw [← hp.2, h1.relSign_eq h1]⟩
  rw [Int.isUnit_mul_self hr] at h2
  exact ⟨h2.1, by rw [← mul_one (σ p), ← Int.isUnit_mul_self (hσ.isUnit p'), ← mul_assoc, ← h2.2,
    one_mul]⟩

namespace CobordismData

attribute [local instance] borel

variable {X X' : TwistedLink} [Nonempty X.Y] [Nonempty X'.Y] {T : TorusExcision X X'}
  {S : T.StandardCobordism} {a : TwistedFloerData X (dualClasses T.tori)}
  {b : TwistedFloerData X' (dualClasses T.symm.tori)}
  {E : CobordismData a b S.left S.right S.surface S.curve (dualClasses S.slices)}
  {α : MarkedConnection a.atlas univ X.curve} {β : MarkedConnection b.atlas univ X'.curve}
  {c : MarkedConnection E.atlas univ S.curve}

local instance : BorelSpace S.W := ⟨rfl⟩

variable [LindelofSpace S.W] {hα : E.leftEnd.IsAsymptotic c α (Iic (-2))}
  {hβ : E.rightEnd.IsAsymptotic c β (Ici 2)}
  {Q : SliceTerm (a.bundleSlice E.convex_left α).quaternions}
  {Q' : SliceTerm (b.bundleSlice E.convex_right β).quaternions} {δ : ℝ} {ι κ : Type}
  {m : (E.bifoldEnds hα hβ).Model E.isOriented E.isConvex (sliceTerms Q Q') δ}
  {D : BifoldSlice.Division a.field Q {y | (y : X.Y) ∉ T.tori} ι}
  {D' : BifoldSlice.Division b.field Q' {y | (y : X'.Y) ∉ T.symm.tori} κ} {w : m.bundle.TwoForm}
  {P : Family m.bundle Unit} {o : ∀ x, P.Signs (m.ends.withLimits x)} (hP : IsFamilyOf m D D' w P o)
include hP

/-- **The equation for an isomorphic bundle** is the same. -/
private theorem IsFamilyOf.carry {c₂ : MarkedConnection E.atlas univ S.curve}
    (hα₂ : E.leftEnd.IsAsymptotic c₂ α (Iic (-2))) (hβ₂ : E.rightEnd.IsAsymptotic c₂ β (Ici 2))
    {ρ : FrameZeroForm E.atlas} (hρ : c.bundle.IsBundleIso c₂.bundle ρ)
    (h : ∀ e i t, 1 + δ < Sum.elim (fun _ => -1) (fun _ => 1) e * t →
      ∀ x ∈ (E.slices α β e).atlas.domain i,
        ρ ((E.bifoldEnds hα hβ).index e i) (timeCons t x) = 1) :
    IsFamilyOf (c := c₂) (hα := hα₂) (hβ := hβ₂)
      (m.carry (E.bifoldEnds hα₂ hβ₂).isPullBack hρ h) D D' w P o where
  metric_eq := hP.metric_eq
  isTermOf := hP.isTermOf.carry _ hρ h
  isCylindrical := hP.isCylindrical
  isFormOf := hP.isFormOf.carry _ hρ h
  isInvariant := hP.isInvariant
  isOrientedBy := hP.isOrientedBy

variable (hg : E.IsGood 1) (hδ : 0 < δ) (hδ' : δ < 1) {hQ : TwistedFloerData.IsTerm Q}
  {hQ' : TwistedFloerData.IsTerm Q'}
include hg hδ hδ'

/-- Instantons on a bundle which is that of `c` near the ends are solutions over the orbifold. -/
private theorem IsFamilyOf.exists_isReadAs_of_isBundleIso
    {c₂ : MarkedConnection E.atlas univ S.curve} {B : {B // Q.IsCritical B}}
    {B' : {B // Q'.IsCritical B}}
    (h : E.IsInstanton (ofCritical (a := a.webData) hQ B).1
      (ofCritical (a := b.webData) hQ' B').1 c₂)
    (h0 : E.HasIndex (ofCritical (a := a.webData) hQ B).1
      (ofCritical (a := b.webData) hQ' B').1 c₂ 0)
    {ρ : FrameZeroForm E.atlas} (hρ : c.bundle.IsBundleIso c₂.bundle ρ)
    (hρ' : c.spin.IsCompatible c₂.spin (univ \ (S.surface ∪ S.curve)) ρ)
    (h1 : ∀ e i t, 1 + δ < Sum.elim (fun _ => -1) (fun _ => 1) e * t →
      ∀ x ∈ (E.slices α β e).atlas.domain i,
        ρ ((E.bifoldEnds hα hβ).index e i) (timeCons t x) = 1) :
    ∃ A : Bifold E.atlas → FormSpace, IsReadAs m c₂ A ∧
      (P.problem fun _ _ => ()).IsSolution ((), A) ∧ (P.problem fun _ _ => ()).IsRegular ((), A) ∧
        A ∈ m.ends.withLimits (sliceClasses ⟦B⟧ ⟦B'⟧) ∧ ∀ p s q s',
          TwistedFloerData.IsFramed D hQ p B s → TwistedFloerData.IsFramed D' hQ' q B' s' →
            ∀ ε, E.IsInstantonSign c₂ p q ε ↔ ε = s * (o (sliceClasses ⟦B⟧ ⟦B'⟧)).sgn ((), A)
              ((P.problem fun _ _ => ()).linearization ((), A)) * s' := by
  let α₁ : {A // α.bundle.IsConnection A} := ⟨_, (ofCritical (a := a.webData) hQ B).1.isConnection⟩
  let β₁ : {A // β.bundle.IsConnection A} :=
    ⟨_, (ofCritical (a := b.webData) hQ' B').1.isConnection⟩
  obtain ⟨hα₃, hβ₃⟩ := isAsymptotic_carriedForm (hα := hα) (hβ := hβ) (α₂ := α₁) (β₂ := β₁) hδ' h.1
    h.2.1 hρ h1
  have hP₃ := hP.carry hα₃ hβ₃ hρ h1
  set m₃ := m.carry (E.bifoldEnds hα₃ hβ₃).isPullBack hρ h1
  let c₃ := c₂.withForm ⟨_, isConnection_carriedForm hρ c.isConnection⟩
  let C : {C // c₃.bundle.IsConnection C} := ⟨c₂.form, c₂.isConnection⟩
  have h2 := isBundleIso_star hρ
  have h3 := carries_carriedForm (B := c₂.form) h2
  have h4 : m₃.read (c₂.form - m₃.form) = m.read (carriedForm _ c₂.form - m.form) :=
    m.read_carry _ hρ h1 (isConnection_carriedForm h2 c₂.isConnection)
      (by simpa using carries_star h2 h3)
  obtain ⟨h6, h5⟩ := hP₃.isSolution_read (c := c₃) hδ.le hδ'.le (hQ := hQ) (hQ' := hQ') (C := C) h
  have hB := (ofCritical (a := a.webData) hQ B).2
  have hB' := (ofCritical (a := b.webData) hQ' B').2
  have h7 : (P.problem fun _ _ => ()).IsRegular ((), m₃.read (c₂.form - m₃.form)) := by
    refine Problem.IsRegularTo.isRegular (K := {_}) (k := 0) ?_ ⟨h6, rfl⟩ ((hP₃.hasIndex_iff
      (c := c₃) hδ'.le hQ hQ' (C := C) (α₁ := α₁) (β₁ := β₁) hB hB' h).1 h0)
        le_rfl
    rintro _ ⟨-, rfl⟩ L hL - -
    exact (hP₃.isRegular_iff (c := c₃) hδ'.le hQ hQ' (C := C) (α₁ := α₁)
      (β₁ := β₁) hB hB' h hL).1 (hg _ _ _ hB hB' h 0 zero_le_one h0)
  refine ⟨m₃.read (c₂.form - m₃.form), ⟨⟨_, isConnection_carriedForm h2 c₂.isConnection⟩,
    h4.symm, _, (isTwistedIso_slices_iff S).2 ⟨h2, h3, isCompatible_mono sdiff_subset
      (isCompatible_symm hρ hρ')⟩⟩, h6, h7, h5, fun p s q s' hp hq ε => ?_⟩
  have h8 : p.connection = (ofCritical (a := a.webData) hQ B).1 := congrArg Subtype.val hp.1
  have h9 : q.connection = (ofCritical (a := b.webData) hQ' B').1 := congrArg Subtype.val hq.1
  rw [← h8, ← h9] at h
  exact hP₃.isInstantonSign_iff (c := c₃) hδ'.le (C := C) hp hq h h7

variable {e : Q.CriticalClass → ℤˣ} {e' : Q'.CriticalClass → ℤˣ}
  {cls : a.OrientedPoint → ∀ i, (D.symmetry i).Orbit} {σ : a.OrientedPoint → ℤ}
  {cls' : b.OrientedPoint → ∀ i, (D'.symmetry i).Orbit} {σ' : b.OrientedPoint → ℤ}
  (hσ : IsSignedBy TwistedFloerData.SamePoint cls σ)
  (hσ' : IsSignedBy TwistedFloerData.SamePoint cls' σ')
  (hcls : ∀ p B s, TwistedFloerData.IsFramed D hQ p B s → cls p = D.orbit B ∧ σ p = e ⟦B⟧ * s)
  (hcls' : ∀ q B s, TwistedFloerData.IsFramed D' hQ' q B s →
    cls' q = D'.orbit B ∧ σ' q = e' ⟦B⟧ * s)
include hσ hσ' hcls hcls'

/-- **Instantons are solutions** over the orbifold. -/
theorem exists_isReadAs {p : a.OrientedPoint} {q : b.OrientedPoint}
    {c₁ : MarkedConnection E.atlas univ S.curve} (h : E.IsInstanton p.connection q.connection c₁)
    (h0 : E.HasIndex p.connection q.connection c₁ 0) :
    ∃ (A : Bifold E.atlas → FormSpace) (B : {B // Q.IsCritical B}) (B' : {B // Q'.IsCritical B}),
      IsReadAs m c₁ A ∧ (P.problem fun _ _ => ()).IsSolution ((), A) ∧
        (P.problem fun _ _ => ()).IsRegular ((), A) ∧
        A ∈ m.ends.withLimits (sliceClasses ⟦B⟧ ⟦B'⟧) ∧ cls p = D.orbit B ∧ cls' q = D'.orbit B' ∧
        ∀ τ, E.IsInstantonSign c₁ p q τ ↔ τ = σ p * (e ⟦B⟧ * e' ⟦B'⟧ *
          (o (sliceClasses ⟦B⟧ ⟦B'⟧)).sgn ((), A) ((P.problem fun _ _ => ()).linearization ((), A)))
            * σ' q := by
  obtain ⟨B, B', c₂, _, _, τ, τ', hB, hB', h1, h2, h3, h4, hτ', hτ₁, h5⟩ :=
    exists_isIso_ofCritical (hα := hα) (hβ := hβ) hQ hQ' hδ h.1 h.2.1
  obtain ⟨p', s, hp, hp'⟩ := p.exists_isFramed D hQ (isTwistedIso_of_isIso _ hB)
  obtain ⟨q', s', hq, hq'⟩ := q.exists_isFramed D' hQ' (isTwistedIso_of_isIso _ hB')
  have h6 : p'.connection = (ofCritical (a := a.webData) hQ B).1 := congrArg Subtype.val hp'.1
  have h7 : q'.connection = (ofCritical (a := b.webData) hQ' B').1 := congrArg Subtype.val hq'.1
  rw [← h6] at h3
  rw [← h7] at h4
  have h9 := h.of_isStatic hp hq h1.1 h1.2.1 h2 h3 h4
  have h10 := (h.hasIndex_iff_of_isStatic hp hq h1.1 h1.2.1 h2 h3 h4 0).1 h0
  rw [h6, h7] at h9 h10
  obtain ⟨A, ⟨C, hC, ρ, hρ⟩, hA, hr, hx, hs⟩ := hP.exists_isReadAs_of_isBundleIso hg hδ hδ' h9 h10
    hτ' hτ₁ h5
  obtain ⟨h11, h12⟩ := hcls p' B s hp'
  obtain ⟨h13, h14⟩ := hcls' q' B' s' hq'
  obtain ⟨h15, h16⟩ := hp.eq_of_isFramed hσ hp'
  obtain ⟨h17, h18⟩ := hq.eq_of_isFramed hσ' hq'
  refine ⟨A, B, B', ⟨C, hC, _, isTwistedIso_slices_trans S ((isTwistedIso_slices_iff S).2
    ⟨h1.1, h1.2.1, isCompatible_mono sdiff_subset h1.2.2⟩) hρ⟩, hA, hr, hx, h15.trans h11,
      h17.trans h13, fun ε => ?_⟩
  rw [h.isInstantonSign_iff_of_isStatic hp hq h1.1 h1.2.1 h2 h3 h4 ε,
    hs p' s q' s' hp' hq' ε, h16, h18, h12, h14]
  have key (u v : ℤˣ) (n : ℤ) : s * n * s' = u * s * (u * v * n) * (v * s') := by
    linear_combination (-(s * n * s') * (v * v)) * Int.units_coe_mul_self u -
      s * n * s' * Int.units_coe_mul_self v
  exact Eq.congr_right (key _ _ _)

end CobordismData

end FarTopology.Excision
