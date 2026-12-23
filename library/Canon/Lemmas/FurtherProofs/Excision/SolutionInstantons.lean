/-
Solutions over the orbifold of an excision cobordism as instantons.
-/
import Canon.Lemmas.FurtherProofs.Excision.CarriedInstantons
import Canon.Lemmas.FurtherProofs.Excision.ChangedLimits
import Canon.Lemmas.FurtherProofs.Excision.FramedPoints
import Canon.Lemmas.FurtherProofs.Excision.GoodCobordism
import Canon.Lemmas.FurtherProofs.Excision.InstantonIndex
import Canon.Lemmas.FurtherProofs.Excision.InstantonSolutions
import Canon.Lemmas.FurtherProofs.Excision.ReadSymmetry
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CarriedOrbits

/-!
# Solutions over the orbifold of an excision cobordism

The solutions of index zero over the orbifold of an excision cobordism are instantons over the
cobordism, up to isomorphisms in the enlarged gauge group.  The critical point from which they start
may be replaced by each other one in its class.

## Main results

* `FarTopology.Excision.CobordismData.IsReadAs.of_isGaugeEquivalent`: gauge equivalent connections.
* `FarTopology.Excision.CobordismData.exists_isInstanton`: **solutions are instantons.**
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonWeb
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FarTopology.Excision.CobordismData

attribute [local instance] borel

variable {X X' : TwistedLink} [Nonempty X.Y] [Nonempty X'.Y] {T : TorusExcision X X'}
  {S : T.StandardCobordism} [LindelofSpace S.W] {a : TwistedFloerData X (dualClasses T.tori)}
  {b : TwistedFloerData X' (dualClasses T.symm.tori)}
  {E : CobordismData a b S.left S.right S.surface S.curve (dualClasses S.slices)}
  {α : MarkedConnection a.atlas univ X.curve} {β : MarkedConnection b.atlas univ X'.curve}
  {c : MarkedConnection E.atlas univ S.curve}

local instance : BorelSpace S.W := ⟨rfl⟩

variable {hα : E.leftEnd.IsAsymptotic c α (Iic (-2))} {hβ : E.rightEnd.IsAsymptotic c β (Ici 2)}
  {Q : SliceTerm (a.bundleSlice E.convex_left α).quaternions}
  {Q' : SliceTerm (b.bundleSlice E.convex_right β).quaternions} {δ : ℝ}
  {m : (E.bifoldEnds hα hβ).Model E.isOriented E.isConvex (sliceTerms Q Q') δ}

omit [LindelofSpace S.W] in
/-- Gauge transformations are symmetries of the slices. -/
private theorem innerAutomorphisms_le (e) :
    ((E.slices α β e).datum (sliceTerms Q Q' e)).bundle.innerAutomorphisms ≤ sliceGroups e :=
  match e with
  | .inl _ | .inr _ => fun _ ⟨u, hu, h⟩ => ⟨QuaternionBundle.innerAutomorphisms_le _ ⟨u, hu, h⟩, u,
      fun x _ => ⟨hu.1.isSmoothAt x, hu.2 x, h x⟩⟩

/-- **Gauge equivalent connections** over the orbifold are the same marked connections, up to
isomorphisms in the enlarged gauge group. -/
theorem IsReadAs.of_isGaugeEquivalent {c₁ : MarkedConnection E.atlas univ S.curve}
    {A B : Bifold E.atlas → FormSpace} (h : IsReadAs m c₁ B) (hA : m.bundle.theory.IsField A)
    (hB : m.bundle.theory.IsField B) (hAB : m.bundle.IsGaugeEquivalent A B) : IsReadAs m c₁ A := by
  obtain ⟨C, hC, rfl⟩ := m.exists_read_sub_eq hA.1
  have h1 : IsReadAs m (c.withForm ⟨C, hC⟩) (m.read (C - m.form)) :=
    ⟨⟨C, hC⟩, rfl, _, (isTwistedIso_slices_iff S).2 ⟨(GaugeAnalysis.BifoldConnection.isIso_refl _).1,
      (GaugeAnalysis.BifoldConnection.isIso_refl _).2.1,
        GaugeAnalysis.BifoldConnection.isCompatible_mono sdiff_subset
          (GaugeAnalysis.BifoldConnection.isIso_refl _).2.2⟩⟩
  have h2 : m.bundle.innerAutomorphisms ≤ m.ends.symmetries sliceGroups :=
    QuaternionBundle.innerAutomorphisms_le_symmetries innerAutomorphisms_le
  have h3 := QuaternionBundle.areSymmetric_of_isGaugeEquivalent h2 hB hA hAB.symm
  obtain ⟨τ, hτ⟩ := (h.areSymmetric_iff h1 hB.2 hA.2).1 h3
  exact ⟨⟨C, hC⟩, rfl, τ, hτ⟩

variable {ι κ : Type}
  {D : BifoldSlice.Division a.field Q {y | (y : X.Y) ∉ T.tori} ι}
  {D' : BifoldSlice.Division b.field Q' {y | (y : X'.Y) ∉ T.symm.tori} κ}
  {w : m.bundle.TwoForm} {P : Family m.bundle Unit} {o : ∀ x, P.Signs (m.ends.withLimits x)}
  (hP : IsFamilyOf m D D' w P o) (hδ : 0 < δ) (hδ' : δ ≤ 1)
  {e : Q.CriticalClass → ℤˣ} {cls : a.OrientedPoint → ∀ i, (D.symmetry i).Orbit}
  {σ : a.OrientedPoint → ℤ} (hσ : IsSignedBy TwistedFloerData.SamePoint cls σ)
  {hQ : TwistedFloerData.IsTerm Q} (hQ' : TwistedFloerData.IsTerm Q')
  (hcls : ∀ p B s, TwistedFloerData.IsFramed D hQ p B s → cls p = D.orbit B ∧ σ p = e ⟦B⟧ * s)
include hP hδ hδ' hσ hQ' hcls

/-- **Solutions are instantons** from a given critical point. -/
theorem exists_isInstanton {A : Bifold E.atlas → FormSpace} {B : {B // Q.IsCritical B}}
    {B' : {B // Q'.IsCritical B}} (hA : (P.problem fun _ _ => ()).IsSolution ((), A))
    (hr : (P.problem fun _ _ => ()).IsRegular ((), A))
    (hx : A ∈ m.ends.withLimits (sliceClasses ⟦B⟧ ⟦B'⟧)) {p : a.OrientedPoint}
    (hp : cls p = D.orbit B) : ∃ (q : b.OrientedPoint) (c₁ : MarkedConnection E.atlas univ S.curve),
      E.IsInstanton p.connection q.connection c₁ ∧ E.HasIndex p.connection q.connection c₁ 0 ∧
        IsReadAs m c₁ A := by
  obtain ⟨C, B₁, B₁', hB, -, h1, h2⟩ := hP.exists_isInstanton_ofCritical hδ.le hδ' hQ hQ' hA hx
  have hC := (hP.isSolution_read hδ.le hδ' h2).1.isField
  have h3 : E.HasIndex (ofCritical (a := a.webData) hQ B₁).1 (ofCritical (a := b.webData) hQ' B₁').1
      (c.withForm C) 0 := by
    refine (hP.hasIndex_iff hδ' hQ hQ' (C := C) (α₁ := ⟨_, (ofCritical
      (a := a.webData) hQ B₁).1.isConnection⟩) (β₁ := ⟨_, (ofCritical (a := b.webData) hQ'
        B₁').1.isConnection⟩) (ofCritical (a := a.webData) hQ B₁).2
          (ofCritical (a := b.webData) hQ' B₁').2 h2).2 ?_
    exact hr.hasDimension.of_isGaugeEquivalent (P.isGaugeInvariant_problem
      (m.bundle.theory.isCondition_of_subsingleton _)) hA.isField hC h1
  obtain ⟨p₁, s, hp₁⟩ := TwistedFloerData.exists_isFramed D hQ B₁
  obtain ⟨q₁, s', hq₁⟩ := TwistedFloerData.exists_isFramed D' hQ' B₁'
  have h4 : p₁.connection = (ofCritical (a := a.webData) hQ B₁).1 := congrArg Subtype.val hp₁.1
  have h5 : q₁.connection = (ofCritical (a := b.webData) hQ' B₁').1 := congrArg Subtype.val hq₁.1
  rw [← h4, ← h5] at h2 h3
  have h6 : cls p₁ = cls p := (hcls p₁ B₁ s hp₁).1.trans (hp ▸ funext fun i =>
    congrArg (fun x => SliceDatum.orbit _ (D.hasParts.restrictClass i x)) hB)
  obtain ⟨σ₀, h7, -⟩ := (hσ.iff ((hσ.isUnit p₁).mul (hσ.isUnit p))).2 ⟨h6, rfl⟩
  obtain ⟨c', β', τ, ρ, h8, h9, h10, h11, h12⟩ := exists_isTwistedIso h2.1 h2.2.1 h7
  obtain ⟨p', hp', h13⟩ := p₁.exists_isCarried (c := p.point) h7
  obtain ⟨q, hq, h14⟩ := q₁.exists_isCarried (c := ⟨β',
    (TwistedFloerData.keeps_of_isTwistedIso h9).mem_criticalSet h9.1 β'.isConnection h9.2.1
      q₁.point.2⟩) h9
  have h15 : p'.connection = p.connection := congrArg Subtype.val hp'
  have h16 : q.connection = β' := congrArg Subtype.val hq
  rw [← h15] at h11 ⊢
  rw [← h16] at h12
  exact ⟨q, c', .of_isStatic h13 h14 h8.1 h8.2.1 h10 h2 h11 h12,
    (IsInstanton.hasIndex_iff_of_isStatic h13 h14 h8.1 h8.2.1 h10 h2 h11 h12 0).1 h3,
      .of_isGaugeEquivalent ⟨C, rfl, _, isTwistedIso_slices_symm S h8⟩ hA.isField hC h1⟩

end FarTopology.Excision.CobordismData
