/-
Data of an excision cobordism which are good if they are regular over the orbifold.
-/
import Canon.Lemmas.GaugeAnalysis.TwistedUntwisted
import Canon.Lemmas.FurtherProofs.Excision.CarriedInstantons
import Canon.Lemmas.FurtherProofs.Excision.InstantonIndex
import Canon.Lemmas.FurtherProofs.Excision.InstantonSolutions
import Canon.Lemmas.FurtherProofs.Excision.OneBundle

/-!
# Good data of an excision cobordism

All marked connections over the cobordism of an excision live on one bundle, up to isomorphisms.  So
the data of the cobordism are good if on this bundle the solutions over the orbifold are regular up
to dimension one.

## Main result

* `FarTopology.Excision.CobordismData.IsEquation.isGood`
-/

open Set InstantonWeb GaugeAnalysis GaugeAnalysis.Marking
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace FarTopology.Excision.CobordismData

attribute [local instance] borel

variable {X X' : TwistedLink} [Nonempty X.Y] [Nonempty X'.Y] {T : TorusExcision X X'}
  {S : T.StandardCobordism} [LindelofSpace S.W] {a : TwistedFloerData X (dualClasses T.tori)}
  {b : TwistedFloerData X' (dualClasses T.symm.tori)}
  {E : CobordismData a b S.left S.right S.surface S.curve (dualClasses S.slices)}
  {α : MarkedConnection a.atlas univ X.curve} {β : MarkedConnection b.atlas univ X'.curve}
  {c c₁ : MarkedConnection E.atlas univ S.curve}

local instance : BorelSpace S.W := ⟨rfl⟩

variable {hα : E.leftEnd.IsAsymptotic c α (Iic (-2))} {hβ : E.rightEnd.IsAsymptotic c β (Ici 2)}
  {Q : SliceTerm (a.bundleSlice E.convex_left α).quaternions}
  {Q' : SliceTerm (b.bundleSlice E.convex_right β).quaternions} {δ : ℝ}
  {m : (E.bifoldEnds hα hβ).Model E.isOriented E.isConvex (sliceTerms Q Q') δ}
  {P : Family m.bundle Unit}

/-- **Instantons are solutions** over the orbifold with the same index, up to isomorphisms. -/
private theorem IsEquation.exists_isSolution (hP : IsEquation m P) (hδ : 0 < δ) (hδ' : δ < 1)
    (hQ : TwistedFloerData.IsTerm Q) (hQ' : TwistedFloerData.IsTerm Q') {p : a.OrientedPoint}
    {q : b.OrientedPoint} (h : E.IsInstanton p.connection q.connection c₁) :
    ∃ A x y, (P.problem fun _ _ => ()).IsSolution ((), A) ∧
      A ∈ m.ends.withLimits (sliceClasses x y) ∧
      (∀ d, E.HasIndex p.connection q.connection c₁ d ↔
        (P.problem fun _ _ => ()).HasDimension ((), A) d) ∧
      ∀ L, (P.problem fun _ _ => ()).IsLinearization ((), A) L →
        (E.IsRegular p.connection q.connection c₁ ↔ Function.Surjective L) := by
  obtain ⟨B, B', c₂, _, _, τ, τ', hB, hB', h1, h2, h3, h4, hτ', -, h5⟩ :=
    exists_isIso_ofCritical (hα := hα) (hβ := hβ) hQ hQ' hδ h.1 h.2.1
  obtain ⟨p', hp', hp⟩ := p.exists_isCarried (c := ofCritical (a := a.webData) hQ B)
    (isTwistedIso_of_isIso _ hB)
  obtain ⟨q', hq', hq⟩ := q.exists_isCarried (c := ofCritical (a := b.webData) hQ' B')
    (isTwistedIso_of_isIso _ hB')
  obtain ⟨x, f, hf⟩ := p'
  obtain ⟨y, f', hf'⟩ := q'
  subst hp' hq'
  have hi := h.of_isStatic hp hq h1.1 h1.2.1 h2 h3 h4
  have hd := h.hasIndex_iff_of_isStatic hp hq h1.1 h1.2.1 h2 h3 h4
  have hr' := h.isRegular_iff_of_isStatic hp hq h1.1 h1.2.1 h2 h3 h4
  let x := ofCritical (a := a.webData) hQ B
  let y := ofCritical (a := b.webData) hQ' B'
  -- the bundle has a model with the same orbifold
  obtain ⟨hα', hβ'⟩ := isAsymptotic_carriedForm (hα := hα) (hβ := hβ)
    (α₂ := ⟨_, x.1.isConnection⟩) (β₂ := ⟨_, y.1.isConnection⟩) hδ' h3 h4 hτ' h5
  let m' : (E.bifoldEnds hα' hβ').Model E.isOriented E.isConvex (sliceTerms Q Q') δ :=
    m.carry (E.bifoldEnds hα' hβ').isPullBack hτ' h5
  have hP' : IsEquation m' P := ⟨hP.metric_eq, hP.isTermOf.carry _ _ _, hP.isCylindrical⟩
  have h6 := hP'.isSolution_read (hQ := hQ) (hQ' := hQ') (C := ⟨c₂.form, c₂.isConnection⟩) hδ.le
    hδ'.le hi
  have h7 (d) := hP'.hasIndex_iff (C := ⟨c₂.form, c₂.isConnection⟩) (α₁ := ⟨_, x.1.isConnection⟩)
    (β₁ := ⟨_, y.1.isConnection⟩) (d := d) hδ'.le hQ hQ' x.2 y.2 hi
  have h8 (L hL) := hP'.isRegular_iff (C := ⟨c₂.form, c₂.isConnection⟩)
    (α₁ := ⟨_, x.1.isConnection⟩) (β₁ := ⟨_, y.1.isConnection⟩) (L := L) hδ'.le hQ hQ' x.2 y.2 hi hL
  exact ⟨_, _, _, h6.1, h6.2, fun d => (hd d).trans (h7 d), fun L hL => hr'.trans (h8 L hL)⟩

/-- **Data are good** if the solutions over the orbifold are regular up to dimension one. -/
theorem IsEquation.isGood (hP : IsEquation m P) (hδ : 0 < δ) (hδ' : δ < 1)
    (hQ : TwistedFloerData.IsTerm Q) (hQ' : TwistedFloerData.IsTerm Q')
    (h : ∀ x y, (P.problem fun _ _ => ()).IsRegularTo
      {z | z.2 ∈ m.ends.withLimits (sliceClasses x y)} 1) : E.IsGood 1 := by
  intro α₁ β₁ c₁ hα₁ hβ₁ hi d hd h1
  obtain ⟨p, hp⟩ := TwistedFloerData.exists_point_eq E.convex_left ⟨α₁, hα₁⟩
  obtain ⟨q, hq⟩ := TwistedFloerData.exists_point_eq E.convex_right ⟨β₁, hβ₁⟩
  obtain rfl : p.connection = α₁ := congrArg Subtype.val hp
  obtain rfl : q.connection = β₁ := congrArg Subtype.val hq
  obtain ⟨A, x, y, h2, h3, h4, h5⟩ := hP.exists_isSolution hδ hδ' hQ hQ' hi
  obtain ⟨L, hL, hF, rfl⟩ := (h4 d).1 h1
  exact (h5 L hL).2 (h x y _ ⟨h2, h3⟩ L hL hF hd)

end FarTopology.Excision.CobordismData

end
