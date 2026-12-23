/-
The signs of instantons over an excision cobordism.
-/
import Canon.Lemmas.FurtherProofs.Excision.GoodCobordism
import Canon.Lemmas.FurtherProofs.Excision.InstantonIndex
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.LateSigns
import Canon.Lemmas.FurtherProofs.SingularSigns.InstantonSigns

/-!
# The signs of instantons over an excision cobordism

The sign of an instanton of index zero over an excision cobordism is its sign over the orbifold,
multiplied by the signs of the framings of its limits.

## Main result

* `FarTopology.Excision.CobordismData.IsFamilyOf.isInstantonSign_iff`: **the sign.**
-/

open scoped Manifold ContDiff
open Set InstantonWeb
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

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
  {m : (E.bifoldEnds hα hβ).Model E.isOriented E.isConvex (sliceTerms Q Q') δ} {ι κ : Type}
  {D : BifoldSlice.Division a.field Q {y | (y : X.Y) ∉ T.tori} ι}
  {D' : BifoldSlice.Division b.field Q' {y | (y : X'.Y) ∉ T.symm.tori} κ} {w : m.bundle.TwoForm}
  {P : Family m.bundle Unit} {o : ∀ x, P.Signs (m.ends.withLimits x)}
  {hQ : TwistedFloerData.IsTerm Q} {hQ' : TwistedFloerData.IsTerm Q'}
  {C : {C // c.bundle.IsConnection C}}

/-- **The signs of instantons** over the cobordism and over the orbifold. -/
theorem IsFamilyOf.isInstantonSign_iff (hP : IsFamilyOf m D D' w P o) (hδ : δ ≤ 1)
    {p : a.OrientedPoint} {q : b.OrientedPoint} {B : {B // Q.IsCritical B}}
    {B' : {B // Q'.IsCritical B}} {s s' : ℤ} (hp : TwistedFloerData.IsFramed D hQ p B s)
    (hq : TwistedFloerData.IsFramed D' hQ' q B' s')
    (h : E.IsInstanton p.connection q.connection (c.withForm C))
    (hr : (P.problem fun _ _ => ()).IsRegular ((), m.read (C.1 - m.form))) {τ : ℤ} :
    E.IsInstantonSign (c.withForm C) p q τ ↔ τ = s * (o (sliceClasses ⟦B⟧ ⟦B'⟧)).sgn
      ((), m.read (C.1 - m.form))
        ((P.problem fun _ _ => ()).linearization ((), m.read (C.1 - m.form))) * s' := by
  have hd : 0 ≤ 1 - δ := sub_nonneg.2 hδ
  have h1 : m.ends.IsShift (m.late hd).ends := m.ends.isShift_late hd
  have hw : (m.late hd).IsFormOf E.complexField sliceFields w :=
    { hP.isFormOf with isAtEnds := h1.isAtEnds hP.isFormOf.isAtEnds }
  let Y : ∀ e, {B // (sliceTerms (E := E) Q Q' e).IsCritical B}
    | .inl _ => B
    | .inr _ => B'
  have h4 (e) : (sliceTerms (E := E) Q Q' e).IsRegular := match e with
    | .inl _ => isRegular hQ a.isGood
    | .inr _ => isRegular hQ' b.isGood
  have h5 (x) (hx : x = sliceClasses (E := E) ⟦B⟧ ⟦B'⟧) (z) (L) :
      (h1.signs o x).sgn (Ψ := Unit) z L = (o (sliceClasses ⟦B⟧ ⟦B'⟧)).sgn z L := by
    subst hx
    by_cases hz : z.2 ∈ (m.late hd).ends.withLimits (sliceClasses ⟦B⟧ ⟦B'⟧)
    · exact Problem.Signs.sgn_mono _ _ hz _
    · refine (dif_neg hz).trans (Eq.symm ?_)
      exact dif_neg fun h => hz ((h1.withLimits_eq _).superset h)
  refine (isInstantonSign_withForm_iff (m := m.late hd) (Y := Y) (add_sub_cancel δ 1) (hP.late hδ)
    hw (h1.isOrientedBy hP.isOrientedBy) rfl rfl h4 hp hq h hr).trans
      (iff_of_eq (congrArg (fun x => τ = s * x * s') (h5 _ ?_ _ _)))
  exact funext fun | .inl _ => rfl | .inr _ => rfl

end FarTopology.Excision.CobordismData

end
