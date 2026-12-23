/-
The ends of an excision cobordism in parts.
-/
import Canon.Lemmas.FurtherProofs.Excision.CobordismWindows
import Canon.Lemmas.FurtherProofs.Excision.Readings
import Canon.Lemmas.FurtherProofs.Orbifold.Components.DividedEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Components.SliceParts
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.ExistsCount

/-!
# The ends of an excision cobordism in parts

The slices at the two ends of the orbifold of an excision cobordism are divided into parts.  The
parts are the slices of more ends of the same orbifold.  These ends have the same symmetries, the
connections with limits in given orbits are those with corresponding limits at the whole ends, and
the signs of the solutions agree up to signs of the limits.

## Main results

* `FarTopology.Excision.CobordismData.exists_isDivided`
* `FarTopology.Excision.CobordismData.IsDivided.symmetries_eq`
* `FarTopology.Excision.CobordismData.IsDivided.mem_withOrbits_iff`
* `FarTopology.Excision.CobordismData.IsDivided.exists_isCoherent`: **the signs.**
-/

open scoped Manifold
open Set Function InstantonWeb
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
  {m : (E.bifoldEnds hα hβ).Model E.isOriented E.isConvex (sliceTerms Q Q') δ} {ι κ : Type}
  {D : BifoldSlice.Division a.field Q {y | (y : X.Y) ∉ T.tori} ι}
  {D' : BifoldSlice.Division b.field Q' {y | (y : X'.Y) ∉ T.symm.tori} κ} {w : m.bundle.TwoForm}
  {P : Family m.bundle Unit} {o : ∀ x, P.Signs (m.ends.withLimits x)}

variable (E D D') in
/-- The parts of the slices at the two ends. -/
def slicePart : ∀ e, OpenPartialHomeomorph (Bordism.slice D.slice D'.slice e).Slice
    ((E.slices α β (Sum.map (fun _ => (0 : Fin 1)) (fun _ => (0 : Fin 1)) e)).datum
      (sliceTerms Q Q' (Sum.map (fun _ => (0 : Fin 1)) (fun _ => (0 : Fin 1)) e))).Slice
  | .inl i => D.part i
  | .inr k => D'.part k

omit [LindelofSpace S.W] in
theorem areLocalParts : SliceDatum.AreLocalParts (Bordism.slice D.slice D'.slice)
    (fun e => (E.slices α β e).datum (sliceTerms Q Q' e))
    (Sum.map (fun _ => (0 : Fin 1)) fun _ => (0 : Fin 1)) (slicePart E D D') :=
  .of_sum D.hasParts.toAreLocalParts D'.hasParts.toAreLocalParts

/-- The ends may be taken in parts. -/
theorem exists_isDivided (m : (E.bifoldEnds hα hβ).Model E.isOriented E.isConvex
    (sliceTerms Q Q') δ) (D : BifoldSlice.Division a.field Q {y | (y : X.Y) ∉ T.tori} ι)
    (D' : BifoldSlice.Division b.field Q' {y | (y : X'.Y) ∉ T.symm.tori} κ) :
    ∃ V, IsDivided m D D' V :=
  ⟨m.ends.divide (areLocalParts (D := D) (D' := D')).toAreParts
    (Sum.rec (fun _ => rfl) fun _ => rfl), fun _ _ => rfl, fun _ _ => rfl⟩

variable {V : m.bundle.Ends (Bordism.slice D.slice D'.slice) (Bordism.endSign ι κ)}
  (hV : IsDivided m D D' V)
include hV

theorem IsDivided.map_eq (e : ι ⊕ κ) (p : ℝ × (Bordism.slice D.slice D'.slice e).Slice) :
    (V.endAt e).map p = (m.ends.endAt (Sum.map (fun _ => 0) (fun _ => 0) e)).map
      (p.1, slicePart E D D' e p.2) := by
  rcases e with i | k
  exacts [hV.map_inl i p, hV.map_inr k p]

/-- The times of the ends in parts. -/
theorem IsDivided.time_pos {y : Bifold E.atlas} (hy : 0 < m.ends.time y) : 0 < V.time y := by
  have h := QuaternionBundle.Ends.max_time_eq_of_parts (Sum.rec (fun _ => rfl) fun _ => rfl)
    hV.map_eq areLocalParts.toAreParts le_rfl y
  exact (lt_max_iff.1 (h ▸ lt_max_of_lt_right hy)).resolve_left (lt_irrefl _)

/-- The symmetries of the orbifold. -/
theorem IsDivided.symmetries_eq : V.symmetries (Bordism.groups D.symmetry D'.symmetry) =
    m.ends.symmetries sliceGroups := by
  let O : ∀ e, Set ((E.slices α β e).datum (sliceTerms Q Q' e)).Slice := Sum.rec
    (fun _ => {y | ((y : (a.bundleSlice E.convex_left α).Slice) : X.Y) ∉ T.tori})
    fun _ => {y | ((y : (b.bundleSlice E.convex_right β).Slice) : X'.Y) ∉ T.symm.tori}
  refine .trans ?_ ((QuaternionBundle.Ends.symmetries_eq_of_parts (Sum.rec (fun _ => rfl)
    fun _ => rfl) hV.map_eq areLocalParts.toAreParts O).trans ?_)
  · exact congrArg V.symmetries (funext (Sum.rec D.group_eq D'.group_eq))
  · exact congrArg m.ends.symmetries (funext (Sum.rec (fun _ => rfl) fun _ => rfl))

/-- The connections with given limits. -/
theorem IsDivided.withLimits_eq {B B'} {x : ∀ e, (Bordism.slice D.slice D'.slice e).CriticalClass}
    (hx : ∀ i, x (.inl i) = D.hasParts.restrictClass i ⟦B⟧)
    (hx' : ∀ k, x (.inr k) = D'.hasParts.restrictClass k ⟦B'⟧) :
    V.withLimits x = m.ends.withLimits (sliceClasses ⟦B⟧ ⟦B'⟧) :=
  QuaternionBundle.Ends.withLimits_eq_of_parts (Sum.rec (fun _ => rfl) fun _ => rfl) hV.map_eq
    areLocalParts (Sum.rec hx hx')

/-- The connections with limits in given orbits. -/
theorem IsDivided.mem_withOrbits_iff {s : ∀ i, (D.symmetry i).Orbit}
    {t : ∀ k, (D'.symmetry k).Orbit} {A : Bifold E.atlas → FormSpace} :
    A ∈ V.withOrbits (Bordism.groups D.symmetry D'.symmetry) (Bordism.orbits s t) ↔
      ∃ B B', D.orbit B = s ∧ D'.orbit B' = t ∧
        A ∈ m.ends.withLimits (sliceClasses ⟦B⟧ ⟦B'⟧) := by
  constructor
  · rintro ⟨x, hx, hA⟩
    choose C hC using fun i => (x (.inl i)).exists_rep
    choose C' hC' using fun k => (x (.inr k)).exists_rep
    obtain ⟨B, hB⟩ := D.hasParts.toAreLocalParts.exists_restrict_eq C
    obtain ⟨B', hB'⟩ := D'.hasParts.toAreLocalParts.exists_restrict_eq C'
    have h2 (i : ι) : x (.inl i) = D.hasParts.restrictClass i ⟦B⟧ :=
      (hC i).symm.trans (congrArg _ (hB i).symm)
    have h3 (k : κ) : x (.inr k) = D'.hasParts.restrictClass k ⟦B'⟧ :=
      (hC' k).symm.trans (congrArg _ (hB' k).symm)
    exact ⟨B, B', funext fun i => (congrArg _ (h2 i).symm).trans (hx (.inl i)),
      funext fun k => (congrArg _ (h3 k).symm).trans (hx (.inr k)), (hV.withLimits_eq h2 h3).le hA⟩
  · rintro ⟨B, B', rfl, rfl, hA⟩
    exact ⟨Sum.rec (fun i => D.hasParts.restrictClass i ⟦B⟧)
      fun k => D'.hasParts.restrictClass k ⟦B'⟧, Sum.rec (fun _ => rfl) fun _ => rfl,
        (hV.withLimits_eq (fun _ => rfl) fun _ => rfl).ge hA⟩

omit hV in
/-- The almost complex structure far out on the ends. -/
theorem isAtEnds (hw : m.IsFormOf E.complexField sliceFields w) :
    m.ends.IsAtEnds (fun e => (sliceSigns D.signs D'.signs e).unitForm) w := by
  obtain ⟨R, hR⟩ := hw.isAtEnds
  exact ⟨R, Sum.rec (fun i p hp => (hR (.inl i) p hp).trans
    (congrArg (fun v => v.toFun p.2) D.unitForm_eq.symm)) fun k p hp =>
      (hR (.inr k) p hp).trans (congrArg (fun v => v.toFun p.2) D'.unitForm_eq.symm)⟩

/-- **The almost complex structure** far out on the ends in parts. -/
theorem IsDivided.isAtEnds (hw : m.IsFormOf E.complexField sliceFields w) :
    V.IsAtEnds (fun e => (Bordism.normalSigns D.symmetry D'.symmetry e).unitForm) w := by
  obtain ⟨R, hR⟩ := CobordismData.isAtEnds (D := D) (D' := D') hw
  exact ⟨R, Sum.rec (fun i p hp => (congrArg w.toFun (hV.map_inl i p)).trans ((hR (.inl 0)
    (p.1, D.part i p.2) hp).trans (D.hasParts.toFun_unitForm i p.2).symm)) fun k p hp =>
      (congrArg w.toFun (hV.map_inr k p)).trans ((hR (.inr 0) (p.1, D'.part k p.2) hp).trans
        (D'.hasParts.toFun_unitForm k p.2).symm)⟩

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- **The signs** for the ends in parts. -/
theorem IsDivided.exists_isCoherent (hP : IsFamilyOf m D D' w P o) {r : ι → ℕ} {r' : κ → ℕ}
    (hr : Injective r) (hr' : Injective r') {e : Q.CriticalClass → ℤˣ}
    {e' : Q'.CriticalClass → ℤˣ} (he : D.hasParts.ArePartSigns r e)
    (he' : D'.hasParts.ArePartSigns r' e') : ∃ o' : ∀ x, P.Signs (V.withLimits x),
    Bordism.IsCoherent r r' P o' ∧
      V.IsOrientedBy (Bordism.normalSigns D.symmetry D'.symmetry) (Sum.elim r r') w o' ∧
      ∀ x B B', ∀ A ∈ V.withLimits x, A ∈ m.ends.withLimits (sliceClasses ⟦B⟧ ⟦B'⟧) →
        (P.problem fun _ _ => ()).IsSolution ((), A) → (P.problem fun _ _ => ()).IsRegular ((), A) →
          (o' x).sgn ((), A) ((P.problem fun _ _ => ()).linearization ((), A)) =
            e ⟦B⟧ * e' ⟦B'⟧ * (o (sliceClasses ⟦B⟧ ⟦B'⟧)).sgn ((), A)
              ((P.problem fun _ _ => ()).linearization ((), A)) := by
  have hN (e : ι ⊕ κ) : (Bordism.slice D.slice D'.slice e).term.IsRegular :=
    (Sum.elim D.slice D'.slice e).isRegular
  have hN' (e : Fin 1 ⊕ Fin 1) : ((E.slices α β e).datum (sliceTerms Q Q' e)).term.IsRegular := by
    rcases e with e | e
    · exact D.hasParts.toAreLocalParts.areRestrictions.isRegular fun i => (D.slice i).isRegular
    · exact D'.hasParts.toAreLocalParts.areRestrictions.isRegular fun i => (D'.slice i).isRegular
  have hV' : P.IsCylindrical V := hP.isCylindrical.of_parts (Sum.rec (fun _ => rfl) fun _ => rfl)
    hV.map_eq areLocalParts
  obtain ⟨o', h1, h2⟩ := (hV.isAtEnds hP.isFormOf).exists_isOrientedBy (r := Sum.elim r r') hN
    (Bordism.eq_of_order_eq hr hr') hV'
    (d := fun e => (Sum.elim D.slice D'.slice e).degree)
    (Sum.rec (fun i => (D.symmetry i).degree_inl) fun k => (D'.symmetry k).degree_inl)
    (o₀ := fun e => (Sum.elim D.slice D'.slice e).signs)
    (Sum.rec (fun i => (D.symmetry i).isGivenBy) fun k => (D'.symmetry k).isGivenBy)
  refine ⟨o', h1, h2, fun x B B' A hx hA hs hA' => ?_⟩
  obtain rfl : x = Sum.rec (fun i => D.hasParts.restrictClass i ⟦B⟧)
      fun k => D'.hasParts.restrictClass k ⟦B'⟧ := QuaternionBundle.Ends.eq_of_mem_withLimits hx
    ((hV.withLimits_eq (fun _ => rfl) fun _ => rfl).ge hA)
  exact SliceDatum.NormalSigns.HasParts.ArePartSigns.sgn_eq (D := sliceSigns D.signs D'.signs)
    (DP := Bordism.normalSigns D.symmetry D'.symmetry) (r := Sum.elim r r') (h := D.hasParts)
    (h' := D'.hasParts) (x := sliceClasses ⟦B⟧ ⟦B'⟧) hV.map_inl hV.map_inr (fun _ => rfl)
    (fun _ => rfl) he he' hr hr' hN' hN (CobordismData.isAtEnds hP.isFormOf) hP.isCylindrical hV'
    hP.isInvariant h1.isInvariant hP.isOrientedBy h2 hA hs.isField hA'

end FarTopology.Excision.CobordismData
