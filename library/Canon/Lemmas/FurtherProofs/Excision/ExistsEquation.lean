/-
The equation of a cobordism over its orbifold exists.
-/
import Canon.Lemmas.FurtherProofs.Excision.CobordismEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Components.OfficialTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ComponentSolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Official.RegularClasses

/-!
# The equation of a cobordism exists

The equation of a cobordism with data of singular instanton homology is a family over its orbifold.
The terms on the ends make it a sliced equation there.

## Main definition

* `FarTopology.Excision.CobordismData.endGradient`: the perturbations of the two ends.

## Main results

* `FarTopology.Excision.CobordismData.exists_sliceTerms`: the terms of the slices.
* `FarTopology.Excision.CobordismData.isSliceTermAfter`: far out the equation is that of the slices.
* `FarTopology.Excision.CobordismData.exists_isEquation`: the equation exists.
* `FarTopology.Excision.CobordismData.exists_isTermOf`: its perturbation as one term.
-/

open scoped Manifold ContDiff
open Set InstantonWeb
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FarTopology.Excision.CobordismData

section Slice

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K w : Set M} {A : BifoldAtlas 3 (𝓡 3) M K}

/-- Far out only the perturbation of the end is left. -/
private theorem term_eq_gradient (η : EndTerm A w) (g : BifoldMetric A)
    (π : InstantonWeb.Perturbation A univ w) {P : BifoldBundle A}
    (L : SpinLift P (univ \ (K ∪ w))) {s : ℝ} (hs : 1 ≤ s) : η.term g π L s = π.gradient g L :=
  funext₃ fun B i x => funext fun μ => by
    have h0 (T : End3) : (0 : ℝ) • T = 0 := zero_smul ℝ T
    simp [EndTerm.term, η.far s hs, h0]

attribute [local instance] borel

variable [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [Nonempty M]

local instance : BorelSpace M := ⟨rfl⟩

variable {g : BifoldMetric A} {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)}
  {π : InstantonWeb.Perturbation A univ w} {α : MarkedConnection A univ w}

/-- The slice term of a perturbation is local. -/
private theorem isLocal {S : SliceTerm (markedSlice g ho hA α).quaternions}
    (h : (markedSlice g ho hA α).IsTermOf S (π.gradient g α.spin)) : S.IsLocal :=
  IsTermOf.isLocal h

variable (g ho hA π α) in
/-- The slice term of a perturbation. -/
private theorem exists_sliceTerm : ∃ S : SliceTerm (markedSlice g ho hA α).quaternions,
    (markedSlice g ho hA α).IsTermOf S (π.gradient g α.spin) ∧ S.IsSmoothTerm ∧ S.IsLocal ∧
      ∀ n, IsGoodUpTo g π n → S.IsRegular := by
  obtain ⟨S, hS, hSt⟩ := exists_isSmoothTerm g ho hA π α.spin α.isConnection
  exact ⟨S, hSt, hS.1, hSt.isLocal, fun n hn => isRegular hSt hn⟩

end Slice

section Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {P : Family F Unit}

/-- Families which are cylindrical for the components of the slices. -/
private theorem isCylindrical_of_components (hP : P.IsCylindrical W.components) {R : ℝ}
    (h : ∀ k, (W.toEnd k).IsSliceTermAfter (P.term ()) R) : P.IsCylindrical W where
  isStraight := hP.isStraight
  isAdapted := by
    obtain ⟨R', hR'⟩ := (P.isCompact_core.image W.isEndSystem.contMDiff.continuous).bddAbove
    refine ⟨max (max R 0) R', fun k A hA t y ht => ?_⟩
    obtain ⟨ht, ht'⟩ := max_lt_iff.1 ht
    obtain ⟨ht, ht0⟩ := max_lt_iff.1 ht
    refine (P.term_eq_of_notMem () fun hx => ?_).symm.trans (h k A hA t y ht)
    exact ht'.not_ge ((W.isEndSystem.apply_map k (t, y)
      (((W.endAt k).mem_source_map _).2 ht0)).ge.trans (hR' (mem_image_of_mem _ hx)))
  exists_isLocalOver := hP.exists_isLocalOver

end Ends

variable {X X' : TwistedLink} [Nonempty X.Y] [Nonempty X'.Y] {φ : AddSubgroup (signClasses X.Y)}
  {φ' : AddSubgroup (signClasses X'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'} {left : ℝ × X.Y → W}
  {right : ℝ × X'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  (E : CobordismData a b left right S₄ w₄ φ₄)
  (α : MarkedConnection a.atlas univ X.curve) (β : MarkedConnection b.atlas univ X'.curve)

/-- The gradients of the perturbations at the two ends. -/
def endGradient : ∀ e, FrameOneForm (E.slices α β e).atlas → FrameOneForm (E.slices α β e).atlas
  | .inl _ => a.perturbation.gradient a.metric α.spin
  | .inr _ => b.perturbation.gradient b.metric β.spin

/-- **The terms of the slices** at the two ends of a cobordism. -/
theorem exists_sliceTerms : ∃ S : ∀ e, SliceTerm (E.slices α β e).quaternions, ∀ e,
    (E.slices α β e).IsTermOf (S e) (E.endGradient α β e) ∧ (S e).IsSmoothTerm ∧ (S e).IsLocal ∧
      (S e).IsRegular := by
  obtain ⟨S, h1, h2, h3, h4⟩ :=
    exists_sliceTerm a.metric a.bifold.isOriented E.convex_left a.perturbation α
  obtain ⟨S', h1', h2', h3', h4'⟩ :=
    exists_sliceTerm b.metric b.bifold.isOriented E.convex_right b.perturbation β
  exact ⟨fun | .inl _ => S | .inr _ => S', fun
    | .inl _ => ⟨h1, h2, h3, h4 _ a.isGood⟩
    | .inr _ => ⟨h1', h2', h3', h4' _ b.isGood⟩⟩

variable {E α β} {c : MarkedConnection E.atlas univ w₄}
  {hα : E.leftEnd.IsAsymptotic c α (Iic (-2))} {hβ : E.rightEnd.IsAsymptotic c β (Ici 2)}
  {S : ∀ e, SliceTerm (E.slices α β e).quaternions} {δ : ℝ} [LindelofSpace W]
  {m : (E.bifoldEnds hα hβ).Model E.isOriented E.isConvex S δ}

/-- The equation is that of the slices far out. -/
theorem isSliceTermAfter (hδ : 0 ≤ δ)
    (hS : ∀ e, (E.slices α β e).IsTermOf (S e) (E.endGradient α β e))
    {R : (Bifold E.atlas → FormSpace) → Bifold E.atlas → FormSpace}
    (hR : m.IsTermOf R (E.endTerm α β)) (e : Fin 1 ⊕ Fin 1) :
    (m.ends.toEnd e).IsSliceTermAfter R 2 := by
  refine hR.isSliceTermAfter hδ hS zero_le_two (fun e t ht => ?_) e
  rcases e with e | e
  · exact term_eq_gradient _ _ _ _ (s := -t - 2) (by linarith [show 1 + δ + 2 < -1 * t from ht])
  · exact term_eq_gradient _ _ _ _ (s := t - 2) (by linarith [show 1 + δ + 2 < 1 * t from ht])

variable (m) in
/-- **The equation of a cobordism over its orbifold** exists. -/
theorem exists_isEquation [MeasurableSpace W] [BorelSpace W] (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (hS : ∀ e, (E.slices α β e).IsTermOf (S e) (E.endGradient α β e)) :
    ∃ P : Family m.bundle Unit, IsEquation m P ∧ P.IsSlicedAfter m.ends.components 0 (1 - δ) ∧
      ((∀ e, (S e).IsSmoothTerm) → P.fixedTerm.IsSmoothTerm ∧ IsEmpty P.Index) := by
  obtain ⟨Q₁, hQ₁, h1, hl₁, -⟩ :=
    exists_sliceTerm a.metric a.bifold.isOriented E.convex_left E.leftTerm.auxiliary α
  obtain ⟨Q₂, hQ₂, h2, hl₂, -⟩ :=
    exists_sliceTerm b.metric b.bifold.isOriented E.convex_right E.rightTerm.auxiliary β
  obtain ⟨δ₁, hδ₁, h3⟩ := E.leftTerm.cutoff_near
  obtain ⟨δ₂, hδ₂, h4⟩ := E.rightTerm.cutoff_near
  let S' : ∀ e, SliceTerm (E.slices α β e).quaternions
    | .inl _ => Q₁
    | .inr _ => Q₂
  let v' : ∀ e, FrameOneForm (E.slices α β e).atlas → FrameOneForm (E.slices α β e).atlas
    | .inl _ => E.leftTerm.auxiliary.gradient a.metric α.spin
    | .inr _ => E.rightTerm.auxiliary.gradient b.metric β.spin
  let φ : Fin 1 ⊕ Fin 1 → ℝ → ℝ
    | .inl _ => fun t => E.leftTerm.cutoff (-t - 2)
    | .inr _ => fun t => E.rightTerm.cutoff (t - 2)
  let ψ : Fin 1 ⊕ Fin 1 → ℝ → ℝ
    | .inl _ => fun t => E.leftTerm.bump (-t - 2)
    | .inr _ => fun t => E.rightTerm.bump (t - 2)
  have h5 (e) (t : ℝ) (ht : Sum.elim (fun _ => -1) (fun _ => 1) e * t ≤ 1 + δ + (1 - δ)) :
      φ e t = 0 ∧ ψ e t = 0 := by
    rcases e with e | e
    · have h5 : -t - 2 ≤ 0 := by linarith [show -1 * t ≤ 1 + δ + (1 - δ) from ht]
      exact ⟨h3 _ (h5.trans hδ₁.le), E.leftTerm.bump_near _ h5⟩
    · have h5 : t - 2 ≤ 0 := by linarith [show 1 * t ≤ 1 + δ + (1 - δ) from ht]
      exact ⟨h4 _ (h5.trans hδ₂.le), E.rightTerm.bump_near _ h5⟩
  have h6 (e) (t : ℝ) (ht : 1 + δ + (2 - δ) ≤ Sum.elim (fun _ => -1) (fun _ => 1) e * t) :
      φ e t = 1 ∧ ψ e t = 0 := by
    rcases e with e | e
    · exact E.leftTerm.far _ (by linarith [show 1 + δ + (2 - δ) ≤ -1 * t from ht])
    · exact E.rightTerm.far _ (by linarith [show 1 + δ + (2 - δ) ≤ 1 * t from ht])
  obtain ⟨P, hP, hPc, hPs, hPt, hPS⟩ := m.exists_family_components (S' := S')
    (Sum.rec (fun i => isLocal (hS (.inl i))) fun i => isLocal (hS (.inr i)))
    (Sum.rec (fun _ => hl₁) fun _ => hl₂) (v' := v') hδ hS (Sum.rec (fun _ => hQ₁) fun _ => hQ₂)
    (φ := φ) (ψ := ψ)
    (Sum.rec (fun _ => E.leftTerm.contDiff.1.comp (contDiff_id.neg.sub contDiff_const)) fun _ =>
      E.rightTerm.contDiff.1.comp (contDiff_id.sub contDiff_const))
    (Sum.rec (fun _ => E.leftTerm.contDiff.2.comp (contDiff_id.neg.sub contDiff_const)) fun _ =>
      E.rightTerm.contDiff.2.comp (contDiff_id.sub contDiff_const)) (sub_pos.2 hδ') h5 h6
  have hPt' : m.IsTermOf (P.term ()) (E.endTerm α β) := by
    convert hPt using 1
    exact funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  exact ⟨P, ⟨hP, hPt', isCylindrical_of_components hPc (isSliceTermAfter hδ hS hPt')⟩, hPs,
    fun h => hPS h (Sum.rec (fun _ => h1) fun _ => h2)⟩

/-- **The perturbation** of this equation, if the terms of the slices are smooth. -/
theorem exists_isTermOf [MeasurableSpace W] [BorelSpace W] (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (hS : ∀ e, (E.slices α β e).IsTermOf (S e) (E.endGradient α β e))
    (hS' : ∀ e, (S e).IsSmoothTerm) :
    ∃ P : FurtherProofs.Orbifold.Perturbation m.bundle, m.IsTermOf P.toFun (E.endTerm α β) := by
  obtain ⟨P, hP, -, h⟩ := exists_isEquation m hδ hδ' hS
  obtain ⟨-, h⟩ := h hS'
  refine ⟨P.fixedTerm, ?_⟩
  convert hP.isTermOf using 1
  exact funext₂ fun A x => by
    rw [Family.term, Finset.univ_eq_empty, Finset.sum_empty, add_zero]

end FarTopology.Excision.CobordismData

end
