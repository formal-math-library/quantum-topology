/-
Instantons over the cobordisms of the instanton homology of webs as solutions over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.FamilyNumber
import Canon.Lemmas.FurtherProofs.Webs.CobordismIndex

/-!
# Instantons over foams as solutions over an orbifold

The bundle of a marked connection over a cobordism with data of the instanton homology of webs is a
bundle over an orbifold with ends.  The connections with critical limits on the ends are the
one-forms over the orbifold with limits, up to gauge transformations.  The instantons among them are
the solutions of the equation over the orbifold.

## Main results

* `InstantonWeb.CylinderCobordism.isSolution_read_iff`: the solutions.
* `InstantonWeb.CylinderCobordism.isRegular_read_iff`: the regular ones.
* `InstantonWeb.CylinderCobordism.exists_read_mem_withLimits`,
  `InstantonWeb.CylinderCobordism.exists_hasLimits`: the limits.
-/

open scoped Manifold ContDiff
open Set GaugeAnalysis FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace InstantonWeb

section Problem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] [CompleteSpace Φ]

/-- Regular connections have the dimension zero, and the linearised problem is onto. -/
private theorem isRegular_iff {P : Problem F.theory Λ Φ} {z : Λ × (M → FormSpace)} :
    P.IsRegular z ↔ P.HasDimension z 0 ∧ ∀ L, P.IsLinearization z L → Function.Surjective L := by
  refine ⟨fun h => ⟨h.hasDimension, fun L hL => ?_⟩, fun ⟨⟨L, hL, hF, h1⟩, h2⟩ => ?_⟩
  · obtain ⟨_, hL', e, rfl⟩ := h
    exact hL.eq hL' ▸ e.surjective
  · have h3 : FiniteDimensional ℝ L.toLinearMap.ker := hF.finite_ker
    rw [LinearMap.index_of_surjective (f := L.toLinearMap) (h2 L hL), Nat.cast_eq_zero,
      Submodule.finrank_eq_zero] at h1
    exact ⟨L, hL, .ofBijective L h1 (LinearMap.range_eq_top.2 (h2 L hL)), rfl⟩

end Problem

section Terms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {K U w : Set M}
  {A : BifoldAtlas 3 I M K} {η : CollarPerturbation A U w} {g : BifoldMetric A}
  {π : Perturbation A U w} {P : BifoldBundle A} {L : SpinLift P (U \ (K ∪ w))} {s : ℝ}

/-- The term far out. -/
theorem CollarPerturbation.term_eq_gradient (h : η.cutoff s = 1 ∧ η.bump s = 0) :
    η.term g π L s = π.gradient g L := funext₃ fun C i x => funext fun μ => by
  have h0 (T : End3) : (0 : ℝ) • T = 0 := zero_smul ℝ T
  simp [CollarPerturbation.term, h, h0]

/-- The term near the compact part. -/
theorem CollarPerturbation.term_eq_zero (h : η.cutoff s = 0 ∧ η.bump s = 0) (C : FrameOneForm A) :
    η.term g π L s C = 0 := funext₃ fun i x μ => by
  have h0 (T : End3) : (0 : ℝ) • T = 0 := zero_smul ℝ T
  simp [CollarPerturbation.term, h, h0]

end Terms

namespace CylinderCobordism

attribute [local instance] borel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] {S U w S' U' w' : Set M}
  {a : FloerData (𝓡 3) S U w} {b : FloerData (𝓡 3) S' U' w'} {S₄ U₄ w₄ : Set (ℝ × M)}
  (X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄)
  (ha : ∀ i, Convex ℝ (a.atlas.domain i)) (hb : ∀ i, Convex ℝ (b.atlas.domain i))
  {α : MarkedConnection a.atlas U w} {β : MarkedConnection b.atlas U' w'}
  {c : MarkedConnection X.atlas U₄ w₄}

local instance : BorelSpace M := ⟨rfl⟩

section Nonempty

variable [Nonempty M] (hX : ∀ i, Convex ℝ (X.atlas.domain i))
  (hα : X.left.IsAsymptotic c α (Iic (-1))) (hβ : X.right.IsAsymptotic c β (Ici 2))
  {T : SliceTerm (markedSlice a.metric a.isOriented ha α).quaternions}
  {T' : SliceTerm (markedSlice b.metric b.isOriented hb β).quaternions}
  (hT : IsTermOf a.metric a.isOriented ha a.perturbation α.spin α.isConnection T)
  (hT' : IsTermOf b.metric b.isOriented hb b.perturbation β.spin β.isConnection T')
  {δ : ℝ} (hδ : 0 < δ)
  (h0 : ∀ s ≤ δ, X.leftEnd.cutoff s = 0 ∧ X.leftEnd.bump s = 0 ∧
    X.rightEnd.cutoff s = 0 ∧ X.rightEnd.bump s = 0)
  (m : (X.bifoldEnds ha hb hα hβ).Model X.isOriented hX (X.sliceTerm ha hb T T') δ)
  {B : {B // c.bundle.IsConnection B}} {α₁ : {A // α.bundle.IsConnection A}}
  {β₁ : {A // β.bundle.IsConnection A}}
  (h : X.HasLimits (c.withForm B, α.withForm α₁, β.withForm β₁))

include hT hT' h in
/-- **Connections with critical limits** have limits over the orbifold. -/
theorem exists_read_mem_withLimits : (∃ K, ∀ x, ‖m.read (B.1 - m.form) x‖ ≤ K) ∧
    ∃ Y : ∀ e, {Y // (X.sliceTerm ha hb T T' e).IsCritical Y},
      (∀ e, (Y e).1 = toForm (X.slices ha hb α β e).metric (X.slices ha hb α β e).convex_domain
        (X.endForm ha hb α β α₁.1 β₁.1 e - (X.slices ha hb α β e).form)) ∧
          m.read (B.1 - m.form) ∈ m.ends.withLimits fun e => ⟦Y e⟧ := by
  let Y (e) : {Y // (X.sliceTerm ha hb T T' e).IsCritical Y} :=
    ⟨toForm (X.slices ha hb α β e).metric (X.slices ha hb α β e).convex_domain
      (X.endForm ha hb α β α₁.1 β₁.1 e - (X.slices ha hb α β e).form), match e with
        | .inl _ => (isCritical_toForm_iff _ _ _ α.isConnection hT α₁.2).2 h.1
        | .inr _ => (isCritical_toForm_iff _ _ _ β.isConnection hT' β₁.2).2 h.2.1⟩
  have h1 := m.read_mem_withLimits B.2 (α := X.endForm ha hb α β α₁.1 β₁.1)
    (fun e => match e with | .inl _ => α₁.2 | .inr _ => β₁.2) (X := Y) (fun _ => rfl) one_pos
      ((X.forall_isExpSmall_iff ha hb).2 ⟨h.2.2.1.2.2.2, h.2.2.2.2.2.2⟩)
  exact ⟨h1.1, Y, fun _ => rfl, h1.2⟩

variable {Q : Family m.bundle Unit} (hQ1 : Q.metric () = 1)
  (hQt : m.IsTermOf (Q.term ()) (X.endTerm ha hb α β))

include hT hT' hδ h0 hQ1 hQt h in
/-- **Instantons** are solutions over the orbifold. -/
theorem isSolution_read_iff : (Q.problem fun _ _ => ()).IsSolution ((), m.read (B.1 - m.form)) ↔
    X.IsInstanton (c.withForm B, α.withForm α₁, β.withForm β₁) := by
  have h1 := X.isInstanton_withForm_iff ha hb hα hβ B α₁ β₁
  have h2 : m.bundle.IsSolution (Q.term ()) (m.read (B.1 - m.form)) ↔
      (X.bifoldEnds ha hb hα hβ).Solves (X.endTerm ha hb α β) B.1 :=
    m.isSolution_read_iff hδ.le hQt (fun e t C ht => match e with
      | .inl _ => CollarPerturbation.term_eq_zero (by
          obtain ⟨h, h', -, -⟩ := h0 (-t) (by linarith [show -1 * t ≤ 0 + δ from ht])
          exact ⟨h, h'⟩) C
      | .inr _ => CollarPerturbation.term_eq_zero (by
          obtain ⟨-, -, h, h'⟩ := h0 (t - 1) (by linarith [show 1 * t ≤ 1 + δ from ht])
          exact ⟨h, h'⟩) C)
      (fun e t C hC => match e with
      | .inl _ => isOneForm_add (isOneForm_smul _ (isOneForm_gradient _ _ _ hC))
          (isOneForm_smul _ (isOneForm_gradient _ _ _ hC))
      | .inr _ => isOneForm_add (isOneForm_smul _ (isOneForm_gradient _ _ _ hC))
          (isOneForm_smul _ (isOneForm_gradient _ _ _ hC))) B.2
  have h3 := (X.exists_read_mem_withLimits ha hb hX hα hβ hT hT' m h).1
  rw [Family.isSolution_problem_iff _ fun x => by rw [hQ1]; rfl, and_iff_left h3, h2]
  exact ⟨fun h4 => h1.2 ⟨⟨h.1, h.2.1⟩, h4,
    (X.forall_isExpSmall_iff ha hb).2 ⟨h.2.2.1.2.2.2, h.2.2.2.2.2.2⟩⟩, fun h4 => (h1.1 h4).2.1⟩

include hT hT' hδ h0 hQ1 hQt h in
/-- **Regular solutions** over the orbifold are instantons of index zero which are regular. -/
theorem isRegular_read_iff (hTr : T.IsRegular) (hTr' : T'.IsRegular) :
    (Q.problem fun _ _ => ()).IsRegular ((), m.read (B.1 - m.form)) ↔
      X.HasIndex (c.withForm B, α.withForm α₁, β.withForm β₁) 0 ∧
        X.IsRegular (c.withForm B, α.withForm α₁, β.withForm β₁) := by
  rw [isRegular_iff, X.hasIndex_withForm_iff ha hb hX hα hβ hT hT' hTr hTr' hδ h0 m hQ1 hQt h]
  refine and_congr_right fun h1 => ⟨fun h2 => ?_, fun h2 L hL =>
    (X.isRegular_withForm_iff ha hb hX hα hβ hT hT' hTr hTr' hδ h0 m hQ1 hQt h hL).1 h2⟩
  obtain ⟨L, hL, -⟩ := h1
  exact (X.isRegular_withForm_iff ha hb hX hα hβ hT hT' hTr hTr' hδ h0 m hQ1 hQt h hL).2 (h2 L hL)

end Nonempty

/-- **Solutions with limits** over the orbifold are connections with critical limits after a gauge
transformation. -/
theorem exists_hasLimits [ConnectedSpace M] {hX : ∀ i, Convex ℝ (X.atlas.domain i)}
    {hα : X.left.IsAsymptotic c α (Iic (-1))} {hβ : X.right.IsAsymptotic c β (Ici 2)}
    {T : SliceTerm (markedSlice a.metric a.isOriented ha α).quaternions}
    {T' : SliceTerm (markedSlice b.metric b.isOriented hb β).quaternions}
    (hT : IsTermOf a.metric a.isOriented ha a.perturbation α.spin α.isConnection T)
    (hT' : IsTermOf b.metric b.isOriented hb b.perturbation β.spin β.isConnection T')
    (hTr : T.IsRegular) (hTr' : T'.IsRegular) {δ : ℝ} (hδ : 0 ≤ δ)
    (m : (X.bifoldEnds ha hb hα hβ).Model X.isOriented hX (X.sliceTerm ha hb T T') δ)
    {Q : (Bifold X.atlas → FormSpace) → Bifold X.atlas → FormSpace}
    (hQt : m.IsTermOf Q (X.endTerm ha hb α β)) {A : Bifold X.atlas → FormSpace}
    (hA : m.bundle.IsSolution Q A)
    {x : ∀ e, ((X.slices ha hb α β e).datum (X.sliceTerm ha hb T T' e)).CriticalClass}
    (hx : A ∈ m.ends.withLimits x) : ∃ (B : {B // c.bundle.IsConnection B})
      (α₁ : {A // α.bundle.IsConnection A}) (β₁ : {A // β.bundle.IsConnection A}),
        X.HasLimits (c.withForm B, α.withForm α₁, β.withForm β₁) ∧
          m.bundle.IsGaugeEquivalent A (m.read (B.1 - m.form)) ∧
            ∃ Y : ∀ e, {Y // (X.sliceTerm ha hb T T' e).IsCritical Y},
              (∀ e, (Y e).1 = toForm (X.slices ha hb α β e).metric
                (X.slices ha hb α β e).convex_domain
                  (X.endForm ha hb α β α₁.1 β₁.1 e - (X.slices ha hb α β e).form)) ∧
                x = fun e => ⟦Y e⟧ := by
  have hM (e) : ConnectedSpace (X.slices ha hb α β e).Space :=
    match e with | .inl _ | .inr _ => inferInstanceAs (ConnectedSpace M)
  have hc := X.collar_leftEnd
  have hc' := X.collar_rightEnd
  obtain ⟨_, -, hc⟩ := hc
  obtain ⟨_, -, hc'⟩ := hc'
  let v : ∀ e, FrameOneForm (X.slices ha hb α β e).atlas →
      FrameOneForm (X.slices ha hb α β e).atlas
    | .inl _ => a.perturbation.gradient a.metric α.spin
    | .inr _ => b.perturbation.gradient b.metric β.spin
  have h1 := hQt.isSliceTermAfter hδ (v := v)
    (fun e => match e with | .inl _ => hT | .inr _ => hT') (le_max_left 0 X.reach)
      fun e t ht => match e with
      | .inl _ => CollarPerturbation.term_eq_gradient ((hc (-t)).2 (by
          linarith [show 0 + δ + max 0 X.reach < -1 * t from ht,
            le_max_right 0 X.reach]))
      | .inr _ => CollarPerturbation.term_eq_gradient ((hc' (t - 1)).2 (by
          linarith [show 1 + δ + max 0 X.reach < 1 * t from ht,
            le_max_right 0 X.reach]))
  have h2 := m.exists_tendsTo (fun e => match e with | .inl _ => hTr | .inr _ => hTr')
    hA.isConnection hx (fun e => ⟨_, (h1 e).isSolutionAfter hA⟩) one_pos
  obtain ⟨u, hu, B, hB, hBA, Y, γ, hY, hγ, hBγ⟩ := h2
  have h3 := (X.forall_isExpSmall_iff ha hb).1 hBγ
  exact ⟨⟨B, hB⟩, ⟨γ (.inl 0), (hγ (.inl 0)).1⟩, ⟨γ (.inr 0), (hγ (.inr 0)).1⟩, ⟨
    (isCritical_toForm_iff _ _ _ α.isConnection hT (hγ (.inl 0)).1).1
      ((hγ (.inl 0)).2 ▸ (Y (.inl 0)).2), (isCritical_toForm_iff _ _ _ β.isConnection hT'
        (hγ (.inr 0)).1).1 ((hγ (.inr 0)).2 ▸ (Y (.inr 0)).2), ⟨hα.1, hα.2.1, hα.2.2.1, h3.1⟩,
          hβ.1, hβ.2.1, hβ.2.2.1, h3.2⟩, ⟨u, hu, hBA.symm⟩, Y, fun
            | .inl 0 => (hγ (.inl 0)).2
            | .inr 0 => (hγ (.inr 0)).2, funext fun e => (hY e).symm⟩

end CylinderCobordism

end InstantonWeb
