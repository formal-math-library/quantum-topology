/-
The linearised equation of instantons on the cobordisms of the instanton homology of webs.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsSobolev
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Hessian
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PerturbationTerm
import Canon.Lemmas.FurtherProofs.Webs.CobordismEnds

/-!
# The index of instantons over foams

The bundle of a marked connection over a cobordism with data of the instanton homology of webs is a
bundle over an orbifold with ends.  The linearised equation at a connection with critical limits has
the same index over both, and it is onto over both or over none.

## Main results

* `InstantonWeb.CylinderCobordism.hasIndex_withForm_iff`: the index.
* `InstantonWeb.CylinderCobordism.isRegular_withForm_iff`: regular connections.
* `InstantonWeb.CylinderCobordism.exists_isSobolevOperator_withForm`: the equation between Sobolev
  completions.
-/

open scoped Manifold ContDiff
open Set GaugeAnalysis FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace InstantonWeb.CylinderCobordism

attribute [local instance] borel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [Nonempty M]

local instance : BorelSpace M := ⟨rfl⟩

section Slice

variable {K U w : Set M} {A : BifoldAtlas 3 (𝓡 3) M K} {g : BifoldMetric A} {ho : A.IsOriented}
  {hA : ∀ i, Convex ℝ (A.domain i)} {c : MarkedConnection A U w}
  {π : InstantonWeb.Perturbation A U w}
  {S : SliceTerm (markedSlice g ho hA c).quaternions}

/-- The derivative of the gradient of a perturbation as that of a slice term. -/
private theorem isDerivOf (hS : IsTermOf g ho hA π c.spin c.isConnection S) :
    (markedSlice g ho hA c).IsDerivOf S (π.gradientDeriv g c.spin) := fun C b hC hb => by
  have h1 := S.isConnection_deriv (isConnection_toForm g ho hA c.isConnection
    (isOneForm_sub hC c.isConnection)) (isConnection_toForm g ho hA c.isConnection hb)
  rw [gradientDeriv_eq g ho hA c.isConnection hS hC hb]
  exact ⟨isOneForm_ofForm g ho hA c.isConnection h1.1, (toForm_ofForm g hA c.bundle h1.2).symm⟩

variable (g ho hA π c) in
/-- The gradient of a perturbation as a slice term. -/
private theorem exists_isTermOf : ∃ S : SliceTerm (markedSlice g ho hA c).quaternions,
    (markedSlice g ho hA c).IsTermOf S (π.gradient g c.spin) ∧
      (markedSlice g ho hA c).IsDerivOf S (π.gradientDeriv g c.spin) :=
  let ⟨S, _, hS⟩ := exists_isSmoothTerm g ho hA π c.spin c.isConnection
  ⟨S, hS, isDerivOf hS⟩

end Slice

variable {S U w S' U' w' : Set M} {a : FloerData (𝓡 3) S U w}
  {b : FloerData (𝓡 3) S' U' w'} {S₄ U₄ w₄ : Set (ℝ × M)}
  (X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄)
  (ha : ∀ i, Convex ℝ (a.atlas.domain i)) (hb : ∀ i, Convex ℝ (b.atlas.domain i))
  {α : MarkedConnection a.atlas U w} {β : MarkedConnection b.atlas U' w'}
  {c : MarkedConnection X.atlas U₄ w₄}

/-- The derivatives of the terms on the two ends. -/
private def endDeriv (α : MarkedConnection a.atlas U w) (β : MarkedConnection b.atlas U' w') :
    ∀ e, ℝ → FrameOneForm (X.slices ha hb α β e).atlas →
      FrameOneForm (X.slices ha hb α β e).atlas → FrameOneForm (X.slices ha hb α β e).atlas
  | .inl _ => fun t => X.leftEnd.termDeriv a.metric a.perturbation α.spin (-t)
  | .inr _ => fun t => X.rightEnd.termDeriv b.metric b.perturbation β.spin (t - 1)

section Ends

variable (hα : X.left.IsAsymptotic c α (Iic (-1))) (hβ : X.right.IsAsymptotic c β (Ici 2))
  (B : {B // c.bundle.IsConnection B}) (α₁ : {A // α.bundle.IsConnection A})
  (β₁ : {A // β.bundle.IsConnection A})

private theorem variations_eq : X.variations (c.withForm B, α.withForm α₁, β.withForm β₁) =
    (X.bifoldEnds ha hb hα hβ).variations 1 :=
  Set.ext fun u => and_congr_right fun _ => (X.forall_isExpSmall_iff ha hb (f := fun e t =>
    (timePart ((X.bifoldEnds ha hb hα hβ).index e) u t,
      slicePart ((X.bifoldEnds ha hb hα hβ).index e) u t))).symm

private theorem obstructions_eq : X.obstructions (c.withForm B, α.withForm α₁, β.withForm β₁) =
    (X.bifoldEnds ha hb hα hβ).obstructions 1 :=
  have h {p q r s : Prop} : p ∧ q ∧ r ∧ s ↔ (p ∧ q ∧ r) ∧ s := by rw [and_assoc, and_assoc]
  Set.ext fun v => (and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    (X.forall_isExpSmall_iff ha hb (f := fun e t =>
      (fun i x => v.1 ((X.bifoldEnds ha hb hα hβ).index e i) (timeCons t x),
        timeContraction ((X.bifoldEnds ha hb hα hβ).index e) v.2 t))).symm).trans h

private theorem solvesLinearized_iff {u : FrameOneForm X.atlas}
    {v : FrameZeroForm X.atlas × FrameTwoForm X.atlas} :
    X.SolvesLinearized (c.withForm B, α.withForm α₁, β.withForm β₁) u v ↔
      (X.bifoldEnds ha hb hα hβ).SolvesLinearized (X.endDeriv ha hb α β) B.1 u v := by
  refine and_congr_right fun _ => and_congr
    (forall₃_congr fun i z _ => imp_congr_left (X.fst_mem_Icc_iff ha hb hα hβ)) (Iff.symm ?_)
  refine forall_times_iff.trans (and_congr ⟨fun h i t ht => h t ht i, fun h t ht i => h i t ht⟩
    ⟨fun h i t ht => h t ht i, fun h t ht i => h i t ht⟩)

end Ends

variable (hX : ∀ i, Convex ℝ (X.atlas.domain i)) (hα : X.left.IsAsymptotic c α (Iic (-1)))
  (hβ : X.right.IsAsymptotic c β (Ici 2))
  {T : SliceTerm (markedSlice a.metric a.isOriented ha α).quaternions}
  {T' : SliceTerm (markedSlice b.metric b.isOriented hb β).quaternions}
  (hT : IsTermOf a.metric a.isOriented ha a.perturbation α.spin α.isConnection T)
  (hT' : IsTermOf b.metric b.isOriented hb b.perturbation β.spin β.isConnection T')
  (hTr : T.IsRegular) (hTr' : T'.IsRegular) {δ : ℝ} (hδ : 0 < δ)
  (h0 : ∀ s ≤ δ, X.leftEnd.cutoff s = 0 ∧ X.leftEnd.bump s = 0 ∧
    X.rightEnd.cutoff s = 0 ∧ X.rightEnd.bump s = 0)
  (m : (X.bifoldEnds ha hb hα hβ).Model X.isOriented hX (X.sliceTerm ha hb T T') δ)
  {Q : Family m.bundle Unit} (hQ1 : Q.metric () = 1)
  (hQt : m.IsTermOf (Q.term ()) (X.endTerm ha hb α β)) {B : {B // c.bundle.IsConnection B}}
  {α₁ : {A // α.bundle.IsConnection A}} {β₁ : {A // β.bundle.IsConnection A}}
  (h : X.HasLimits (c.withForm B, α.withForm α₁, β.withForm β₁))
include hT hT' hTr hTr' hδ h0 hQ1 hQt h

/-- The linearised equation over the cobordism and over the orbifold. -/
private theorem hasIndex_and : ((∀ d, (X.bifoldEnds ha hb hα hβ).HasIndex (X.endDeriv ha hb α β)
      B.1 1 d ↔ (Q.problem fun _ _ => ()).HasDimension ((), m.read (B.1 - m.form)) d) ∧
    ∀ L, (Q.problem fun _ _ => ()).IsLinearization ((), m.read (B.1 - m.form)) L →
      ((∀ y ∈ (X.bifoldEnds ha hb hα hβ).obstructions 1, ∃ u ∈
        (X.bifoldEnds ha hb hα hβ).variations 1, (X.bifoldEnds ha hb hα hβ).SolvesLinearized
          (X.endDeriv ha hb α β) B.1 u y) ↔ Function.Surjective L)) ∧
    (∀ u ∈ oneForms c.bundle ⊓ compactForms X.atlas _, ∃ y ∈ selfDualPairs X.metric c.bundle ⊓
      (compactForms X.atlas _).prod (compactForms X.atlas _),
        (X.bifoldEnds ha hb hα hβ).SolvesLinearized (X.endDeriv ha hb α β) B.1 u y) ∧
    ∃ r > 0, ∀ χ : ℝ × M → ℝ, m.ends.IsExponent r χ → ∀ k,
      ∃ (E F : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
        (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (_ : CompleteSpace F) (L : E →L[ℝ] F),
        IsSobolevOperator k X.metric c.bundle ((X.bifoldEnds ha hb hα hβ).IsNormSet 1)
          (fun x => Real.exp (χ x))
          ((X.bifoldEnds ha hb hα hβ).SolvesLinearized (X.endDeriv ha hb α β) B.1) L ∧
        L.IsFredholm ∧ (∀ d, (X.bifoldEnds ha hb hα hβ).HasIndex (X.endDeriv ha hb α β) B.1 1 d ↔
          L.toLinearMap.index = d) ∧
        ((∀ y ∈ (X.bifoldEnds ha hb hα hβ).obstructions 1, ∃ u ∈
          (X.bifoldEnds ha hb hα hβ).variations 1, (X.bifoldEnds ha hb hα hβ).SolvesLinearized
            (X.endDeriv ha hb α β) B.1 u y) ↔ Function.Surjective L) := by
  have hR := exists_isTermOf a.metric a.isOriented ha α X.leftEnd.auxiliary
  have hR' := exists_isTermOf b.metric b.isOriented hb β X.rightEnd.auxiliary
  obtain ⟨R, hR, hR₁⟩ := hR
  obtain ⟨R', hR', hR₁'⟩ := hR'
  let φ : Fin 1 ⊕ Fin 1 → ℝ → ℝ := Sum.elim (fun _ t => X.leftEnd.cutoff (-t))
    fun _ t => X.rightEnd.cutoff (t - 1)
  let ψ : Fin 1 ⊕ Fin 1 → ℝ → ℝ := Sum.elim (fun _ t => X.leftEnd.bump (-t))
    fun _ t => X.rightEnd.bump (t - 1)
  let v : ∀ e, FrameOneForm (X.slices ha hb α β e).atlas →
      FrameOneForm (X.slices ha hb α β e).atlas
    | .inl _ => a.perturbation.gradient a.metric α.spin
    | .inr _ => b.perturbation.gradient b.metric β.spin
  let v' : ∀ e, FrameOneForm (X.slices ha hb α β e).atlas →
      FrameOneForm (X.slices ha hb α β e).atlas
    | .inl _ => X.leftEnd.auxiliary.gradient a.metric α.spin
    | .inr _ => X.rightEnd.auxiliary.gradient b.metric β.spin
  let v₁ : ∀ e, FrameOneForm (X.slices ha hb α β e).atlas →
      FrameOneForm (X.slices ha hb α β e).atlas → FrameOneForm (X.slices ha hb α β e).atlas
    | .inl _ => a.perturbation.gradientDeriv a.metric α.spin
    | .inr _ => b.perturbation.gradientDeriv b.metric β.spin
  let v₁' : ∀ e, FrameOneForm (X.slices ha hb α β e).atlas →
      FrameOneForm (X.slices ha hb α β e).atlas → FrameOneForm (X.slices ha hb α β e).atlas
    | .inl _ => X.leftEnd.auxiliary.gradientDeriv a.metric α.spin
    | .inr _ => X.rightEnd.auxiliary.gradientDeriv b.metric β.spin
  have h1 : X.endTerm ha hb α β = fun e t C => φ e t • v e C + ψ e t • v' e C :=
    funext fun | .inl _ => rfl | .inr _ => rfl
  have h2 : X.endDeriv ha hb α β = fun e t C c => φ e t • v₁ e C c + ψ e t • v₁' e C c :=
    funext fun | .inl _ => rfl | .inr _ => rfl
  have hc := X.collar_leftEnd
  have hc' := X.collar_rightEnd
  obtain ⟨_, -, hc⟩ := hc
  obtain ⟨_, -, hc'⟩ := hc'
  rw [h1] at hQt
  simp only [h2]
  let N := X.slices ha hb α β
  let S := X.sliceTerm ha hb T T'
  have h3 (e) : (N e).IsTermOf (S e) (v e) := match e with | .inl _ => hT | .inr _ => hT'
  have h4 (e) : (N e).IsTermOf (X.sliceTerm ha hb R R' e) (v' e) :=
    match e with | .inl _ => hR | .inr _ => hR'
  have h5 (e) : (N e).IsDerivOf (S e) (v₁ e) :=
    match e with | .inl _ => isDerivOf hT | .inr _ => isDerivOf hT'
  have h6 (e) : (N e).IsDerivOf (X.sliceTerm ha hb R R' e) (v₁' e) :=
    match e with | .inl _ => hR₁ | .inr _ => hR₁'
  have h7 (e) : ContDiff ℝ ∞ (φ e) := match e with
    | .inl _ => X.leftEnd.contDiff.1.comp contDiff_neg
    | .inr _ => X.rightEnd.contDiff.1.comp (contDiff_id.sub contDiff_const)
  have h8 (e) : ContDiff ℝ ∞ (ψ e) := match e with
    | .inl _ => X.leftEnd.contDiff.2.comp contDiff_neg
    | .inr _ => X.rightEnd.contDiff.2.comp (contDiff_id.sub contDiff_const)
  have h9 (e t) (ht : (Sum.elim (fun _ => -1) fun _ => 1 : _ → ℝ) e * t ≤
      (Sum.elim (fun _ => 0) fun _ => 1 : _ → ℝ) e + δ) : φ e t = 0 ∧ ψ e t = 0 := by
    rcases e with e | e
    · obtain ⟨h, h', -, -⟩ := h0 (-t) (by linarith [show -1 * t ≤ 0 + δ from ht])
      exact ⟨h, h'⟩
    · obtain ⟨-, -, h, h'⟩ := h0 (t - 1) (by linarith [show 1 * t ≤ 1 + δ from ht])
      exact ⟨h, h'⟩
  have h10 (e t) (ht : (Sum.elim (fun _ => 0) fun _ => 1 : _ → ℝ) e + δ + X.reach ≤
      (Sum.elim (fun _ => -1) fun _ => 1 : _ → ℝ) e * t) : φ e t = 1 ∧ ψ e t = 0 := by
    rcases e with e | e
    · exact (hc (-t)).2 (by linarith [show 0 + δ + X.reach ≤ -1 * t from ht])
    · exact (hc' (t - 1)).2 (by linarith [show 1 + δ + X.reach ≤ 1 * t from ht])
  have h11 (e) : (S e).IsRegular := match e with | .inl _ => hTr | .inr _ => hTr'
  have h12 (e) : (N e).bundle.IsConnection (X.endForm ha hb α β α₁.1 β₁.1 e) :=
    match e with | .inl _ => α₁.2 | .inr _ => β₁.2
  have h13 (e) : (S e).IsCritical (toForm (N e).metric (N e).convex_domain
      (X.endForm ha hb α β α₁.1 β₁.1 e - (N e).form)) := match e with
    | .inl _ => (isCritical_toForm_iff _ _ _ α.isConnection hT α₁.2).2 h.1
    | .inr _ => (isCritical_toForm_iff _ _ _ β.isConnection hT' β₁.2).2 h.2.1
  have h14 : (X.bifoldEnds ha hb hα hβ).TendsTo B.1 (X.endForm ha hb α β α₁.1 β₁.1) 1 :=
    (X.forall_isExpSmall_iff ha hb).2 ⟨h.2.2.1.2.2.2, h.2.2.2.2.2.2⟩
  exact ⟨⟨fun d => m.hasIndex_iff hδ.le h3 h4 h5 h6 h7 h8 h9 h10 hQ1 hQt h11 B.2 h12 h13 one_pos
    h14, fun L => m.forall_exists_solvesLinearized_iff hδ.le h3 h4 h5 h6 h7 h8 h9 h10 hQ1 hQt h11
      B.2 h12 h13 one_pos h14⟩, m.exists_isSobolevOperator hδ.le h3 h4 h5 h6 h7 h8 h9 h10 hQ1 hQt
        h11 B.2 h12 h13 one_pos h14⟩

/-- **The index** over the cobordism and over the orbifold. -/
theorem hasIndex_withForm_iff {d : ℤ} : X.HasIndex (c.withForm B, α.withForm α₁, β.withForm β₁) d ↔
    (Q.problem fun _ _ => ()).HasDimension ((), m.read (B.1 - m.form)) d := by
  rw [← (X.hasIndex_and ha hb hX hα hβ hT hT' hTr hTr' hδ h0 m hQ1 hQt h).1.1, HasIndex,
    and_iff_right h]
  simp only [X.variations_eq ha hb hα hβ, X.obstructions_eq ha hb hα hβ,
    X.solvesLinearized_iff ha hb hα hβ]
  rfl

/-- **Regular connections** over the cobordism and over the orbifold. -/
theorem isRegular_withForm_iff {L}
    (hL : (Q.problem fun _ _ => ()).IsLinearization ((), m.read (B.1 - m.form)) L) :
    X.IsRegular (c.withForm B, α.withForm α₁, β.withForm β₁) ↔ Function.Surjective L := by
  rw [← (X.hasIndex_and ha hb hX hα hβ hT hT' hTr hTr' hδ h0 m hQ1 hQt h).1.2 L hL, IsRegular]
  simp only [X.variations_eq ha hb hα hβ, X.obstructions_eq ha hb hα hβ,
    X.solvesLinearized_iff ha hb hα hβ]

/-- **The linearised equation between Sobolev completions** over the cobordism, in each order and
with each small weight. -/
theorem exists_isSobolevOperator_withForm :
    (∀ u ∈ oneForms c.bundle ⊓ compactForms X.atlas _, ∃ y ∈ selfDualPairs X.metric c.bundle ⊓
      (compactForms X.atlas _).prod (compactForms X.atlas _),
        X.SolvesLinearized (c.withForm B, α.withForm α₁, β.withForm β₁) u y) ∧
    ∃ r > 0, ∀ χ : ℝ × M → ℝ, m.ends.IsExponent r χ → ∀ k,
      ∃ (E F : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
        (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (_ : CompleteSpace F) (L : E →L[ℝ] F),
        IsSobolevOperator k X.metric c.bundle ((X.bifoldEnds ha hb hα hβ).IsNormSet 1)
          (fun x => Real.exp (χ x))
          (X.SolvesLinearized (c.withForm B, α.withForm α₁, β.withForm β₁)) L ∧
        L.IsFredholm ∧ (∀ d, X.HasIndex (c.withForm B, α.withForm α₁, β.withForm β₁) d ↔
          L.toLinearMap.index = d) ∧
        (X.IsRegular (c.withForm B, α.withForm α₁, β.withForm β₁) ↔ Function.Surjective L) := by
  have h1 : X.SolvesLinearized (c.withForm B, α.withForm α₁, β.withForm β₁) =
      (X.bifoldEnds ha hb hα hβ).SolvesLinearized (X.endDeriv ha hb α β) B.1 :=
    funext₂ fun u y => propext (X.solvesLinearized_iff ha hb hα hβ B α₁ β₁)
  simp only [HasIndex, and_iff_right h, IsRegular, X.variations_eq ha hb hα hβ,
    X.obstructions_eq ha hb hα hβ, h1]
  exact (X.hasIndex_and ha hb hX hα hβ hT hT' hTr hTr' hδ h0 m hQ1 hQt h).2

end InstantonWeb.CylinderCobordism
