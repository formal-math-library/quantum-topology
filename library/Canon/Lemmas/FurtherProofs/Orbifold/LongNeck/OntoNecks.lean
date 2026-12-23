/-
Solutions on longer and longer necks at which the linearised problem is onto.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.OntoPieces
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.OntoTransforms
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.InnerPairs

/-!
# Linearised problems which are onto on longer and longer necks

On longer and longer necks let solutions lose nothing.  If the linearised problems are onto at their
limits on both halves, then in the end they are onto at the solutions.

## Main result

* `FurtherProofs.Orbifold.LongNeck.IsStretching.eventually_surjective_linearization`
-/

open scoped NNReal Quaternion Topology
open Set Filter Function MeasureTheory
open FurtherProofs.InstantonKnot (exists_eventually_forall ImaginaryForm surjective_beside
  toForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I₁ L] [MeasurableSpace L] [BorelSpace L] [T2Space L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {R : Type*} [TopologicalSpace R]
  [OrbifoldSpace I₂ R] [MeasurableSpace R] [BorelSpace R] [T2Space R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {E' : Type} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*}
  [Finite κ] [Finite κ'] {K : η → SliceDatum J} {N : κ → SliceDatum J}
  {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ} {Λ' Λ'' Φ' Φ'' : Type*}
  [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ'] [NormedAddCommGroup Λ'']
  [NormedSpace ℝ Λ''] [FiniteDimensional ℝ Λ''] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ']
  [FiniteDimensional ℝ Φ'] [NormedAddCommGroup Φ''] [NormedSpace ℝ Φ''] [FiniteDimensional ℝ Φ'']
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')} {Q' : Family F' Λ'}
  {Q'' : Family F'' Λ''} {c' : Λ' → (L → FormSpace) → Φ'} {c'' : Λ'' → (R → FormSpace) → Φ''}
  {z' : Λ' × (L → FormSpace)} {z'' : Λ'' × (R → FormSpace)}

section Sums

variable [Finite η] {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, OrbifoldSpace I (M i)] [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
  [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)}
  {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} {Q : ∀ i, Family (F i) (Λ' × Λ'')}
  {c : ∀ i, Λ' × Λ'' → (M i → FormSpace) → Φ' × Φ''} {z : ∀ i, (Λ' × Λ'') × (M i → FormSpace)}
  {x : ∀ i, (Λ' × Λ'') × (F i).imaginaryForms.jets}

/-- In the end the linearised problem is onto at sums of glued solutions and of small forms. -/
private theorem LongNeck.IsStretching.eventually_surjective_of_isTranslate
    (h : IsStretching l X W' W'' W Q' Q'' Q c' c'' c) (hz' : (Q'.problem c').IsSolution z')
    (hz'' : (Q''.problem c'').IsSolution z'') (h' : Surjective ((Q'.problem c').linearization z'))
    (h'' : Surjective ((Q''.problem c'').linearization z'')) (hab : W'.AreMatched W'' z'.2 z''.2)
    (hx : Tendsto (fun i => ‖x i‖) l (𝓝 0)) (hz : ∀ᶠ i in l,
      (F i).theory.IsTranslate ((z'.1, z''.1), (X i).glue z'.2 z''.2) (x i) (z i) ∧
        (F i).theory.IsField (z i).2) :
    ∀ᶠ i in l, Surjective (((Q i).problem (c i)).linearization (z i)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact eventually_bot
  have i₀ := l.nonempty_of_neBot.some
  obtain ⟨C', hC'⟩ := W'.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨C'', hC''⟩ := W''.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨D', hD'⟩ := Family.exists_isLinearization (P := Q') h.isCondition_left hz'.isField
    (F'.imaginaryForms.isEmbedded hC')
  obtain ⟨D'', hD''⟩ := Family.exists_isLinearization (P := Q'') h.isCondition_right hz''.isField
    (F''.imaginaryForms.isEmbedded hC'')
  rw [hD'.linearization_eq] at h'
  rw [hD''.linearization_eq] at h''
  have h2 := h.isSplitting hz' hz'' hab hx hz hD' hD''
    (D := fun i => ((Q i).problem (c i)).linearization (z i)) (h.eventually_isLinearization hz)
  have h3 := (isExhausting_pieces (ImaginaryForm 4) X h.tendsto
    (X i₀).isNeckTime_left.contMDiff.continuous.measurable
    (X i₀).isNeckTime_right.contMDiff.continuous.measurable
    (fun i => (h.isGluedProblem i).left.isIdentification_imaginaryForms)
    fun i => (h.isGluedProblem i).right.isIdentification_imaginaryForms).extend (U := Λ' × Λ'')
      (W := Φ' × Φ'')
  exact (h3.eventually_surjective h2 (surjective_beside
    (h'.comp (ContinuousLinearEquiv.prodComm ℝ F'.imaginaryForms.jets Λ').surjective)
    (h''.comp (ContinuousLinearEquiv.prodComm ℝ F''.imaginaryForms.jets Λ'').surjective))).mono
      fun i hi => Surjective.of_comp hi

/-- Small zeros of the equation with gauge fixing are solutions at which the linearised problem is
onto. -/
private theorem LongNeck.IsStretching.exists_forall_surjective
    (h : IsStretching l X W' W'' W Q' Q'' Q c' c'' c) (hz' : (Q'.problem c').IsSolution z')
    (hz'' : (Q''.problem c'').IsSolution z'') (h' : Surjective ((Q'.problem c').linearization z'))
    (h'' : Surjective ((Q''.problem c'').linearization z'')) (hab : W'.AreMatched W'' z'.2 z''.2)
    (hC' : ∃ C, F'.HasGap z'.2 C) (hC'' : ∃ C, F''.HasGap z''.2 C)
    {S : ∀ i, (Λ' × Λ'') × (F i).imaginaryForms.jets →
      Lp (ImaginaryForm 4) 2 (T i).volume × (Φ' × Φ'')}
    (hS : ∀ᶠ i in l,
      ((Q i).problem (c i)).IsSliceMap ((z'.1, z''.1), (X i).glue z'.2 z''.2) (S i)) :
    ∃ ρ > 0, ∀ᶠ i in l, ∀ x, ‖x‖ ≤ ρ → S i x = 0 → ∀ z,
      (F i).theory.IsTranslate ((z'.1, z''.1), (X i).glue z'.2 z''.2) x z →
        ((Q i).problem (c i)).IsSolution z ∧
          Surjective (((Q i).problem (c i)).linearization z) := by
  refine exists_eventually_forall fun l' hl hx h0 => ?_
  obtain ⟨z, hz⟩ := (skolem (P := fun (x : Σ i, (Λ' × Λ'') × (F i).imaginaryForms.jets) z =>
    (F x.1).theory.IsTranslate ((z'.1, z''.1), (X x.1).glue z'.2 z''.2) x.2 z ∧
      ((Q x.1).problem (c x.1)).IsSolution z)).1 (((h.comp hl).eventually_exists_isSolution hz' hz''
        hab hC' hC'' (x := fun x => x.2) hx (S := fun x => S x.1) (hl.eventually hS) h0).mono
          fun x ⟨w, hw, hi, _⟩ => ⟨_, ⟨w, hw, rfl⟩, hi⟩)
  filter_upwards [hz, (h.comp hl).eventually_surjective_of_isTranslate hz' hz'' h' h'' hab hx
    (hz.mono fun _ hi => ⟨hi.1, hi.2.isField⟩)] with x hz hs z₂ hz₂
  rw [← hz.1.eq hz₂]
  exact ⟨hz.2, hs⟩

end Sums

section Half

variable {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

omit [I.Boundaryless] [Finite κ] [T2Space M] in
/-- **Subsequences** of connections with a calm limit. -/
theorem QuaternionBundle.Ends.IsCalmLimit.comp {σ : ℝ}
    {W : F.Ends (Sum.elim K N) (Sum.elim (fun _ => σ) ε)} {s : M → ℝ} {ι ι' : Type*} {l : Filter ι}
    {r : ι → ℝ} {A : ι → M → FormSpace} {B : M → FormSpace}
    {x : ∀ k, (Sum.elim K N k).CriticalClass} (h : W.IsCalmLimit l r A B x s) {l' : Filter ι'}
    {ψ : ι' → ι} (hψ : Tendsto ψ l' l) :
    W.IsCalmLimit l' (fun i => r (ψ i)) (fun i => A (ψ i)) B x s where
  isConnection i := h.isConnection (ψ i)
  isConnection_limit := h.isConnection_limit
  mem_withLimits := h.mem_withLimits
  exists_isSolutionAfter := h.exists_isSolutionAfter
  exists_equation := h.exists_equation.imp fun _ hR c => hψ.eventually (hR c)
  exists_lintegral_le e he := (h.exists_lintegral_le e he).imp fun _ hR c => hψ.eventually (hR c)
  isQuiet t _ hδ := hψ.eventually (h.isQuiet t hδ)

variable {W : F.Ends N ε} {P : Family F Λ'} {C : Λ' → (M → FormSpace) → Φ'}
  {z : Λ' × (M → FormSpace)} {x : ∀ k, (N k).CriticalClass}

omit [FiniteDimensional ℝ Φ'] in
/-- Transforms of a solution at which the linearised problem is onto, with limits at the ends. -/
private theorem surjective_of_isAsymptotic (hP : P.IsCylindrical W) (hC : F.theory.IsCondition C)
    (hN : ∀ k, (N k).IsMorse)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hz : (P.problem C).IsSolution z) (hx : z.2 ∈ W.withLimits x)
    (hs : Surjective ((P.problem C).linearization z)) {A : M → FormSpace}
    (hA : F.IsGaugeEquivalent z.2 A) {B : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hB : W.IsAsymptotic A B) : (P.problem C).IsSolution (z.1, A) ∧
      Surjective ((P.problem C).linearization (z.1, A)) ∧ ∃ a, F.HasGap A a := by
  obtain ⟨h, B', -, -, h'⟩ := Ends.exists_isCritical_of_isSolution hP hC hN hz hx hA hB
  obtain ⟨a, ha⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨D, hD⟩ := Family.exists_isLinearization (P := P) hC hz.isField
    (F.imaginaryForms.isEmbedded ha)
  rw [hD.linearization_eq] at hs
  exact ⟨h, hD.surjective_of_isGaugeEquivalent hs (P.isGaugeInvariant_problem hC) hz.isField
    h.isField hA, W.exists_hasGap hM (fun k B _ φ hφ h0 h => (hN k).isRegular.eq_zero_of_covForm B.2
      ⟨hφ, .of_compactSpace _, h0⟩ h) h.isField.1 (W.near_subset B' h')⟩

end Half

variable [Subsingleton η] {ι : Type} {l : Ultrafilter ι} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, OrbifoldSpace I (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4}
  {F : ∀ i, QuaternionBundle (T i)} {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} {Q : ∀ i, Family (F i) (Λ' × Λ'')}
  {c : ∀ i, Λ' × Λ'' → (M i → FormSpace) → Φ' × Φ''} {z : ∀ i, (Λ' × Λ'') × (M i → FormSpace)}
  {B : ι → L → FormSpace} {B' : ι → R → FormSpace} {u : ∀ k, (Sum.elim K N k).CriticalClass}
  {v : ∀ k, (Sum.elim K N' k).CriticalClass}

/-- **Solutions on longer and longer necks which lose nothing**: the linearised problem is onto if
it is onto at the limits on both halves. -/
theorem LongNeck.IsStretching.eventually_surjective_linearization
    (h : IsStretching l X W' W'' W Q' Q'' Q c' c'' c) (hK : ∀ k, (K k).IsMorse)
    (hN : ∀ k, (N k).IsMorse) (hN' : ∀ k, (N' k).IsMorse)
    (hL : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
    (hR : ∀ U : Set R, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y)
    (hz : ∀ i, ((Q i).problem (c i)).IsSolution (z i))
    (hl : Tendsto (fun i => (z i).1) l (𝓝 (z'.1, z''.1)))
    (hB : ∀ i, (X i).HasHalves F' F'' (z i).2 (B i) (B' i))
    (hb : W'.IsCalmLimit l r B z'.2 u s) (hb' : W''.IsCalmLimit l r B' z''.2 v s')
    (huv : ∀ k, u (.inl k) = v (.inl k)) (hz' : (Q'.problem c').IsSolution z')
    (hz'' : (Q''.problem c'').IsSolution z'') (h' : Surjective ((Q'.problem c').linearization z'))
    (h'' : Surjective ((Q''.problem c'').linearization z'')) :
    ∀ᶠ i in l, Surjective (((Q i).problem (c i)).linearization (z i)) := by
  have hKN : ∀ k, (Sum.elim K N k).IsMorse := Sum.rec hK hN
  have hKN' : ∀ k, (Sum.elim K N' k).IsMorse := Sum.rec hK hN'
  have hc (k) : ConnectedSpace (Sum.elim K N k).Slice := (hKN k).connectedSpace
  have hc' (k) : ConnectedSpace (Sum.elim K N' k).Slice := (hKN' k).connectedSpace
  obtain ⟨S, l₁, hl₁, hS⟩ := exists_ultrafilter (h.tendsto.eventually_gt_atTop 2)
  have hψ : Tendsto (Subtype.val : S → ι) l₁ l := hl₁.le
  have h₁ := h.comp hψ
  rw [← hl₁, eventually_map]
  have hB₁ (i : S) (x : L) (hx : s x < r i + 1) :=
    (hB i).eventuallyEq_left x (by linarith [hS i])
  have hB₂ (i : S) (x : R) (hx : s' x < r i + 1) :=
    (hB i).eventuallyEq_right x (by linarith [hS i])
  -- the glued solutions
  obtain ⟨a, b, ha, hb₂, hab, hcl⟩ := exists_areMatched h₁.tendsto h₁.joinsEnds
    (canBeJoined_of_isCalmLimit h₁.tendsto h₁.joinsEnds (fun k => (hKN k).isRegular)
      (fun k => (hKN' k).isRegular) hB₁ hB₂ (hb.comp hψ) (hb'.comp hψ))
    (fun k => (hKN k).isRegular) (fun k => (hKN' k).isRegular) (fun i => (hz i).isField.1)
    hB₁ hB₂ huv (hb.comp hψ) (hb'.comp hψ)
  obtain ⟨C, C', hC, hC', -⟩ := id hab
  obtain ⟨hz', h', hg'⟩ := surjective_of_isAsymptotic h.isCylindrical_left h.isCondition_left hKN hL
    hz' hb.mem_withLimits h' ha hC
  obtain ⟨hz'', h'', hg''⟩ := surjective_of_isAsymptotic h.isCylindrical_right h.isCondition_right
    hKN' hR hz'' hb'.mem_withLimits h'' hb₂ hC'
  obtain ⟨S', hS'⟩ := h₁.exists_isSliceMap hz' hz'' hab
  have hS'' := hS'.mono fun _ => And.right
  obtain ⟨ρ, hρ, h1⟩ := h₁.exists_forall_surjective hz' hz'' h' h'' hab hg' hg'' hS''
  obtain ⟨_, hg'⟩ := hg'
  obtain ⟨_, hg''⟩ := hg''
  obtain ⟨δ, hδ, h2⟩ := h₁.exists_eventually_exists_zero hz' hz'' hab hS'' hg' hg''
    (δ := ⟨ρ, hρ.le⟩) hρ
  have hl' : ∀ᶠ i : S in l₁, ‖(z i).1 - (z'.1, z''.1)‖ < min ρ δ :=
    (tendsto_iff_norm_sub_tendsto_zero.1 (hl.comp hψ)).eventually_lt_const (lt_min hρ hδ)
  filter_upwards [h1, h2, hl', hcl δ hδ] with i h1 h2 hl' hcl
  obtain ⟨x, w, hx, hw, he, h0⟩ := h2 (z i) (hz i) (hl'.le.trans (min_le_right _ _)) hcl
  obtain ⟨h3, h4⟩ := h1 ((z i).1 - (z'.1, z''.1), x) (max_le (hl'.le.trans (min_le_left _ _)) hx) h0
    ((z i).1, (X i).glue a b + fun p => toForm (w p))
      ⟨w, hw, Prod.ext (add_sub_cancel _ _).symm rfl⟩
  obtain ⟨d, hd⟩ := (W i).isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨D, hD⟩ := Family.exists_isLinearization (P := Q i) (h.isCondition i) h3.isField
    ((F i).imaginaryForms.isEmbedded hd)
  rw [hD.linearization_eq] at h4
  exact hD.surjective_of_isGaugeEquivalent h4 ((Q i).isGaugeInvariant_problem (h.isCondition i))
    h3.isField (hz i).isField he.symm

end FurtherProofs.Orbifold
