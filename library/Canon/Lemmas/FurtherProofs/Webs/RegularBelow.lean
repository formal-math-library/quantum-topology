/-
Good data on the cobordisms of the instanton homology of webs are regular over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ChangedMarking
import Canon.Lemmas.FurtherProofs.Orbifold.Official.RelativeTerm
import Canon.Lemmas.FurtherProofs.Webs.InstantonSolutions

/-!
# Good data on foams are regular over orbifolds

Let the data of the instanton homology of webs on a cobordism be good: the instantons of small index
are regular.  Then the solutions over the orbifold with the bundle of a marked connection are
regular, and so are those on all bundles which are the same on the ends and where the bundle is
marked, since these are bundles of marked connections too.

## Main results

* `InstantonWeb.CylinderCobordism.isRegularTo_of_isGoodUpTo`: one bundle.
* `InstantonWeb.CylinderCobordism.exists_model_eq`: the other ones belong to marked connections.
* `InstantonWeb.CylinderCobordism.isRegularBelow`: they are regular too.
-/

open scoped Manifold ContDiff
open Set GaugeAnalysis FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace InstantonWeb.CylinderCobordism

attribute [local instance] borel

section Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

/-- The linearised problem at a field is onto if it is at a gauge equivalent one. -/
private theorem exists_isLinearization_of_isGaugeEquivalent {P : Problem F.theory Λ Φ}
    (hP : P.IsGaugeInvariant) {l : Λ} {A B : M → FormSpace} (hA : F.theory.IsField A)
    (hB : F.theory.IsField B) (h : F.IsGaugeEquivalent A B) {L} (hL : P.IsLinearization (l, A) L) :
    ∃ L', P.IsLinearization (l, B) L' ∧ (Function.Surjective L' → Function.Surjective L) := by
  obtain ⟨g, rfl⟩ := QuaternionBundle.exists_boundedGaugeGroup hA hB h
  have h1 := hL.gaugeTransform hP hA g⁻¹
  rw [show (fun x => ((g⁻¹).1.1 x)⁻¹) = g.1.1 from funext fun x => inv_inv _] at h1
  exact ⟨_, h1, fun h2 => (EquivLike.surjective_comp (Problem.conjugateVariation Λ g⁻¹).symm _).1
    ((EquivLike.comp_surjective _ (Problem.conjugateValue Φ (g⁻¹).1)).1 h2)⟩

end Gauge

section Marking

variable {M : Type*} [TopologicalSpace M] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  {S₄ U₄ w₄ : Set (ℝ × M)} {A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod I) (ℝ × M) S₄} {S U w : Set M}
  {A₃ : BifoldAtlas 3 I M S} {g : BifoldMetric A} {g₃ : BifoldMetric A₃} {T T' : Set ℝ}
  {e : ProductEnd g g₃ T} {c c' : MarkedConnection A U₄ w₄} {α : MarkedConnection A₃ U w}

/-- A marked connection on another bundle with the same marking on an end and with a form which does
not depend on the time. -/
private theorem isAsymptotic_of_spin (h : e.IsAsymptotic c α T')
    (hP : IsPullBack c'.bundle α.bundle T e.index) {K : Set (ℝ × M)}
    (hK : ∀ p : ℝ × M, p.1 ∈ T → p ∉ K)
    (h1 : ∀ p ∈ c.spin.pieces, Disjoint (A.chart p.1 '' A.domain p.1) K → p ∈ c'.spin.pieces)
    (h2 : ∀ p ∈ c.spin.pieces, Disjoint (A.chart p.1 '' A.domain p.1) K → ∀ q ∈ c.spin.pieces,
      Disjoint (A.chart q.1 '' A.domain q.1) K → c'.spin.lift p q = c.spin.lift p q) {O : Set ℝ}
    (hO : IsOpen O) (hT' : T' ⊆ O) (h3 : ∀ t ∈ O, timePart e.index c'.form t = 0 ∧
      slicePart e.index c'.form t = α.form) : e.IsAsymptotic c' α T' := by
  have hK' (i) : Disjoint (A.chart (e.index i) '' A.domain (e.index i)) K := by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [e.domain_index] at hz
    have h4 := e.chart_index i _ hz.1 _ hz.2
    rw [show timeCons (z 0) (spacePart z) = z from timeEquiv.apply_symm_apply z] at h4
    exact h4 ▸ hK _ hz.1
  refine ⟨hP, fun p hp => h1 _ (h.2.1 p hp) (hK' _), fun p hp q hq x hx y hy hxy t ht => ?_,
    GaugeAnalysis.WebProductCylinder.isExpSmall_congr hO hT' (u := fun _ => 0) (fun t ht i x _ => ?_)
      ⟨1, one_pos, fun i C _ _ k => ⟨0, fun t _ x _ => ⟨by simp, fun μ => by simp⟩⟩⟩⟩
  · rw [h2 _ (h.2.1 p hp) (hK' _) _ (h.2.1 q hq) (hK' _)]
    exact h.2.2.1 p hp q hq x hx y hy hxy t ht
  · have h4 : e.oneFormPath c'.form t - ((0 : FrameZeroForm A₃), α.form) = 0 :=
      sub_eq_zero.2 (Prod.ext (h3 t ht).1 (h3 t ht).2)
    rw [h4]
    exact ⟨rfl, fun _ => rfl⟩

end Marking

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] {S U w S' U' w' : Set M}
  {a : FloerData (𝓡 3) S U w} {b : FloerData (𝓡 3) S' U' w'} {S₄ U₄ w₄ : Set (ℝ × M)}
  (X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄)
  (ha : ∀ i, Convex ℝ (a.atlas.domain i)) (hb : ∀ i, Convex ℝ (b.atlas.domain i))
  {α : MarkedConnection a.atlas U w} {β : MarkedConnection b.atlas U' w'}
  {c : MarkedConnection X.atlas U₄ w₄}

local instance : BorelSpace M := ⟨rfl⟩

variable (hX : ∀ i, Convex ℝ (X.atlas.domain i)) {k : ℤ} (hg : X.IsGoodUpTo k)
  (hα : X.left.IsAsymptotic c α (Iic (-1))) (hβ : X.right.IsAsymptotic c β (Ici 2))
  {T : SliceTerm (markedSlice a.metric a.isOriented ha α).quaternions}
  {T' : SliceTerm (markedSlice b.metric b.isOriented hb β).quaternions}
  (hT : IsTermOf a.metric a.isOriented ha a.perturbation α.spin α.isConnection T)
  (hT' : IsTermOf b.metric b.isOriented hb b.perturbation β.spin β.isConnection T')
  (hTr : T.IsRegular) (hTr' : T'.IsRegular) {δ : ℝ} (hδ : 0 < δ)
  (h0 : ∀ s ≤ δ, X.leftEnd.cutoff s = 0 ∧ X.leftEnd.bump s = 0 ∧
    X.rightEnd.cutoff s = 0 ∧ X.rightEnd.bump s = 0)
  (m : (X.bifoldEnds ha hb hα hβ).Model X.isOriented hX (X.sliceTerm ha hb T T') δ)
  {Q : Family m.bundle Unit} (hQ1 : Q.metric () = 1)
  (hQt : m.IsTermOf (Q.term ()) (X.endTerm ha hb α β))

include hg hT hT' hTr hTr' hδ h0 hQ1 hQt in
/-- **Good data** are regular over the orbifold. -/
theorem isRegularTo_of_isGoodUpTo
    (x : ∀ e, ((X.slices ha hb α β e).datum (X.sliceTerm ha hb T T' e)).CriticalClass) :
    (Q.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ m.ends.withLimits x} k := by
  rintro ⟨⟨⟩, A⟩ ⟨hz, hx⟩ L hL hF hk
  have hC := m.bundle.theory.isCondition_of_subsingleton fun (_ : Unit) _ => ()
  have hP := Q.isGaugeInvariant_problem hC
  have h1 := X.exists_hasLimits ha hb hT hT' hTr hTr' hδ.le m hQt
    ((Family.isSolution_problem_iff _ fun x => by rw [hQ1]; rfl).1 hz).1 hx
  obtain ⟨B, α₁, β₁, h, hAB, -⟩ := h1
  have h2 : m.bundle.theory.IsField (m.read (B.1 - m.form)) :=
    ⟨m.isConnection_read (isOneForm_sub B.2 m.isConnection),
      (X.exists_read_mem_withLimits ha hb hX hα hβ hT hT' m h).1⟩
  have h3 := (X.isSolution_read_iff ha hb hX hα hβ hT hT' hδ h0 m h hQ1 hQt).1
    (Family.isSolution_of_isGaugeEquivalent hC hz h2 hAB)
  have h4 := exists_isLinearization_of_isGaugeEquivalent hP hz.isField h2 hAB hL
  obtain ⟨L', hL', h4⟩ := h4
  exact h4 ((X.isRegular_withForm_iff ha hb hX hα hβ hT hT' hTr hTr' hδ h0 m hQ1 hQt h hL').1
    (hg _ h3 L.toLinearMap.index hk
      ((X.hasIndex_withForm_iff ha hb hX hα hβ hT hT' hTr hTr' hδ h0 m hQ1 hQt h).2
        (.of_isGaugeEquivalent hP hz.isField h2 hAB ⟨L, hL, hF, rfl⟩))))

/-- **Bundles which are the same as that of a marked connection** on the ends and where it is marked
are those of other marked connections. -/
theorem exists_model_eq (hδ : 0 ≤ δ) {C : Set (Bifold X.atlas)}
    (hCT : ∀ p : ℝ × M, p.1 < 0 ∨ 1 < p.1 → p ∈ (C : Set (ℝ × M)))
    (hCU : U₄ ⊆ (C : Set (ℝ × M))) (hCm : ∀ x, 0 < m.ends.time x → x ∈ C)
    {T₁ : MetricFrame 𝓘(ℝ, Coord 4) (Bifold X.atlas) 4} {F₁ : QuaternionBundle T₁}
    (h : F₁.IsRelative m.bundle C) :
    ∃ (c₁ : MarkedConnection X.atlas U₄ w₄) (hα₁ : X.left.IsAsymptotic c₁ α (Iic (-1)))
      (hβ₁ : X.right.IsAsymptotic c₁ β (Ici 2))
      (m₁ : (X.bifoldEnds ha hb hα₁ hβ₁).Model X.isOriented hX (X.sliceTerm ha hb T T') δ),
      (⟨m₁.frame, m₁.bundle, m₁.ends⟩ : (T₁ : MetricFrame 𝓘(ℝ, Coord 4) (Bifold X.atlas) 4) ×
        (F : QuaternionBundle T₁) × F.Ends (fun e => (X.slices ha hb α β e).datum
          (X.sliceTerm ha hb T T' e)) (Sum.elim (fun _ => -1) fun _ => 1)) =
            ⟨T₁, F₁, h.ends m.ends hCm⟩ := by
  have hCD (e) (p : ℝ × (X.slices ha hb α β e).Space)
      (hp : (Sum.elim (fun _ => 0) fun _ => 1 : _ → ℝ) e <
        (Sum.elim (fun _ => -1) fun _ => 1 : _ → ℝ) e * p.1) :
      ((X.bifoldEnds ha hb hα hβ).collar e p : ℝ × M) ∈ (C : Set (ℝ × M)) := by
    rcases e with e | e
    · exact hCT p (.inl (by linarith [show 0 < -1 * p.1 from hp]))
    · exact hCT p (.inr (by linarith [show 1 < 1 * p.1 from hp]))
  obtain ⟨K, P₁, τ, hP₁, m₁, hKC, hτ, h2⟩ := m.exists_isIsoOff hδ hCD hCm h
  -- a marked connection on the bundle
  have h3 := ((X.bifoldEnds ha hb hα hβ).withBundle hP₁).exists_isConstantAfter X.isOriented hX
    m₁.isConnection (half_pos one_pos)
  obtain ⟨B, hB, hBc⟩ := h3
  have h4 := hτ.exists_isMarking (disjoint_left.2 fun p hp hpK => disjoint_left.1 hKC hpK (hCU hp))
    c.isMarking
  obtain ⟨L, hL, -, hL1, hL2⟩ := h4
  have hK {p : ℝ × M} (hp : p.1 < 0 ∨ 1 < p.1) : p ∉ K :=
    fun hpK => disjoint_left.1 hKC hpK (hCT p hp)
  refine ⟨⟨P₁, B, hB, L, hL⟩, ?_, ?_, m₁, h2⟩
  · refine isAsymptotic_of_spin hα (fun i j x y hx hy hxy t ht =>
      hP₁ (.inl 0) i j x y hx hy hxy t ?_) (fun p hp => hK (.inl hp)) hL1 hL2
        (O := Iio (-(1 / 2))) isOpen_Iio (Iic_subset_Iio.2 (by norm_num))
          fun t ht => hBc (.inl 0) t ?_
    · show 0 < -1 * t
      linarith [show t < 0 from ht]
    · show 0 + 1 / 2 < -1 * t
      linarith [show t < -(1 / 2) from ht]
  · refine isAsymptotic_of_spin hβ (fun i j x y hx hy hxy t ht =>
      hP₁ (.inr 0) i j x y hx hy hxy t ?_) (fun p hp => hK (.inr hp)) hL1 hL2
        (O := Ioi (1 + 1 / 2)) isOpen_Ioi (Ici_subset_Ioi.2 (by norm_num))
          fun t ht => hBc (.inr 0) t ?_
    · show 1 < 1 * t
      linarith [show 1 < t from ht]
    · show 1 + 1 / 2 < 1 * t
      linarith [show 1 + 1 / 2 < t from ht]

include hg hT hT' hTr hTr' hδ h0 hQ1 hQt in
/-- **Good data** are regular on all bundles which are the same on the ends and where the bundle is
marked. -/
theorem isRegularBelow {C : Set (Bifold X.atlas)} (hC : IsClosed C)
    (hCT : ∀ p : ℝ × M, p.1 < 0 ∨ 1 < p.1 → p ∈ (C : Set (ℝ × M)))
    (hCU : U₄ ⊆ (C : Set (ℝ × M))) (hQC : Q.IsWithin C) :
    Q.IsRegularBelow m.ends C univ k := by
  have hCm (x : Bifold X.atlas) (hx : 0 < m.ends.time x) : x ∈ C := by
    obtain ⟨e, p, hp, rfl⟩ := m.ends.isEndSystem.exists_map_eq hx
    have hp' := ((m.ends.endAt e).mem_source_map p).1 hp
    have h1 := (X.bifoldEnds ha hb hα hβ).sign_mul_time δ e p.1
    refine (congrArg (· ∈ (C : Set (ℝ × M))) (m.map_eq e p hp')).mpr ?_
    rcases e with e | e
    · have h2 : 0 < -1 * p.1 := hp'
      have h3 : -1 * _ = -1 * p.1 + (0 + δ) := h1
      exact hCT _ (.inl (show (X.bifoldEnds ha hb hα hβ).time δ _ _ < 0 by linarith))
    · have h2 : 0 < 1 * p.1 := hp'
      have h3 : 1 * _ = 1 * p.1 + (1 + δ) := h1
      exact hCT _ (.inr (show 1 < (X.bifoldEnds ha hb hα hβ).time δ _ _ by linarith))
  refine ⟨hC, hCm, hQC, fun {T₁ F₁} h x => ?_⟩
  obtain ⟨c₁, h5, h6, m₁, h2⟩ := X.exists_model_eq ha hb hX hα hβ m hδ.le hCT hCU hCm h
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h2
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h2)
  have h2 := eq_of_heq h2
  have h7 := X.isRegularTo_of_isGoodUpTo ha hb hX hg h5 h6 hT hT' hTr hTr' hδ h0 m₁
    (Q := h.carryFamily hC hQC) (congrArg h.isIdentification_frame.carryMetric hQ1)
      (hQt.carryFamily hδ.le hC hQC hCm h h2) x
  rw [← h2]
  exact h7.mono fun z hz => hz.1

end InstantonWeb.CylinderCobordism
