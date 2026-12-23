/-
Finitely many marked bundles over a cobordism of foams carry instantons of index zero.
-/
import Canon.Lemmas.GaugeAnalysis.WebCriticalClass
import Canon.Lemmas.FurtherProofs.FoamMaps.ChangedLimits
import Canon.Lemmas.FurtherProofs.FoamMaps.JoinOn
import Canon.Lemmas.FurtherProofs.FoamMaps.MarkedSlices
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.FinitelyMany
import Canon.Lemmas.FurtherProofs.Orbifold.Official.IsomorphicModels
import Canon.Lemmas.FurtherProofs.Orbifold.Official.RegularSlice
import Canon.Lemmas.FurtherProofs.Orbifold.Official.SameEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Official.SignChart
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Bifold
import Canon.Lemmas.FurtherProofs.Webs.EndTerms
import Canon.Lemmas.FurtherProofs.Webs.MarkedRegion
import Canon.Lemmas.FurtherProofs.Webs.OfficialFamily
import Canon.Lemmas.FurtherProofs.Webs.RegularBelow
import Canon.Lemmas.FurtherProofs.Webs.StaticInstantons

/-!
# Finitely many marked bundles with instantons

The instantons of index zero on a cobordism of foams with good data live on finitely many marked
bundles, up to isomorphism.

## Main results

* `InstantonWeb.CylinderCobordism.exists_finset_of_seq`: it suffices that two of infinitely many
  marked bundles with the same limits are isomorphic.
* `InstantonWeb.CylinderCobordism.exists_models`: these marked bundles over the orbifold.
* `InstantonWeb.CylinderCobordism.exists_finset`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set InstantonWeb GaugeAnalysis GaugeAnalysis.BifoldConnection
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

section Within

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {T T' : MetricFrame I M 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ}
  {C S : Set M}

/-- A family which is carried from another bundle also lies in larger sets. -/
private theorem isWithin_carryFamily_of_subset (h : F'.IsRelative F C) (hC : IsClosed C)
    (hP : P.IsWithin C) (hS : C ⊆ S) : (h.carryFamily hC hP).IsWithin S := by
  have h1 {R : Perturbation F} (hR : R.IsWithin C) : (h.carryTerm hC hR).IsWithin S :=
    ⟨(h.support_carryTerm hC hR).trans_subset (hR.support_subset.trans hS), fun hfg x _ => by
      rw [h.majorant_carryTerm, h.majorant_carryTerm, indicator_congr fun y hy => hfg (hS hy)]⟩
  exact ⟨h1 hP.fixedTerm, fun k => h1 (hP.localTerm k)⟩

end Within

namespace InstantonWeb.CylinderCobordism

section Sequences

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {S U w S' U' w' : Set M} {a : FloerData (𝓡 3) S U w} {b : FloerData (𝓡 3) S' U' w'}
  {S₄ U₄ w₄ : Set (ℝ × M)}
  {X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄}

/-- **Finitely many marked bundles** with the limits `α` and `β` carry instantons of index zero if
two of infinitely many of them are isomorphic. -/
theorem exists_finset_of_seq {α : MarkedConnection a.atlas U w} {β : MarkedConnection b.atlas U' w'}
    (h : ∀ c : ℕ → MarkedConnection X.atlas U₄ w₄, (∀ n, X.left.IsAsymptotic (c n) α (Iic (-1))) →
      (∀ n, X.right.IsAsymptotic (c n) β (Ici 2)) →
        (∀ n, ∃ I, X.IsInstanton I ∧ X.HasIndex I 0 ∧ X.IsOn (c n) I) →
          ∃ m n, m ≠ n ∧ (c m).SameBundle (c n)) :
    ∃ s : Finset (MarkedConnection X.atlas U₄ w₄),
      (∀ c ∈ s, X.left.IsAsymptotic c α (Iic (-1)) ∧ X.right.IsAsymptotic c β (Ici 2)) ∧
      (∀ c ∈ s, ∀ c' ∈ s, c.SameBundle c' → c = c') ∧
      ∀ {c}, X.left.IsAsymptotic c α (Iic (-1)) → X.right.IsAsymptotic c β (Ici 2) →
        ∀ {I}, X.IsInstanton I → X.HasIndex I 0 → X.IsOn c I → ∃ c' ∈ s, c'.SameBundle c := by
  classical
  let R : Setoid {c : MarkedConnection X.atlas U₄ w₄ // (X.left.IsAsymptotic c α (Iic (-1)) ∧
      X.right.IsAsymptotic c β (Ici 2)) ∧ ∃ I, X.IsInstanton I ∧ X.HasIndex I 0 ∧ X.IsOn c I} :=
    ⟨fun c c' => c.1.SameBundle c'.1, fun c => .refl c.1, .symm, .trans⟩
  have hR {q q' : Quotient R} (h : q.out.1.SameBundle q'.out.1) : q = q' :=
    Quotient.out_equiv_out.1 h
  have : Finite (Quotient R) := by
    by_contra hR'
    have := not_finite_iff_infinite.1 hR'
    let f := Infinite.natEmbedding (Quotient R)
    obtain ⟨m, n, hmn, h1⟩ := h (fun n => (f n).out.1) (fun n => (f n).out.2.1.1)
      (fun n => (f n).out.2.1.2) fun n => (f n).out.2.2
    exact hmn (f.injective (hR h1))
  have := Fintype.ofFinite (Quotient R)
  refine ⟨Finset.univ.image fun q : Quotient R => q.out.1, ?_, ?_, fun {c} h1 h2 I hI h0 hc =>
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟦⟨c, ⟨h1, h2⟩, I, hI, h0, hc⟩⟧),
      Quotient.mk_out (s := R) _⟩⟩
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨q, rfl⟩
    exact q.out.2.1
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨q, rfl⟩ _ ⟨q', rfl⟩ h1
    rw [hR h1]

end Sequences

attribute [local instance] borel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
  {S U w S' U' w' : Set M} {a : FloerData (𝓡 3) S U w} {b : FloerData (𝓡 3) S' U' w'}
  {S₄ U₄ w₄ : Set (ℝ × M)}
  {X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄}
  {ha : ∀ i, Convex ℝ (a.atlas.domain i)} {hb : ∀ i, Convex ℝ (b.atlas.domain i)}
  {hX : ∀ i, Convex ℝ (X.atlas.domain i)} {C : Set (Bifold X.atlas)}
  {α : MarkedConnection a.atlas U w} {β : MarkedConnection b.atlas U' w'}

local instance : BorelSpace M := ⟨rfl⟩

section Instantons

variable {c : MarkedConnection X.atlas U₄ w₄}

/-- Instantons are solutions over the orbifold, of the same dimension. -/
private theorem exists_mem_solutions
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
    (hQt : m.IsTermOf (Q.term ()) (X.endTerm ha hb α β)) {I : X.Triple} (hI : X.IsInstanton I)
    {d : ℤ} (hd : X.HasIndex I d) (hc : X.IsOn c I) : ∃ x z, z ∈ (Q.problem fun _ _ => ()).solutions
      (m.ends.ofDimension (Q.problem fun _ _ => ()) x d) := by
  obtain ⟨B, α₁, β₁, τ, σ, σ', h1⟩ := exists_isStaticIso ha hb hα hβ hd.1.isOverEnds hc
  have h2 := h1.symm.hasIndex hd
  obtain ⟨-, x, -, hx⟩ := X.exists_read_mem_withLimits ha hb hX hα hβ hT hT' m h2.1
  exact ⟨_, ((), m.read (B.1 - m.form)), (X.isSolution_read_iff ha hb hX hα hβ hT hT' hδ h0 m h2.1
    hQ1 hQt).2 (h1.symm.isInstanton hI), hx, (X.hasIndex_withForm_iff ha hb hX hα hβ hT hT' hTr hTr'
      hδ h0 m hQ1 hQt h2.1).1 h2⟩

end Instantons

/-- **Marked bundles with instantons** of index zero, with the same limits, are bundles over the
orbifold which are the same on the ends.  They carry solutions of dimension zero of regular
equations. -/
theorem exists_models (hC : X.IsMarkedRegion C) (hg : X.IsGoodUpTo 0)
    {c : ℕ → MarkedConnection X.atlas U₄ w₄} (hα : ∀ n, X.left.IsAsymptotic (c n) α (Iic (-1)))
    (hβ : ∀ n, X.right.IsAsymptotic (c n) β (Ici 2))
    (hc : ∀ n, ∃ I, X.IsInstanton I ∧ X.HasIndex I 0 ∧ X.IsOn (c n) I) :
    ∃ (T : SliceTerm (markedSlice a.metric a.isOriented ha α).quaternions)
      (T' : SliceTerm (markedSlice b.metric b.isOriented hb β).quaternions) (δ : ℝ)
      (m : (X.bifoldEnds ha hb (hα 0) (hβ 0)).Model X.isOriented hX (X.sliceTerm ha hb T T') δ)
      (m' : ∀ n, (X.bifoldEnds ha hb (hα n) (hβ n)).Model X.isOriented hX
        (X.sliceTerm ha hb T T') δ) (Q : Family m.bundle Unit) (C₀ : Set (Bifold X.atlas))
      (hC₀ : IsClosed C₀) (hW : ∀ x, 0 < m.ends.time x → x ∈ C₀) (hQ : Q.IsWithin C₀)
      (hR : ∀ n, (m' n).bundle.IsRelative m.bundle C₀),
      IsTermOf a.metric a.isOriented ha a.perturbation α.spin α.isConnection T ∧
      IsTermOf b.metric b.isOriented hb b.perturbation β.spin β.isConnection T' ∧
      (∀ e, ((X.slices ha hb α β e).datum (X.sliceTerm ha hb T T' e)).IsRegularModTwo) ∧ 0 < δ ∧
      C₀ ⊆ C ∧ Q.metric () = 1 ∧ Q.IsCylindrical m.ends ∧ Q.IsWithin {x | δ ≤ m.ends.time x} ∧
      ∀ n, ((hR n).carryFamily hC₀ hQ).IsRegularBelow ((hR n).ends m.ends hW) C univ 0 ∧
        ∃ x z, z ∈ (((hR n).carryFamily hC₀ hQ).problem fun _ _ => ()).solutions
          (((hR n).ends m.ends hW).ofDimension (((hR n).carryFamily hC₀ hQ).problem fun _ _ => ())
            x 0) := by
  obtain ⟨T, T', hT, hT', hN, δ, hδ, h0⟩ := X.exists_isTermOf ha hb α β
  have h0' (s : ℝ) (hs : s ≤ δ) := h0 s (hs.trans (le_add_of_nonneg_left hδ.le))
  -- models which are the same on the ends
  obtain ⟨m, hm⟩ := (X.bifoldEnds ha hb (hα 0) (hβ 0)).exists_model_isRelative X.isOriented hX
    (X.sliceTerm ha hb T T') hδ (c 0).isConnection
  have hm' (n : ℕ) : ∃ (m' : (X.bifoldEnds ha hb (hα n) (hβ n)).Model X.isOriented hX
      (X.sliceTerm ha hb T T') δ) (h : m'.bundle.IsRelative m.bundle {x | 0 ≤ m.ends.time x}),
        m'.ends = h.ends m.ends fun _ => le_of_lt :=
    hm _ (X.bifoldEnds ha hb (hα n) (hβ n)).isPullBack _ (c n).isConnection
  choose m' hF hF' using hm'
  set C₀ := closure {x | 0 < m.ends.time x}
  have hC₀ : IsClosed C₀ := isClosed_closure
  have hW (x) (hx : 0 < m.ends.time x) : x ∈ C₀ := subset_closure hx
  have hC₀' : C₀ ⊆ {x | 0 ≤ m.ends.time x} :=
    closure_lt_subset_le continuous_const m.ends.isEndSystem.contMDiff.continuous
  have hC₀C : C₀ ⊆ C := closure_minimal (fun x hx => hC.mem_of_time_pos hδ.le m hx) hC.isClosed
  have hR (n) : (m' n).bundle.IsRelative m.bundle C₀ := (hF n).mono hC₀'
  have hR' (n) : (m' n).ends = (hR n).ends m.ends hW := hF' n
  -- the equations
  obtain ⟨Q, hQ1, hQ, -, hQt, hQw⟩ := X.exists_family (hα 0) (hβ 0) hT hT' hδ.le hδ h0 m
  have hQC : Q.IsWithin C₀ := hQw C₀ fun x hx => subset_closure (hδ.trans_le hx)
  have hQ1' (n) : ((hR n).carryFamily hC₀ hQC).metric () = 1 :=
    congrArg (hR n).isIdentification_frame.carryMetric hQ1
  have hQt' (n) : (m' n).IsTermOf (((hR n).carryFamily hC₀ hQC).term ()) (X.endTerm ha hb α β) :=
    hQt.carryFamily hδ.le hC₀ hQC hW (hR n) (hR' n)
  refine ⟨T, T', δ, m, m', Q, C₀, hC₀, hW, hQC, hR, hT, hT', hN, hδ, hC₀C, hQ1, hQ,
    hQw _ fun _ => id, fun n => ?_⟩
  rw [← hR' n]
  obtain ⟨I, hI, hI0, hIc⟩ := hc n
  have hT₁ := (hN (.inl 0)).isRegular
  have hT₂ := (hN (.inr 0)).isRegular
  exact ⟨X.isRegularBelow ha hb hX hg (hα n) (hβ n) hT hT' hT₁ hT₂ hδ h0' (m' n) (hQ1' n) (hQt' n)
    hC.isClosed (fun p hp => hC.mem_of_lt hp) hC.subset
      (isWithin_carryFamily_of_subset (hR n) hC₀ hQC hC₀C),
    exists_mem_solutions (hα n) (hβ n) hT hT' hT₁ hT₂ hδ h0' (m' n) (hQ1' n) (hQt' n) hI hI0 hIc⟩

/-- **Marked bundles are isomorphic** if their bundles over the orbifold are, by a gauge
transformation far out. -/
theorem IsMarkedRegion.sameBundle (hC : X.IsMarkedRegion C)
    {c c₁ c₂ : MarkedConnection X.atlas U₄ w₄}
    {hα : X.left.IsAsymptotic c α (Iic (-1))} {hβ : X.right.IsAsymptotic c β (Ici 2)}
    {hα₁ : X.left.IsAsymptotic c₁ α (Iic (-1))} {hβ₁ : X.right.IsAsymptotic c₁ β (Ici 2)}
    {hα₂ : X.left.IsAsymptotic c₂ α (Iic (-1))} {hβ₂ : X.right.IsAsymptotic c₂ β (Ici 2)}
    {T : SliceTerm (markedSlice a.metric a.isOriented ha α).quaternions}
    {T' : SliceTerm (markedSlice b.metric b.isOriented hb β).quaternions} {δ : ℝ} (hδ : 0 ≤ δ)
    (m : (X.bifoldEnds ha hb hα hβ).Model X.isOriented hX (X.sliceTerm ha hb T T') δ)
    (m₁ : (X.bifoldEnds ha hb hα₁ hβ₁).Model X.isOriented hX (X.sliceTerm ha hb T T') δ)
    (m₂ : (X.bifoldEnds ha hb hα₂ hβ₂).Model X.isOriented hX (X.sliceTerm ha hb T T') δ) {r : ℝ}
    (hr : 0 ≤ r)
    (h : m.bundle.AreIsomorphicAlong {x | r ≤ m.ends.time x} m₁.bundle m₂.bundle) :
    c₁.SameBundle c₂ := by
  obtain ⟨τ, hτ, hq⟩ := m.exists_isBundleIso_of_areIsomorphicAlong m₁ m₂ hδ hr h
  have ht : 0 + δ + r < -1 * -(δ + r + 1) := by linarith
  have ht' : -(δ + r + 1) < 0 := by linarith
  obtain ⟨q, hq, hqτ⟩ := hq (.inl 0) _ ht
  obtain ⟨f, hf, hfm, hf'⟩ := hC.exists_motion (-(δ + r + 1))
  exact X.sameBundle_of_isCompatible_slice ⟨hα₁.1, hα₁.2.1, hα₁.2.2.1⟩
    ⟨hα₂.1, hα₂.2.1, hα₂.2.2.1⟩ hτ ht' (isCompatible_congr (hq.isCompatible α.spin _)
      fun i x hx => (hqτ i x hx).symm) hf hfm hf'

variable (ha hb hX) (hC : X.IsMarkedRegion C) (hM : HasIndexStep 2 𝓘(ℝ, Coord 4) (Bifold X.atlas))
  (hI : ∀ x : Bifold X.atlas, ¬IsClopenOnStrata 𝓘(ℝ, Coord 4) {x}) (hg : X.IsGoodUpTo 0)
include ha hb hX hC hM hI hg

/-- Of infinitely many marked bundles with the same limits, which carry instantons of index zero,
two are isomorphic. -/
private theorem exists_sameBundle {c : ℕ → MarkedConnection X.atlas U₄ w₄}
    (hα : ∀ n, X.left.IsAsymptotic (c n) α (Iic (-1)))
    (hβ : ∀ n, X.right.IsAsymptotic (c n) β (Ici 2))
    (hc : ∀ n, ∃ I, X.IsInstanton I ∧ X.HasIndex I 0 ∧ X.IsOn (c n) I) :
    ∃ m n, m ≠ n ∧ (c m).SameBundle (c n) := by
  obtain ⟨T, T', δ, m, m', Q, C₀, hC₀, hW, hQC, hR, -, -, hN, hδ, hC₀C, -, hQ, hQδ, h⟩ :=
    exists_models (ha := ha) (hb := hb) (hX := hX) hC hg hα hβ hc
  choose hr x z hz using h
  have h1 : ∀ e, ConnectedSpace ((X.slices ha hb α β e).datum (X.sliceTerm ha hb T T' e)).Slice
    | .inl _ => inferInstanceAs (ConnectedSpace M)
    | .inr _ => inferInstanceAs (ConnectedSpace M)
  have h2 : ConnectedSpace (Bifold X.atlas) := inferInstanceAs (ConnectedSpace (ℝ × M))
  have h3 : SigmaCompactSpace (Bifold X.atlas) := inferInstanceAs (SigmaCompactSpace (ℝ × M))
  obtain ⟨y⟩ := ‹ConnectedSpace M›.toNonempty
  obtain ⟨k, n, hkn, h⟩ := Family.HasRegluedDimensions.exists_areIsomorphicAlong (ν := 2)
    (m := 0) (d := 0) (F := m.bundle) (F' := fun n => (m' n).bundle) (W := m.ends) (P := Q)
    (U := univ) (z := z) (r := δ) hC₀ hW hC₀C
    (fun V hV ⟨x, hx, hxC⟩ => hC.exists_time_pos hδ.le m hxC hV hx) (isSharp X.atlas) hI
    (hasSignChart X.atlas) (hF := hR) (hPC₀ := hQC) (x := x)
    (fun n => ((hr n).hasDimensionsBelow (by norm_num)).hasRegluedDimensions) hM hQ (fun V hV hV' =>
      hC.exists_time_pos hδ.le m (x := ((2 : ℝ), y)) (hC.mem_of_lt (.inr one_lt_two))
        (isClopenOnStrata hV) (hV.eq_univ hV' ▸ mem_univ _))
    hδ hQδ (fun e => (hN e).slice.isMorse) isCompact_univ (by norm_num)
    fun n => ⟨hz n, mem_univ _⟩
  exact ⟨k, n, hkn, hC.sameBundle hδ.le m (m' k) (m' n) hδ.le h⟩

/-- **Finitely many marked bundles** carry instantons of index zero. -/
theorem exists_finset [Finite a.CriticalClass] [Finite b.CriticalClass] :
    ∃ s : Finset (MarkedConnection X.atlas U₄ w₄),
      (∀ c ∈ s, ∃ (α : MarkedConnection a.atlas U w) (β : MarkedConnection b.atlas U' w'),
        α.IsReduced ∧ β.IsReduced ∧ X.left.IsAsymptotic c α (Iic (-1)) ∧
          X.right.IsAsymptotic c β (Ici 2)) ∧
      ∀ I, X.IsInstanton I → X.HasIndex I 0 → ∃ c ∈ s, X.IsOn c I := by
  classical
  have hs (α : MarkedConnection a.atlas U w) (β : MarkedConnection b.atlas U' w') :=
    exists_finset_of_seq (X := X) (α := α) (β := β) fun _ =>
      exists_sameBundle ha hb hX hC hM hI hg
  choose s hs _ hs' using hs
  -- reduced connections in all classes
  have hr (x : a.CriticalClass) : ∃ c : a.CriticalPoint, c.1.IsReduced ∧ Quot.mk _ c = x := by
    obtain ⟨c, rfl⟩ := Quot.exists_rep x
    obtain ⟨α, σ, hσ, hα⟩ := c.1.exists_isReduced
    exact ⟨⟨α, mem_criticalSet_of_isIso _ _ hσ c.2⟩, hα, Quot.sound ⟨_, isIso_symm hσ⟩⟩
  have hr' (x : b.CriticalClass) : ∃ c : b.CriticalPoint, c.1.IsReduced ∧ Quot.mk _ c = x := by
    obtain ⟨c, rfl⟩ := Quot.exists_rep x
    obtain ⟨α, σ, hσ, hα⟩ := c.1.exists_isReduced
    exact ⟨⟨α, mem_criticalSet_of_isIso _ _ hσ c.2⟩, hα, Quot.sound ⟨_, isIso_symm hσ⟩⟩
  choose α hα hαx using hr
  choose β hβ hβx using hr'
  have := Fintype.ofFinite (a.CriticalClass × b.CriticalClass)
  refine ⟨Finset.univ.biUnion fun p : a.CriticalClass × b.CriticalClass => s (α p.1).1 (β p.2).1,
    fun c hc => ?_, fun I hI hI₀ => ?_⟩
  · obtain ⟨p, -, hc⟩ := Finset.mem_biUnion.1 hc
    exact ⟨_, _, hα p.1, hβ p.2, hs _ _ c hc⟩
  · obtain ⟨σ, hσ⟩ := (criticalClass_eq_iff a ⟨I.2.1, hI.1⟩ _).1 (hαx _).symm
    obtain ⟨σ', hσ'⟩ := (criticalClass_eq_iff b ⟨I.2.2, hI.2.1⟩ _).1 (hβx _).symm
    obtain ⟨c, τ, hc, hl⟩ := X.exists_isIso_left hI₀.1 hσ (hα _)
    obtain ⟨c', τ', hc', hl'⟩ := X.exists_isIso_right hl hσ' (hβ _)
    have h1 := isIso_symm (isIso_trans hc hc')
    obtain ⟨c₀, hc₀, h2⟩ := hs' _ _ hl'.2.2.1 hl'.2.2.2 hI hI₀ ⟨_, h1.1, h1.2.2⟩
    exact ⟨c₀, Finset.mem_biUnion.2 ⟨(Quot.mk _ ⟨I.2.1, hI.1⟩, Quot.mk _ ⟨I.2.2, hI.2.1⟩),
      Finset.mem_univ _, hc₀⟩, h2.trans ⟨_, h1.1, h1.2.2⟩⟩

end InstantonWeb.CylinderCobordism
