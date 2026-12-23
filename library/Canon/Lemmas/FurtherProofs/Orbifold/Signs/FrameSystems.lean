/-
Systems of signs over orbifolds in the frames of another metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.UniqueOrientation
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.FormerFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.StretchedSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.UniqueSigns

/-!
# Systems of signs over orbifolds in other frames

Families of metrics and perturbations are given in the frames of another metric `G`, which is one on
the ends.  They have the signs of a system for the given frames.  If the metrics of the families are
joined with `G` by straight lines, these are the signs of a system for the new frames: two systems
differ by one sign for each family, and this sign is the one for the metric `G`.

## Main definitions

* `FurtherProofs.Orbifold.Family.IsStraightFrom P G`: the metrics of the family are joined with
  the metric `G` by straight lines.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.SignSystem.IsInFrames`: **the same signs in the
  frames of the metric `G`**.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.SignSystem.exists_isInFrames`: **each system of
  signs is one in other frames**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter Function
open FurtherProofs.PropertyP (FormSpace)
open Real (smoothTransition)

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (ImaginaryForm Orientation corner)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {κ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε) {G : T.Stretch}
  (hG : ∀ x, 0 < W.time x → G.toFun x = 1)

/-- The family in the frames of the metric `G`, which is one on the ends. -/
abbrev Family.inFrames {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (P : Family F Λ) :
    Family (F.stretch G) Λ :=
  P.stretch (W.isEndSystem.isCompact_le 0) fun x hx => hG x (not_le.1 hx)

/-- The perturbation in the frames of the metric `G`, which is one on the ends. -/
abbrev Perturbation.inFrames (Q : Perturbation F) : Perturbation (F.stretch G) :=
  Q.stretch (W.isEndSystem.isCompact_le 0) fun x hx => hG x (not_le.1 hx)

/-- The ends in the frames of the metric `G`, which is one on them. -/
abbrev QuaternionBundle.Ends.inFrames : (F.stretch G).Ends N ε := W.stretch le_rfl hG

variable {W}

namespace Family

variable {Λ Λ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] {P : Family F Λ} {P' : Family F Λ'} {Q : Perturbation F}

/-- The metrics of the family are joined with the metric `G` by straight lines. -/
def IsStraightFrom (P : Family F Λ) (G : T.Stretch) : Prop :=
  ∀ l x, ∀ c ∈ Icc (0 : ℝ) 1, IsStraight ((1 - c) • G.toFun x + c • (P.metric l).toFun x)

/-- Data which agree do so in the frames of the metric `G`. -/
theorem AgreesAt.inFrames {l : Λ} {l' : Λ'} (h : P.AgreesAt l P' l') :
    (P.inFrames W hG).AgreesAt l (P'.inFrames W hG) l' := by
  refine ⟨congrArg G.relative h.1, funext fun A => ?_⟩
  rw [← G.components_components_inv A, term_stretch, term_stretch, h.2]

/-- **A path** from the metric `G` without further perturbations to the data of a family. -/
private theorem exists_path (hP : P.IsOver W Q)
    (hP' : (P.inFrames W hG).IsOver (W.inFrames hG) (Q.inFrames W hG)) (hPG : P.IsStraightFrom G)
    (l : Λ) : ∃ R : Family F ℝ, R.IsOver W Q ∧
      (R.inFrames W hG).IsOver (W.inFrames hG) (Q.inFrames W hG) ∧ R.AgreesAt 1 P l ∧
        R.metric 0 = G ∧ R.term 0 = Q.toFun := by
  have h01 (s : ℝ) : smoothTransition s ∈ Icc (0 : ℝ) 1 :=
    ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩
  have hT := smoothTransition.contDiff (n := ⊤)
  have hK := W.isEndSystem.isCompact_le 0
  have hG' (x) (hx : x ∉ {x | W.time x ≤ 0}) := hG x (not_le.1 hx)
  let g (s : ℝ) : T.Stretch :=
    G.line (P.metric l) (smoothTransition s) fun x => (hPG l x _ (h01 s)).det_pos
  have hg1 {s : ℝ} {x : M} (h : G.toFun x = 1) (h' : (P.metric l).toFun x = 1) :
      (g s).toFun x = 1 := by
    change (1 - smoothTransition s) • G.toFun x + smoothTransition s • (P.metric l).toFun x = 1
    rw [h, h', ← add_smul, sub_add_cancel, one_smul]
  let R : Family F ℝ :=
    { metric := g
      isSmoothFamily_metric := (MetricFrame.isSmoothFamily_const G).line
        (MetricFrame.isSmoothFamily_const (P.metric l)) hT _
      core := P.core ∪ {x | W.time x ≤ 0}
      isCompact_core := P.isCompact_core.union hK
      metric_eq_one := fun s {x} hx => hg1 (hG' x fun h => hx (.inr h))
        (P.metric_eq_one l fun h => hx (.inl h))
      fixedTerm := Q
      Index := P.Index
      localTerm := P.localTerm
      hasCompactDomain := P.hasCompactDomain
      support_subset := fun m => (P.support_subset m).trans subset_union_left
      coefficient := fun m s => smoothTransition s * P.coefficient m l
      contDiff_coefficient := fun m => hT.mul contDiff_const }
  have hm (s : ℝ) (x : M) : ((R.inFrames W hG).metric s).toFun x =
      (1 - smoothTransition s) • 1 +
        smoothTransition s • ((P.inFrames W hG).metric l).toFun x := by
    show ((1 - smoothTransition s) • G.toFun x + smoothTransition s • (P.metric l).toFun x) *
      (G.toFun x)⁻¹ = _
    rw [add_mul, smul_mul_assoc, smul_mul_assoc, Matrix.mul_nonsing_inv _ (G.det_pos x).ne'.isUnit]
    rfl
  have ht : (W.inFrames hG).time = W.time := funext fun x => sub_zero _
  obtain ⟨r, h1, h2⟩ := hP.exists_isLocalOver
  rw [hP.fixedTerm_eq] at h1
  have h3 := hP.isAdapted
  have h4 := hP'.isAdapted
  rw [IsAdapted, hP.fixedTerm_eq] at h3
  rw [IsAdapted, hP'.fixedTerm_eq] at h4
  refine ⟨R, ⟨⟨fun s x => hPG l x _ (h01 s), h3, r, h1, h2⟩, rfl, fun s x hx => ?_⟩,
    ⟨⟨fun s x => hm s x ▸ (hP'.isStraight l x).shrink (h01 s), h4, r, ht ▸ h1.stretch hK hG',
      fun m => ht ▸ (h2 m).stretch hK hG'⟩, rfl, fun s x hx => ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · filter_upwards [hP.eventually_eq_one l hx, hP'.eventually_eq_one l hx] with y h5 h6
    refine hg1 ?_ h5
    have h6 : (P.metric l).toFun y * (G.toFun y)⁻¹ = 1 := h6
    rw [h5, one_mul] at h6
    rw [← Matrix.nonsing_inv_nonsing_inv _ (G.det_pos y).ne'.isUnit, h6, inv_one]
  · filter_upwards [hP'.eventually_eq_one l hx] with y h5
    rw [hm, h5, ← add_smul, sub_add_cancel, one_smul]
  · refine MetricFrame.Stretch.ext (funext fun x => ?_)
    show (1 - smoothTransition 1) • G.toFun x + smoothTransition 1 • (P.metric l).toFun x = _
    simp [smoothTransition.one]
  · refine funext₂ fun A x => ?_
    show Q.toFun A x + ∑ m, (smoothTransition 1 * P.coefficient m l) • _ = _
    simp only [smoothTransition.one, one_mul, term, hP.fixedTerm_eq]
    rfl
  · refine MetricFrame.Stretch.ext (funext fun x => ?_)
    show (1 - smoothTransition 0) • G.toFun x + smoothTransition 0 • (P.metric l).toFun x = _
    simp [smoothTransition.zero]
  · refine funext₂ fun A x => ?_
    show Q.toFun A x + ∑ m, (smoothTransition 0 * P.coefficient m l) • _ = _
    simp [smoothTransition.zero]

end Family

namespace QuaternionBundle.Ends

variable [J.Boundaryless] {Q : Perturbation F} {r : κ → ℕ}
  {d : ∀ k, (N k).CriticalClass → ZMod 2} {o₀ : ∀ k, (N k).Signs}

/-- The orientation of a family at one connection. -/
private def orientationAt {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ}
    {S : Set (M → FormSpace)} (o : P.Signs S) {A : M → FormSpace} (hA : A ∈ S) :
    Orientation fun l => P.operator l A :=
  o.comap (f := fun l => ⟨(l, A), hA⟩) <| Isometry.continuous fun _ _ =>
    (congrArg (max _) (T.sectionDist_self A)).trans (max_eq_left zero_le)

/-- Two orientations of a path of data, at one connection, differ by the same sign for all data. -/
private theorem sign_eq_mul [Fintype κ] {P : Family F ℝ} (hP : P.IsCylindrical W)
    (hN : ∀ k, (N k).term.IsRegular) {x : ∀ k, (N k).CriticalClass}
    {o o' : P.Signs (W.withLimits x)} {A : M → FormSpace} (hA : F.theory.IsField A)
    (hx : A ∈ W.withLimits x) {e : ℤˣ} {s₀ : ℝ} (h : ∀ ⦃p q : ℕ⦄
      ⦃S : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)⦄,
        corner S = P.operator s₀ A → S.IsInvertible →
          o'.sign ⟨(s₀, A), hx⟩ S = e * o.sign ⟨(s₀, A), hx⟩ S) (s : ℝ) {p q : ℕ}
    {S : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)}
    (hS : corner S = P.operator s A) (hi : S.IsInvertible) :
    o'.sign ⟨(s, A), hx⟩ S = e * o.sign ⟨(s, A), hx⟩ S := by
  obtain ⟨C, hC⟩ := W.exists_isEmbedded
  exact Orientation.isMultiple_of_preconnectedSpace (o := orientationAt o hx)
    (o' := orientationAt o' hx) (P.continuous_operator hA hC)
    (fun s => isFredholm_operator_of_mem_withLimits hP hN (hP.isStraight s) hA hx) h s hS hi

/-- Coherent orientations, multiplied by a sign. -/
private theorem IsCoherent.smul {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {P : Family F Λ} {o : ∀ x, P.Signs (W.withLimits x)} (h : W.IsCoherent r d o₀ P o) (e : ℤˣ) :
    W.IsCoherent r d o₀ P fun x => e • o x where
  isInvariant x g z z' hz hz' p q L hL hL' :=
    congrArg ((e : ℤ) * ·) (h.isInvariant x g z z' hz hz' hL hL')
  incoming l B k C hk := by
    obtain ⟨U, hU, h1⟩ := h.incoming l B C hk
    have h2 := h1.smul_left e e
    simp only [Int.units_coe_mul_self, one_mul] at h2
    exact ⟨U, hU, h2⟩
  outgoing l B k C hk := by
    obtain ⟨U, hU, h1⟩ := h.outgoing l B C hk
    have h2 := h1.smul_right e e
    simp only [Int.units_coe_mul_self, one_mul] at h2
    exact ⟨U, hU, h2⟩

namespace SignSystem

/-- The signs `σ'` in the frames of the metric `G` are the signs `σ`, for all families whose metrics
are joined with `G` by straight lines. -/
def IsInFrames (σ' : (W.inFrames hG).SignSystem (Q.inFrames W hG) r d o₀)
    (σ : W.SignSystem Q r d o₀) : Prop :=
  ∀ {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P : Family F Λ}
    (hP : P.IsOver W Q) (hP' : (P.inFrames W hG).IsOver (W.inFrames hG) (Q.inFrames W hG)),
    P.IsStraightFrom G → ∀ x, (σ.stretch hP (W.isEndSystem.isCompact_le 0)
      (fun x hx => hG x (not_le.1 hx)) hG x).IsMultiple 1 (σ'.signs hP' x)

/-- **The signs in the frames of the metric `G`** are a system. -/
theorem exists_isInFrames [Finite κ] (σ : W.SignSystem Q r d o₀)
    (τ : (W.inFrames hG).SignSystem (Q.inFrames W hG) r d o₀) (hN : ∀ k, (N k).term.IsRegular) :
    ∃ σ' : (W.inFrames hG).SignSystem (Q.inFrames W hG) r d o₀, σ'.IsInFrames hG σ := by
  have := Fintype.ofFinite κ
  by_cases h : ∃ P : Family F Unit, P.IsOver W Q ∧
    (P.inFrames W hG).IsOver (W.inFrames hG) (Q.inFrames W hG) ∧ P.metric () = G ∧
      P.term () = Q.toFun
  swap
  · refine ⟨τ, fun {Λ _ _ _ P} hP hP' hPG => (h ?_).elim⟩
    obtain ⟨R, hR, hR', -, h0⟩ := Family.exists_path hG hP hP' hPG 0
    exact ⟨R.comp (contDiff_const (c := 0)), hR.comp _, hR'.comp contDiff_const, h0⟩
  obtain ⟨P₀, h₀, h₀', hG₀, hQ₀⟩ := h
  have hK := W.isEndSystem.isCompact_le 0
  have hG' (x) (hx : x ∉ {x | W.time x ≤ 0}) := hG x (not_le.1 hx)
  obtain ⟨e, he⟩ := (σ.isCoherent_stretch h₀ hK hG' hG).exists_isMultiple (τ.isCoherent h₀')
    h₀'.toIsCylindrical hN
  refine ⟨⟨fun hP x => e • τ.signs hP x, fun hP => (τ.isCoherent hP).smul e,
    fun hP hP' _ _ h x _ hA _ _ S => congrArg ((e : ℤ) * ·) (τ.sign_eq hP hP' h x hA S)⟩,
    fun {Λ _ _ _ P} hP hP' hPG x ⟨⟨l, A⟩, hx⟩ p q S hS hi => ?_⟩
  obtain ⟨R, hR, hR', k, hGR, hQR⟩ := Family.exists_path hG hP hP' hPG l
  have k₀ : R.AgreesAt 0 P₀ () := ⟨hGR.trans hG₀.symm, hQR.trans hQ₀.symm⟩
  have hA := (P.inFrames W hG).isField_of_isInvertible hS hi
  obtain ⟨C, hC⟩ := (W.inFrames hG).exists_isEmbedded
  have h1 := sign_eq_mul hR'.toIsCylindrical hN hA hx (o := σ.stretch hR hK hG' hG x)
    (o' := τ.signs hR' x) (e := e) (s₀ := 0) (fun p₀ q₀ S₀ hS₀ i₀ => by
      have h2 := hS₀.trans ((k₀.inFrames hG).coincidesAt.operator_eq hC _)
      rw [← τ.sign_eq h₀' hR' (k₀.symm.inFrames hG) x hx S₀,
        ← σ.sign_stretch_eq h₀ hK hG' hG hR k₀.symm.coincidesAt hx h2 i₀]
      exact he x ⟨((), A), hx⟩ h2 i₀) 1
    (hS.trans ((k.inFrames hG).coincidesAt.operator_eq hC _).symm) hi
  rw [← τ.sign_eq hP' hR' (k.symm.inFrames hG) x hx S,
    ← σ.sign_stretch_eq hP hK hG' hG hR k.symm.coincidesAt hx hS hi] at h1
  refine (congrArg ((e : ℤ) * ·) h1).trans ?_
  rw [← mul_assoc, Int.units_coe_mul_self, Units.val_one]

end SignSystem

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
