/-
Systems of signs in the frames of another metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.NormalSystems
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.FormerFrames
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.StretchedSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.UniqueOrientation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.UniqueSigns

/-!
# Systems of signs in other frames

Families of metrics and perturbations are given in the frames of another metric `G`, which is one on
the ends.  They have the signs of a system for the given frames.  These are the signs of a system
for the new frames: two systems differ by one sign for each family, and this sign is the same for
all families because two data are joined by a path.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.SignSystem.IsInFrames`: **the same signs in
  the frames of the metric `G`**.

## Main results

* `FurtherProofs.InstantonKnot.Bordism.exists_isInFrames`: **each system of signs is one in other
  frames**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter Function
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J}
  {ε : κ → ℝ} (W : F.Ends N ε) {G : T.Stretch} (hG : ∀ x, 0 < W.time x → G.toFun x = 1)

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

variable {Λ Λ' Λ'' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] {P : Family F Λ}
  {P' : Family F Λ'} {R : Family F Λ''} {Q : Perturbation F}

/-- Data which agree do so in the frames of the metric `G`. -/
private theorem AgreesAt.inFrames {l : Λ} {l' : Λ'} (h : P.AgreesAt l P' l') :
    (P.inFrames W hG).AgreesAt l (P'.inFrames W hG) l' := by
  refine ⟨congrArg G.relative h.1, funext fun A => ?_⟩
  rw [← G.components_components_inv A, term_stretch, term_stretch, h.2]

/-- The means of two families are a family in the frames of the metric `G`. -/
private theorem IsOver.inFrames (hR : R.IsOver W Q)
    (hP : (P.inFrames W hG).IsOver (W.inFrames hG) (Q.inFrames W hG))
    (hP' : (P'.inFrames W hG).IsOver (W.inFrames hG) (Q.inFrames W hG)) {l : Λ} {l' : Λ'}
    (h : ∀ s, ∃ a ∈ Icc (0 : ℝ) 1, ∀ x, (R.metric s).toFun x =
      (1 - a) • (P.metric l).toFun x + a • (P'.metric l').toFun x) :
    (R.inFrames W hG).IsOver (W.inFrames hG) (Q.inFrames W hG) := by
  have hf : (R.inFrames W hG).fixedTerm = Q.inFrames W hG :=
    congrArg (Perturbation.inFrames W hG) hR.fixedTerm_eq
  have hm (s) : ∃ a ∈ Icc (0 : ℝ) 1, ∀ x, ((R.inFrames W hG).metric s).toFun x =
      (1 - a) • ((P.inFrames W hG).metric l).toFun x +
        a • ((P'.inFrames W hG).metric l').toFun x := by
    obtain ⟨a, ha, h⟩ := h s
    refine ⟨a, ha, fun x => (congrArg (· * (G.toFun x)⁻¹) (h x)).trans ?_⟩
    rw [add_mul, smul_mul_assoc, smul_mul_assoc]
    rfl
  have ht : (W.inFrames hG).time = W.time := funext fun x => sub_zero _
  refine ⟨⟨fun s x => ?_, ?_, ?_⟩, hf, fun s x hx => ?_⟩
  · obtain ⟨a, ha, h⟩ := hm s
    rw [h]
    exact convex_posDef 4 (hP.posDef l x) (hP'.posDef l' x) (sub_nonneg.2 ha.2) ha.1
      (sub_add_cancel 1 _)
  · have h1 := hP.isAdapted
    rwa [IsAdapted, hP.fixedTerm_eq, ← hf] at h1
  · obtain ⟨r, h1, h2⟩ := hR.exists_isLocalOver
    have hK := W.isEndSystem.isCompact_le 0
    have hG' (x) (hx : x ∉ {x | W.time x ≤ 0}) := hG x (not_le.1 hx)
    rw [ht]
    exact ⟨r, h1.stretch hK hG', fun m => (h2 m).stretch hK hG'⟩
  · obtain ⟨a, -, h⟩ := hm s
    filter_upwards [hP.eventually_eq_one l hx, hP'.eventually_eq_one l' hx] with y h1 h2
    rw [h, h1, h2, ← add_smul, sub_add_cancel, one_smul]

end Family

namespace QuaternionBundle.Ends

variable [J.Boundaryless] [I.Boundaryless] {Q : Perturbation F} {r : κ → ℕ}
  {d : ∀ k, (N k).CriticalClass → ZMod 2} {o₀ : ∀ k, (N k).Signs}

/-- The orientation of a family at one connection. -/
private def orientationAt {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ}
    {S : Set (M → FormSpace)} (o : P.Signs S) {A : M → FormSpace} (hA : A ∈ S) :
    Orientation fun l => P.operator l A :=
  o.comap (f := fun l => ⟨(l, A), hA⟩) <| Isometry.continuous fun _ _ =>
    (congrArg (max _) (T.sectionDist_self A)).trans (max_eq_left zero_le)

omit [I.Boundaryless] in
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
    (fun s => isFredholm_operator_of_mem_withLimits hP hN (hP.posDef s) hA hx) h s hS hi

omit [I.Boundaryless] in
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

/-- The signs `σ'` in the frames of the metric `G` are the signs `σ`. -/
def IsInFrames (σ' : (W.inFrames hG).SignSystem (Q.inFrames W hG) r d o₀)
    (σ : W.SignSystem Q r d o₀) : Prop :=
  ∀ {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P : Family F Λ}
    (hP : P.IsOver W Q) (hP' : (P.inFrames W hG).IsOver (W.inFrames hG) (Q.inFrames W hG)) (x),
    (σ.stretch hP (W.isEndSystem.isCompact_le 0) (fun x hx => hG x (not_le.1 hx)) hG x).IsMultiple 1
      (σ'.signs hP' x)

/-- **The signs in the frames of the metric `G`** are a system. -/
theorem exists_isInFrames [Finite κ] (σ : W.SignSystem Q r d o₀)
    (τ : (W.inFrames hG).SignSystem (Q.inFrames W hG) r d o₀) (hN : ∀ k, (N k).term.IsRegular) :
    ∃ σ' : (W.inFrames hG).SignSystem (Q.inFrames W hG) r d o₀, σ'.IsInFrames hG σ := by
  have := Fintype.ofFinite κ
  by_cases h : ∃ P : Family F Unit, P.IsOver W Q ∧
    (P.inFrames W hG).IsOver (W.inFrames hG) (Q.inFrames W hG)
  swap
  · exact ⟨τ, fun {Λ _ _ _ P} hP hP' => (h ⟨P.comp (contDiff_const (c := 0)), hP.comp _,
      hP'.comp contDiff_const⟩).elim⟩
  obtain ⟨P₀, h₀, h₀'⟩ := h
  have hK := W.isEndSystem.isCompact_le 0
  have hG' (x) (hx : x ∉ {x | W.time x ≤ 0}) := hG x (not_le.1 hx)
  obtain ⟨e, he⟩ := (σ.isCoherent_stretch h₀ hK hG' hG).exists_isMultiple (τ.isCoherent h₀')
    h₀'.toIsCylindrical hN
  refine ⟨⟨fun hP x => e • τ.signs hP x, fun hP => (τ.isCoherent hP).smul e,
    fun hP hP' _ _ h x _ hA _ _ S => congrArg ((e : ℤ) * ·) (τ.sign_eq hP hP' h x hA S)⟩,
    fun {Λ _ _ _ P} hP hP' x ⟨⟨l, A⟩, hx⟩ p q S hS hi => ?_⟩
  -- a path between the data
  obtain ⟨R, hR, k₀, k, hm⟩ := Family.exists_path_of_means h₀ hP () l
  have hR' := hR.inFrames hG h₀' hP' fun s => (hm s).1
  have hA := (P.inFrames W hG).isField_of_isInvertible hS hi
  obtain ⟨C, hC⟩ := (W.inFrames hG).exists_isEmbedded
  have h1 := sign_eq_mul hR'.toIsCylindrical hN hA hx (o := σ.stretch hR hK hG' hG x)
    (o' := τ.signs hR' x) (e := e) (s₀ := 0) (fun p₀ q₀ S₀ hS₀ i₀ => by
      have h2 := hS₀.trans (((k₀ 0 le_rfl).inFrames hG).coincidesAt.operator_eq hC _)
      rw [← τ.sign_eq h₀' hR' ((k₀ 0 le_rfl).symm.inFrames hG) x hx S₀,
        ← σ.sign_stretch_eq h₀ hK hG' hG hR (k₀ 0 le_rfl).symm.coincidesAt hx h2 i₀]
      exact he x ⟨((), A), hx⟩ h2 i₀) 1
    (hS.trans (((k 1 le_rfl).inFrames hG).coincidesAt.operator_eq hC _).symm) hi
  rw [← τ.sign_eq hP' hR' ((k 1 le_rfl).symm.inFrames hG) x hx S,
    ← σ.sign_stretch_eq hP hK hG' hG hR (k 1 le_rfl).symm.coincidesAt hx hS hi] at h1
  refine (congrArg ((e : ℤ) * ·) h1).trans ?_
  rw [← mul_assoc, Int.units_coe_mul_self, Units.val_one]

end SignSystem

end QuaternionBundle.Ends

namespace Bordism

variable [I.Boundaryless] {ι κ : Type} [Finite ι] [Finite κ] {N : ι → FloerSlice}
  {N' : κ → FloerSlice} {W : F.Ends (slice N N') (endSign ι κ)} {Q : Perturbation F}
  {o₀ : ∀ N : FloerSlice, N.datum.Signs} {r : ι → ℕ} {r' : κ → ℕ}

/-- **Signs in other frames.**  Each system of signs is one in the frames of the metric `G`. -/
theorem exists_isInFrames (σ : SignSystem W Q o₀ r r')
    (h : ∀ N : FloerSlice, ∃ σ, N.IsNormal (o₀ N) σ) (hr : Injective r) (hr' : Injective r')
    {G : T.Stretch} (hG : ∀ x, 0 < W.time x → G.toFun x = 1) :
    ∃ σ' : SignSystem (W.inFrames hG) (Q.inFrames W hG) o₀ r r', σ'.IsInFrames hG σ := by
  obtain ⟨τ⟩ := nonempty_signSystem (W.inFrames hG) (Q.inFrames W hG) h hr hr'
  exact σ.exists_isInFrames hG τ fun k => (Sum.elim N N' k).isRegular

end Bordism

end FurtherProofs.InstantonKnot
