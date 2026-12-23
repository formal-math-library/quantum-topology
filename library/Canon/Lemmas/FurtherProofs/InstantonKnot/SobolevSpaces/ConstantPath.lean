/-
The transport of framings along a constant path of connections.
-/
import Canon.Lemmas.GaugeAnalysis.WebFlow
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.ComplexFramings
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.EndOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.Isomorphisms
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.TimeChange
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.TrajectoryOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.Transport

/-!
# Transport along a constant path

The linearised equation of a constant path of connections and its complex version are invertible for
all small weights, so a border without unknowns and equations frames them.  Transport along the
constant path then compares two framings of the operator of the connection: its sign is their
relative sign.

## Main results

* `FurtherProofs.InstantonKnot.AreLineSigns.apply_eq_one`: an operator with constant terms has the
  sign one.
* `FurtherProofs.InstantonKnot.Official.isTransportSign_const_iff`: the transport.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory Module UniformSpace InstantonWeb GaugeAnalysis
open InstantonFloer.Admissible hiding switchTime
open SingularInstanton (Border TransportSign)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Line

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {F : MetricBundle Ψ.frame V} {F' : MetricBundle Ψ.frame.cylinder V'} {𝓛 : Type*}
  {γ : Fin (n + 1) → V' →L[ℝ] W} {L : V' →L[ℝ] V} {L' : V →L[ℝ] W}
  {hF' : ∀ c, F'.IsIdentification F' (translate Ψ.Slice c)}
  {β : 𝓛 → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
  {σ : 𝓛 → 𝓛 → BorderFunction F'.jets (Lp W 2 Ψ.frame.cylinder.volume)}

/-- Equal terms give equal operators. -/
private theorem lineOperator_congr
    {b c : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (h : ∀ t, b t = c t) : F.lineOperator F' γ L L' b = F.lineOperator F' γ L L' c :=
  congrArg _ (BoundedContinuousFunction.ext h)

/-- **An operator with constant terms** has the sign one: cut at a late time it is itself twice. -/
theorem AreLineSigns.apply_eq_one (hσ : AreLineSigns γ L L' hF' β σ) {s : 𝓛}
    {b : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (hb : ∀ t, b t = β s) : F.lineOperator F' γ L L' b ∈ F.lineOperators F' γ L L' (β s) (β s) ∧
      (F.lineOperator F' γ L L' b).IsInvertible ∧
        σ s s ((F.lineOperator F' γ L L' b).prodMap (.id ℝ (Fin 0 → ℝ))) = 1 := by
  obtain rfl : b = .const ℝ (β s) := BoundedContinuousFunction.ext hb
  set K := F.lineOperator F' γ L L' (.const ℝ (β s))
  have h1 : K ∈ F.lineOperators F' γ L L' (β s) (β s) :=
    ⟨_, tendsto_const_nhds, tendsto_const_nhds, rfl⟩
  refine ⟨h1, hσ.isInvertible s, ?_⟩
  have h2 : (K.prodMap (.id ℝ (Fin 0 → ℝ))).IsInvertible :=
    (hσ.isInvertible s).prodMap ⟨.refl ℝ _, rfl⟩
  obtain ⟨a, ha⟩ := (hσ.multiplies s s s).exists
  obtain ⟨ε, hε, h3⟩ := ha (K.prodMap (.id ℝ (Fin 0 → ℝ))) (K.prodMap (.id ℝ (Fin 0 → ℝ))) h1 h1 h2
    h2
  have h4 := MetricBundle.isSplitting_lineOperator (a := a) (γ := γ) (L := L) (L' := L') (F := F)
    hF' (b := fun _ => .const ℝ (β s)) (b' := .const ℝ (β s)) (b'' := .const ℝ (β s))
    (fun ε hε => .of_forall fun r t _ => by simpa using hε.le)
    fun ε hε => .of_forall fun r t _ => by simpa using hε.le
  obtain ⟨r, h5, h6⟩ := (h3.and (h4 ε hε)).exists
  have h7 := (hσ.orients s s).mul_self (S := K.prodMap (.id ℝ (Fin 0 → ℝ))) h1 h2
  have h8 := h5 K h1 h6
  rw [h7] at h8
  have h9 (R : F'.jets × (Fin 0 → ℝ) →L[ℝ] Lp W 2 Ψ.frame.cylinder.volume × (Fin 0 → ℝ))
      (hR : R = K.prodMap (.id ℝ (Fin 0 → ℝ))) (h : σ s s R = 1) :
      σ s s (K.prodMap (.id ℝ (Fin 0 → ℝ))) = 1 := hR ▸ h
  refine h9 _ (ContinuousLinearMap.ext fun x => Prod.ext ?_ (Subsingleton.elim _ _))
    (h8.trans (by simp))
  obtain ⟨x, u⟩ := x
  obtain rfl := Subsingleton.elim u 0
  exact DFunLike.congr_fun Pieces.corner_glued x

end Line

section Sliding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N]

/-- The slices of the cylinder carry the Borel sets. -/
private local instance : MeasurableSpace N := borel N

/-- The slices of the cylinder carry the Borel sets. -/
private local instance : BorelSpace N := ⟨rfl⟩

variable {n : ℕ} {S : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle S V} {α : Fin n → V →L[ℝ] V}
  {B : C(EReal × EReal, Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F))} {δ : ℝ}
  (hB : ∀ p q q', B (p, q) = B (p, q'))

include hB

/-- The second time does not matter if the terms depend on the first one alone. -/
theorem slidingOperator_congr (p q q' : EReal) :
    slidingOperator α B δ p q = slidingOperator α B δ p q' :=
  lineOperator_congr fun t : ℝ => (sub_smul_id_eq_weightedTerms B δ (t + p, t + q)).symm.trans
    ((congrArg (· - δ • .id ℝ _) (hB (t + p) (t + q) (t + q'))).trans
      (sub_smul_id_eq_weightedTerms B δ (t + p, t + q')))

/-- **The operators at infinite times** have constant terms, so they are invertible and have the
sign one. -/
theorem AreLineSigns.apply_slidingOperator {𝓛 : Type*}
    {β : 𝓛 → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    {σ : 𝓛 → 𝓛 → BorderFunction F.cylinder.jets (Lp V 2 S.cylinder.volume)}
    (hσ : AreLineSigns (Ψ := S.earlyEnd) (F := F) (cylinderSymbol α) (.id ℝ V) (.id ℝ V)
      F.isIdentification_translate β σ) {s : 𝓛} {p r : EReal} (hs : β s = B (r, ⊥) - δ • .id ℝ _)
    (hp : ∀ t : ℝ, (t : EReal) + p = r) (q : EReal) :
    slidingOperator α B δ p q ∈ F.lineOperators (Ψ := S.earlyEnd) F.cylinder (cylinderSymbol α)
        (.id ℝ V) (.id ℝ V) (β s) (β s) ∧ (slidingOperator α B δ p q).IsInvertible ∧
      σ s s ((slidingOperator α B δ p q).prodMap (.id ℝ (Fin 0 → ℝ))) = 1 := by
  exact hσ.apply_eq_one fun t => (sub_smul_id_eq_weightedTerms B δ (t + p, t + q)).symm.trans (by
    rw [hp, hB r _ ⊥, ← hs])

end Sliding

section Border

variable {X E F : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Submodule ℝ X} {L : E →L[ℝ] F}

/-- A border without unknowns and equations has the sign of the operator itself. -/
theorem WeakSpaces.hasSign_noBorder (W : WeakSpaces U E F) (σ : BorderFunction E F)
    (hL : L.IsInvertible) :
    W.HasSign L σ ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ (σ (L.prodMap (.id ℝ (Fin 0 → ℝ)))) :=
  ⟨L.prodMap (.id ℝ (Fin 0 → ℝ)), {
    mem := fun j => j.elim0
    fst_eq := fun x p => by simp
    isInvertible := hL.prodMap ⟨.refl ℝ _, rfl⟩
    exists_lastMap := ⟨.id ℝ _, by simp [ContinuousLinearMap.det], fun _ _ _ _ _ =>
      Subsingleton.elim _ _⟩ }, rfl⟩

end Border

namespace Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {P : BifoldBundle A} {b c e f : Border (FramePairPath A) (FramePairPath A)}

variable (A) in
/-- The border without unknowns and equations. -/
def noBorder : Border (FramePairPath A) (FramePairPath A) :=
  ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩

theorem isTestBorder_noBorder : IsTestBorder P (noBorder A) :=
  ⟨fun j => j.elim0, fun i => i.elim0⟩

/-- Trivial rotations do not change a border. -/
theorem transport_conjugate_one (b : Border (FramePairPath A) (FramePairPath A)) :
    b.transport (InstantonFloer.Admissible.conjugate fun _ _ => 1)
      (InstantonFloer.Admissible.conjugate fun _ _ => star 1) = b := by
  obtain ⟨m, n, ψ, Q, N⟩ := b
  simp only [Border.transport, star_one, conjugate_one]
  rfl

variable [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M] [T2Space M]

/-- The manifold carries the Borel sets. -/
private local instance : MeasurableSpace M := borel M

/-- The manifold carries the Borel sets. -/
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : BifoldMetric A} {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)}
  {B : FrameOneForm A} {hB : P.IsConnection B}
  {K : C(EReal × EReal, Completion (SmoothPair (I := I) g ho hA hB) →L[ℝ]
    Completion (SmoothPair (I := I) g ho hA hB))}
  {D : EReal → EReal → FramePairPath A → FramePairPath A}

namespace IsSlidingFamily

section Signs

variable {hT : SpectralFlow.SolvableOperator (referenceOperator (I := I) g ho hA hB)}
  (hΦ : IsSlowSpace hT (sectionPath (I := I) g ho hA hB) 0) {δ : ℝ} (hδ : 0 < δ)
  {γ : Bool → Completion (SmoothPair (I := I) g ho hA hB) →L[ℝ]
    Completion (SmoothPair (I := I) g ho hA hB)}
  {σ : Bool → Bool → BorderFunction (PairJets (I := I) g ho hA hB) (PairValues (I := I) g ho hA)}
  (hσ : AreLineSigns (Ψ := (frameCover (I := I) g ho hA).toMetricFrame.earlyEnd)
    (F := (quaternionBundle (I := I) g ho hA hB).imaginaryPairs) (cylinderSymbol pairSymbol)
      (.id ℝ _) (.id ℝ _)
        (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.isIdentification_translate γ σ)

include hσ

/-- Where the terms are constant the operator alone has the sign one. -/
private theorem hasSign_noBorder (hK : ∀ p q q', K (p, q) = K (p, q')) {a : Bool} {p r : EReal}
    (ha : γ a = K (r, ⊥) - δ • .id ℝ _) (hp : ∀ t : ℝ, (t : EReal) + p = r) (q : EReal) :
    (hΦ.fasterSpaces hδ).HasSign (slidingOperator pairSymbol K δ p q) (σ a a) (noBorder A) 1 :=
  have h := (hσ.apply_slidingOperator hK ha hp q).2
  h.2 ▸ WeakSpaces.hasSign_noBorder _ _ h.1

end Signs

variable [Nonempty M] (h : IsSlidingFamily (I := I) g ho hA hB K D)

include h

/-- Framings have signs for all small weights. -/
private theorem eventually_exists_hasSign
    {hT : SpectralFlow.SolvableOperator (referenceOperator (I := I) g ho hA hB)}
    (hΦ : IsSlowSpace hT (sectionPath (I := I) g ho hA hB) 0) (p q : EReal)
    (hb : IsFraming P (D p q) b) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) σ, ∃ s,
      (hΦ.fasterSpaces hδ).HasSign (slidingOperator pairSymbol K δ p q) σ b s := by
  filter_upwards [h.eventually_realises_fasterSpaces hΦ, hb.2] with δ h1 h2 hδ σ
  exact (h1 hδ p q).2.exists_hasSign (h1 hδ p q).1 ((isFraming_classBorder_iff g ho hA hB hΦ hδ
    (h1 hδ p q).2 (h1 hδ p q).1 (fun φ => h.mem_testSections p q) hb.1).1 h2) σ

/-- Relative signs are products of signs. -/
private theorem eventually_mul_eq
    {hT : SpectralFlow.SolvableOperator (referenceOperator (I := I) g ho hA hB)}
    (hΦ : IsSlowSpace hT (sectionPath (I := I) g ho hA hB) 0) (p q : EReal) (hb : IsTestBorder P b)
    (hc : IsTestBorder P c) {s : ℤ} (hs : HasRelSign P (D p q) b c s) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) {𝒟 σ}, Orients 𝒟 σ →
      slidingOperator pairSymbol K δ p q ∈ 𝒟 → ∀ {s₁ s₂},
        (hΦ.fasterSpaces hδ).HasSign (slidingOperator pairSymbol K δ p q) σ b s₁ →
        (hΦ.fasterSpaces hδ).HasSign (slidingOperator pairSymbol K δ p q) σ c s₂ → s₁ * s₂ = s := by
  filter_upwards [h.eventually_realises_fasterSpaces hΦ, h.eventually_realises, hs]
    with δ h1 h2 h3 hδ 𝒟 σ hσ hL s₁ s₂ h4 h5
  rw [← h3]
  exact (FloerAnalysis.Orientation.Realisation.HasSign.relSign_eq
    ((hasSign_classBorder_iff g ho hA hB hΦ hδ (h1 hδ p q).2 hσ hL hb).2 h4)
    ((hasSign_classBorder_iff g ho hA hB hΦ hδ (h1 hδ p q).2 hσ hL hc).2 h5) (h2 p q).2 hσ hL
    (fun i => ⟨_, hb.2 i, rfl⟩) fun i => ⟨_, hc.2 i, rfl⟩).symm

private theorem eventually_exists_areLineSigns : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    ∃ (γ : Bool → Completion (SmoothPair (I := I) g ho hA hB) →L[ℝ]
        Completion (SmoothPair (I := I) g ho hA hB)) (σ : Bool → Bool →
          BorderFunction (PairJets (I := I) g ho hA hB) (PairValues (I := I) g ho hA)),
      AreLineSigns (Ψ := (frameCover (I := I) g ho hA).toMetricFrame.earlyEnd)
        (F := (quaternionBundle (I := I) g ho hA hB).imaginaryPairs) (cylinderSymbol pairSymbol)
          (.id ℝ _) (.id ℝ _)
            (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.isIdentification_translate γ σ ∧
        γ true = K (⊤, ⊥) - δ • .id ℝ _ ∧ γ false = K (⊥, ⊥) - δ • .id ℝ _ := by
  obtain ⟨hT, k, k', hk, hk', -⟩ := id h
  exact (hk.eventually_exists_areLineSigns hk'
    (quaternionBundle (I := I) g ho hA hB).isParallelSymbol_imaginaryPairs inner_pairSymbol
    (fun i j p => Subtype.ext (hessianMap_hessianMap i j p.1))
    (congrArg _ (QuaternionBundle.hessian_eq_operator _).symm)
    fun a : Bool => (cond a ⊤ ⊥, ⊥)).mono fun δ h => ⟨_, h.choose, h.choose_spec, rfl, rfl⟩

variable (hK : ∀ p q q', K (p, q) = K (p, q'))

include hK

/-- Where the terms are constant the sign of a framing is its relative sign to the operator alone.
-/
private theorem eventually_hasSign_of_const
    {hT : SpectralFlow.SolvableOperator (referenceOperator (I := I) g ho hA hB)}
    (hΦ : IsSlowSpace hT (sectionPath (I := I) g ho hA hB) 0) {p r : EReal}
    (hp : ∀ t : ℝ, (t : EReal) + p = r) (q : EReal) (hb : IsFraming P (D p q) b) {s : ℤ}
    (hs : HasRelSign P (D p q) b (noBorder A) s) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ)
      {γ : Bool → Completion (SmoothPair (I := I) g ho hA hB) →L[ℝ]
        Completion (SmoothPair (I := I) g ho hA hB)} {σ : Bool → Bool →
          BorderFunction (PairJets (I := I) g ho hA hB) (PairValues (I := I) g ho hA)},
      AreLineSigns (Ψ := (frameCover (I := I) g ho hA).toMetricFrame.earlyEnd)
        (F := (quaternionBundle (I := I) g ho hA hB).imaginaryPairs) (cylinderSymbol pairSymbol)
          (.id ℝ _) (.id ℝ _)
            (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.isIdentification_translate γ σ →
      ∀ {a : Bool}, γ a = K (r, ⊥) - δ • .id ℝ _ →
        (hΦ.fasterSpaces hδ).HasSign (slidingOperator pairSymbol K δ p q) (σ a a) b s := by
  filter_upwards [h.eventually_exists_hasSign hΦ p q hb,
    h.eventually_mul_eq hΦ p q hb.1 isTestBorder_noBorder hs] with δ h1 h2 hδ γ σ hσ a ha
  obtain ⟨s', hs'⟩ := h1 hδ (σ a a)
  exact ((mul_one s').symm.trans (h2 hδ (hσ.orients a a) (hσ.apply_slidingOperator hK ha hp q).1 hs'
    (hasSign_noBorder hΦ hδ hσ hK ha hp q))) ▸ hs'

/-- **The equation with constant terms** is invertible. -/
theorem isFraming_noBorder {p : EReal} (hp : p = ⊤ ∨ p = ⊥) (q : EReal) :
    IsFraming P (D p q) (noBorder A) := by
  obtain ⟨hT, -⟩ := id h
  have hΦ := isSlowSpace_sectionPath hT
  refine ⟨isTestBorder_noBorder, ?_⟩
  filter_upwards [self_mem_nhdsWithin, h.eventually_realises_fasterSpaces hΦ,
    h.eventually_exists_areLineSigns] with δ hδ h1 h2
  obtain ⟨γ, σ, hσ, ht, hf⟩ := h2
  obtain ⟨a, ha⟩ : ∃ a, (hΦ.fasterSpaces hδ).HasSign (slidingOperator pairSymbol K δ p q) (σ a a)
      (noBorder A) 1 := by
    rcases hp with rfl | rfl
    exacts [⟨_, hasSign_noBorder hΦ hδ hσ hK ht EReal.coe_add_top q⟩,
      ⟨_, hasSign_noBorder hΦ hδ hσ hK hf (fun t => EReal.add_bot _) q⟩]
  exact (isFraming_classBorder_iff g ho hA hB hΦ hδ (h1 hδ p q).2 (h1 hδ p q).1
    (fun φ => h.mem_testSections p q) isTestBorder_noBorder).2 (ha.isFraming (h1 hδ p q).2
      (fun i => i.elim0) fun l hl => ((isLinearMap_testForms hl).mk' _ ∘ₗ
        Submodule.inclusion fasterPart_le).isLinear)

/-- The border without unknowns and equations is a complex framing where it is a framing. -/
theorem isComplexFraming_noBorder (ξ : UnitField g) {p : EReal} (hp : p = ⊤ ∨ p = ⊥) (q : EReal) :
    IsComplexFraming P (D p q) (fun u t => ξ.pairI (u t)) (noBorder A) :=
  (h.isComplexFraming_iff ξ p q).2 ⟨isTestBorder_noBorder, 0, 0, Fin.elim0, fun _ => Fin.elim0, 0,
    congrArg (fun x => (⟨0, 0, x⟩ : Border (FramePairPath A) (FramePairPath A)))
      (Subsingleton.elim _ _), fun _ _ i => i.elim0,
      ((h.isFraming_iff p q).1 (h.isFraming_noBorder hK hp q)).2⟩

/-- **Transport with constant terms** at one weight. -/
private theorem eventually_transportSign_iff (hb : IsFraming P (D ⊤ 0) b)
    (hc : IsFraming P (D ⊥ 0) c) (hcm : Even c.m) (hcn : Even c.n) (he : IsFraming P (D 0 ⊥) e)
    (hf : IsFraming P (D 0 ⊥) f) {s₁ s₂ s₃ : ℤ} (h₁ : HasRelSign P (D ⊤ 0) b (noBorder A) s₁)
    (h₂ : HasRelSign P (D ⊥ 0) c (noBorder A) s₂) (h₃ : HasRelSign P (D 0 ⊥) e f s₃) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ r : ℝ in atTop, ∀ s, TransportSign
      (fun x => InstantonFloer.Admissible.extend P δ
        (D ((2 * r * (1 - x) : ℝ) : EReal) ((2 * r * x : ℝ) : EReal)))
      (sobolevSpace P δ 1) (sobolevSpace P δ 0) (classForms A)
      (classBorder ((b.transport (shift 0) (shift (-0))).append
        (e.transport (shift (-(2 * r))) (shift (2 * r)))))
      (classBorder ((c.transport (shift (-(2 * r))) (shift (2 * r))).append
        (f.transport (shift 0) (shift (-0))))) s ↔
          s = (-1) ^ (b.m * (e.m + e.n)) * (s₁ * s₂ * s₃) := by
  obtain ⟨hT, -⟩ := id h
  have hΦ := isSlowSpace_sectionPath hT
  filter_upwards [self_mem_nhdsWithin, h.eventually_exists_areLineSigns,
    h.eventually_transportSign hΦ, h.eventually_hasSign_of_const hK hΦ EReal.coe_add_top 0 hb h₁,
    h.eventually_hasSign_of_const hK hΦ (fun t => EReal.add_bot _) 0 hc h₂,
    h.eventually_exists_hasSign hΦ 0 ⊥ he, h.eventually_exists_hasSign hΦ 0 ⊥ hf,
    h.eventually_mul_eq hΦ 0 ⊥ he.1 hf.1 h₃] with δ hδ h2 h1 hb' hc' he' hf' h3
  obtain ⟨γ, σ, hσ, ht, hf₀⟩ := h2
  obtain ⟨se, he'⟩ := he' hδ (σ true false)
  obtain ⟨sf, hf'⟩ := hf' hδ (σ true false)
  have n := h3 hδ (hσ.orients true false) (slidingOperator_zero_bot_mem ht hf₀) he' hf'
  rw [slidingOperator_congr hK 0 ⊥ ⊤] at hf'
  filter_upwards [h1 hδ hσ ht hf₀ (hK ⊤ ⊤ ⊥ ▸ ht) (hK ⊥ ⊤ ⊥ ▸ hf₀) (hb' hδ hσ ht) (hc' hδ hσ hf₀)
    he' hf' hb.1 hc.1 he.1 hf.1 hcm hcn] with r hr s
  rw [hr, ← n]
  exact Eq.congr_right (by ring)

/-- **Transport with constant terms** compares the framings of the operators at its ends. -/
theorem isTransportSign_iff_of_const (hb : IsFraming P (D ⊤ 0) b)
    (hc : IsFraming P (D ⊥ 0) c) (hcm : Even c.m) (hcn : Even c.n) (he : IsFraming P (D 0 ⊥) e)
    (hf : IsFraming P (D 0 ⊥) f) {s s₁ s₂ s₃ : ℤ} (h₁ : HasRelSign P (D ⊤ 0) b (noBorder A) s₁)
    (h₂ : HasRelSign P (D ⊥ 0) c (noBorder A) s₂) (h₃ : HasRelSign P (D 0 ⊥) e f s₃) :
    IsTransportSign P
      (fun T x => D ((2 * T * (1 - x) : ℝ) : EReal) ((2 * T * x : ℝ) : EReal))
      (fun T => (b.transport (shift 0) (shift (-0))).append
        (e.transport (shift (-(2 * T))) (shift (2 * T))))
      (fun T => (c.transport (shift (-(2 * T))) (shift (2 * T))).append
        (f.transport (shift 0) (shift (-0)))) s ↔
          s = (-1) ^ (b.m * (e.m + e.n)) * (s₁ * s₂ * s₃) := by
  have key := h.eventually_transportSign_iff hK hb hc hcm hcn he hf h₁ h₂ h₃
  refine ⟨fun hs => ?_, fun hs => key.mono fun δ h => h.mono fun r h => (h s).2 hs⟩
  obtain ⟨δ, h1, h2⟩ := (key.and hs).exists
  obtain ⟨r, h3, h4⟩ := (h1.and h2).exists
  exact (h3 s).1 h4

end IsSlidingFamily

variable {w : Set M} {ξ : UnitField g} {π : InstantonWeb.Perturbation A univ w}
  {L : SpinLift P (univ \ (∅ ∪ w))} {α : FrameOneForm A}

variable [Nonempty M] (ho hA)

include ho hA

/-- **The linearised equation of a constant path** is invertible for all small weights. -/
theorem isFraming_noBorder_const (hα : P.IsConnection α) :
    IsFraming P (pathOperator ξ π L (fun _ => α) fun _ => 0) (noBorder A) := by
  obtain ⟨K, h, hK⟩ := exists_isSlidingFamily_const ho hA ξ π L hα
  exact switchedOperator_top_zero ξ π L (fun _ => α) ▸ h.isFraming_noBorder hK (.inl rfl) 0

/-- **The complex version** is invertible for all small weights. -/
theorem isComplexFraming_noBorder_const (hα : P.IsConnection α) :
    IsComplexFraming P (pathOperator ξ π L (fun _ => α) fun _ => 1) (fun u t => ξ.pairI (u t))
      (noBorder A) := by
  obtain ⟨K, h, hK⟩ := exists_isSlidingFamily_const ho hA ξ π L hα
  exact switchedOperator_bot_zero ξ π L (fun _ => α) ▸
    h.isComplexFraming_noBorder hK ξ (.inr rfl) 0

/-- **Transport along the constant path** of a connection, as it orients trajectories: the sign is
the product of the relative signs of the framings.  An odd number of unknowns of the first framing
changes it if the operator of the connection has odd index. -/
theorem isTransportSign_const_iff_mul (hα : P.IsConnection α)
    (hb : IsFraming P (pathOperator ξ π L (fun _ => α) fun _ => 0) b)
    (hc : IsFraming P (pathOperator ξ π L (fun _ => α) fun _ => 1) c) (hcm : Even c.m)
    (hcn : Even c.n) (he : IsFraming P (endOperator ξ π L α) e)
    (hf : IsFraming P (endOperator ξ π L α) f) {s s₁ s₂ s₃ : ℤ}
    (h₁ : HasRelSign P (pathOperator ξ π L (fun _ => α) fun _ => 0) b (noBorder A) s₁)
    (h₂ : HasRelSign P (pathOperator ξ π L (fun _ => α) fun _ => 1) c (noBorder A) s₂)
    (h₃ : HasRelSign P (endOperator ξ π L α) e f s₃) :
    IsTransportSign P
      (fun T r => pathOperator ξ π L (fun _ => α)
        fun t => Real.smoothTransition (-InstantonFloer.Admissible.switchTime (-T) r t))
      (fun T => (b.transport (shift T) (shift (-T))).append (e.transport (shift (-T)) (shift T)))
      (fun T => (c.transport (shift (-T)) (shift T)).append (f.transport (shift T) (shift (-T))))
      s ↔ s = (-1) ^ (b.m * (e.m + e.n)) * (s₁ * s₂ * s₃) := by
  obtain ⟨K, h, hK⟩ := exists_isSlidingFamily_const ho hA ξ π L hα
  rw [← switchedOperator_top_zero ξ π L (fun _ => α)] at hb h₁
  rw [← switchedOperator_bot_zero ξ π L (fun _ => α)] at hc h₂
  rw [← switchedOperator_zero_bot ξ π L (fun _ => α)] at he hf h₃
  exact (isTransportSign_switchTime_iff (C := fun _ => α) hb.1 hc.1 he.1 hf.1).trans
    (h.isTransportSign_iff_of_const hK hb hc hcm hcn he hf h₁ h₂ h₃)

/-- **Transport along the constant path** of a critical connection, for a complex framing: it
compares the framings of the connection. -/
theorem isTransportSign_const_iff (hα : α ∈ criticalForms g π L)
    (hb : IsFraming P (pathOperator ξ π L (fun _ => α) fun _ => 0) b) (hm : Even b.m)
    (hc : IsComplexFraming P (pathOperator ξ π L (fun _ => α) fun _ => 1)
      (fun u t => ξ.pairI (u t)) c) (he : IsFraming P (endOperator ξ π L α) e)
    (hf : IsFraming P (endOperator ξ π L α) f) {s s₁ s₂ : ℤ}
    (h₁ : HasRelSign P (pathOperator ξ π L (fun _ => α) fun _ => 0) b (noBorder A) s₁)
    (h₂ : HasRelSign P (endOperator ξ π L α) e f s₂) :
    IsTransportSign P
      (fun T r => pathOperator ξ π L (fun _ => α)
        fun t => Real.smoothTransition (-InstantonFloer.Admissible.switchTime (-T) r t))
      (fun T => (b.transport (shift T) (shift (-T))).append (e.transport (shift (-T)) (shift T)))
      (fun T => (c.transport (shift (-T)) (shift T)).append (f.transport (shift T) (shift (-T))))
      s ↔ s = s₁ * s₂ := by
  obtain ⟨K, h, -⟩ := exists_isSlidingFamily_const ho hA ξ π L hα.1
  have hl := (exists_isSlidingFamily_of_isFlowLine ho hA ξ hα.1 hα.1
    ((isFlowLine_const_iff hα.1 hα.1).2 ⟨hα, rfl, rfl⟩)).2
  have hC : closedPath α α (fun _ => α) = fun _ => α := funext fun q => by induction q <;> rfl
  rw [hC] at hl
  have hc' := h.hasRelSign_of_isComplexFraming ξ hl
    (switchedOperator_bot_zero ξ π L (fun _ => α) ▸ hc)
    (switchedOperator_bot_zero ξ π L (fun _ => α) ▸ isComplexFraming_noBorder_const ho hA hα.1)
  rw [switchedOperator_bot_zero] at hc'
  refine (isTransportSign_const_iff_mul ho hA hα.1 hb hc.isFraming.1 hc.isFraming.2.1
    hc.isFraming.2.2 he hf h₁ hc' h₂).trans ?_
  rw [(hm.mul_right _).neg_one_pow, one_mul, mul_one]

end Official

end FurtherProofs.InstantonKnot
