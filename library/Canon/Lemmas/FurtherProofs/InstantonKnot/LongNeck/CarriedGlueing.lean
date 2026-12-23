/-
Operators which are glued over necks of different lengths.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Pieces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CompactBorders
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Together
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Turn

/-!
# Glued operators on necks of different lengths

The same manifold has a short neck for one metric and a long neck for another one.  An operator
which is glued from two halves is the same for both necks, up to its corner, if the further unknowns
and equations live before the necks.

## Main definition

* `FurtherProofs.InstantonKnot.LongNeck.AgreeOn X Y K`: two necks have the same left half near
  `K`.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.carried_glued`.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (neckLeft neckLeft_eq_one)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

/-- Glued operators correspond if the further unknowns and equations do. -/
theorem carried_glued_eq {E F E₁ F₁ E' F' U W : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup U]
    [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W] {P : Pieces E F E' F'}
    {P₁ : Pieces E₁ F₁ E' F'} {a : E ≃L[ℝ] E₁} {b : F ≃L[ℝ] F₁} {S : E' × U →L[ℝ] F' × W}
    (h1 : ∀ u, b (P.glueF (S (0, u)).1) = P₁.glueF (S (0, u)).1)
    (h2 : ∀ x u, (S (P.cut x, u)).2 = (S (P₁.cut (a x), u)).2) (D : E →L[ℝ] F) :
    carried a b (P.glued D S) = P₁.glued (b ∘L D ∘L a.symm) S := by
  refine ContinuousLinearMap.ext fun ⟨x, u⟩ => ?_
  obtain ⟨x, rfl⟩ := a.surjective x
  refine (congrArg (fun y => (b (P.glued D S (y, u)).1, (P.glued D S (y, u)).2))
    (a.symm_apply_apply x)).trans (Prod.ext ?_ (h2 x u))
  rw [Pieces.glued_apply, Pieces.glued_apply, map_add, h1]
  simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R]
  {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' L n} {T'' : MetricFrame I'' R n}
  {s s₁ : L → ℝ} {s' s₁' : R → ℝ} {r r₁ : ℝ} {G : T.Stretch} {K : Set L} {K' : Set R} {x : L}

/-- Two necks, for the metric of the manifold and for the metric `G`, have the same left half near
`K`, and there nothing is cut off. -/
def AgreeOn (X : LongNeck T' s T'' s' T r) (Y : LongNeck T' s₁ T'' s₁' (T.stretch G) r₁)
    (K : Set L) : Prop :=
  ∀ x ∈ K, s x < r / 2 ∧ s₁ x < r₁ / 2 ∧
    ∀ᶠ y in 𝓝 x, Y.left y = X.left y ∧ G.toFun (X.left y) = 1

/-- Before the neck nothing is cut off. -/
private theorem neckLeft_eq (X : LongNeck T' s T'' s' T r) (hx : s x < r / 2) :
    x ∈ X.left.source ∧ neckLeft (s x / r - 1) = 1 := by
  have hr := X.pos
  refine ⟨?_, neckLeft_eq_one ?_⟩
  · rw [X.isNeckHalf_left.source_eq]
    exact hx.trans (by linarith)
  · have h1 : s x / r < 1 / 2 := (div_lt_iff₀ hr).2 (by linarith)
    linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace L] [BorelSpace L]
  {X : LongNeck T' s T'' s' T r} {Y : LongNeck T' s₁ T'' s₁' (T.stretch G) r₁}

/-- Functions which vanish off `K` are glued in the same way. -/
private theorem AgreeOn.cutLp_eq (h : X.AgreeOn Y K) {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {b : Lp W 2 T.volume ≃L[ℝ] Lp W 2 (T.stretch G).volume}
    (hb : ∀ f, b f =ᵐ[T.volume] f) {f : Lp W 2 T'.volume} (hf : ∀ᵐ x ∂T'.volume, x ∉ K → f x = 0) :
    b (X.isSharedCutoff.symm.cutLp W f) = Y.isSharedCutoff.symm.cutLp W f := by
  have hv : (T.stretch G).volume ≪ T.volume := by
    rw [G.volume_stretch]
    exact withDensity_absolutelyContinuous _ _
  refine Lp.ext ?_
  filter_upwards [hv.ae_le (hb (X.isSharedCutoff.symm.cutLp W f)),
    hv.ae_le (X.isSharedCutoff.symm.coeFn_cutLp f), Y.isSharedCutoff.symm.coeFn_cutLp f,
    hv.ae_le (X.isSharedCutoff.symm.toIsIdentification.ae_comp hf),
    Y.isSharedCutoff.symm.toIsIdentification.ae_comp hf] with y h1 h2 h3 h4 h5
  rw [h1, h2, h3]
  by_cases hy : ∃ x ∈ K, X.left x = y
  · obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨h6, h7, h8⟩ := h x hx
    obtain ⟨h9, h10⟩ := X.neckLeft_eq h6
    obtain ⟨h11, h12⟩ := Y.neckLeft_eq h7
    have h13 := h8.self_of_nhds.1
    rw [X.isSharedCutoff.apply_eq x h9, h10, X.left.left_inv h9, ← h13,
      Y.isSharedCutoff.apply_eq x h11, h12, Y.left.left_inv h11]
  · have h6 : neckLeft (X.time y / r) • f (X.left.symm y) = 0 := by
      by_cases h6 : y ∈ X.left.target
      · rw [h4 h6 fun h7 => hy ⟨_, h7, X.left.right_inv h6⟩, smul_zero]
      · rw [X.isSharedCutoff.symm.eq_zero h6, zero_smul]
    have h7 : neckLeft (Y.time y / r₁) • f (Y.left.symm y) = 0 := by
      by_cases h7 : y ∈ Y.left.target
      · rw [h5 h7 fun h8 => hy ⟨_, h8, ((h _ h8).2.2.self_of_nhds.1).symm.trans
          (Y.left.right_inv h7)⟩, smul_zero]
      · rw [Y.isSharedCutoff.symm.eq_zero h7, zero_smul]
    rw [h6, h7]

variable [BoundarylessManifold I' L] [SigmaCompactSpace L] [T2Space L] [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {F : MetricBundle T V}
  {F' : MetricBundle T' V} {F₁ : MetricBundle (T.stretch G) V} {a : F.jets ≃L[ℝ] F₁.jets} {p q : ℕ}

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
/-- Equations in `K` do not see the cut. -/
private theorem AgreeOn.snd_apply_eq (h : X.AgreeOn Y K) {hF : F'.IsIdentification F X.left}
    {hF₁ : F'.IsIdentification F₁ Y.left} (ha : ∀ (J : F.jets) (w : M → V), F.IsJet J.1 w →
      ∃ w', F₁.IsJet (a J).1 w' ∧ ∀ x, G.toFun x = 1 → w' x = w x)
    {S : F'.jets × (Fin p → ℝ) →L[ℝ] Lp W 2 T'.volume × (Fin q → ℝ)} (hS : LivesIn K S) (J : F.jets)
    (u : Fin p → ℝ) : (S (X.isSharedCutoff.cutJets hF J, u)).2 =
      (S (Y.isSharedCutoff.cutJets hF₁ (a J), u)).2 := by
  let A : F.jets →L[ℝ] F'.jets := X.isSharedCutoff.cutJets hF
  let B : F.jets →L[ℝ] F'.jets := Y.isSharedCutoff.cutJets hF₁ ∘L (a : F.jets →L[ℝ] F₁.jets)
  have h1 (J : F.jets) : (S (A J - B J, 0)).2 = 0 := by
    refine MetricBundle.jets_induction (P := fun J => (S (A J - B J, 0)).2 = 0)
      (isClosed_eq (by fun_prop) continuous_const) (fun J w _ hJ => hS.apply_eq_zero _ ?_) J
    obtain ⟨w', hJ', hw⟩ := ha J w hJ
    have h2 := X.isSharedCutoff.isJet_cutJets hF hJ
    have h3 := Y.isSharedCutoff.isJet_cutJets hF₁ hJ'
    refine (h2.sub h3).mem_supportedJets (J := A J - B J) fun x hx hxK => ?_
    obtain ⟨h4, h5, h6⟩ := h x hxK
    refine notMem_tsupport_iff_eventuallyEq.2 ?_ hx
    filter_upwards [X.isNeckTime_left.contMDiff.continuous.continuousAt.eventually_lt_const h4,
      Y.isNeckTime_left.contMDiff.continuous.continuousAt.eventually_lt_const h5, h6]
      with y h7 h8 ⟨h9, h10⟩
    rw [(X.neckLeft_eq h7).2, (Y.neckLeft_eq h8).2, h9, hw _ h10, sub_self, Pi.zero_apply]
  have h2 : S (A J, u) - S (B J, u) = S (A J - B J, 0) := by
    rw [← map_sub, Prod.mk_sub_mk, sub_self]
  exact sub_eq_zero.1 ((congrArg Prod.snd h2).trans (h1 J))

variable [FiniteDimensional ℝ E''] [MeasurableSpace E''] [BorelSpace E''] [MeasurableSpace R]
  [BorelSpace R] [BoundarylessManifold I'' R] [SigmaCompactSpace R] [T2Space R]
  {F'' : MetricBundle T'' V}

/-- **Glued operators do not see the length of the neck** but in their corner, if the further
unknowns and equations live before the neck. -/
theorem carried_glued {p' q' : ℕ} (h : X.AgreeOn Y K) (h' : X.swap.AgreeOn Y.swap K')
    {hL : F'.IsIdentification F X.left} {hR : F''.IsIdentification F X.right}
    {hL₁ : F'.IsIdentification F₁ Y.left} {hR₁ : F''.IsIdentification F₁ Y.right}
    (ha : ∀ (J : F.jets) (w : M → V), F.IsJet J.1 w →
      ∃ w', F₁.IsJet (a J).1 w' ∧ ∀ x, G.toFun x = 1 → w' x = w x)
    {b : Lp W 2 T.volume ≃L[ℝ] Lp W 2 (T.stretch G).volume} (hb : ∀ f, b f =ᵐ[T.volume] f)
    {S' : F'.jets × (Fin p → ℝ) →L[ℝ] Lp W 2 T'.volume × (Fin q → ℝ)}
    {S'' : F''.jets × (Fin p' → ℝ) →L[ℝ] Lp W 2 T''.volume × (Fin q' → ℝ)} (hS' : LivesIn K S')
    (hS'' : LivesIn K' S'') (D : F.jets →L[ℝ] Lp W 2 T.volume) :
    carried a b ((X.pieces W hL hR).glued D (together S' S'')) =
      (Y.pieces W hL₁ hR₁).glued (b ∘L D ∘L a.symm) (together S' S'') := by
  refine carried_glued_eq (fun w => ?_) (fun J w => ?_) D
  · have h0 := (append p p').surjective w
    obtain ⟨⟨u, v⟩, rfl⟩ := h0
    have h1 := congrArg Prod.fst (together_apply (S₁ := S') (S₂ := S'') (0, 0) u v)
    refine (congrArg (fun w => b ((X.pieces W hL hR).glueF w)) h1).trans (Eq.trans ?_
      (congrArg (Y.pieces W hL₁ hR₁).glueF h1).symm)
    exact (map_add b _ _).trans (congrArg₂ (· + ·) (h.cutLp_eq hb (hS'.ae_eq_zero u))
      (h'.cutLp_eq hb (hS''.ae_eq_zero v)))
  · have h0 := (append p p').surjective w
    obtain ⟨⟨u, v⟩, rfl⟩ := h0
    refine (congrArg Prod.snd (together_apply (S₁ := S') (S₂ := S'') _ u v)).trans (Eq.trans ?_
      (congrArg Prod.snd (together_apply (S₁ := S') (S₂ := S'') _ u v)).symm)
    exact congrArg (append q q')
      (Prod.ext (h.snd_apply_eq ha hS' J u) (h'.snd_apply_eq ha hS'' J v))

end FurtherProofs.InstantonKnot.LongNeck
