/-
Borders over a cobordism and over its ends, moved to their places.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.EndLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.Ends
import Canon.Lemmas.FurtherProofs.SingularCobordism.EndReading
import Canon.Lemmas.FurtherProofs.SingularCobordism.TestBorders
import Canon.Lemmas.FurtherProofs.SingularForms.SphereHessian
import Canon.Lemmas.FurtherProofs.SingularSigns.MovedApart
import Canon.Lemmas.FurtherProofs.SingularSigns.MovedBorders
import Canon.Lemmas.FurtherProofs.SingularSigns.WeightedSpaces

/-!
# Borders which are moved to their places

An end of the four-orbifold of a cobordism is cut far out.  This gives the orbifold itself and the
whole cylinder over the end.  Borders of smooth sections with compact support over the cobordism do
not see a late cut.  Borders over the cylinder, moved far out in time, are borders over the
cobordism, up to a positive factor in the weighted spaces.

## Main definition

* `FurtherProofs.Orbifold.WeightedSpaces.forms`: the weighted spaces over a cylinder as spaces of
  one-forms.

## Main results

* `FurtherProofs.Orbifold.isPlaced_core`: **borders over the cobordism**.
* `FurtherProofs.Orbifold.isPlaced_end`: **borders over the cylinder over an end**.
-/

open scoped Manifold Quaternion Topology
open Set SingularInstanton MeasureTheory Filter
open FloerAnalysis.Orientation (Realisation)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (ImaginaryForm component consForm readForm readPair readPath readValue)
open Quaternion (linearIsometryEquivTuple)

set_option maxSynthPendingDepth 3

/-- Smooth sections with compact support vanish at late times and outside the slices. -/
private theorem exists_forall_eq_zero {S : SobolevData} {φ : PairPath} (hφ : φ ∈ S.testSections) :
    ∃ C, ∀ t x, ¬(|t| ≤ C ∧ x ∈ S.slice t) → (φ t).1 x = 0 ∧ ∀ a, (φ t).2 a x = 0 := by
  obtain ⟨-, -, -, K, hK, hKS, h0⟩ := hφ
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn continuous_fst.continuousOn
  exact ⟨C, fun t x h => h0 t x fun h1 => h ⟨hC _ h1, hKS _ h1⟩⟩

/-- The reading of a multiple of a pair. -/
private theorem readPair_smul {Y : Type*} {R : Gram} {r : Y → ℍ[ℝ]} {x : Y} (c : ℝ) (u : Pair) :
    readPair R r (c • u) x = c • readPair R r u x :=
  WithLp.ofLp_injective 2 (Prod.ext rfl (PiLp.ext fun i => by
    simp [readPair, readForm, Finset.smul_sum, smul_comm _ c]))

/-- Glueing on the second piece. -/
private theorem swap_glueF {E F E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (P : InstantonKnot.Pieces E F (E₁ × E₂) (F₁ × F₂)) (y : F₂) :
    P.swap.glueF (y, 0) = P.glueF (0, y) := rfl

section Neck

open InstantonKnot (Pieces)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I' L] [MeasurableSpace L] [BorelSpace L] [T2Space L] {E'' : Type*}
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E''] [MeasurableSpace E'']
  [BorelSpace E''] {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  [I''.Boundaryless] {R : Type*} [TopologicalSpace R] [OrbifoldSpace I'' R] [MeasurableSpace R]
  [BorelSpace R] [T2Space R] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' L n}
  {T'' : MetricFrame I'' R n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T' V} {F'' : MetricBundle T'' V} {s : L → ℝ}
  {s' : R → ℝ} {r : ℝ} (X : LongNeck T' s T'' s' T r) (hF' : F'.IsIdentification F X.left)
  (hF'' : F''.IsIdentification F X.right)

/-- Glueing functions on the left half. -/
private theorem coeFn_glueF_left (f : Lp W 2 T'.volume) : (X.pieces W hF' hF'').glueF (f, 0)
    =ᵐ[T.volume] fun y => PropertyP.neckLeft (X.time y / r) • f (X.left.symm y) := by
  have h : (X.pieces W hF' hF'').glueF (f, 0) = X.isSharedCutoff.symm.cutLp W f := by
    simp [LongNeck.pieces]
  exact h ▸ X.isSharedCutoff.symm.coeFn_cutLp f

/-- Glueing functions on the right half. -/
private theorem coeFn_glueF_right (f : Lp W 2 T''.volume) : (X.pieces W hF' hF'').glueF (0, f)
    =ᵐ[T.volume] fun y => PropertyP.neckLeft (-X.time y / r) • f (X.right.symm y) := by
  have h : (X.pieces W hF' hF'').glueF (0, f) = X.swap.isSharedCutoff.symm.cutLp W f := by
    simp [LongNeck.pieces]
  exact h ▸ X.swap.isSharedCutoff.symm.coeFn_cutLp f

/-- Cutting sections on the left half. -/
private theorem jetValue_cut_fst (J : F.jets) : F'.jetValue ((X.pieces W hF' hF'').cut J).1
    =ᵐ[T'.volume] fun x => PropertyP.neckLeft (s x / r - 1) • F.jetValue J (X.left x) :=
  (Lp.ext_iff.1 (X.isSharedCutoff.jetValue_cutJets hF' J)).trans
    (X.isSharedCutoff.coeFn_cutLp (F.jetValue J))

/-- Cutting sections on the right half. -/
private theorem jetValue_cut_snd (J : F.jets) : F''.jetValue ((X.pieces W hF' hF'').cut J).2
    =ᵐ[T''.volume] fun x => PropertyP.neckLeft (s' x / r - 1) • F.jetValue J (X.right x) :=
  (Lp.ext_iff.1 (X.swap.isSharedCutoff.jetValue_cutJets hF'' J)).trans
    (X.swap.isSharedCutoff.coeFn_cutLp (F.jetValue J))

end Neck

section Slice

variable {N : SliceDatum (𝓡 3)} {V : Set ℍ[ℝ]} {G : Gram}

/-- The weighted spaces over the cylinder over a slice as spaces of one-forms. -/
def WeightedSpaces.forms (𝒮 : WeightedSpaces N V G) (ε : ℝ) :
    Realisation (𝒮.unknowns ε) (𝒮.values ε) (cylinderData V G).forms
      N.bundle.cylinder.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume) where
  emb := N.bundle.toPairJets.symm.toLinearMap ∘ₗ (𝒮.realisation ε).emb
  tgt := (toPairs N.frame).symm.toLinearMap ∘ₗ (𝒮.realisation ε).tgt
  emb_injective := N.bundle.toPairJets.symm.injective.comp (𝒮.realisation ε).emb_injective
  tgt_injective := (toPairs N.frame).symm.injective.comp (𝒮.realisation ε).tgt_injective
  denseRange_tgt := (toPairs N.frame).symm.surjective.denseRange.comp
    (𝒮.realisation ε).denseRange_tgt (toPairs N.frame).symm.continuous
  exists_form q hq := by
    obtain ⟨l, hl⟩ := (𝒮.realisation ε).exists_form q hq
    exact ⟨l ∘L N.bundle.toPairJets.toContinuousLinearMap, fun u => (hl u).trans
      (congrArg l (N.bundle.toPairJets.apply_symm_apply _).symm)⟩
  forms_separate := (𝒮.realisation ε).forms_separate

namespace WeightedSpaces

variable {𝒮 : WeightedSpaces N V G} {ε : ℝ}

/-- Sections with a derivative as square integrable forms. -/
theorem jetValue_emb_forms (u : 𝒮.unknowns ε) :
    N.bundle.cylinder.imaginaryForms.jetValue ((𝒮.forms ε).emb u) =
      (𝒮.forms ε).tgt ⟨u, (𝒮.areWeightedPaths ε).le u.2⟩ := by
  refine (toPairs N.frame).injective ((QuaternionBundle.jetValue_toPairJets _).symm.trans ?_)
  refine (congrArg N.bundle.imaginaryPairs.cylinder.jetValue
    (N.bundle.toPairJets.apply_symm_apply _)).trans ?_
  exact ((𝒮.areWeightedPaths ε).jetValue_emb u).trans
    ((toPairs N.frame).apply_symm_apply _).symm

/-- The values of the forms are read off from the sections. -/
theorem IsReadBy.toForm_tgt_forms {R : Gram} {r : N.Slice → ℍ[ℝ]} (h𝒮 : 𝒮.IsReadBy R r)
    (f : 𝒮.values ε) : ∀ᵐ q ∂N.frame.cylinder.volume,
      InstantonKnot.toForm ((𝒮.forms ε).tgt f q) =
        Real.exp (ε * q.1) • consForm 3 ℍ[ℝ] (readPair R r (ofClass f q.1) q.2) := by
  have h1 : toPairs N.frame ((𝒮.forms ε).tgt f) = (𝒮.realisation ε).tgt f :=
    (toPairs N.frame).apply_symm_apply _
  filter_upwards [h𝒮 ε f, coeFn_toPairs ((𝒮.forms ε).tgt f)] with q e1 e2
  rw [h1] at e2
  rw [← map_smul, ← e1, e2]
  exact ((consForm 3 ℍ[ℝ]).apply_symm_apply _).symm

end WeightedSpaces

end Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {V : ℝ → Set ℍ[ℝ]}
  {G R : Gram4} {A₀ : PairPath} {r : X → ℝ × ℍ[ℝ]} {κ : Type*} {N : κ → SliceDatum (𝓡 3)}
  {ς : κ → ℝ} {W : F.Ends N ς} {k : κ} {V' : Set ℍ[ℝ]} {G' R' : Gram} {A' : Form}
  {r' : (N k).Slice → ℍ[ℝ]} {c : ℝ}

/-- Bounded times are early for cuts which are far out. -/
private theorem eventually_neg_mul_le (W : F.Ends N ς) (k : κ) (b : ℝ) :
    ∀ᶠ a : Ioi (0 : ℝ) in atTop, ∀ t, |t| ≤ b → -ς k * t ≤ a / 2 := by
  filter_upwards [eventually_ge_atTop (⟨max (2 * b) 1, by simp⟩ : Ioi (0 : ℝ))] with a ha t ht
  have h1 : |ς k| = 1 := by
    have h := congrArg abs (W.sign_mul_self k)
    rw [abs_mul, abs_one] at h
    nlinarith [abs_nonneg (ς k)]
  have h2 := neg_le_abs (ς k * t)
  rw [abs_mul, h1, one_mul] at h2
  have h3 : 2 * b ≤ a.1 := (le_max_left _ _).trans ha
  linarith

/-- Bounded times are moved to the end. -/
private theorem eventually_pos (W : F.Ends N ς) (k : κ) (b : ℝ) :
    ∀ᶠ a : Ioi (0 : ℝ) in atTop, ∀ t, |t| ≤ b → 0 < ς k * (t + ς k * (2 * a + 3)) := by
  filter_upwards [eventually_neg_mul_le W k b] with a ha t ht
  rw [mul_add, ← mul_assoc, W.sign_mul_self, one_mul]
  linarith [ha t ht, a.2.out]

/-- One-forms over the cobordism on an end. -/
private theorem readPath_map (hk : W.IsReadAt k V R r V' R' r' c) (ε : ℝ) (u : PairPath) {s : ℝ}
    {q : ℝ × (N k).Slice} (hq : 0 < ς k * (q.1 + s)) (hV : r' q.2 ∈ V') :
    Real.exp (ε * (r ((W.endAt k).map (q.1 + s, q.2))).1) •
      readPath R r u ((W.endAt k).map (q.1 + s, q.2)) = Real.exp (ε * (s + c)) •
        Real.exp (ε * q.1) • consForm 3 ℍ[ℝ] (readPair R' r' (u (q.1 + (s + c))) q.2) := by
  have h1 := hk.map_eq (q.1 + s, q.2) hq
  have h2 := hk.frame_eq (q.1 + s) hq hV
  have h3 : readPath R r u ((W.endAt k).map (q.1 + s, q.2)) =
      consForm 3 ℍ[ℝ] (readPair R' r' (u (q.1 + s + c)) q.2) := by
    refine PiLp.ext (Fin.cases ?_ fun i => ?_) <;>
      simp [readPath, readPair, readForm, component, h1, h2, productGram, Fin.sum_univ_succ]
  rw [h3, h1, smul_smul, ← Real.exp_add, ← mul_add, add_comm (s + c), ← add_assoc]

/-- Values of operators over the cobordism on an end. -/
private theorem readValue_map (hk : W.IsReadAt k V R r V' R' r' c) (ε : ℝ) (u : PairPath) {s : ℝ}
    {q : ℝ × (N k).Slice} (hq : 0 < ς k * (q.1 + s)) (hV : r' q.2 ∈ V') :
    Real.exp (ε * (r ((W.endAt k).map (q.1 + s, q.2))).1) •
      readValue R r u ((W.endAt k).map (q.1 + s, q.2)) = Real.exp (ε * (s + c)) •
        Real.exp (ε * q.1) • consForm 3 ℍ[ℝ] (readPair R' r' (u (q.1 + (s + c))) q.2) := by
  refine Eq.trans (congrArg _ (PiLp.ext (Fin.cases ?_ fun i => ?_))) (readPath_map hk ε u hq hV) <;>
    simp [readValue, readPath, component, hk.map_eq (q.1 + s, q.2) hq,
      hk.frame_eq (q.1 + s) hq hV, productGram, Fin.sum_univ_succ]

variable [MeasurableSpace E] [BorelSpace E]

/-- Late points lie on the end. -/
private theorem exists_map_eq (h : IsCobordism V G A₀ R F r) (hk : W.IsReadAt k V R r V' R' r' c)
    (h' : IsSphere V' G' A' R' (N k).bundle r') {x : X} (hx : (r x).2 ∈ V') {t : ℝ}
    (ht : 0 < ς k * t) (hxt : t + c = (r x).1) : ∃ z, (W.endAt k).map (t, z) = x := by
  obtain ⟨z, hz⟩ := h'.subset_range hx
  exact ⟨z, h.injective ((hk.map_eq (t, z) ht).trans (Prod.ext hxt hz))⟩

variable [I.Boundaryless] [MeasurableSpace X] [BorelSpace X] [T2Space X]

/-- Cutting far out on an end does not change sections over a compact set. -/
private theorem eventually_cut (W : F.Ends N ς) (k : κ) {K : Set X} (hK : IsCompact K) :
    ∀ᶠ a in atTop, ∀ J, ∀ᵐ x ∂T.volume, x ∈ K →
      F.imaginaryForms.jetValue ((W.pieces k a).cut J).1 x = F.imaginaryForms.jetValue J x := by
  let s : X → ℝ := lateTimeOn W.time (fun k => ((W.endAt k).toEnd (W.sign_mul_self k)).toEnd) {k}
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := s)
    (W.isEndSystem.isNeckTime_lateTimeOn {k}).contMDiff.continuous.continuousOn
  filter_upwards [eventually_ge_atTop (⟨max (2 * C) 1, by simp⟩ : Ioi (0 : ℝ))] with a ha J
  have h2 : F.imaginaryForms.jetValue ((W.pieces k a).cut J).1 =ᵐ[T.volume]
      fun x => PropertyP.neckLeft (s x / a - 1) • F.imaginaryForms.jetValue J x :=
    jetValue_cut_fst (W.isEndSystem.neck k a.2) _ _ J
  filter_upwards [h2] with x e1 hx
  have h3 : 2 * C ≤ a.1 := (le_max_left _ _).trans ha
  have h4 : s x / a ≤ 1 / 2 :=
    (div_le_iff₀ a.2).2 (by linarith [(le_abs_self _).trans (hC x hx)])
  rw [e1, PropertyP.neckLeft_eq_one (by linarith), one_smul]

variable {𝒮 : BordismSpaces F V G R r}

/-- **Borders over the cobordism** hardly see an end which is cut far out. -/
theorem isPlaced_core (h : IsCobordism V G A₀ R F r) {b : Border PairPath PairPath} {ε : ℝ}
    (hψ : ∀ j, toClass (b.ψ j) ∈ 𝒮.values ε)
    (hQ : ∀ i, (fun u => b.Q u i) ∈ (cobordismSpaces V G).testForms) :
    (𝒮.realisation ε).IsPlaced (𝒮.realisation ε) atTop (W.pieces k) (fun _ => id) (fun _ => id)
      (fun _ => 1) (classBorder b) := by
  refine ⟨fun _ => one_pos, fun j => ?_, fun i => ?_⟩
  · let f := (𝒮.realisation ε).tgt ⟨_, hψ j⟩
    have h1 : Tendsto (fun a => (W.pieces k a).glueF (f, 0)) atTop (𝓝 f) :=
      W.isEndSystem.tendsto_glueF k (ImaginaryForm 4) _ _ f
    refine ⟨_, by simpa using h1.const_sub f, .of_forall fun a => ⟨hψ j, hψ j, ?_⟩⟩
    exact (add_sub_cancel _ f).symm.trans (one_smul ℝ _).symm
  · obtain ⟨η, ⟨-, -, -, K, hK, hKV, h0⟩, e⟩ := hQ i
    filter_upwards [eventually_cut W k (h.isCompact_preimage hK hKV)] with a ha u v hv
    refine (one_mul _).trans ((congrFun e _).symm.trans (Eq.trans ?_ (congrFun e _)))
    have h3 : ∀ᵐ x ∂T.volume, ((r x).1, toQuaternion (linearIsometryEquivTuple (r x).2)) ∈ K →
        valueAt (ofClass u) ((r x).1, linearIsometryEquivTuple (r x).2) =
          valueAt (ofClass v) ((r x).1, linearIsometryEquivTuple (r x).2) := by
      filter_upwards [ha ((𝒮.realisation ε).emb u), 𝒮.toForm_emb ε u, 𝒮.toForm_emb ε v]
        with x e1 e2 e3 hx
      have h4 : toQuaternion (linearIsometryEquivTuple (r x).2) = (r x).2 :=
        linearIsometryEquivTuple.symm_apply_apply _
      rw [h4] at hx
      rw [hv, e1 hx, e2] at e3
      exact h.valueAt_eq_of_readPath (hKV _ hx)
        (smul_right_injective _ (Real.exp_pos (ε * (r x).1)).ne' e3)
    refine integral_congr_ae ?_
    filter_upwards [h.ae_of_ae (P := fun p => (p.1, toQuaternion p.2) ∈ K →
      valueAt (ofClass u) p = valueAt (ofClass v) p) h3] with p hp
    by_cases hpK : (p.1, toQuaternion p.2) ∈ K
    · exact congrArg (fun q : ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) =>
        inner ℝ (valueAt η p).1 q.1 + ∑ a, inner ℝ ((valueAt η p).2 a) (q.2 a)) (hp (hKV _ hpK) hpK)
    · obtain ⟨h5, h6⟩ := h0 p.1 (toQuaternion p.2) hpK
      simp [valueAt, h5, h6]

/-- Cutting far out on an end keeps sections over the cylinder with a bounded support. -/
private theorem eventually_cut_end (W : F.Ends N ς) (k : κ) (b : ℝ) :
    ∀ᶠ a : Ioi (0 : ℝ) in atTop,
      (∀ {p : X → Prop}, (∀ᵐ x ∂T.volume, p x) → ∀ᵐ q ∂(N k).frame.cylinder.volume, |q.1| ≤ b →
        p ((W.endAt k).map (q.1 + ς k * (2 * a + 3), q.2))) ∧
      (∀ (e : ℝ) f g, (∀ᵐ x ∂T.volume, f x ≠ 0 →
          ∃ q : ℝ × (N k).Slice, |q.1| ≤ b ∧
            (W.endAt k).map (q.1 + ς k * (2 * a + 3), q.2) = x) →
        (∀ᵐ q ∂(N k).frame.cylinder.volume, b < |q.1| → g q = 0) →
        (∀ᵐ q ∂(N k).frame.cylinder.volume, |q.1| ≤ b →
          f ((W.endAt k).map (q.1 + ς k * (2 * a + 3), q.2)) = e • g q) →
        f = e • (W.pieces k a).glueF (0, g)) ∧
      ∀ J, ∀ᵐ q ∂(N k).frame.cylinder.volume, |q.1| ≤ b →
        (N k).bundle.cylinder.imaginaryForms.jetValue ((W.pieces k a).cut J).2 q =
          F.imaginaryForms.jetValue J ((W.endAt k).map (q.1 + ς k * (2 * a + 3), q.2)) := by
  filter_upwards [eventually_neg_mul_le W k b] with a ha
  let P := W.isEndSystem.neck k a.2
  have h0 {t : ℝ} (ht : |t| ≤ b) : -ς k * t < 2 * a := by linarith [ha t ht, a.2.out]
  have h1 {t : ℝ} (ht : |t| ≤ b) : PropertyP.neckLeft (-ς k * t / a - 1) = 1 := by
    have h4 : -ς k * t / a ≤ 1 / 2 := (div_le_iff₀ a.2).2 (by linarith [ha t ht])
    exact PropertyP.neckLeft_eq_one (by linarith)
  refine ⟨fun hp => ?_, fun e f g hf hg hfg => ?_, fun J => ?_⟩
  · filter_upwards [P.isNeckHalf_right.toIsIdentification.ae_comp hp] with q hq hqb
    exact hq (P.isNeckHalf_right.source_eq ▸ h0 hqb)
  · have h2 : (W.pieces k a).glueF (0, g) =ᵐ[T.volume]
        fun x => PropertyP.neckLeft (-P.time x / a) • g (P.right.symm x) :=
      (coeFn_glueF_right (W.isEndSystem.neck k a.2) _ _) g
    have h3 {q : ℝ × (N k).Slice} (hq : |q.1| ≤ b) : q ∈ P.right.source :=
      P.isNeckHalf_right.source_eq ▸ h0 hq
    have h4 := P.isNeckHalf_right.toIsIdentification.symm
    refine Lp.ext (.symm ((Lp.coeFn_smul e _).trans ?_))
    filter_upwards [h2, hf, h4.ae_comp hg, h4.ae_comp hfg] with x e0 e1 e2 e3
    rw [Pi.smul_apply, e0]
    by_cases hx : x ∈ P.right.target
    · have h5 := P.right.right_inv hx
      by_cases h6 : |(P.right.symm x).1| ≤ b
      · have h7 : -P.time x = -ς k * (P.right.symm x).1 - a :=
          (congrArg (fun x => -P.time x) h5).symm.trans (P.isNeckHalf_right.apply_eq _ (h0 h6))
        rw [h7, sub_div, div_self a.2.ne', h1 h6, one_smul]
        exact (e3 hx h6).symm.trans (congrArg f h5)
      · rw [e2 hx (not_le.1 h6), smul_zero, smul_zero]
        by_contra h7
        obtain ⟨q, hq, h8⟩ := e1 (Ne.symm h7)
        exact h6 ((congrArg P.right.symm h8).symm.trans (P.right.left_inv (h3 hq)) ▸ hq)
    · have h5 : a ≤ -P.time x := not_lt.1 fun h5 => hx (P.isNeckHalf_right.target_eq.ge h5)
      rw [PropertyP.neckLeft_eq_zero (by linarith [(one_le_div₀ a.2).2 h5]), zero_smul, smul_zero]
      by_contra h7
      obtain ⟨q, hq, h8⟩ := e1 (Ne.symm h7)
      exact hx (h8 ▸ P.right.map_source (h3 hq))
  · have h2 : (N k).bundle.cylinder.imaginaryForms.jetValue ((W.pieces k a).cut J).2
        =ᵐ[(N k).frame.cylinder.volume] fun q => PropertyP.neckLeft (-ς k * q.1 / a - 1) •
          F.imaginaryForms.jetValue J ((W.endAt k).map (q.1 + ς k * (2 * a + 3), q.2)) :=
      jetValue_cut_snd (W.isEndSystem.neck k a.2) _ _ J
    filter_upwards [h2] with q e1 hq
    rw [e1, h1 hq, one_smul]

/-- **Sections over the cylinder over an end** which are moved far out. -/
private theorem eventually_tgt_eq (h : IsCobordism V G A₀ R F r)
    (hk : W.IsReadAt k V R r V' R' r' c) (h' : IsSphere V' G' A' R' (N k).bundle r')
    {𝒮' : WeightedSpaces (N k) V' G'} (h𝒮' : 𝒮'.IsReadBy R' r') {ψ : PairPath}
    (hψ : ψ ∈ (cylinderData V' G').testSections) {ε : ℝ} (hf : toClass ψ ∈ 𝒮'.values ε) :
    ∀ᶠ a : Ioi (0 : ℝ) in atTop,
      ∃ h1 : mapClass (shift (ς k * (2 * a + 3) + c)) (toClass ψ) ∈ 𝒮.values ε,
        (𝒮.realisation ε).tgt ⟨_, h1⟩ = Real.exp (ε * (ς k * (2 * a + 3) + c)) •
          (W.pieces k a).glueF (0, (𝒮'.forms ε).tgt ⟨_, hf⟩) := by
  have h0 (C : ℝ) : ∀ᶠ a : Ioi (0 : ℝ) in atTop, ∀ t, |t| ≤ C →
      (cobordismSpaces V G).slice (t + (ς k * (2 * a + 3) + c)) = V' :=
    (eventually_pos W k C).mono fun a ha t ht => by
      rw [← add_assoc]
      exact hk.slice_eq _ (ha t ht)
  have h1 : ∀ᵐ q ∂(N k).frame.cylinder.volume,
      InstantonKnot.toForm ((𝒮'.forms ε).tgt ⟨_, hf⟩ q) =
        Real.exp (ε * q.1) • consForm 3 ℍ[ℝ] (readPair R' r' (ψ q.1) q.2) := by
    filter_upwards [h𝒮'.toForm_tgt_forms ⟨_, hf⟩, h'.quasiMeasurePreserving.ae
      (coeFn_toClass (SobolevData.aestronglyMeasurable_of_test hψ))] with q e1 e2
    have h2 : toQuaternion (linearIsometryEquivTuple (r' q.2)) = r' q.2 :=
      linearIsometryEquivTuple.symm_apply_apply _
    simp only [valueAt, Prod.map, id, h2] at e2
    simp only [e1, readPair, readForm, ofClass, e2]
  obtain ⟨C, hC⟩ := exists_forall_eq_zero hψ
  filter_upwards [SobolevData.eventually_shift_mem (S := cylinderData V' G') (fun _ => rfl) h0 hψ,
    eventually_pos W k C, eventually_cut_end W k C] with a hφ hpos ha
  have e := toClass_shift hψ (ς k * (2 * a + 3) + c)
  have h4 := 𝒮.toClass_mem_values h hφ ε
  have h5 := BordismSpaces.toForm_tgt_toClass h hφ h4
  have h6 : mapClass (shift (ς k * (2 * a + 3) + c)) (toClass ψ) ∈ 𝒮.values ε := e ▸ h4
  refine ⟨h6, (congrArg (𝒮.realisation ε).tgt (Subtype.ext e.symm : ⟨_, h6⟩ = ⟨_, h4⟩)).trans ?_⟩
  refine ha.2.1 _ ((𝒮.realisation ε).tgt ⟨_, h4⟩) ((𝒮'.forms ε).tgt ⟨_, hf⟩) ?_ ?_ ?_
  · filter_upwards [h5] with x e1 hx
    have h7 : |(r x).1 - (ς k * (2 * a + 3) + c)| ≤ C ∧ (r x).2 ∈ V' := by
      by_contra h7
      obtain ⟨h8, h9⟩ := hC _ _ h7
      refine hx (InstantonKnot.toForm.injective (e1.trans ?_))
      refine PiLp.ext (Fin.cases ?_ fun i => ?_) <;> simp [readValue, shift, h8, h9]
    obtain ⟨z, hz⟩ := exists_map_eq h hk h' h7.2 (hpos _ h7.1) (by ring)
    exact ⟨(_, z), h7.1, hz⟩
  · filter_upwards [h1] with q e1 hq
    obtain ⟨h7, h8⟩ := hC q.1 (r' q.2) fun h7 => h7.1.not_gt hq
    refine InstantonKnot.toForm.injective (e1.trans ?_)
    refine PiLp.ext (Fin.cases ?_ fun i => ?_) <;> simp [readPair, readForm, h7, h8]
  · filter_upwards [h1, ha.1 h5, h'.ae_mem] with q e1 e2 e3 hq
    refine InstantonKnot.toForm.injective ((e2 hq).trans ?_)
    rw [readValue_map hk ε _ (hpos _ hq) e3, map_smul, e1]
    simp only [shift, add_sub_cancel_right]

/-- **Linear forms over the cylinder over an end** which are moved far out. -/
private theorem eventually_integralAgainst_eq (hk : W.IsReadAt k V R r V' R' r' c)
    (h' : IsSphere V' G' A' R' (N k).bundle r') {𝒮' : WeightedSpaces (N k) V' G'}
    (h𝒮' : 𝒮'.IsReadBy R' r') {η : PairPath} (hη : η ∈ (cylinderData V' G').testSections)
    (ε : ℝ) : ∀ᶠ a : Ioi (0 : ℝ) in atTop, ∀ (u : 𝒮.unknowns ε) (v : 𝒮'.unknowns ε),
      (𝒮'.forms ε).emb v = ((W.pieces k a).cut ((𝒮.realisation ε).emb u)).2 →
        Real.exp (ε * (ς k * (2 * a + 3) + c)) *
          integralAgainst η (ofClass (mapClass (shift (-(ς k * (2 * a + 3) + c))) u)) =
            integralAgainst η (ofClass v) := by
  obtain ⟨C, hC⟩ := exists_forall_eq_zero hη
  filter_upwards [eventually_pos W k C, eventually_cut_end W k C] with a hpos ha u v hv
  have h1 : ∀ᵐ q ∂(N k).frame.cylinder.volume, |q.1| ≤ C →
      valueAt (ofClass v) (q.1, linearIsometryEquivTuple (r' q.2)) =
        Real.exp (ε * (ς k * (2 * a + 3) + c)) • valueAt (ofClass u)
          (q.1 + (ς k * (2 * a + 3) + c), linearIsometryEquivTuple (r' q.2)) := by
    filter_upwards [ha.2.2 ((𝒮.realisation ε).emb u), ha.1 (𝒮.toForm_emb ε u),
      h𝒮'.toForm_tgt_forms ⟨v, (𝒮'.areWeightedPaths ε).le v.2⟩, h'.ae_mem] with q e1 e2 e3 e4 hq
    rw [← WeightedSpaces.jetValue_emb_forms, hv, e1 hq, e2 hq, readPath_map hk ε _ (hpos _ hq) e4,
      smul_comm, ← map_smul] at e3
    have e5 := (consForm 3 ℍ[ℝ]).injective (smul_right_injective _ (Real.exp_pos (ε * q.1)).ne' e3)
    have e6 := (h'.readPair_inj e4).1 ((readPair_smul _ _).trans e5)
    have e7 : toQuaternion (linearIsometryEquivTuple (r' q.2)) = r' q.2 :=
      linearIsometryEquivTuple.symm_apply_apply _
    simp only [valueAt, e7]
    exact (Prod.ext e6.1 (funext e6.2)).symm
  have h2 := h'.ae_of_ae (P := fun p => |p.1| ≤ C → valueAt (ofClass v) p =
    Real.exp (ε * (ς k * (2 * a + 3) + c)) •
      valueAt (ofClass u) (p.1 + (ς k * (2 * a + 3) + c), p.2)) h1
  refine (integral_const_mul _ _).symm.trans (integral_congr_ae ?_)
  filter_upwards [h2, coeFn_mapClass_shift (-(ς k * (2 * a + 3) + c)) u] with p e1 e2
  by_cases hp : |p.1| ≤ C ∧ toQuaternion p.2 ∈ V'
  · have e3 : valueAt (ofClass (mapClass (shift (-(ς k * (2 * a + 3) + c))) u)) p =
        valueAt (ofClass u) (p.1 + (ς k * (2 * a + 3) + c), p.2) := by
      rw [valueAt_ofClass, valueAt_ofClass, e2, sub_neg_eq_add]
    rw [e1 hp.2 hp.1, e3]
    simp [inner_smul_right, mul_add, Finset.mul_sum]
  · obtain ⟨e3, e4⟩ := hC _ _ hp
    simp [valueAt, e3, e4]

/-- **Borders over the cylinder over an end** which are moved far out. -/
theorem isPlaced_end (h : IsCobordism V G A₀ R F r) (hk : W.IsReadAt k V R r V' R' r' c)
    (h' : IsSphere V' G' A' R' (N k).bundle r') {𝒮' : WeightedSpaces (N k) V' G'}
    (h𝒮' : 𝒮'.IsReadBy R' r') {b : Border PairPath PairPath}
    (hb : (cylinderData V' G').IsTestBorder b) (ε : ℝ) :
    (𝒮.realisation ε).IsPlaced (𝒮'.forms ε) atTop (fun a => (W.pieces k a).swap)
      (fun a => mapClass (shift (ς k * (2 * a + 3) + c)))
      (fun a => mapClass (shift (-(ς k * (2 * a + 3) + c))))
      (fun a => Real.exp (ε * (ς k * (2 * a + 3) + c))) (classBorder b) := by
  refine .of_eventually_eq (fun _ => Real.exp_pos _) (fun j => ?_) fun i => ?_
  · have h1 := mem_iInter.1 ((𝒮'.isCompactBorder hb).vector_mem j) ε
    exact (eventually_tgt_eq h hk h' h𝒮' (hb.1 j) h1).mono fun a ha => ha.elim fun h2 h3 =>
      ⟨h2, h1, h3.trans (congrArg _ (swap_glueF _ _).symm)⟩
  · obtain ⟨η, hη, e⟩ := hb.2 i
    exact (eventually_integralAgainst_eq hk h' h𝒮' hη ε).mono fun a ha u v hv =>
      (congrArg (_ * ·) (congrFun e _)).symm.trans ((ha u v hv).trans (congrFun e _))

end FurtherProofs.Orbifold
