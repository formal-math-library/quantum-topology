/-
Operators on the weighted spaces of a cobordism which are given on smooth forms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.ExponentialFactor
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FieldFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.TameDeformation
import Canon.Lemmas.FurtherProofs.Orbifold.WeightedSigns.DiracOver
import Canon.Lemmas.FurtherProofs.SingularSigns.WeightedSequences

/-!
# Operators which are given on smooth forms

An operator on the weighted Sobolev spaces of a cobordism with data of singular instanton homology
is given by its values on smooth one-forms if it is continuous in `C¹`.  If these are the values of
a linearised equation of anti-self-duality over the orbifold with its ends, then the operator is
this equation, with the weight.

## Main result

* `FarTopology.Excision.CobordismData.IsWeighted.realises_sliceDeriv`: **the operator.**
-/

open scoped Manifold ContDiff Topology NNReal Quaternion
open Set Filter MeasureTheory InstantonWeb
open FloerAnalysis.Orientation (Realisation)
open FurtherProofs.InstantonKnot (ImaginaryForm toForm_imaginaryPart)
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FloerAnalysis.Orientation.Realisation

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}
  {R : Realisation U0 T0 Q0 W E} {D : U → T} {L : W →L[ℝ] E}

/-- Maps whose values are those of an operator are linear. -/
theorem realises_of_exists (h : ∀ u : U0, ∃ v : T0, (v : T) = D u ∧ R.tgt v = L (R.emb u))
    (hr : ∀ (w : W) (f : T0), L w = R.tgt f → w ∈ LinearMap.range R.emb) : R.Realises D L := by
  have h1 (u : U0) : D u ∈ T0 := by
    obtain ⟨v, hv, -⟩ := h u
    exact hv ▸ v.2
  have h2 (u : U0) : L (R.emb u) = R.tgt ⟨D u, h1 u⟩ := by
    obtain ⟨v, hv, hv'⟩ := h u
    exact hv'.symm.trans (congrArg R.tgt (Subtype.ext hv))
  refine ⟨⟨fun u v => ?_, fun c u => ?_⟩, h1, h2, hr⟩
  · refine congrArg Subtype.val (R.tgt_injective (a₁ := ⟨D (u + v : U0), h1 _⟩)
      (a₂ := ⟨D u, h1 u⟩ + ⟨D v, h1 v⟩) ?_)
    rw [map_add, ← h2, ← h2, ← h2, map_add, map_add]
  · refine congrArg Subtype.val (R.tgt_injective (a₁ := ⟨D (c • u : U0), h1 _⟩)
      (a₂ := c • ⟨D u, h1 u⟩) ?_)
    rw [map_smul, ← h2, ← h2, map_smul, map_smul]

end FloerAnalysis.Orientation.Realisation

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {τ : M → ℝ} {c : κ → ℝ} (hτ : W.IsClock τ c) {η : ℝ} {A : M → FormSpace} (hA : F.IsConnection A)
  (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C)

/-- **The linearised equation** of a family of perturbations, for the metric of the orbifold. -/
theorem Family.operator_eq_sliceDeriv {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [FiniteDimensional ℝ Λ] {P : Family F Λ} {l : Λ} (hl : P.metric l = 1) {S : Perturbation F}
    (hS : S.toFun = P.term l) : P.operator l A = S.sliceDeriv hA hb hC 0 := by
  obtain ⟨K, hK, h⟩ := P.exists_operator_eq l ⟨hA, hb⟩ hC
  exact ContinuousLinearMap.ext fun J => (h J).trans
    (Family.linearization_apply_zero (fun x => by rw [hl]; rfl) hS hA hK hb hC J)

/-- **Equations with a weight** gain one derivative, and lose one on sequences. -/
private theorem mem_limitSpace_and_exists_tendsToBy
    {B : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hN : ∀ k, (N k).term.IsRegular)
    (hB : ∀ k, (N k).term.IsCritical (B k)) {P : Perturbation F} {R : ℝ} {A₁ : M → FormSpace}
    (hP : ∀ k, (W.toEnd k).IsSliceTermAfter P.toFun R) (hA₁ : F.IsConnection A₁)
    (hA₁B : ∀ k t y, R < ε k * t → A₁ ((W.endAt k).map (t, y)) = liftForm (B k y))
    (hd : A - A₁ ∈ W.decayingForms) {k : ℕ}
    {L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (hL : ∃ K, IsTame W.formJet W.valueClass W.formSize W.valueSize k K
      (L - P.sliceDeriv hA hb hC 0)) (hη : η ∈ Icc (0 : ℝ) 1) :
    let L' := F.withWeight (hτ.isExponent.const_mul η) L
    (∀ x, L' x ∈ limitSpace W.valueClass (W.valueSize k) →
      x ∈ limitSpace W.formJet (W.formSize (k + 1))) ∧
    ∀ u x, TendsToBy W.formJet (W.formSize (k + 1)) u x →
      ∃ v, (∀ n, L' (W.formJet (u n)) = W.valueClass (v n)) ∧
        TendsToBy W.valueClass (W.valueSize k) v (L' x) := by
  have hG := QuaternionBundle.Ends.isGaining hN hP hB hA₁ hA₁B hA hd hb hC
  obtain ⟨K₁, hK₁⟩ := hτ.exists_isTame_withWeight k
  obtain ⟨K₂, hK₂⟩ := hL
  obtain ⟨K', hK'⟩ := QuaternionBundle.Ends.exists_valueSize_le hP hA₁ hA₁B hA hd hb hC k
  have hK := (hK₁ η hη L).add hK₂
  rw [sub_add_sub_cancel] at hK
  intro L'
  refine ⟨fun x hx => ?_, fun u x hu => ?_⟩
  · obtain ⟨D, hD⟩ := hG.exists_limitSize_le k (K₁ + K₂)
    have h1 := hD _ hK x
    simp only [add_sub_cancel] at h1
    exact (h1 hx).1
  · have h1 (w : W.decayingForms) : ∃ v, L' (W.formJet w) = W.valueClass v ∧
        W.valueSize k v ≤ ((K₁ + K₂ : ℝ≥0) + K') * W.formSize (k + 1) w := by
      obtain ⟨v, hv, hv'⟩ := hK w
      obtain ⟨v', h2, h3⟩ := hK' w
      refine ⟨v + v', ?_, (map_add_le_add _ _ _).trans ?_⟩
      · rw [map_add, ← hv, ← h2, ← add_apply, sub_add_cancel]
      · rw [add_mul]
        exact add_le_add ((hv' k le_rfl).trans (mul_le_mul_of_nonneg_left
          (hG.monotone_left k.le_succ w) (K₁ + K₂).coe_nonneg)) h3
    choose g hg hgν using h1
    have h2 (a b : W.decayingForms) : g a - g b = g (a - b) := hG.injective <| by
      rw [map_sub, ← hg, ← hg, ← hg, map_sub, map_sub]
    exact ⟨fun n => g (u n), fun n => hg _,
      by simpa only [Function.comp_def, hg] using (L'.continuous.tendsto _).comp hu.tendsto,
      squeeze_zero (fun _ => apply_nonneg _ _) (fun n => (congrArg _ (h2 _ _)).trans_le (hgν _))
        (by simpa using hu.tendsto_sub.const_mul ((K₁ + K₂ : ℝ≥0) + K' : ℝ))⟩

variable {S : Perturbation F} (hD : F.IsDiracOver τ (S.sliceDeriv hA hb hC 0))
include hD

/-- The values of the linearised equation with a weight on products with the weight. -/
private theorem eq_exp_smul {r : M → FormSpace} (hr : F.IsConnection r) (hc : HasCompactSupport r)
    {w : W.decayingForms} (hw : ∀ x, w.1 x = Real.exp (η * τ x) • r x) {v : W.decayingValues}
    (hv : F.withWeight (hτ.isExponent.const_mul η) (S.sliceDeriv hA hb hC 0) (W.formJet w) =
      W.valueClass v) (x : M) :
    v.1 x = Real.exp (η * τ x) • (F.deformation A r x + S.deriv A r x) := by
  have hr' : r ∈ W.decayingForms := ⟨hr, exists_orderSize_le_exp_of_hasCompactSupport W hr.1 hc⟩
  have hJ := W.isJet_formJet ⟨r, hr'⟩
  have h1 := S.toForm_sliceDeriv hA hb hC hJ
  simp only [toForm_imaginaryPart (hr.2 _)] at h1
  obtain ⟨B, hB, hL'⟩ := hD
  rw [hL'] at h1 hv
  have h2 := MetricBundle.diracOperator_exp_smul (γ := InstantonKnot.imaginarySymbol)
    hτ.isExponent hB η hJ (J := W.formJet w) (by simpa only [hw, map_smul] using W.isJet_formJet w)
  refine MetricBundle.eqOn_of_ae_eq (F := F.values)
    (g := fun x => Real.exp (η * τ x) • (F.deformation A r x + S.deriv A r x)) isOpen_univ
    (fun x _ => v.2.1.isSmoothAt x) (fun x _ => .smul ?_ ((QuaternionBundle.isSmoothAt_deformation
      (hA.1.isSmoothAt x) (hr.1.isSmoothAt x)).add ((S.isSmooth_deriv hA hr).isSmoothAt x))) ?_
        (mem_univ x)
  · exact (Real.contDiff_exp.comp_contMDiff (hτ.isExponent.const_mul η).contMDiff).contMDiffAt
  · filter_upwards [h1, h2, QuaternionBundle.Ends.toForm_valueClass v] with x e1 e2 e3 _
    rw [← e3, ← hv, ← e1, ← map_smul]
    exact congrArg _ e2

/-- **Limits of forms and of their images** under the linearised equation with a weight, by products
of forms with compact support and the weight. -/
private theorem exists_sequences {k : ℕ}
    (hL : ∀ u x, TendsToBy W.formJet (W.formSize (k + 1)) u x → ∃ v, (∀ n,
      F.withWeight (hτ.isExponent.const_mul η) (S.sliceDeriv hA hb hC 0) (W.formJet (u n)) =
        W.valueClass (v n)) ∧ TendsToBy W.valueClass (W.valueSize k) v
          (F.withWeight (hτ.isExponent.const_mul η) (S.sliceDeriv hA hb hC 0) x))
    {x : F.imaginaryForms.jets} (hx : x ∈ limitSpace W.formJet (W.formSize (k + 1))) :
    ∃ (r : ℕ → M → FormSpace) (w : ℕ → W.decayingForms) (v : ℕ → W.decayingValues),
      (∀ n, F.IsConnection (r n)) ∧ (∀ n x, (w n).1 x = Real.exp (η * τ x) • r n x) ∧
        (∀ n x, (v n).1 x = Real.exp (η * τ x) •
          (F.deformation A (r n) x + S.deriv A (r n) x)) ∧
            TendsToBy W.formJet (W.formSize (k + 1)) w x ∧
              TendsToBy W.valueClass (W.valueSize k) v
                (F.withWeight (hτ.isExponent.const_mul η) (S.sliceDeriv hA hb hC 0) x) := by
  obtain ⟨w, hw, hwc⟩ := exists_tendsToBy_of_dense
    (p := fun w : W.decayingForms => HasCompactSupport w.1)
    (fun w => (QuaternionBundle.Ends.exists_tendsto_forms w).imp fun v hv =>
      ⟨hv.1, hv.2.1, hv.2.2 (k + 1)⟩) hx
  obtain ⟨v, hv, hv'⟩ := hL w x hw
  let r (n : ℕ) (x : M) : FormSpace := Real.exp (-η * τ x) • (w n).1 x
  have hr (n : ℕ) : F.IsConnection (r n) := (w n).2.1.smul
    (Real.contDiff_exp.comp_contMDiff (hτ.isExponent.const_mul (-η)).contMDiff)
  have hrc (n : ℕ) : HasCompactSupport (r n) := (hwc n).mono fun x hx h =>
    hx ((congrArg (Real.exp (-η * τ x) • ·) h).trans (smul_zero _))
  have hwr (n : ℕ) (x : M) : (w n).1 x = Real.exp (η * τ x) • r n x := by
    rw [smul_smul, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_smul]
  exact ⟨r, w, v, hr, hwr, fun n => eq_exp_smul hτ hA hb hC hD (hr n) (hrc n) (hwr n) (hv n), hw,
    hv'⟩

end FurtherProofs.Orbifold

namespace FarTopology.Excision.CobordismData

variable {X X' : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
  {φ' : AddSubgroup (signClasses X'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'} {left : ℝ × X.Y → W}
  {right : ℝ × X'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  {E : CobordismData a b left right S₄ w₄ φ₄} {c : MarkedConnection E.atlas univ w₄} {κ : Type}
  [Finite κ] {N : κ → BifoldSlice} {ε ρ : κ → ℝ} {Φ : BifoldEnds E.metric c.bundle N ε ρ}
  {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ} [MeasurableSpace W] [BorelSpace W]
  [LindelofSpace W] {m : Φ.Model E.isOriented E.isConvex S δ}
  {U : Submodule ℝ (FrameOneForm E.atlas)}
  {V : Submodule ℝ (FrameZeroForm E.atlas × FrameTwoForm E.atlas)}
  {Q : Set (FrameOneForm E.atlas → ℝ)} {η : ℝ}
  {R : Realisation U V Q m.bundle.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 m.frame.volume)}

/-- **Operators which are given on smooth forms.**  Let `D` be continuous in `C¹`, with the values
`D₀` on smooth one-forms.  If these are the values of the linearised equation over the orbifold with
the perturbation `T`, and if this equation differs by a term of order zero from one with a
perturbation of the slices, then `D` is the equation, with the weight. -/
theorem IsWeighted.realises_sliceDeriv (hR : IsWeighted m η R) (hη : η ∈ Icc 0 1) (hδ : 0 ≤ δ)
    {k : κ → ℝ} (hτ : m.ends.IsClock (time left right) k) (hS : ∀ e, (S e).IsRegular)
    {B : ∀ e, (N e).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hB : ∀ e, (S e).IsCritical (B e))
    {P T : Perturbation m.bundle} {r : ℝ} {A A₁ : Bifold E.atlas → FormSpace}
    (hP : ∀ e, (m.ends.toEnd e).IsSliceTermAfter P.toFun r) (hA₁ : m.bundle.IsConnection A₁)
    (hA₁B : ∀ e t y, r < ε e * t → A₁ ((m.ends.endAt e).map (t, y)) = liftForm (B e y))
    (hA : m.bundle.IsConnection A) (hd : A - A₁ ∈ m.ends.decayingForms)
    (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) {C : ℝ≥0} (hC : m.bundle.imaginaryForms.IsEmbedded C)
    (hT : ∃ K, IsTame m.ends.formJet m.ends.valueClass m.ends.formSize m.ends.valueSize 4 K
      (T.sliceDeriv hA hb hC 0 - P.sliceDeriv hA hb hC 0))
    (hTτ : m.bundle.IsDiracOver (time left right) (T.sliceDeriv hA hb hC 0))
    {D D₀ : FrameOneForm E.atlas → FrameZeroForm E.atlas × FrameTwoForm E.atlas}
    (hD₀ : ∀ v, c.bundle.IsOneForm v → (c.bundle.IsZeroForm (D₀ v).1 ∧ c.bundle.IsTwoForm (D₀ v).2 ∧
      ∀ i, ∀ z ∈ E.atlas.domain i, ∀ μ ν, selfDual E.metric (D₀ v).2 i z μ ν = (D₀ v).2 i z μ ν) ∧
        ∀ x, m.readValue (-(D₀ v).1, (2 : ℝ)⁻¹ • (D₀ v).2) x =
          m.bundle.deformation A (m.read v) x + T.deriv A (m.read v) x)
    (hD : ∀ {u f} {v : ℕ → FrameOneForm E.atlas}, (∀ n, c.bundle.IsOneForm (v n)) →
      TendsToC1 v u → (∀ i z, Tendsto (fun n => valueAt (D₀ (v n)) i z) atTop (𝓝 (valueAt f i z))) →
        D u = f) :
    R.Realises D (m.bundle.withWeight (hτ.isExponent.const_mul η) (T.sliceDeriv hA hb hC 0)) := by
  obtain ⟨h1, h2⟩ := FurtherProofs.Orbifold.mem_limitSpace_and_exists_tendsToBy hτ hA hb hC hS hB
    hP hA₁ hA₁B hd hT hη
  refine Realisation.realises_of_exists (fun u => ?_) fun x f hx =>
    hR.range_emb.ge (h1 x (hR.range_tgt.le ⟨f, hx.symm⟩))
  obtain ⟨s, w, y, hs, hw, hy, hw', hy'⟩ := FurtherProofs.Orbifold.exists_sequences hτ hA hb hC
    hTτ h2 (hR.range_emb ▸ R.emb.mem_range_self u)
  choose v hv hvs using fun n => m.exists_read_eq (hs n)
  obtain ⟨f, hf⟩ : m.bundle.withWeight (hτ.isExponent.const_mul η) (T.sliceDeriv hA hb hC 0)
    (R.emb u) ∈ R.tgt.range := hR.range_tgt ▸ ⟨y, hy'⟩
  simp only [← hvs] at hw hy
  exact ⟨f, (hD hv (hR.tendsToC1 hδ hτ.contMDiff hv hw hw') (hR.tendsto_valueAt hδ hτ.contMDiff
    (fun n => (hD₀ _ (hv n)).1) (fun n x => (hy n x).trans
      (congrArg _ ((hD₀ _ (hv n)).2 x).symm)) (hf ▸ hy'))).symm, hf⟩

end FarTopology.Excision.CobordismData
