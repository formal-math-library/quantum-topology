/-
Parts of connections on long necks which correspond under automorphisms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.Close
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.CarriedMajorant
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Glue
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CarriedParts
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.ClosedOrbits

/-!
# Parts of connections which correspond

On longer and longer necks let automorphisms of the bundles carry connections to each other which
are near glued ones.  Then automorphisms of a half carry one part close to the other.

## Main result

* `FurtherProofs.Orbifold.LongNeck.areSymmetric_of_frequently`
-/

open scoped Manifold Quaternion ENNReal NNReal Topology
open Set Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.LongNeck

open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I₁ L] [MeasurableSpace L] [BorelSpace L] {E₂ : Type*}
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] {H₂ : Type*}
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {R : Type*}
  [TopologicalSpace R] [OrbifoldSpace I₂ R] {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4}
  {s : L → ℝ} {s' : R → ℝ} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}

section One

variable {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {r : ℝ}
  {X : LongNeck T' s T'' s' T r} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {c : M → FormSpace}
  {V : L → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {c' : L → FormSpace} {a a₁ : L → FormSpace} {b b₁ : R → FormSpace}

/-- One neck. -/
private theorem eLpNorm_carry_sub_le
    (hX : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left)
    (hX' : F''.toMetricBundle.IsIdentification F.toMetricBundle X.right)
    (h : F.IsTurn F U c) (h' : F'.IsTurn F' V c') {K : Set L} (hK : MeasurableSet K)
    (hKs : ∀ x ∈ K, s x ≤ r / 2) (hV : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, U (X.left y) = V y)
    (ha : F'.IsConnection a) (ha₁ : F'.IsConnection a₁) (hb : F''.IsConnection b)
    (hb₁ : F''.IsConnection b₁) {A : M → FormSpace} (hA : F.IsConnection A) {δ δ₁ : ℝ≥0}
    (hδ : T.IsClose univ A (X.glue a b) δ) (hδ₁ : T.IsClose univ (h.carry A) (X.glue a₁ b₁) δ₁) :
    eLpNorm (fun x => h'.carry a x - a₁ x) 2 (T'.volume.restrict K) ≤ δ + δ₁ := by
  have hr := X.pos
  have hKX : K ⊆ X.left.source := fun x hx => by
    rw [X.isNeckHalf_left.source_eq]
    exact (hKs x hx).trans_lt (by linarith)
  have h1 := (hA.1.sub (X.isConnection_glue hX hX' ha hb).1).stronglyMeasurable
  have h2 := ((h.isConnection_carry.2 hA).1.sub
    (X.isConnection_glue hX hX' ha₁ hb₁).1).stronglyMeasurable
  let f (y : M) : ℝ≥0∞ := ‖A y - X.glue a b y‖ₑ + ‖h.carry A y - X.glue a₁ b₁ y‖ₑ
  have hf : Measurable f := h1.enorm.add h2.enorm
  have h3 : eLpNorm f 2 T.volume ≤ δ + δ₁ := by
    refine (eLpNorm_add_le h1.enorm.aestronglyMeasurable h2.enorm.aestronglyMeasurable
      one_le_two).trans (add_le_add ?_ ?_)
    · exact (eLpNorm_enorm _).trans_le (hδ.eLpNorm_le 2 (.inl rfl))
    · exact (eLpNorm_enorm _).trans_le (hδ₁.eLpNorm_le 2 (.inl rfl))
  refine le_trans ?_ ((MetricFrame.IsIdentification.eLpNorm_indicator_comp_le
    hX.toIsIdentification hKX hf 2).trans h3)
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hK]
  refine eLpNorm_mono_enorm_ae (ae_restrict_of_forall_mem hK fun x hx => ?_)
  have hx' := hKX hx
  have hglue (f : L → FormSpace) (g : R → FormSpace) : X.glue f g (X.left x) = f x := by
    rw [X.glue_eq f g (by
      rw [X.isNeckHalf_left.apply_eq x ((hKs x hx).trans_lt (by linarith))]
      linarith [hKs x hx]), X.left.left_inv hx']
  have h4 : h'.carry a x - a₁ x = (h'.carry a x - h'.carry (A ∘ X.left) x) +
      (h.carry A (X.left x) - a₁ x) := by
    rw [h.carry_comp hX h' hx' (hV x hx) A, sub_add_sub_cancel]
  have h5 : ‖h'.carry a x - h'.carry (A ∘ X.left) x‖ₑ = ‖A (X.left x) - a x‖ₑ :=
    enorm_eq_iff_norm_eq.2 ((h'.norm_carry_sub _ _ x).trans (norm_sub_rev _ _))
  rw [h4, enorm_eq_self, Function.comp_apply]
  refine (enorm_add_le _ _).trans_eq ?_
  simp only [f, hglue, h5]

end One

variable {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, OrbifoldSpace I (M i)] [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
  [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)}
  {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)} {𝒰 : Subgroup (L → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  {a a₁ : L → FormSpace} {b b₁ : R → FormSpace} {A A₁ : ∀ i, M i → FormSpace} [T2Space L]

/-- **Parts of connections which correspond.**  On longer and longer necks let automorphisms carry
connections near `a` and `b` to such near `a₁` and `b₁`, and up to larger and larger times `τ` let
them be automorphisms in `𝒰` of the left half.  If the orbit of `a` consists of finitely many gauge
classes, then `a₁` lies in it. -/
theorem areSymmetric_of_frequently (h𝒰 : F'.innerAutomorphisms ≤ 𝒰) (hr : Tendsto r l atTop)
    (hX : ∀ i, F'.toMetricBundle.IsIdentification (F i).toMetricBundle (X i).left)
    (hX' : ∀ i, F''.toMetricBundle.IsIdentification (F i).toMetricBundle (X i).right)
    (ha : F'.theory.IsField a) (ha₁ : F'.theory.IsField a₁) (hb : F''.IsConnection b)
    (hb₁ : F''.IsConnection b₁) {S : Set (L → FormSpace)} (hS : S.Finite)
    (hSa : ∀ C, F'.AreSymmetric 𝒰 a C → ∃ D ∈ S, F'.IsGaugeEquivalent D C)
    (hA : ∀ δ : ℝ≥0, 0 < δ → ∀ᶠ i in l, (F i).IsConnection (A i) ∧
      (T i).IsClose univ (A i) ((X i).glue a b) δ)
    (hA₁ : ∀ δ : ℝ≥0, 0 < δ → ∀ᶠ i in l, (T i).IsClose univ (A₁ i) ((X i).glue a₁ b₁) δ)
    {τ : L → ℝ} (hτ : Continuous τ)
    (h : ∃ᶠ i in l, ∃ U c, ∃ h : (F i).IsTurn (F i) U c, h.carry (A i) = A₁ i ∧
      ∃ V ∈ 𝒰, ∃ c', F'.IsTurn F' V c' ∧ ∀ x, τ x < r i → V x = U ((X i).left x)) :
    F'.AreSymmetric 𝒰 a a₁ := by
  refine areSymmetric_of_forall_exists h𝒰 ha ha₁ hS hSa fun K hK δ hδ => ?_
  obtain ⟨i₀, -⟩ := h.exists
  obtain ⟨c, hc⟩ := (hK.image (X i₀).isNeckTime_left.contMDiff.continuous).bddAbove
  obtain ⟨d, hd⟩ := (hK.image hτ).bddAbove
  obtain ⟨i, ⟨U, e, h, h1, V, hV, e', h', h2⟩, ⟨h3, h4⟩, h5, h6, h7⟩ := (h.and_eventually
    ((hA _ (half_pos hδ)).and ((hA₁ _ (half_pos hδ)).and
      ((hr.eventually_ge_atTop (2 * c)).and (hr.eventually_gt_atTop d))))).exists
  refine ⟨_, ⟨V, hV, e', h', rfl⟩, (eLpNorm_carry_sub_le (hX i) (hX' i) h h' hK.measurableSet
    (fun x hx => ?_) (fun x hx => ?_) ha.1 ha₁.1 hb hb₁ h3 h4 (h1 ▸ h5)).trans_eq ?_⟩
  · linarith [hc ⟨x, hx, rfl⟩]
  · filter_upwards [(isOpen_lt hτ continuous_const).mem_nhds ((hd ⟨x, hx, rfl⟩).trans_lt h7)]
      with y hy using (h2 y hy).symm
  · rw [← ENNReal.coe_add, add_halves]

end FurtherProofs.Orbifold.LongNeck
