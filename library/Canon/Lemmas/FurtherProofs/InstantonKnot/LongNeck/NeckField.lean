/-
Joint fields of connections on a long neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.JointField

/-!
# Joint fields of connections on the neck

Let a field of connections on a manifold with a long neck consist of fields on both halves which are
those of the slices far out.  Then it is the field of the slices on the neck.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.IsJointField.agrees_slice`
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*}
  [TopologicalSpace L] [ChartedSpace H₁ L] [IsManifold I₁ ∞ L] {E₂ : Type*} [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*}
  [TopologicalSpace R] [ChartedSpace H₂ R] [IsManifold I₂ ∞ R] {T : MetricFrame I M 4}
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ} {r : ℝ}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {η κ κ' : Type*} {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J}
  {ε : κ → ℝ} {ε' : κ' → ℝ} {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')} {X : LongNeck T' s T'' s' T r}

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₁] [J.Boundaryless] {𝒟 : Set (M → FormSpace)}

omit [MeasurableSpace E'] [BorelSpace E'] in
/-- Connections which come from a slice in one half. -/
private theorem agrees_comapSlice {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y]
    [IsManifold J ∞ Y] [CompactSpace Y] {S : MetricFrame J Y 3} {G : QuaternionBundle S} {y : Y}
    {𝒢 : Set (Y → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])} {θ₀ : G.PointConnection 𝒢 y}
    {𝒟' : Set (L → FormSpace)} {x : L} {z : M} {i : L → M}
    {C : (M → FormSpace) →ₗ[ℝ] L → FormSpace} {θ' : F'.PointConnection 𝒟' x}
    {θ : F.PointConnection 𝒟 z} (h : θ'.IsCarried i C θ) {j : OpenPartialHomeomorph (ℝ × Y) L}
    {j' : OpenPartialHomeomorph (ℝ × Y) M} {hj : G.cylinder.IsIdentification F'.toMetricBundle j}
    {hj' : G.cylinder.IsIdentification F.toMetricBundle j'} {t t' : ℝ}
    {ht : ∀ y, (t, y) ∈ j.source} {ht' : ∀ y, (t', y) ∈ j'.source} {hx : j (t, y) = x}
    {hx' : j' (t', y) = z} (e : θ'.Agrees (θ₀.comapSlice hj ht hx))
    (hC : ∀ f y, C f (j (t, y)) = f (j' (t', y))) (hi : ∀ y, i (j (t, y)) = j' (t', y)) :
    θ.Agrees (θ₀.comapSlice hj' ht' hx') := by
  have h1 : sliceForm j t ∘ₗ C = sliceForm j' t' :=
    LinearMap.ext fun f => funext fun y => congrArg (tailForm 3 ℍ[ℝ]) (hC f y)
  refine ⟨funext fun A => ?_, funext fun A => ?_, ?_⟩
  · rw [h.form_eq, e.form_eq]
    exact congrArg (fun Q : (M → FormSpace) →ₗ[ℝ] Y → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] =>
      θ₀.form (Q A) ∘ₗ Q) h1
  · rw [h.curvature_eq, e.curvature_eq]
    exact congrArg (fun Q : (M → FormSpace) →ₗ[ℝ] Y → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] =>
      (θ₀.curvature (Q A)).compLinearMap Q) h1
  · rw [h.support_eq, e.support_eq]
    show i '' (range fun y => j (t, y)) = range fun y => j' (t', y)
    rw [← range_comp]
    exact congrArg range (funext hi)

variable [FiniteDimensional ℝ E₂] {a b : ℝ} {θ' : W'.SliceFields a b} {θ'' : W''.SliceFields a b}
  {O : Set M} {θ : F.ConnectionField 𝒟 O}

/-- **On the neck a joint field is that of the slices.** -/
theorem IsJointField.agrees_slice (h : X.IsJointField θ' θ'' θ) (hX : X.JoinsEnds F W' W'')
    (hb : 3 ≤ b) {k : η} {t : ℝ} (ht : t ∈ Ioo b (2 * r + 6 - b))
    (htX : ∀ y, (t, y) ∈ ((W'.endAt (.inl k)).map.trans X.left).source) (y : (K k).Slice) :
    (θ.toFun (X.left ((W'.endAt (.inl k)).map (t, y)))).Agrees
      (((K k).bundle.horizontalConnection y).comapSlice
        ((W'.endAt (.inl k)).isIdentification.trans hX.isIdentification_left) htX rfl) := by
  have hr := X.pos
  obtain ⟨htb, htb'⟩ := ht
  rcases lt_or_ge t (r + 7 / 2) with htr | htr
  · -- the left part of the neck
    have hbr : b ≤ r + 7 / 2 := (htb.trans htr).le
    have h1 (y : (K k).Slice) : (t, y) ∈ (W'.endAt (.inl k)).map.source := (htX y).1
    have h2 : W'.time ((W'.endAt (.inl k)).map (t, y)) < r + 7 / 2 :=
      (W'.isEndSystem.apply_map (.inl k) _ (h1 y)).trans_lt (by
        show 1 * t < _
        linarith)
    refine agrees_comapSlice (G := (K k).bundle) (h.left hbr le_rfl h2)
      (θ'.isSliceField _ hbr (.inl k) t h1 y (by
        show b < 1 * t
        linarith) h2) (fun f z => ?_) fun z => rfl
    exact X.leftSection_apply f (hX.isEndTime_left.apply_inl_le (by linarith) k (p := (t, z)) (by
      show 0 < 1 * t
      linarith) (by
      show 1 * t ≤ r + 1 + 3
      linarith))
  · -- the right part of the neck
    have hbr : b ≤ r + 7 / 2 := by linarith
    have h0 : t ∈ Ioo 3 (2 * r + 3) := ⟨by linarith, by linarith⟩
    have h1 (y : (K k).Slice) : (t - (2 * r + 6), y) ∈ (W''.endAt (.inl k)).map.source :=
      ((W''.endAt (.inl k)).mem_source_map _).2 (by
        show 0 < -1 * (t - (2 * r + 6))
        linarith)
    have h2 : W''.time ((W''.endAt (.inl k)).map (t - (2 * r + 6), y)) < r + 7 / 2 :=
      (W''.isEndSystem.apply_map (.inl k) _ (h1 y)).trans_lt (by
        show -1 * (t - (2 * r + 6)) < _
        linarith)
    have h3 := h.right hbr le_rfl h2
    rw [← hX.apply_neck k t y h0] at h3
    refine agrees_comapSlice (G := (K k).bundle) h3
      (θ''.isSliceField _ hbr (.inl k) (t - (2 * r + 6)) h1 y (by
        show b < -1 * (t - (2 * r + 6))
        linarith) h2) (fun f z => ?_) fun z => (hX.apply_neck k t z h0).symm
    refine (X.swap.leftSection_apply f (hX.isEndTime_right.apply_inl_le (by linarith) k
      (p := (t - (2 * r + 6), z)) (by
        show 0 < -1 * (t - (2 * r + 6))
        linarith) (by
        show -1 * (t - (2 * r + 6)) ≤ r + 1 + 3
        linarith))).trans (congrArg f (hX.apply_neck k t z h0).symm)

end FurtherProofs.InstantonKnot.LongNeck
