/-
Fields of connections on the halves of a long neck are joined.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.MatchedGlue
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NeckSlices
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.FieldComap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.EndField

/-!
# Fields of connections on long necks

A section over a manifold with a long neck, cut off behind the middle of the neck, is a section over
each half.  So a field of connections over a half gives one over the whole.  If the fields over both
halves are those of the slices on the neck, they are joined.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.PointConnection.IsCarried`: connections at a point
  of one manifold are carried to another.
* `FurtherProofs.InstantonKnot.LongNeck.IsJointField X θ' θ'' θ`: the field `θ` consists of the
  fields over the halves.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.JoinsEnds.exists_isJointField`: such fields exist.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold
open FurtherProofs.PropertyP (FormSpace halfCut)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*}
  [TopologicalSpace L] [ChartedSpace H₁ L] [IsManifold I₁ ∞ L] [FiniteDimensional ℝ E₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4}
  {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {𝒟 : Set (M → FormSpace)} {𝒟' : Set (L → FormSpace)}

/-- Connections over `L` at the point `x` are carried to connections over `M`: sections over `M` are
carried to `L` by `C`, and the part of `L` which is seen to `M` by `j`. -/
structure QuaternionBundle.PointConnection.IsCarried {x : L} {y : M} (j : L → M)
    (C : (M → FormSpace) →ₗ[ℝ] L → FormSpace) (θ' : F'.PointConnection 𝒟' x)
    (θ : F.PointConnection 𝒟 y) : Prop where
  form_eq (A : M → FormSpace) : θ.form A = θ'.form (C A) ∘ₗ C
  curvature_eq (A : M → FormSpace) : θ.curvature A = (θ'.curvature (C A)).compLinearMap C
  support_eq : θ.support = j '' θ'.support

theorem QuaternionBundle.PointConnection.IsCarried.congr {x : L} {y : M} {j : L → M}
    {C : (M → FormSpace) →ₗ[ℝ] L → FormSpace} {θ' : F'.PointConnection 𝒟' x}
    {θ : F.PointConnection 𝒟 y} {𝒟₁ : Set (M → FormSpace)} {θ₁ : F.PointConnection 𝒟₁ y}
    (h : θ'.IsCarried j C θ) (h' : θ₁.Agrees θ) : θ'.IsCarried j C θ₁ :=
  ⟨fun A => h'.form_eq ▸ h.form_eq A, fun A => h'.curvature_eq ▸ h.curvature_eq A,
    h'.support_eq.trans h.support_eq⟩

theorem QuaternionBundle.PointConnection.IsCarried.congr_left {x : L} {y : M} {j : L → M}
    {C : (M → FormSpace) →ₗ[ℝ] L → FormSpace} {θ' : F'.PointConnection 𝒟' x}
    {θ : F.PointConnection 𝒟 y} {𝒟₁ : Set (L → FormSpace)} {θ₁ : F'.PointConnection 𝒟₁ x}
    (h : θ'.IsCarried j C θ) (h' : θ₁.Agrees θ') : θ₁.IsCarried j C θ :=
  ⟨fun A => h'.form_eq ▸ h.form_eq A, fun A => h'.curvature_eq ▸ h.curvature_eq A,
    h'.support_eq ▸ h.support_eq⟩

variable {F'' : QuaternionBundle T''}

section Slice

variable [FiniteDimensional ℝ E₂] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [J.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [CompactSpace N] {S : MetricFrame J N 3} {G : QuaternionBundle S} {y : N}
  {𝒟'' : Set (R → FormSpace)} {𝒢 : Set (N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])}
  {𝒟₁ 𝒟₂ : Set (M → FormSpace)} {j : OpenPartialHomeomorph (ℝ × N) L}
  {j' : OpenPartialHomeomorph (ℝ × N) R} {t t' : ℝ}

/-- Connections which come from one slice in both halves. -/
private theorem QuaternionBundle.PointConnection.IsCarried.agrees {x : L} {x' : R} {z : M}
    {i : L → M} {i' : R → M}
    {C : (M → FormSpace) →ₗ[ℝ] L → FormSpace} {C' : (M → FormSpace) →ₗ[ℝ] R → FormSpace}
    {θ' : F'.PointConnection 𝒟' x} {θ'' : F''.PointConnection 𝒟'' x'} {θ₁ : F.PointConnection 𝒟₁ z}
    {θ₂ : F.PointConnection 𝒟₂ z} (h₁ : θ'.IsCarried i C θ₁) (h₂ : θ''.IsCarried i' C' θ₂)
    {θ : G.PointConnection 𝒢 y} {hj : G.cylinder.IsIdentification F'.toMetricBundle j}
    {hj' : G.cylinder.IsIdentification F''.toMetricBundle j'} {ht : ∀ y, (t, y) ∈ j.source}
    {ht' : ∀ y, (t', y) ∈ j'.source} {hx : j (t, y) = x} {hx' : j' (t', y) = x'}
    (e : θ'.Agrees (θ.comapSlice hj ht hx)) (e' : θ''.Agrees (θ.comapSlice hj' ht' hx'))
    (hC : ∀ f y, C f (j (t, y)) = C' f (j' (t', y))) (hi : ∀ y, i (j (t, y)) = i' (j' (t', y))) :
    θ₁.Agrees θ₂ := by
  have h : sliceForm j t ∘ₗ C = sliceForm j' t' ∘ₗ C' :=
    LinearMap.ext fun f => funext fun y => congrArg (tailForm 3 ℍ[ℝ]) (hC f y)
  refine ⟨funext fun A => ?_, funext fun A => ?_, ?_⟩
  · rw [h₁.form_eq, h₂.form_eq, e.form_eq, e'.form_eq]
    exact congrArg (fun Q : (M → FormSpace) →ₗ[ℝ] N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] =>
      θ.form (Q A) ∘ₗ Q) h
  · rw [h₁.curvature_eq, h₂.curvature_eq, e.curvature_eq, e'.curvature_eq]
    exact congrArg (fun Q : (M → FormSpace) →ₗ[ℝ] N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] =>
      (θ.curvature (Q A)).compLinearMap Q) h
  · rw [h₁.support_eq, h₂.support_eq, e.support_eq, e'.support_eq]
    show i '' (range fun y => j (t, y)) = i' '' range fun y => j' (t', y)
    rw [← range_comp, ← range_comp]
    exact congrArg range (funext hi)

end Slice

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}

/-- A field of connections over the left half gives one over the whole. -/
private theorem LongNeck.exists_comap {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
    {W : F'.Ends N ε} (X : LongNeck T' s T'' s' T r)
    (hX : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left) {D : ℝ} (hD : 0 < D)
    (hr : 2 ≤ r) (h1 : ∀ x, W.time x ≤ D + 1 → s x < 2 * r) (h2 : ∀ x, W.time x < D → s x < r + 1)
    (θ' : F'.ConnectionField 𝒟' {x | W.time x < D}) (hθ' : θ'.SeesOnly {x | W.time x < D}) :
    ∃ θ : F.ConnectionField {A | F.IsConnection A ∧ X.leftSection FormSpace A ∈ 𝒟'}
      (X.left '' {x | W.time x < D}), ∀ x, W.time x < D →
        (θ'.toFun x).IsCarried X.left (X.leftSection FormSpace) (θ.toFun (X.left x)) := by
  have hs := X.isNeckTime_left
  have hs' := hs.contMDiff.continuous
  have hτ := W.isEndSystem.contMDiff.continuous
  have h3 : tsupport (fun x => halfCut (s x - r)) ⊆ X.left.source := by
    refine (closure_minimal (t := {x | s x ≤ r + 3 / 2}) (fun x (hx : halfCut (s x - r) ≠ 0) => ?_)
      (isClosed_le hs' continuous_const)).trans ?_
    · show s x ≤ r + 3 / 2
      exact not_lt.1 fun h => hx (PropertyP.halfCut_eq_zero (by linarith))
    rw [X.isNeckHalf_left.source_eq]
    exact fun x (hx : s x ≤ r + 3 / 2) => hx.trans_lt (by linarith)
  have h4 (x : L) (hx : W.time x < D) : (fun x => halfCut (s x - r)) =ᶠ[𝓝 x] 1 := by
    filter_upwards [(isOpen_lt hs' continuous_const).mem_nhds (h2 x hx)] with y hy
    exact PropertyP.halfCut_eq_one (by linarith [show s y < r + 1 from hy])
  have h5 (u : M → ℍ[ℝ]) (hu : u ∈ F.gaugeGroup) :
      ∃ u' ∈ F'.gaugeGroup, ∀ x ∈ {x | W.time x < D}, u' =ᶠ[𝓝 x] u ∘ X.left := by
    obtain ⟨v, hv, h⟩ := exists_mem_gaugeGroup_eq (Φ := W.toEnd) W.isEndSystem hD
      (w := u ∘ X.left) fun x hx => ⟨(hX.isSmoothAt_comp_iff (by
        rw [X.isNeckHalf_left.source_eq]
        exact h1 x hx)).2 (hu.1.isSmoothAt _), hu.2 _⟩
    exact ⟨v, hv, fun x hx => Filter.eventually_of_mem
      ((isOpen_lt hτ continuous_const).mem_nhds hx) h⟩
  obtain ⟨θ, hθ⟩ := θ'.exists_comap hX hs.contMDiff_halfCut h3 h4 h5 Subset.rfl hθ'
  exact ⟨θ, fun x hx => ⟨fun A => ((hθ x hx).2 A).1, fun A => ((hθ x hx).2 A).2, (hθ x hx).1⟩⟩

variable [FiniteDimensional ℝ E₂] [J.Boundaryless] {𝒟'' : Set (R → FormSpace)} {η κ κ' : Type*}
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}

/-- Fields of connections on the halves of a long neck which are those of the slices on the neck are
joined. -/
private theorem LongNeck.JoinsEnds.exists_field {X : LongNeck T' s T'' s' T r}
    (hX : X.JoinsEnds F W' W'') {b D : ℝ} (hb : 0 ≤ b) (hbr : b + 2 < r)
    (hD : D ∈ Ioo (r + 3) (r + 4))
    (θ' : F'.ConnectionField 𝒟' {x | W'.time x < D})
    (θ'' : F''.ConnectionField 𝒟'' {x | W''.time x < D}) (h' : W'.IsSliceField θ' b)
    (h'' : W''.IsSliceField θ'' b) (hθ' : θ'.SeesOnly {x | W'.time x < D})
    (hθ'' : θ''.SeesOnly {x | W''.time x < D}) :
    ∃ θ : F.ConnectionField {A | F.IsConnection A ∧ X.leftSection FormSpace A ∈ 𝒟' ∧
        X.swap.leftSection FormSpace A ∈ 𝒟''}
        (X.left '' {x | W'.time x < D} ∪ X.right '' {x | W''.time x < D}),
      (∀ x, W'.time x < D →
        (θ'.toFun x).IsCarried X.left (X.leftSection FormSpace) (θ.toFun (X.left x))) ∧
      ∀ x, W''.time x < D →
        (θ''.toFun x).IsCarried X.right (X.swap.leftSection FormSpace) (θ.toFun (X.right x)) := by
  have hr : D - 3 < r + 1 ∧ D - 2 < 2 * r := by constructor <;> linarith [hD.2]
  obtain ⟨θ₁, h1⟩ := X.exists_comap hX.isIdentification_left (D := D) (by linarith [hD.1])
    (by linarith) (fun x hx => (hX.isEndTime_left.lt_of_lt (c := 2 * r) (by linarith)
      (by linarith))) (fun x hx => hX.isEndTime_left.lt_of_lt (by linarith) (by linarith)) θ' hθ'
  obtain ⟨θ₂, h2⟩ := X.swap.exists_comap hX.isIdentification_right (D := D) (by linarith [hD.1])
    (by linarith) (fun x hx => (hX.isEndTime_right.lt_of_lt (c := 2 * r) (by linarith)
      (by linarith))) (fun x hx => hX.isEndTime_right.lt_of_lt (by linarith) (by linarith)) θ'' hθ''
  -- the halves overlap in the neck
  have key (x : L) (hx : W'.time x < D) (x' : R) (hx' : W''.time x' < D)
      (h : X.right x' = X.left x) : (θ₁.toFun (X.left x)).Agrees (θ₂.toFun (X.left x)) := by
    have h3 : s x < r + 1 := hX.isEndTime_left.lt_of_lt (by linarith) (by linarith)
    have h4 : s' x' < r + 1 := hX.isEndTime_right.lt_of_lt (by linarith) (by linarith)
    have h5 := X.isNeckHalf_left.apply_eq x (by linarith)
    have h6 := X.isNeckHalf_right.apply_eq x' (by linarith)
    have h7 := h2 x' hx'
    change PointConnection.IsCarried _ _ _ (θ₂.toFun (X.right x')) at h7
    rw [h] at h6 h7
    obtain ⟨k, t, y, ht, rfl, hst, h8⟩ := hX.exists_map_eq (x := x) (by linarith) (by linarith)
    rw [← h, X.right.left_inv (by
      rw [X.isNeckHalf_right.source_eq]
      exact h4.trans (by linarith))] at h8
    subst h8
    have h9 := h1 _ hx
    have ht1 (y : (K k).Slice) : (t, y) ∈ (W'.endAt (.inl k)).map.source :=
      ((W'.endAt (.inl k)).mem_source_map _).2 (by
        show 0 < 1 * t
        linarith [ht.1])
    have ht2 (y : (K k).Slice) : (t - (2 * r + 6), y) ∈ (W''.endAt (.inl k)).map.source :=
      ((W''.endAt (.inl k)).mem_source_map _).2 (by
        show 0 < -1 * (t - (2 * r + 6))
        linarith [ht.2])
    have e1 := h' (.inl k) t ht1 y (by
      show b < 1 * t
      linarith) hx
    have e2 := h'' (.inl k) (t - (2 * r + 6)) ht2 y (by
      show b < -1 * (t - (2 * r + 6))
      linarith) hx'
    refine h9.agrees h7 e1 e2 (fun f y => ?_) fun y => hX.apply_neck k t y ht
    refine (X.leftSection_apply f ?_).trans ((congrArg f (hX.apply_neck k t y ht)).trans
      (X.swap.leftSection_apply f ?_).symm)
    · refine (hX.isEndTime_left.apply_inl_le (c := r + 1) (by linarith) k (p := (t, y)) ?_ ?_)
      · show 0 < 1 * t
        linarith [ht.1]
      · show 1 * t ≤ r + 1 + 3
        linarith
    · refine (hX.isEndTime_right.apply_inl_le (c := r + 1) (by linarith) k
        (p := (t - (2 * r + 6), y)) ?_ ?_)
      · show 0 < -1 * (t - (2 * r + 6))
        linarith [ht.2]
      · show -1 * (t - (2 * r + 6)) ≤ r + 1 + 3
        linarith
  have hO : IsOpen (X.left '' {x | W'.time x < D}) := X.left.isOpen_image_of_subset_source
    (isOpen_lt W'.isEndSystem.contMDiff.continuous continuous_const) fun x hx => by
      rw [X.isNeckHalf_left.source_eq]
      exact hX.isEndTime_left.lt_of_lt (by linarith) (lt_trans hx (by linarith))
  have hO' : IsOpen (X.right '' {x | W''.time x < D}) := X.right.isOpen_image_of_subset_source
    (isOpen_lt W''.isEndSystem.contMDiff.continuous continuous_const) fun x hx => by
      rw [X.isNeckHalf_right.source_eq]
      exact hX.isEndTime_right.lt_of_lt (by linarith) (lt_trans hx (by linarith))
  obtain ⟨θ, h3, h4⟩ := θ₁.exists_union hO hO' θ₂ (by
    rintro _ ⟨⟨x, hx, rfl⟩, x', hx', h⟩
    exact key x hx x' hx' h)
  have h𝒟 : {A | F.IsConnection A ∧ X.leftSection FormSpace A ∈ 𝒟' ∧
      X.swap.leftSection FormSpace A ∈ 𝒟''} ⊆ {A | F.IsConnection A ∧
        X.leftSection FormSpace A ∈ 𝒟'} ∩ {A | F.IsConnection A ∧
          X.swap.leftSection FormSpace A ∈ 𝒟''} := fun A hA => ⟨⟨hA.1, hA.2.1⟩, hA.1, hA.2.2⟩
  exact ⟨θ.mono h𝒟 Subset.rfl, fun x hx => (h1 x hx).congr ((θ.mono_agrees _ _ _).trans
    (h3 _ (mem_image_of_mem _ hx))), fun x hx => (h2 x hx).congr ((θ.mono_agrees _ _ _).trans
      (h4 _ (mem_image_of_mem _ hx)))⟩

/-- The field `θ` on a manifold with a long neck consists of those on the halves. -/
structure LongNeck.IsJointField {W' : F'.Ends N ε} {W'' : F''.Ends N' ε'} {a b : ℝ}
    {𝒟 : Set (M → FormSpace)} {O : Set M} (X : LongNeck T' s T'' s' T r) (θ' : W'.SliceFields a b)
    (θ'' : W''.SliceFields a b) (θ : F.ConnectionField 𝒟 O) : Prop where
  left {D : ℝ} (hD : b ≤ D) {x : L} : D ≤ r + 7 / 2 → W'.time x < D →
    ((θ'.field D hD).toFun x).IsCarried X.left (X.leftSection FormSpace) (θ.toFun (X.left x))
  right {D : ℝ} (hD : b ≤ D) {x : R} : D ≤ r + 7 / 2 → W''.time x < D →
    ((θ''.field D hD).toFun x).IsCarried X.right (X.swap.leftSection FormSpace)
      (θ.toFun (X.right x))

omit [FiniteDimensional ℝ E₁] [J.Boundaryless] in
/-- The time if all ends are joined. -/
theorem IsEndTime.time_lt {σ : ℝ} [IsEmpty κ]
    {W : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => σ) ε)}
    (h : IsEndTime (fun k => (W.toEnd (.inl k)).toEnd) s) {c : ℝ} (hc : 0 < c) {x : L}
    (hx : s x < c) : W.time x < c + 3 := by
  by_contra! h1
  obtain ⟨k | k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (by linarith : 0 < W.time x)
  · have h2 : W.time ((W.endAt (.inl k)).map p) = σ * p.1 := W.isEndSystem.apply_map (.inl k) p hp
    have h3 : s ((W.endAt (.inl k)).map p) = _ := h.apply_map k p hp
    change W.time ((W.endAt (.inl k)).map p) ≥ _ at h1
    change s ((W.endAt (.inl k)).map p) < c at hx
    have h4 : PropertyP.lateTime (σ * p.1 - 1) < c := h3 ▸ hx
    rw [PropertyP.lateTime_lt_iff hc] at h4
    linarith
  · exact isEmptyElim k

/-- **Fields of connections on the halves** of a long neck are joined if there are no other ends. -/
theorem LongNeck.JoinsEnds.exists_isJointField [IsEmpty κ] [IsEmpty κ'] [I₁.Boundaryless]
    [T2Space L] [SigmaCompactSpace L] [I₂.Boundaryless] [T2Space R] [SigmaCompactSpace R]
    {X : LongNeck T' s T'' s' T r} (hX : X.JoinsEnds F W' W'') {a b : ℝ} (ha : 3 < a) (hab : a ≤ b)
    (hbr : b + 2 < r) (θ' : W'.SliceFields a b) (θ'' : W''.SliceFields a b) :
    ∃ θ : F.ConnectionField (X.sliceIrreducibles F W' a) univ, X.IsJointField θ' θ'' θ := by
  have hD : b ≤ r + 7 / 2 := by linarith
  obtain ⟨θ, h1, h2⟩ := hX.exists_field (by linarith) hbr (D := r + 7 / 2)
    ⟨by linarith, by linarith⟩ (θ'.field _ hD) (θ''.field _ hD) (θ'.isSliceField _ hD)
    (θ''.isSliceField _ hD) (θ'.seesOnly _ hD) (θ''.seesOnly _ hD)
  have h𝒟 : X.sliceIrreducibles F W' a ⊆ {A | F.IsConnection A ∧
      X.leftSection FormSpace A ∈ {A | F'.IsConnection A ∧
        A ∈ W'.irreducibleOn (Ioo a (r + 7 / 2))} ∧
      X.swap.leftSection FormSpace A ∈ {A | F''.IsConnection A ∧
        A ∈ W''.irreducibleOn (Ioo a (r + 7 / 2))}} := fun A hA =>
    ⟨hA.1, hX.leftSection_mem ha hA (by linarith) le_rfl,
      hX.rightSection_mem ha hA (by linarith) le_rfl⟩
  have hO (y : M) : y ∈ X.left '' {x | W'.time x < r + 7 / 2} ∪
      X.right '' {x | W''.time x < r + 7 / 2} := by
    have hr := X.pos
    rcases le_or_gt (X.time y) 0 with hy | hy
    · have h3 : y ∈ X.left.target := X.isNeckHalf_left.target_eq ▸ hy.trans_lt hr
      have h4 := X.left.map_target h3
      rw [X.isNeckHalf_left.source_eq] at h4
      have h5 := X.isNeckHalf_left.apply_eq _ h4
      rw [X.left.right_inv h3] at h5
      exact .inl ⟨X.left.symm y, (hX.isEndTime_left.time_lt (c := r + 1 / 2) (by linarith)
        (by linarith)).trans_eq (by ring), X.left.right_inv h3⟩
    · have h3 : y ∈ X.right.target := X.isNeckHalf_right.target_eq ▸ by
        show -X.time y < r
        linarith
      have h4 := X.right.map_target h3
      rw [X.isNeckHalf_right.source_eq] at h4
      have h5 := X.isNeckHalf_right.apply_eq _ h4
      rw [X.right.right_inv h3] at h5
      exact .inr ⟨X.right.symm y, (hX.isEndTime_right.time_lt (c := r + 1 / 2) (by linarith)
        (by linarith)).trans_eq (by ring), X.right.right_inv h3⟩
  exact ⟨θ.mono h𝒟 fun y _ => hO y, fun {D} hD' {x} hDr hx =>
      ((h1 x (hx.trans_le hDr)).congr (θ.mono_agrees _ _ _)).congr_left
        (θ'.agrees _ _ hD' hD x hx (hx.trans_le hDr)),
    fun {D} hD' {x} hDr hx => ((h2 x (hx.trans_le hDr)).congr (θ.mono_agrees _ _ _)).congr_left
        (θ''.agrees _ _ hD' hD x hx (hx.trans_le hDr))⟩

end FurtherProofs.InstantonKnot
