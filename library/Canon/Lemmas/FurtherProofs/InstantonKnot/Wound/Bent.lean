/-
Cylinders both of whose ends are joined to those of another cylinder.
-/
import Mathlib.Logic.Equiv.Bool
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.Neck
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.SliceMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.OverlappingHalves
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wound.Basic

/-!
# Bent cylinders

Both ends of a cylinder over a closed manifold `Y` are taken as outgoing ones, or both as incoming
ones.  Two such cylinders are joined along necks between these ends.  The result is the cylinder
over `Y`, wound round a circle.

## Main definition

* `FurtherProofs.InstantonKnot.IsBent W G side f u i V`: the ends `W` are those of a cylinder.

## Main result

* `FurtherProofs.InstantonKnot.IsBent.exists_isWound`: two bent cylinders make up a wound one.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function
open FurtherProofs.PropertyP (lateTime_lt_iff)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A function with values in a group which is multiplied by `γ` when its argument grows by `ℓ` is
determined by its values on an interval which is longer than `ℓ`. -/
theorem exists_extension_of_add_eq_mul {Γ : Type*} [Group Γ] {γ : Γ} {ℓ s t : ℝ} (hℓ : 0 < ℓ)
    (hst : s + ℓ < t) {W : ℝ → Γ} (h : ∀ u, s < u → u + ℓ < t → W (u + ℓ) = W u * γ) :
    ∃ U : ℝ → Γ, (∀ u ∈ Ioo s t, U u = W u) ∧ ∀ u, U (u + ℓ) = U u * γ := by
  have h1 (n : ℕ) {u : ℝ} (hu : s < u) (hu' : u + n * ℓ < t) : W (u + n * ℓ) = W u * γ ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast at hu' ⊢
      rw [add_one_mul, ← add_assoc] at hu' ⊢
      rw [h _ (hu.trans_le (le_add_of_nonneg_right (by positivity))) hu', ih (by linarith),
        mul_assoc, pow_succ]
  obtain ⟨c, hc, hc'⟩ := exists_between (lt_sub_iff_add_lt.2 hst)
  refine ⟨fun u => W (toIcoMod hℓ c u) * γ ^ toIcoDiv hℓ c u, fun u hu => ?_, fun u => ?_⟩
  · beta_reduce
    have h2 := toIcoMod_mem_Ico hℓ c u
    have h3 := toIcoMod_add_toIcoDiv_mul hℓ c u
    generalize toIcoMod hℓ c u = m at h2 h3 ⊢
    generalize toIcoDiv hℓ c u = k at h3 ⊢
    have h4 : m < t := by linarith [h2.2]
    obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
    · subst h3
      simpa using (h1 n (hc.trans_le h2.1) (by simpa using hu.2)).symm
    · obtain rfl : m = u + n * ℓ := by simpa [sub_eq_iff_eq_add, ← sub_eq_add_neg] using h3
      simp [h1 n hu.1 h4]
  · beta_reduce
    rw [toIcoMod_add_right, toIcoDiv_add_right, zpow_add_one, mul_assoc]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y]
  [IsManifold J ∞ Y] {S : MetricFrame J Y 3} {G : QuaternionBundle S} {η κ κ' : Type*}
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {δ : κ → ℝ} {δ' : κ' → ℝ}
  {side : η ≃ Bool} {f : ∀ k, (K k).Slice → Y} {u u' : ∀ k, (K k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] {T : MetricFrame I₁ L 4} {F : QuaternionBundle T} {ε : ℝ}

/-- The ends `.inl k` of `W` are the two ends of a cylinder over `G`, from the time one on. -/
structure IsBent (W : F.Ends (Sum.elim K N) (Sum.elim (fun _ => ε) δ)) (G : QuaternionBundle S)
    (side : η ≃ Bool) (f : ∀ k, (K k).Slice → Y) (u : ∀ k, (K k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (i : OpenPartialHomeomorph L (ℝ × Y)) (V : L → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : Prop where
  source_eq : i.source = univ
  target_eq : i.target = univ
  isIsometry : T.IsIsometry S.cylinder i
  isCovered : F.IsCovered G.cylinder.toMetricBundle i V
  map_mul (x : L) (p q : ℍ[ℝ]) : V x (p * q) = V x p * V x q
  surjective (k : η) : Surjective (f k)
  apply_end (k : η) (t : ℝ) (y : (K k).Slice) : 0 < t →
    i ((W.endAt (.inl k)).map (ε * t, y)) = (sideSign (side k) * (t + 1), f k y)
  turn_end (k : η) (t : ℝ) (y : (K k).Slice) : 0 < t →
    V ((W.endAt (.inl k)).map (ε * t, y)) = u k y

namespace IsBent

variable {W : F.Ends (Sum.elim K N) (Sum.elim (fun _ => ε) δ)} {i : OpenPartialHomeomorph L (ℝ × Y)}
  {V : L → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : IsBent W G side f u i V)
include h

theorem symm_apply_apply (x : L) : i.symm (i x) = x := i.left_inv (h.source_eq ▸ mem_univ x)

theorem apply_symm_apply (p : ℝ × Y) : i (i.symm p) = p := i.right_inv (h.target_eq ▸ mem_univ p)

theorem abs_apply_end (k : η) {t : ℝ} (ht : 0 < t) (y : (K k).Slice) :
    |(i ((W.endAt (.inl k)).map (ε * t, y))).1| = t + 1 := by
  rw [h.apply_end k t y ht, abs_mul, abs_of_pos (by linarith : 0 < t + 1)]
  cases side k <;> simp [sideSign]

/-- The points after the time one lie on the ends. -/
theorem exists_end {x : L} (hx : 1 < |(i x).1|) : ∃ k, ∃ t, 0 < t ∧ t + 1 = |(i x).1| ∧
    ∃ y, (W.endAt (.inl k)).map (ε * t, y) = x := by
  obtain ⟨b, hb⟩ : ∃ b, sideSign b * |(i x).1| = (i x).1 := by
    rcases le_total 0 (i x).1 with h1 | h1
    · exact ⟨true, by simp [sideSign, abs_of_nonneg h1]⟩
    · exact ⟨false, by simp [sideSign, abs_of_nonpos h1]⟩
  obtain ⟨y, hy⟩ := h.surjective (side.symm b) (i x).2
  have h1 : 0 < |(i x).1| - 1 := by linarith
  refine ⟨side.symm b, |(i x).1| - 1, h1, sub_add_cancel _ _, y, ?_⟩
  refine (h.symm_apply_apply _).symm.trans (Eq.trans ?_ (h.symm_apply_apply x))
  rw [h.apply_end _ _ _ h1, sub_add_cancel, side.apply_symm_apply, hb, hy]

variable {s : L → ℝ} (hs : IsEndTime (fun k => (W.toEnd (.inl k)).toEnd) s)
include hs

/-- The time on the cylinder. -/
theorem lt_iff {r : ℝ} (hr : 0 < r) (x : L) : s x < 2 * r ↔ |(i x).1| < 2 * r + 4 := by
  by_cases hx : x ∈ ⋃ k, ((W.toEnd (.inl k)).toEnd).map.target
  · obtain ⟨k, t, ht, y, rfl⟩ := exists_map_sign_mul_eq hx
    rw [hs.apply_map_sign_mul k ht y, lateTime_lt_iff (by linarith)]
    refine Iff.trans ?_ (congrArg (· < 2 * r + 4) (h.abs_apply_end k ht y).symm).to_iff
    constructor <;> intro h <;> linarith
  · refine iff_of_true ((hs.eq_neg_one x hx).trans_lt (by linarith)) ?_
    by_contra! h1
    obtain ⟨k, t, ht, -, y, rfl⟩ := h.exists_end (x := x) (by linarith)
    exact hx (mem_iUnion.2 ⟨k, (W.endAt (.inl k)).map.map_source
      (((W.endAt (.inl k)).mem_source_map _).2 (by
        have h2 := W.sign_mul_self (.inl k)
        show 0 < ε * (ε * t)
        rwa [← mul_assoc, show ε * ε = 1 from h2, one_mul]))⟩)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A half of a long neck in a manifold which is a wound cylinder. -/
private theorem exists_half [Nonempty L] {φ : ℝ × Y → M} {r : ℝ} (hφ : IsWinding φ (4 * r + 16))
    (hφ' : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod J) I ∞ φ) (hr : 0 < r) (c : ℝ) :
    ∃ j : OpenPartialHomeomorph L M, j.source = {x | s x < 2 * r} ∧
      (∀ x, j x = φ ((i x).1 + c, (i x).2)) ∧ ContMDiffOn I₁ I ∞ j j.source ∧
        ContMDiffOn I I₁ ∞ j.symm j.target := by
  have h1 (x : L) (hx : s x < 2 * r) : ((i x).1 + c, (i x).2) ∈
      Ioo (c - (2 * r + 4)) (c + (2 * r + 4)) ×ˢ univ := by
    obtain ⟨h2, h3⟩ := abs_lt.1 ((h.lt_iff hs hr x).1 hx)
    exact ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
  have h2 : InjOn (fun x => φ ((i x).1 + c, (i x).2)) {x | s x < 2 * r} := fun x hx y hy hxy => by
    have h3 := hφ.injOn (by linarith) (h1 x hx) (h1 y hy) hxy
    obtain ⟨h4, h5⟩ := Prod.ext_iff.1 h3
    rw [← h.symm_apply_apply x, ← h.symm_apply_apply y]
    exact congrArg i.symm (Prod.ext (add_right_cancel h4) h5)
  have h3 (x : L) (_ : x ∈ {x | s x < 2 * r}) :
      IsLocalDiffeomorphAt I₁ I ∞ (fun x => φ ((i x).1 + c, (i x).2)) x := by
    have h4 := isLocalDiffeomorphAt_of_symm_contMDiffOn i h.isIsometry.contMDiffOn
      h.isIsometry.contMDiffOn_symm (h.source_eq ▸ mem_univ x)
    have h5 := isLocalDiffeomorphAt_of_symm_contMDiffOn (translate Y c)
      (S.isIdentification_translate c).contMDiffOn (S.isIdentification_translate c).contMDiffOn_symm
      (mem_univ (i x))
    exact (h4.comp _ _ h5).comp _ _ (hφ' _)
  obtain ⟨j, hj, -, hj', hj1, hj2⟩ := exists_openPartialHomeomorph_of_injOn
    (isOpen_lt hs.contMDiff.continuous continuous_const) h2 h3
  exact ⟨j, hj, congrFun hj', hj1, hj2⟩

omit hs in
/-- The isomorphism of the fibres at the places of an end. -/
private theorem turn_symm (k : η) {t : ℝ} (ht : 0 < t) (y : (K k).Slice) {p : ℝ × Y}
    (hp : p = (sideSign (side k) * (t + 1), f k y)) : V (i.symm p) = u k y := by
  rw [hp, ← h.apply_end k t y ht, h.symm_apply_apply, h.turn_end k t y ht]

omit hs in
/-- The half in the coordinates of the cylinder. -/
private theorem isIsometricAt_symm (p : ℝ × Y) : G.cylinder.IsIsometricAt F.toMetricBundle i.symm
    (fun p => (V (i.symm p)).symm) p :=
  ⟨i.symm, (h.target_eq ▸ mem_univ p : p ∈ i.target), fun _ _ => rfl, h.isIsometry.symm,
    h.isCovered.symm h.isIsometry.contMDiffOn_symm⟩

end IsBent

section Neck

variable {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*}
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R]
  [ChartedSpace H₂ R] [IsManifold I₂ ∞ R] {T' : MetricFrame I₂ R 4} {F' : QuaternionBundle T'}
  {W : F.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) δ)}
  {W' : F'.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) δ')}
  {i : OpenPartialHomeomorph L (ℝ × Y)} {i' : OpenPartialHomeomorph R (ℝ × Y)}
  {V : L → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {V' : R → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {α : Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {φ : ℝ × Y → M} {r : ℝ} {s : L → ℝ} {s' : R → ℝ}

/-- The isomorphisms of the fibres of the two halves make up one on the whole line. -/
private theorem IsBent.exists_turn (h : IsBent W G side f u i V)
    (h' : IsBent W' G (side.trans Equiv.boolNot) f u' i' V')
    (hu : ∀ k y, u' k y = bif side k then u k y else (u k y).trans (α (f k y))) (hr : 0 < r) :
    ∃ U : ℝ × Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ],
      (∀ t y, t ∈ Ioo (-(2 * r + 4)) (2 * r + 4) → U (t, y) = (V (i.symm (t, y))).symm) ∧
        (∀ t y, t ∈ Ioo 4 (4 * r + 12) → U (t, y) = (V' (i'.symm (t - (2 * r + 8), y))).symm) ∧
          ∀ t y, U (t + (4 * r + 16), y) = (α y).symm.trans (U (t, y)) := by
  have h1 {t : ℝ} (ht : t ∈ Ioo 4 (2 * r + 4)) (y : Y) :
      V' (i'.symm (t - (2 * r + 8), y)) = V (i.symm (t, y)) := by
    obtain ⟨z, rfl⟩ := h.surjective (side.symm true) y
    rw [h.turn_symm (side.symm true) (t := t - 1) (by linarith [ht.1]) z,
      h'.turn_symm (side.symm true) (t := 2 * r + 7 - t) (by linarith [ht.2]) z, hu]
    · simp
    · refine Prod.ext ?_ rfl
      simp [sideSign]
      ring
    · simp [sideSign]
  have h2 {t : ℝ} (ht : t ∈ Ioo (-(2 * r + 4)) (-4)) (y : Y) :
      V' (i'.symm (t + (2 * r + 8), y)) = (V (i.symm (t, y))).trans (α y) := by
    obtain ⟨z, rfl⟩ := h.surjective (side.symm false) y
    rw [h.turn_symm (side.symm false) (t := -t - 1) (by linarith [ht.2]) z,
      h'.turn_symm (side.symm false) (t := t + 2 * r + 7) (by linarith [ht.1]) z, hu]
    · simp
    · refine Prod.ext ?_ rfl
      simp [sideSign]
      ring
    · simp [sideSign]
  have h3 (y : Y) : ∃ U : ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ],
      (∀ t ∈ Ioo (-(2 * r + 4)) (4 * r + 12), U t = if t < 2 * r + 4 then
        (V (i.symm (t, y))).symm else (V' (i'.symm (t - (2 * r + 8), y))).symm) ∧
          ∀ t, U (t + (4 * r + 16)) = U t * (α y).symm := by
    refine exists_extension_of_add_eq_mul (by linarith) (by linarith) fun t ht ht' => ?_
    rw [if_neg (by linarith), if_pos (by linarith), show t + (4 * r + 16) - (2 * r + 8) =
      t + (2 * r + 8) by ring, h2 ⟨ht, by linarith⟩]
    rfl
  choose U hU hU' using h3
  refine ⟨fun p => U p.2 p.1, fun t y ht => ?_, fun t y ht => ?_, fun t y => hU' y t⟩
  · exact (hU y t ⟨ht.1, by linarith [ht.2]⟩).trans (if_pos ht.2)
  · refine (hU y t ⟨by linarith [ht.1], ht.2⟩).trans ?_
    split_ifs with h3
    · rw [h1 ⟨ht.1, h3⟩]
    · rfl

/-- **Two bent cylinders are joined to a wound one**, with necks of any length. -/
theorem IsBent.exists_isWound [Nonempty L] [Nonempty R] (h : IsBent W G side f u i V)
    (h' : IsBent W' G (side.trans Equiv.boolNot) f u' i' V')
    (hα : G.IsCovered G.toMetricBundle (.refl Y) α)
    (hα' : ∀ y p q, α y (p * q) = α y p * α y q)
    (hu : ∀ k y, u' k y = bif side k then u k y else (u k y).trans (α (f k y)))
    (hφ : IsWinding φ (4 * r + 16)) (hφ' : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod J) I ∞ φ)
    (hs : IsEndTime (fun k => (W.toEnd (.inl k)).toEnd) s)
    (hs' : IsEndTime (fun k => (W'.toEnd (.inl k)).toEnd) s') (hr : 0 < r) :
    ∃ (T₁ : MetricFrame I M 4) (F₁ : QuaternionBundle T₁) (X : LongNeck T s T' s' T₁ r)
      (U : ℝ × Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), X.JoinsEnds F₁ W W' ∧
        (∀ k t (y : (K k).Slice), 0 < t → X.left ((W.endAt (.inl k)).map (t, y)) =
          φ (sideSign (side k) * (t + 1), f k y)) ∧ F₁.IsWound G α (4 * r + 16) φ U := by
  obtain ⟨j, hj, hjφ, hj1, hj2⟩ := h.exists_half hs hφ hφ' hr 0
  obtain ⟨j', hj', hjφ', hj1', hj2'⟩ := h'.exists_half hs' hφ hφ' hr (2 * r + 8)
  -- the places on the necks
  have hl (k : η) {t : ℝ} (ht : 0 < t) (y : (K k).Slice) :
      j ((W.endAt (.inl k)).map (t, y)) = φ (sideSign (side k) * (t + 1), f k y) := by
    have h1 := h.apply_end k t y ht
    rw [one_mul] at h1
    rw [hjφ, h1, add_zero]
  have hr' (k : η) {t : ℝ} (ht : t < 2 * r + 6) (y : (K k).Slice) :
      j' ((W'.endAt (.inl k)).map (t - (2 * r + 6), y)) =
        φ (sideSign (side k) * (t + 1), f k y) := by
    have h1 := h'.apply_end k (2 * r + 6 - t) y (by linarith)
    rw [neg_one_mul, neg_sub] at h1
    rw [hjφ', h1]
    show φ (sideSign (!side k) * _ + _, f k y) = _
    cases side k
    · refine Eq.trans ?_ (hφ.apply_add _ _)
      congr 2
      simp [sideSign]
      ring
    · congr 2
      simp [sideSign]
      ring
  have h0 : AreOpposite (fun k => (W.toEnd (.inl k)).toEnd) (fun k => (W'.toEnd (.inl k)).toEnd)
      fun k => .refl (K k).Slice :=
    ⟨W.isEndSystem.disjoint.comp_of_injective Sum.inl_injective,
      W'.isEndSystem.disjoint.comp_of_injective Sum.inl_injective, fun _ => rfl, fun k =>
        (K k).bundle.toMetricBundle.isIdentification_refl.toIsIdentification⟩
  have hmem (x : L) : x ∈ j.source ↔ |(i x).1| < 2 * r + 4 := by
    rw [hj]
    exact h.lt_iff hs hr x
  have hmem' (x : R) : x ∈ j'.source ↔ |(i' x).1| < 2 * r + 4 := by
    rw [hj']
    exact h'.lt_iff hs' hr x
  have st : IsStretched (fun k => (W.toEnd (.inl k)).toEnd) (fun k => (W'.toEnd (.inl k)).toEnd)
      (fun k => .refl (K k).Slice) j j'
      (fun k p => φ (sideSign (side k) * (p.1 * (r + 3) + (r + 3) + 1), f k p.2)) r j j'
      (fun t => (t - (r + 3)) / (r + 3)) := by
    have h1 (k : η) (t : ℝ) (y : (K k).Slice) : φ (sideSign (side k) * (t + 1), f k y) =
        φ (sideSign (side k) * (1 * ((t - (r + 3)) / (r + 3)) * (r + 3) + (r + 3) + 1), f k y) := by
      rw [one_mul, div_mul_cancel₀ _ (by linarith), sub_add_cancel]
    refine ⟨fun x hx => ⟨?_, rfl⟩, fun x hx => ⟨?_, rfl⟩, fun t ht => ?_, fun k t y ht => ⟨?_, ?_⟩,
      fun k t y ht => ⟨?_, ?_⟩, fun x hx => ?_⟩
    · rw [hj]
      exact (hs.eq_neg_one x hx).trans_lt (by linarith)
    · rw [hj']
      exact (hs'.eq_neg_one x hx).trans_lt (by linarith)
    · rw [abs_div, abs_of_pos (by linarith : 0 < r + 3), div_lt_one (by linarith), abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    · exact (hmem _).2 ((h.abs_apply_end k ht.1 y).trans_lt (by linarith [ht.2]))
    · exact (congrArg (fun t => j ((W.endAt (.inl k)).map (t, y))) (one_mul t)).trans
        ((hl k ht.1 y).trans (h1 k t y))
    · have h2 := h'.abs_apply_end k (t := 2 * r + 6 - t) (by linarith [ht.2]) y
      rw [← neg_sub t, neg_mul_neg] at h2
      exact (hmem' _).2 (h2.trans_lt (by linarith [ht.1]))
    · exact (congrArg (fun t => j' ((W'.endAt (.inl k)).map (t, y)))
        (one_mul (t - (2 * r + 6)))).trans ((hr' k ht.2 y).trans (h1 k t y))
    · obtain ⟨z, hz, hxz⟩ : ∃ z ∈ j'.source, j' z = j x :=
        ⟨_, j'.map_target hx.2, j'.right_inv hx.2⟩
      rw [hjφ, hjφ'] at hxz
      obtain ⟨n, hn⟩ := hφ.exists_eq hxz.symm
      have h2 := (Prod.ext_iff.1 hn).1
      have h3 := abs_lt.1 ((hmem x).1 hx.1)
      have h4 := abs_lt.1 ((hmem' z).1 hz)
      have h5 : 4 < |(i x).1| := by
        rw [lt_abs]
        rcases le_or_gt 0 n with h5 | h5
        · have h6 : (0 : ℝ) ≤ n := by exact_mod_cast h5
          left
          nlinarith
        · have h6 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h5
          right
          nlinarith
      obtain ⟨k, t, ht, ht', y, hy⟩ := h.exists_end (by linarith : 1 < |(i x).1|)
      exact ⟨k, t, ⟨by linarith, by linarith [(hmem x).1 hx.1]⟩, y, hy.symm⟩
  -- the two halves are the whole manifold
  have hjs (t : ℝ) (y : Y) (ht : t ∈ Ioo (-(2 * r + 4)) (2 * r + 4)) :
      i.symm (t, y) ∈ j.source ∧ j (i.symm (t, y)) = φ (t, y) := by
    rw [hmem, hjφ, h.apply_symm_apply, add_zero]
    exact ⟨abs_lt.2 ht, rfl⟩
  have hjs' (t : ℝ) (y : Y) (ht : t ∈ Ioo 4 (4 * r + 12)) :
      i'.symm (t - (2 * r + 8), y) ∈ j'.source ∧ j' (i'.symm (t - (2 * r + 8), y)) = φ (t, y) := by
    rw [hmem', hjφ', h'.apply_symm_apply, sub_add_cancel]
    exact ⟨abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
  have hcov : j.target ∪ j'.target = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨⟨t, y⟩, rfl⟩ := hφ.surjective x
    obtain ⟨v, hv, hv'⟩ := (show Periodic (fun t => φ (t, y)) (4 * r + 16) from
      fun t => hφ.apply_add t y).exists_mem_Ico (by linarith) t (-(r + 4))
    rw [hv']
    rcases lt_or_ge v (2 * r + 4) with h1 | h1
    · obtain ⟨h2, h3⟩ := hjs v y ⟨by linarith [hv.1], h1⟩
      exact Or.inl (h3 ▸ j.map_source h2)
    · obtain ⟨h2, h3⟩ := hjs' v y ⟨by linarith, by linarith [hv.2]⟩
      exact Or.inr (h3 ▸ j'.map_source h2)
  obtain ⟨hU, X, hX, hX'⟩ := st.exists_longNeck h0 hs hs' hr hj hj' hj1 hj2 hj1' hj2' hcov
  have hF : F.toMetricBundle.IsIdentification F'.toMetricBundle (j.trans j'.symm) :=
    st.isIdentification h0 (B := fun k => (K k).bundle.toMetricBundle)
      (B' := fun k => (K k).bundle.toMetricBundle)
      (fun k => (W.endAt (.inl k)).isIdentification)
      (fun k => (W'.endAt (.inl k)).isIdentification)
      fun k => (K k).bundle.toMetricBundle.isIdentification_refl
  have h1 := MetricBundle.isIdentification_union_left hU hF
  have h2 := MetricBundle.isIdentification_union_right hU hF
  obtain ⟨U, hU1, hU2, hU3⟩ := h.exists_turn h' hu hr
  refine ⟨hU.union, F.union hU F' hF, X, U, ⟨?_, ?_, hs, hs', fun k t y ht => ?_⟩,
    fun k t y ht => by rw [hX, hl k ht], QuaternionBundle.isWound_of_forall_Ico hα hα'
      (by linarith) hφ hU3 (a := -(r + 4)) fun t ht y => ?_⟩
  · rwa [hX]
  · rwa [hX']
  · rw [hX, hX']
    exact (hl k (by linarith [ht.1]) y).trans (hr' k (by linarith [ht.2]) y).symm
  · have h3 (x : L) (p q : ℍ[ℝ]) : (V x).symm (p * q) = (V x).symm p * (V x).symm q :=
      (V x).injective (by simp [h.map_mul])
    have h3' (x : R) (p q : ℍ[ℝ]) : (V' x).symm (p * q) = (V' x).symm p * (V' x).symm q :=
      (V' x).injective (by simp [h'.map_mul])
    rcases lt_or_ge t (2 * r + 4) with h4 | h4
    · have h5 : t ∈ Ioo (-(2 * r + 4)) (2 * r + 4) := ⟨by linarith [ht.1], h4⟩
      refine ⟨fun p q => by rw [hU1 t y h5, h3], ?_⟩
      refine ((h1.isIsometricAt (hjs t y h5).1).comp (h.isIsometricAt_symm (t, y))).congr ?_ ?_
      all_goals
        filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds h5] with p hp
      · exact (hjs p.1 p.2 hp).2.symm
      · exact hU1 p.1 p.2 hp
    · have h5 : t ∈ Ioo 4 (4 * r + 12) := ⟨by linarith, by linarith [ht.2]⟩
      refine ⟨fun p q => by rw [hU2 t y h5, h3'], ?_⟩
      have h6 := MetricBundle.IsIsometricAt.comp (g := translate Y (-(2 * r + 8)))
        (h'.isIsometricAt_symm _) ((G.isIdentification_translate _).isIsometricAt (mem_univ (t, y)))
      refine (MetricBundle.IsIsometricAt.comp (z := (t, y)) (h2.isIsometricAt (hjs' t y h5).1)
        h6).congr ?_ ?_
      all_goals
        filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds h5] with p hp
      · exact (hjs' p.1 p.2 hp).2.symm
      · exact hU2 p.1 p.2 hp

end Neck

end FurtherProofs.InstantonKnot
