/-
The constants of the index over lines whose slices are the link of a point.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.FlatCritical
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.FlatCylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.FlatIndices
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.StripBound
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.EqualIndices
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.OnEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FlatBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.LineJoin
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.NeckIndices
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.OuterEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.LinkIndices

/-!
# Lines over links

The slices of a line are the link of an isolated point of the strata of a four-orbifold, but the
right end may have another chart.  Then the line and another one of this kind are the two parts of
the cylinder.  There are flat connections over both of them, so their constants of the index are not
positive.  The sum of these constants is that of the cylinder.  So they vanish.

## Main result

* `FurtherProofs.Orbifold.ModTwoSlice.IsLink.exists_hasIndices_line`: **the constants of the
  index** of a line over a link are zero.
-/

open scoped Manifold Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J}
  {ε : κ → ℝ} [I.Boundaryless] [J.Boundaryless]

/-- The constants of the index do not change if the ends begin at other times. -/
private theorem hasIndices_of_isShift [Finite κ] {W W' : F.Ends N ε} (h : W.IsShift W')
    {P : Perturbation F} {c : (∀ k, (N k).CriticalClass) → ℝ} (hc : W.HasIndices P c) :
    W'.HasIndices P c := by
  intro x A R C hA hb hC hx
  obtain ⟨R', h'⟩ := h.symm.exists_map_eq R
  exact hc hA hb hC fun k => (hx k).imp fun b hb => ⟨hb.1, fun t y (ht : R' < ε k * t) =>
    let ⟨t', ht', h2⟩ := h' k t ht
    (congrArg A (h2 y)).trans (hb.2 t' y ht')⟩

end General

namespace ModTwoSlice

variable {K : ModTwoSlice}

/-- The slices of a line are regular. -/
private theorem isRegular_elim (k : Fin 1 ⊕ Fin 1) :
    (Sum.elim (fun _ => K.datum) (fun _ => K.datum) k : SliceDatum (𝓡 3)).term.IsRegular := by
  rcases k with k | k <;> exact K.isRegular

/-- The slices of a line over a link have no perturbation. -/
private theorem IsLink.term_elim (h : K.IsLink) (k : Fin 1 ⊕ Fin 1) (A)
    (y : (Sum.elim (fun _ => K.datum) (fun _ => K.datum) k : SliceDatum (𝓡 3)).Slice) :
    (Sum.elim (fun _ => K.datum) (fun _ => K.datum) k : SliceDatum (𝓡 3)).term.toFun A y = 0 := by
  rcases k with k | k <;> exact h.term_eq_zero A y

variable {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × K.datum.Slice) 4} {F : QuaternionBundle T}

/-- On the ends of a line over a link there is no perturbation. -/
private theorem IsLink.isAdapted_zero (h : K.IsLink) {ε : Fin 1 ⊕ Fin 1 → ℝ}
    (W : F.Ends (Sum.elim (fun _ : Fin 1 => K.datum) fun _ : Fin 1 => K.datum) ε) :
    ∃ R, ∀ k, (W.toEnd k).IsSliceTermAfter (0 : Perturbation F).toFun R :=
  (W.isCylindrical_of_term_eq_zero h.term_elim).isAdapted

variable {W : F.Ends (Sum.elim (fun _ : Fin 1 => K.datum) fun _ : Fin 1 => K.datum)
    (Sum.elim (fun _ => -1) fun _ => 1)} {U : ℝ × K.datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- The constants of the index of a line over a link do not depend on the limits. -/
private theorem IsLink.exists_hasIndices (h : K.IsLink) (s : K.datum.CriticalClass) (W : F.Ends
    (Sum.elim (fun _ : Fin 1 => K.datum) fun _ : Fin 1 => K.datum)
      (Sum.elim (fun _ => -1) fun _ => 1)) : ∃ a : ℝ, W.HasIndices 0 fun _ => a := by
  obtain ⟨c, d, hc, hd, -, h1⟩ := W.exists_hasIndices isRegular_elim (h.isAdapted_zero W)
    (Q := fun k => SliceDatum.perturbation _) fun k => SliceDatum.isAdapted_family _ Unit
  have h2 (k s t) : d k s t = 0 := by
    rcases k with k | k
    exacts [h.eq_zero_of_hasIndices (K.datum.isAdapted_family Unit) (hd (.inl k)) s t,
      h.eq_zero_of_hasIndices (K.datum.isAdapted_family Unit) (hd (.inr k)) s t]
  have h3 : c = fun _ => c (Sum.rec (fun _ => s) fun _ => s) := funext fun x => by
    simp [h1 (Sum.rec (fun _ => s) fun _ => s) x, h2]
  exact ⟨_, h3 ▸ hc⟩

/-- The late points of a line lie on its right end. -/
private theorem exists_forall_exists_map_eq {r : ℝ}
    (hW : ∀ t y, t < -r → (W.endAt (.inl 0)).map (t, y) = (t, y)) (a : ℝ) :
    ∃ b, 2 ≤ b ∧ ∀ p : ℝ × K.datum.Slice, b < p.1 →
      ∃ q : ℝ × K.datum.Slice, a < q.1 ∧ (W.endAt (.inr 0)).map q = p := by
  obtain ⟨b, hb⟩ := ((W.isEndSystem.isCompact_le (max |r| a)).image continuous_fst).bddAbove
  refine ⟨max 2 b, le_max_left _ _, fun p hp => ?_⟩
  have h1 : max |r| a < W.time p := by
    by_contra h
    exact ((le_max_right 2 b).trans_lt hp).not_ge (hb ⟨p, not_lt.1 h, rfl⟩)
  have hr := (abs_nonneg r).trans (le_max_left |r| a)
  obtain ⟨k, q, hq, rfl⟩ := W.isEndSystem.exists_map_eq (hr.trans_lt h1)
  have h2 := h1.trans_eq (W.isEndSystem.apply_map k q hq)
  rcases k with k | k <;> obtain rfl := Subsingleton.elim k 0
  · have h3 : max |r| a < -1 * q.1 := h2
    have h4 : max 2 b < ((W.endAt (.inl 0)).map (q.1, q.2)).1 := hp
    rw [hW q.1 q.2 (by linarith [le_abs_self r, le_max_left |r| a])] at h4
    linarith [le_max_left 2 b]
  · exact ⟨q, ((le_max_right _ _).trans_lt h2).trans_eq (one_mul _), rfl⟩

section Flat

variable (hT : K.datum.frame.cylinder.IsPositive T (.refl _))
  (hU : K.datum.bundle.cylinder.toMetricBundle.IsCovered F.toMetricBundle (.refl _) U)
  (hUm : ∀ x p q, U x (p * q) = U x p * U x q)
include hT hU hUm

/-- There are flat connections over a line over a link. -/
private theorem IsLink.exists_flat (h : K.IsLink) (s : K.datum.CriticalClass) :
    ∃ A, F.IsConnection A ∧ ∀ i j p, F.curvature A i j p = 0 := by
  obtain ⟨b, hb⟩ := s.out
  have hb0 := SliceTerm.IsCritical.curvature_eq_zero (F := K.datum.bundle) (a := b)
    ⟨hb.1, fun i y => by
      have h1 := hb.2 i y
      rwa [h.term_eq_zero] at h1⟩
  have hA := hb.1.path.isConnection_pathForm
  obtain ⟨B, c, h1, -⟩ := QuaternionBundle.exists_isBundleMap hT.symm (U := fun x => (U x).symm)
    (fun x p q => (U x).injective (by simp [hUm])) hU.symm
  exact ⟨_, h1.isConnection rfl hA, fun i j p => h1.curvature_eq_zero (mem_univ p) hA
    (hb.1.curvature_pathForm_eq_zero hb0) i j⟩

/-- The constants of the index are not positive, as there are flat connections. -/
private theorem IsLink.nonpos_of_hasIndices [SimplyConnectedSpace (Cover (𝓡 3) K.datum.Slice)]
    {s₀ : Finset (Move (𝓡 3) K.datum.Slice)}
    (hs₀ : IsUniformized (univ : Set (Cover (𝓡 3) K.datum.Slice)) s₀) (h : K.IsLink)
    (s : K.datum.CriticalClass) {a : ℝ} (ha : W.HasIndices 0 fun _ => a) : a ≤ 0 := by
  obtain ⟨A, hA, hA0⟩ := h.exists_flat hT hU hUm s
  have : SimplyConnectedSpace (Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × K.datum.Slice)) :=
    SimplyConnectedSpace.prod (X := ℝ) (Y := Cover (𝓡 3) K.datum.Slice)
  have hs : IsUniformized (univ : Set (Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × K.datum.Slice))) s₀ := by
    rw [← univ_prod_univ]
    exact hs₀.prod isOpen_univ
  obtain ⟨-, hy⟩ := W.exists_le_zero_of_curvature_eq_zero hs isRegular_elim h.term_elim
    (W.isCylindrical_of_term_eq_zero h.term_elim) rfl
      (fun A x => congrFun (congrFun (Perturbation.family_term _ ()) A) x) ha hA hA0
  exact hy

/-- The cylinder over a link consists of a line and of another one, whose constants of the index are
the opposite ones. -/
private theorem IsLink.exists_line (h : K.IsLink)
    (hUr : ∃ r, ∀ t y, t < -r → (W.endAt (.inl 0)).map (t, y) = (t, y) ∧ U (t, y) = .refl ℝ ℍ[ℝ])
    (s : K.datum.CriticalClass) {a : ℝ} (ha : W.HasIndices 0 fun _ => a) :
    ∃ (T' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × K.datum.Slice) 4) (F' : QuaternionBundle T')
      (W' : F'.Ends (Sum.elim (fun _ : Fin 1 => K.datum) fun _ : Fin 1 => K.datum)
        (Sum.elim (fun _ => -1) fun _ => 1)) (U' : ℝ × K.datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      K.datum.frame.cylinder.IsPositive T' (.refl _) ∧
      K.datum.bundle.cylinder.toMetricBundle.IsCovered F'.toMetricBundle (.refl _) U' ∧
      (∀ x p q, U' x (p * q) = U' x p * U' x q) ∧ W'.HasIndices 0 fun _ => -a := by
  obtain ⟨r, hUr⟩ := hUr
  obtain ⟨b, hb2, hb⟩ := exists_forall_exists_map_eq (fun t y ht => (hUr t y ht).1) (|r| + 1)
  have hr := abs_nonneg r
  -- the cylinder and the line, whose ends begin so late that those on the left are the same
  let Wc := (K.datum.translated ((b - |r|) / 2)).late (R := (b + |r|) / 2 - 1) (by linarith)
  let Wr := (W.late hr).swap
  have hl (k : Fin 1) (t : ℝ) (y : K.datum.Slice) (ht : 0 < -1 * t) :
      (Wr.endAt (.inr k)).map (t, y) = (Wc.endAt (.inl k)).map (t, y) ∧
        (U ((Wr.endAt (.inr k)).map (t, y))).symm = .refl ℝ ℍ[ℝ] := by
    obtain rfl := Subsingleton.elim k 0
    have h1 := hUr (t + -1 * |r|) y (by linarith [le_abs_self r])
    have h2 : (Wr.endAt (.inr 0)).map (t, y) = (t + -1 * |r|, y) := h1.1
    refine ⟨h2.trans (Prod.ext ?_ rfl), by rw [h2, h1.2]; rfl⟩
    show t + -1 * |r| = t + -1 * ((b + |r|) / 2 - 1) + -1 + (b - |r|) / 2
    ring
  have hr' (t : ℝ) (y : K.datum.Slice) (ht : 0 < t) : ∃ s z, 1 < s ∧
      (Wr.endAt (.inl 0)).map (s, z) = (Wc.endAt (.inr 0)).map (t, y) := by
    obtain ⟨q, hq, hq'⟩ := hb (t + b, y) (by linarith)
    refine ⟨q.1 - |r|, q.2, by linarith, ?_⟩
    have h1 : (q.1 - |r| + 1 * |r|, q.2) = q := Prod.ext (by ring) rfl
    refine (congrArg (W.endAt (.inr 0)).map h1).trans (hq'.trans (Prod.ext ?_ rfl))
    show t + b = t + 1 * ((b + |r|) / 2 - 1) + 1 + (b - |r|) / 2
    ring
  obtain ⟨R, hR, F₂, V, T', F', W', e, e', n, hj, he, hel, her, -, hT', U', hU', hUm', -⟩ :=
    exists_isJoin_line Wc Wr (j := .refl _) rfl rfl hT.symm hU.symm
      (fun x p q => (U x).injective (by simp [hUm])) hl hr'
  -- a long neck between the two lines
  obtain ⟨τ, hτ⟩ := (Wr.late hR).isEndSystem.exists_isEndTime (.inl : Fin 1 → Fin 1 ⊕ Fin 1)
  obtain ⟨τ', hτ'⟩ := W'.isEndSystem.exists_isEndTime (.inl : Fin 1 → Fin 1 ⊕ Fin 1)
  obtain ⟨T₁, F₁, X, hX, hF₁, hXe⟩ := hj.exists_joinsEnds hτ hτ' one_pos
  obtain ⟨W₁, hW₁⟩ := hX.exists_hasOuterEnds
  have hWc (k) (t : ℝ) (y) (ht : 0 < Sum.elim (fun _ => -1) (fun _ => 1) k * t) :
      (W₁.endAt k).map (t, y) = ((Wc.late hR).endAt k).map (t, y) := by
    rcases k with k | k
    · exact (hXe.map_inl hW₁ (p := (t, y)) ht).trans (hel k t y ht).symm
    · obtain rfl := Subsingleton.elim k 0
      exact (hXe.map_inr hW₁ (p := (t, y)) ht).trans (her t y (ht.trans_eq (one_mul t))).symm
  obtain ⟨y₀⟩ : Nonempty K.datum.Slice := inferInstance
  have h1 : 0 < W₁.time ((W₁.endAt (.inr 0)).map (1, y₀)) := by
    rw [W₁.time_map (.inr 0) (by simp)]
    simp
  obtain ⟨V', hV'⟩ := W₁.exists_isEquivalence (Wc.late hR) (j := .refl _) rfl rfl (U := V)
    (by simpa using hF₁.symm.isCovered.trans he.isCovered) he.map_mul hWc
    (fun k t y ht _ => he.lift_eq fun h => ht.not_ge <| by
      rwa [hWc k t y ht, mem_ofPred_eq, (Wc.late hR).time_map k (p := (t, y)) ht] at h) ⟨_, h1⟩
  -- the constants of the cylinder
  have hc : K.datum.cylinder.IsShift (Wc.late hR) := by
    refine ⟨Sum.elim (fun _ => R + |r| - 1) fun _ => R + b - 1, 0, fun k p _ => ?_⟩
    rcases k with k | k <;> refine Prod.ext ?_ rfl
    · show p.1 + -1 * R + -1 * ((b + |r|) / 2 - 1) + -1 + (b - |r|) / 2 =
        p.1 + -1 * (R + |r| - 1) + -1
      ring
    · show p.1 + 1 * R + 1 * ((b + |r|) / 2 - 1) + 1 + (b - |r|) / 2 = p.1 + 1 * (R + b - 1) + 1
      ring
  obtain ⟨a₀, ha₀⟩ := h.exists_hasIndices s K.datum.cylinder
  obtain rfl := h.eq_zero_of_hasIndices (c := fun _ _ => a₀) (h.isAdapted_zero _) ha₀ s s
  obtain ⟨a₁, ha₁⟩ := h.exists_hasIndices s W₁
  have h2 := congrFun (hV'.eq_of_hasIndices ⟨0, hWc⟩ isRegular_elim (h.isAdapted_zero _)
    (h.isAdapted_zero _) (hasIndices_of_isShift hc ha₀) ha₁) (Sum.rec (fun _ => s) fun _ => s)
  -- those of the two lines
  obtain ⟨a', ha'⟩ := h.exists_hasIndices s W'
  have hWr : Wr.HasIndices 0 fun _ => a := fun x _ _ _ hA hb hC hx =>
    hasIndices_of_isShift (W.isShift_late hr) ha (x := Sum.rec (fun k => x (.inr k)) fun k =>
      x (.inl k)) hA hb hC (Sum.rec (fun k => hx (.inr k)) fun k => hx (.inl k))
  have h3 := hX.eq_add_of_hasIndices hW₁ (fun _ => K.isRegular) (fun _ => K.isRegular)
    (fun _ => K.isRegular) (h.isAdapted_zero _) (h.isAdapted_zero _) (h.isAdapted_zero _) ha₁
    (hasIndices_of_isShift (Wr.isShift_late hR) hWr) ha' (fun _ => s) (fun _ => s) fun _ => s
  obtain rfl : a' = -a := by linarith
  exact ⟨T', F', W', U', hT', hU', hUm', ha'⟩

end Flat

/-- **The constants of the index of a line over a link** are zero, also if one end of the line has
another chart. -/
theorem IsLink.exists_hasIndices_line [SimplyConnectedSpace (Cover (𝓡 3) K.datum.Slice)]
    {s₀ : Finset (Move (𝓡 3) K.datum.Slice)}
    (hs₀ : IsUniformized (univ : Set (Cover (𝓡 3) K.datum.Slice)) s₀) (h : K.IsLink)
    (hT : K.datum.frame.cylinder.IsPositive T (.refl _))
    (hU : K.datum.bundle.cylinder.toMetricBundle.IsCovered F.toMetricBundle (.refl _) U)
    (hUm : ∀ x p q, U x (p * q) = U x p * U x q)
    (hUr : ∃ r, ∀ t y, t < -r →
      (W.endAt (.inl 0)).map (t, y) = (t, y) ∧ U (t, y) = .refl ℝ ℍ[ℝ]) :
    W.HasIndices 0 0 := by
  rcases isEmpty_or_nonempty K.datum.CriticalClass with hK | ⟨⟨s⟩⟩
  · exact fun x => (hK.false (x (.inl 0))).elim
  obtain ⟨a, ha⟩ := h.exists_hasIndices s W
  obtain ⟨T', F', W', U', hT', hU', hUm', ha'⟩ := h.exists_line hT hU hUm hUr s ha
  obtain rfl := (h.nonpos_of_hasIndices hT hU hUm hs₀ s ha).antisymm
    (neg_nonpos.1 (h.nonpos_of_hasIndices hT' hU' hUm' hs₀ s ha'))
  exact ha

end ModTwoSlice

end FurtherProofs.Orbifold
