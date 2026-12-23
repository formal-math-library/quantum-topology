/-
The full turn across a line in the join, on the slices near time zero.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.LineTurn
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Sheet
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CarriedInner

/-!
# Full turns across a line in the join near time zero

Near time zero the join of the cylinder over `Y` is a cylinder over the orbifold `Y'` which arises
when `Y` is cut along two copies of `S` and glued again crosswise.  On its slices the full turn
across a line is that across the collar of a copy of `S` in `Y'`, up to a gauge transformation.

## Main result

* `FurtherProofs.Orbifold.Join.IsJoin.mul_inv_mem_innerAutomorphisms`
-/

open scoped Manifold Quaternion Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold.Join

open InstantonKnot.Join (fold re_fold)

private theorem symm_one {m : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hm : ∀ p q, m (p * q) = m p * m q) :
    m.symm 1 = 1 := by
  rw [m.symm_apply_eq]
  simpa using hm (m.symm 1) 1

/-- Far from the middle the points of the sheet are far from the line, on one of its sides. -/
private theorem le_side_of_le {b : Bool} {w : ℂ} (h : 0 < side b w) :
    (2 ≤ side b (fold w) → 3 / 2 ≤ side b w) ∧ (side b (fold w) ≤ -2 → side b w ≤ 1 / 2) := by
  have h1 : side b (fold w) = side b w * (1 - (Complex.normSq w)⁻¹) / 2 := by
    cases b
    · exact re_fold w
    · show -(fold w).re = -w.re * (1 - (Complex.normSq w)⁻¹) / 2
      rw [re_fold]
      ring
  have h2 : side b w ^ 2 ≤ Complex.normSq w := by
    have h2 : side b w ^ 2 = w.re ^ 2 := by
      cases b
      exacts [rfl, neg_sq _]
    rw [h2, Complex.normSq_apply]
    nlinarith [sq_nonneg w.im]
  have h3 : 0 < Complex.normSq w := (pow_pos h 2).trans_le h2
  rw [h1]
  refine ⟨fun h4 => ?_, fun h4 => ?_⟩
  · nlinarith [inv_pos.2 h3]
  · have h5 := mul_le_mul_of_nonneg_right h4 h3.le
    have h6 : side b w * (1 - (Complex.normSq w)⁻¹) / 2 * Complex.normSq w =
        side b w * (Complex.normSq w - 1) / 2 := by
      field_simp
    nlinarith [mul_pos h h3]

section Sheets

variable {S Y Y' Z : Type*} [TopologicalSpace S] [TopologicalSpace Y] [TopologicalSpace Y']
  [TopologicalSpace Z] {u : Bool → OpenPartialHomeomorph (ℝ × S) Y}
  {v : Bool → OpenPartialHomeomorph (ℝ × S) Y'} {i : OpenPartialHomeomorph (ℝ × Y) Z}
  {r : OpenPartialHomeomorph (ℝ × ℝ × S) Z} {t : Z → ℝ} {ξ : S → ℍ[ℝ]} {b : Bool} {s : ℝ}
  {p : ℝ × S} (h : IsJoin u i r t) (hs : |s| < 1)
include h hs

/-- Far from the middle the full turn across the line is that across the collar, up to a sign. -/
private theorem lineRotor_sheet (hv : IsPair v) (hp : 2 ≤ |p.1|) :
    lineRotor r b ξ (r (planeMap (sheet b) (s, p))) =
      (bif b then -1 else 1 : ℝ) • collarRotor (v b) ξ (v b p) := by
  have h0 : planeMap (sheet b) (s, p) ∈ r.source := h.source_right.ge sheet_ne_zero
  have h1 := re_sheet (b := b) (z := toPlane (s, p)) hs
  have h2 := le_side_of_le (b := b) (w := sheet b (toPlane (s, p))) (by
    cases b
    exacts [h1, neg_pos.2 h1])
  rw [fold_sheet] at h2
  rcases le_abs.1 hp with hp | hp
  · rw [collarRotor_eq_neg_one (hv.mem_source b p) (by linarith)]
    cases b
    · exact (lineRotor_eq_neg_one h0 (h2.1 hp)).trans (one_smul ℝ _).symm
    · exact (lineRotor_eq_one h0 (h2.2 (neg_le_neg hp))).trans (by simp)
  · rw [collarRotor_eq_one (hv.mem_source b p) (by linarith)]
    cases b
    · exact (lineRotor_eq_one h0 (h2.2 (le_neg.1 hp))).trans (one_smul ℝ _).symm
    · exact (lineRotor_eq_neg_one h0 (h2.1 hp)).trans (neg_one_smul ℝ _).symm

/-- On the other sheet there is no turn. -/
private theorem lineRotor_sheet_not : lineRotor r b ξ (r (planeMap (sheet (!b)) (s, p))) = 1 := by
  refine lineRotor_eq_one (h.source_right.ge sheet_ne_zero) ?_
  have h1 := re_sheet (b := !b) (z := toPlane (s, p)) hs
  cases b
  exacts [h1.le.trans one_half_pos.le, (neg_neg_of_pos h1).le.trans one_half_pos.le]

end Sheets

section Neck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {S Y Y' Z : Type*} [TopologicalSpace S] [OrbifoldSpace J S]
  [TopologicalSpace Y] [OrbifoldSpace I Y] [TopologicalSpace Y'] [OrbifoldSpace I Y']
  [TopologicalSpace Z] {n : ℕ} {T : MetricFrame I Y (n + 1)} {T' : MetricFrame I Y' (n + 1)}
  {TS : MetricFrame J S n} {G : QuaternionBundle TS} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {u : Bool → OpenPartialHomeomorph (ℝ × S) Y}
  {v : Bool → OpenPartialHomeomorph (ℝ × S) Y'} {Ψ : Y ≃ Y'} {i : OpenPartialHomeomorph (ℝ × Y) Z}
  {r : OpenPartialHomeomorph (ℝ × ℝ × S) Z} {t : Z → ℝ} (h : IsJoin u i r t)
  (hΨ : IsCrossing G F F' u v Ψ) {c : ℝ × Y' → Z}
  (hc : ∀ s x, |s| < 1 → (∀ o z, u o (0, z) ≠ x) → c (s, Ψ x) = i (s, x)) {s : ℝ} (hs : |s| < 1)
include h hΨ hc hs

/-- On the collars, off the middles, the cylinder is the product of the surface and a sheet. -/
private theorem apply_collar (b : Bool) {p : ℝ × S} (hp : p.1 ≠ 0) :
    c (s, v b p) = r (planeMap (sheet b) (s, p)) := by
  obtain ⟨b', h1, h2⟩ : ∃ b', Ψ (u b' p) = v b p ∧ decide (1 < ‖sheet b ⟨p.1, s⟩‖) = b' := by
    have h1 := one_lt_norm_sheet_iff (b := b) (z := ⟨p.1, s⟩) hs
    rcases hp.lt_or_gt with hp | hp
    · refine ⟨b, hΨ.apply_of_nonpos b p.1 p.2 hp.le, ?_⟩
      cases b
      exacts [decide_eq_false (h1.not.2 hp.not_gt), decide_eq_true (h1.2 hp)]
    · refine ⟨!b, (hΨ.apply_of_pos (!b) p.1 p.2 hp).trans (by rw [Bool.not_not]), ?_⟩
      cases b
      exacts [decide_eq_true (h1.2 hp), decide_eq_false (h1.not.2 hp.not_gt)]
  rw [← h1, hc s _ hs fun b'' s'' h3 => hp (congrArg Prod.fst (hΨ.isPair.apply_eq_iff.1 h3).2).symm,
    h.apply_right (planeMap (sheet b) (s, p)) sheet_ne_zero
      ((norm_sheet_eq_one_iff (z := ⟨p.1, s⟩) hs).not.2 hp)]
  refine congrArg i ?_
  have h3 : planeMap fold (planeMap (sheet b) (s, p)) = (s, p) := Prod.ext
    (congrArg Complex.im fold_sheet) (Prod.ext (congrArg Complex.re fold_sheet) rfl)
  rw [cross, h3, toPlane_planeMap]
  exact congrArg (fun b => (s, u b p)) h2.symm

/-- Off the collars the cylinder does not meet the product of the surface and the plane. -/
private theorem notMem_target {y : Y'} (hy : ∀ b, y ∉ (v b).target) : c (s, y) ∉ r.target := by
  obtain ⟨y, rfl⟩ := Ψ.surjective y
  have hy' (b : Bool) (p : ℝ × S) : u b p ≠ y := by
    rintro rfl
    rcases le_or_gt p.1 0 with hp | hp
    · exact hy b (hΨ.apply_of_nonpos b p.1 p.2 hp ▸ (v b).map_source (hΨ.isPair'.mem_source _ _))
    · exact hy (!b) (hΨ.apply_of_pos b p.1 p.2 hp ▸ (v _).map_source (hΨ.isPair'.mem_source _ _))
  rw [hc s y hs fun b z => hy' b (0, z)]
  intro h1
  obtain ⟨p, -, -, -, h2⟩ := h.exists_cross_eq hΨ.isPair
    (h.source_left.ge fun ⟨_, b, z, h2⟩ => hy' b (0, z) h2) h1
  exact hy' _ _ (congrArg Prod.snd h2)

/-- On the collars, also at the middles, the cylinder is the product of the surface and one of the
sheets. -/
private theorem apply_collar_of_continuousAt [T2Space Z] {X : Type*} [TopologicalSpace X]
    {f : X → Z} {y : X → Y'} {x : X} (hf : ContinuousAt f x) (hy : map y (𝓝 x) = 𝓝 (y x))
    (hfy : ∀ x, f x = c (s, y x)) {b : Bool} {p : ℝ × S} (hp : y x = v b p) :
    f x = r (planeMap (sheet b) (s, p)) := by
  have hv := hΨ.isPair'.mem_source b
  have h1 : ContinuousAt (fun q : ℝ × S => r (planeMap (sheet b) (s, q))) p := by
    have h1 : ContinuousAt (fun q : ℝ × S => sheet b (toPlane (s, q))) p :=
      ContinuousAt.comp (g := sheet b) (f := fun q : ℝ × S => toPlane (s, q))
        (analyticAt_sheet hs).continuousAt (continuous_toPlane.comp (.prodMk_right s)).continuousAt
    exact ContinuousAt.comp (r.continuousAt (h.source_right.ge sheet_ne_zero))
      ((Complex.continuous_im.continuousAt.comp h1).prodMk
        ((Complex.continuous_re.continuousAt.comp h1).prodMk continuous_snd.continuousAt))
  have h2 : Tendsto (fun x => (v b).symm (y x)) (𝓝 x) (𝓝 p) := by
    have h2 := ((v b).continuousAt_symm ((v b).map_source (hv p))).tendsto
    rw [(v b).left_inv (hv p), ← hp, ← hy, tendsto_map'_iff] at h2
    exact h2
  refine tendsto_nhds_unique_of_frequently_eq hf (h1.tendsto.comp h2) ?_
  have h3 : ∃ᶠ q in 𝓝 p, q.1 ≠ 0 :=
    mem_closure_iff_frequently.1 ((dense_compl_singleton (0 : ℝ)).preimage isOpenMap_fst p)
  have h4 : ∃ᶠ q in map y (𝓝 x), ∃ p, p.1 ≠ 0 ∧ v b p = q := by
    rw [hy, hp, ← (v b).map_nhds_eq (hv p), frequently_map]
    exact h3.mono fun q hq => ⟨q, hq, rfl⟩
  refine (frequently_map.1 h4).mono ?_
  rintro x' ⟨q, hq, h5⟩
  rw [hfy, ← h5, apply_collar h hΨ hc hs b hq, Function.comp_apply]
  rw [← h5, (v b).left_inv (hv q)]

end Neck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless]
  {S Y Y' Z K : Type} [TopologicalSpace S] [CompactSpace S] [OrbifoldSpace J S]
  [TopologicalSpace Y] [OrbifoldSpace (𝓡 3) Y] [TopologicalSpace Y'] [T2Space Y']
  [OrbifoldSpace (𝓡 3) Y'] [TopologicalSpace Z] [T2Space Z]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) Z] [TopologicalSpace K] [OrbifoldSpace (𝓡 3) K]
  {T : MetricFrame (𝓡 3) Y 3} {T' : MetricFrame (𝓡 3) Y' 3} {TK : MetricFrame (𝓡 3) K 3}
  {TS : MetricFrame J S 2} {T₀ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) Z 4} {G : QuaternionBundle TS}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {F₀ : QuaternionBundle T₀}
  {FK : QuaternionBundle TK}
  {u : Bool → OpenPartialHomeomorph (ℝ × S) Y} {v : Bool → OpenPartialHomeomorph (ℝ × S) Y'}
  {Ψ : Y ≃ Y'} {i : OpenPartialHomeomorph (ℝ × Y) Z} {r : OpenPartialHomeomorph (ℝ × ℝ × S) Z}
  {t : Z → ℝ} {ξ : S → ℍ[ℝ]} {c : ℝ × Y' → Z} {s : ℝ} {y : K → Y'} {m R : K → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {f : K → Z} {A U : K → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

open scoped Classical in
/-- **On the slices near time zero** the full turn `U` across the line is the full turn `A` across
the collar `v o`, up to a gauge transformation. -/
theorem IsJoin.mul_inv_mem_innerAutomorphisms (h : IsJoin u i r t) (hΨ : IsCrossing G F F' u v Ψ)
    (hr : G.cylinder.cylinder.AgreesAlong F₀.toMetricBundle r) (hξ : G.IsSmooth ξ)
    (h1 : ∀ s, ‖ξ s‖ = 1 ∧ (ξ s).re = 0)
    (hc : ∀ s x, |s| < 1 → (∀ o z, u o (0, z) ≠ x) → c (s, Ψ x) = i (s, x)) (hs : |s| < 1)
    (hy : ∀ x, FK.IsCoveredAt F'.toMetricBundle y m x)
    (hm : ∀ x p q, m x (p * q) = m x p * m x q) (hR : ∀ x p q, R x (p * q) = R x p * R x q)
    (hf : Continuous f) (hfy : ∀ x, f x = c (s, y x))
    (hfR : ∀ w x, F₀.IsSmoothAt w (f x) → FK.IsSmoothAt (fun x => (R x).symm (w (f x))) x)
    {o : Bool} (hU : ∀ x q, R x (U x q) = lineRotor r o ξ (f x) * R x q * (lineRotor r o ξ (f x))⁻¹)
    (hA : ∀ x q, m x (A x q) = collarRotor (v o) ξ (y x) * m x q * (collarRotor (v o) ξ (y x))⁻¹) :
    U * A⁻¹ ∈ FK.innerAutomorphisms := by
  let w (z : Z) : ℍ[ℝ] := (bif o then -1 else 1 : ℝ) • lineRotor r o ξ z
  let g (x : K) : ℍ[ℝ] := if y x ∈ (v o).target then
    (R x).symm (w (f x)) * ((m x).symm (collarRotor (v o) ξ (y x)))⁻¹ else 1
  have hw0 (z : Z) : ‖w z‖ = 1 := by
    cases o <;> simp [w, norm_lineRotor h1]
  have hφ (x : K) (q : ℍ[ℝ]) :
      U x q = (R x).symm (w (f x)) * q * ((R x).symm (w (f x)))⁻¹ := by
    rw [← QuaternionBundle.symm_conj (hR x) (hw0 _), (R x).eq_symm_apply, hU]
    cases o <;> simp [w]
  have hψ (x : K) (q : ℍ[ℝ]) : A x q = (m x).symm (collarRotor (v o) ξ (y x)) * q *
      ((m x).symm (collarRotor (v o) ξ (y x)))⁻¹ := by
    rw [← QuaternionBundle.symm_conj (hm x) (norm_collarRotor h1 _), (m x).eq_symm_apply, hA]
  have hψ0 (x : K) : (m x).symm (collarRotor (v o) ξ (y x)) ≠ 0 :=
    norm_ne_zero_iff.1 (by simp [norm_collarRotor h1])
  have hyn (x : K) : map y (𝓝 x) = 𝓝 (y x) := by
    obtain ⟨j, hx, h2, -⟩ := hy x
    rw [← map_congr h2, j.map_nhds_eq hx, h2.eq_of_nhds]
  have hv {b : Bool} {x : K} (hx : y x ∈ (v b).target) :
      ∃ p, y x = v b p ∧ f x = r (planeMap (sheet b) (s, p)) := by
    obtain ⟨p, -, hp⟩ := (v b).image_source_eq_target.ge hx
    exact ⟨p, hp.symm, apply_collar_of_continuousAt h hΨ hc hs hf.continuousAt (hyn x) hfy hp.symm⟩
  have hoff {x : K} (hx : y x ∉ (v o).target) : lineRotor r o ξ (f x) = 1 := by
    by_cases hx' : y x ∈ (v (!o)).target
    · obtain ⟨p, -, hp⟩ := hv hx'
      rw [hp, lineRotor_sheet_not h hs]
    · refine if_neg (hfy x ▸ notMem_target h hΨ hc hs fun b => ?_)
      cases b <;> cases o <;> first | exact hx | exact hx'
  refine ⟨g, ⟨MetricBundle.isSmooth_iff.2 fun x => ?_, fun x => ?_⟩, fun x q => ?_⟩
  · by_cases hx : y x ∈ (v o).target
    · obtain ⟨p, -, hp⟩ := hv hx
      have h2 : F₀.IsSmoothAt w (f x) := .smul ((isSmoothFunction_const _).isSmoothFunctionAt _)
        (isSmoothAt_lineRotor hr hξ (hp ▸ r.map_source (h.source_right.ge sheet_ne_zero)))
      refine (QuaternionBundle.isSmoothAt_mul (hfR w x h2) (QuaternionBundle.isSmoothAt_inv
        ((hy x).isSmoothAt (isSmoothAt_collarRotor (hΨ.agreesAlong' o) hξ hx))
          (hψ0 x))).congr_of_eventuallyEq ?_
      filter_upwards [(hyn x).le ((v o).open_target.mem_nhds hx)] with x' hx' using if_pos hx'
    · have hK : IsClosed (v o '' (Icc (-2) 2 ×ˢ univ)) :=
        ((isCompact_Icc.prod isCompact_univ).image_of_continuousOn ((v o).continuousOn.mono
          fun p _ => hΨ.isPair'.mem_source o p)).isClosed
      refine (QuaternionBundle.isSmooth_one.isSmoothAt x).congr_of_eventuallyEq ?_
      filter_upwards [(hyn x).le (hK.isOpen_compl.mem_nhds fun ⟨p, _, hp⟩ =>
        hx (hp ▸ (v o).map_source (hΨ.isPair'.mem_source o p)))] with x' hx'
      by_cases hx2 : y x' ∈ (v o).target
      · obtain ⟨p, h3, h4⟩ := hv hx2
        have h5 : 2 ≤ |p.1| := le_of_not_gt fun h5 =>
          hx' ⟨p, ⟨⟨(abs_lt.1 h5).1.le, (abs_lt.1 h5).2.le⟩, trivial⟩, h3.symm⟩
        have h6 : w (f x') = collarRotor (v o) ξ (y x') := by
          rw [h4, h3]
          simp only [w, lineRotor_sheet h hs hΨ.isPair' h5, smul_smul]
          cases o <;> simp
        have h7 : collarRotor (v o) ξ (y x') = 1 ∨ collarRotor (v o) ξ (y x') = -1 := by
          rw [h3]
          rcases le_abs.1 h5 with h5 | h5
          · exact .inr (collarRotor_eq_neg_one (hΨ.isPair'.mem_source o p) (by linarith))
          · exact .inl (collarRotor_eq_one (hΨ.isPair'.mem_source o p) (by linarith))
        rcases h7 with h7 | h7 <;>
          simp [g, hx2, h6, h7, symm_one (hR x'), symm_one (hm x')]
      · exact if_neg hx2
  · by_cases hx : y x ∈ (v o).target
    · simp [g, hx, hw0, norm_collarRotor h1]
    · simp [g, hx]
  · obtain ⟨q, rfl⟩ := (A x).surjective q
    refine (congrArg (U x) ((A x).symm_apply_apply q)).trans ?_
    by_cases hx : y x ∈ (v o).target
    · simp [g, hx, hφ, hψ, mul_assoc, hψ0]
    · have h2 : U x q = q := (R x).injective (by simp [hU, hoff hx])
      have h3 : A x q = q := (m x).injective (by simp [hA, collarRotor, hx])
      simp [g, hx, h2, h3]

end FurtherProofs.Orbifold.Join
