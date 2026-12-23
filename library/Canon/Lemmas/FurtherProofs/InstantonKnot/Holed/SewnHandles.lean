/-
Sewn surfaces with handles are twisted surfaces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.Collar
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.Handles
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.Sewing

/-!
# Sewn surfaces with handles

A closed surface consists of two surfaces with a hole, and some of them are tori with a hole.  A
line over it is trivial over the first surface and turns once around the hole of the second, and a
map to the circle turns along the tori.  Then the surface is twisted.

## Main results

* `FurtherProofs.InstantonKnot.IsJoined.isSimpleZero`: the simple zero of a section of the line.
* `FurtherProofs.InstantonKnot.IsJoined.isTwistedSurface`
* `FurtherProofs.InstantonKnot.isHoledTorus_toRight_symm`: the coordinates of a torus in a surface
  sewn to it.
* `FurtherProofs.InstantonKnot.HoledMetric.exists_map_half_eq_left`,
  `FurtherProofs.InstantonKnot.HoledMetric.exists_map_half_eq_right`: the place of the zero.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Manifold Function Filter Metric BoundaryCoordinates FurtherProofs.PropertyP HeegaardFloer

noncomputable section

namespace FurtherProofs.InstantonKnot

/-! ### A torus with a hole -/

/-- The points with the second coordinate in the middle are not in the disc. -/
theorem torusMap_mem_holedSurface {z : ℂ} (h : 1 / 4 < z.im) (h' : z.im < 3 / 4) :
    torusMap z ∈ holedSurface originCoordinates 0 := by
  rintro ⟨w, hw, e⟩
  obtain ⟨m, n, rfl⟩ := torusMap_eq_iff.1 ((originCoord_symm w).symm.trans e)
  have h1 : (w / 4 + ⟨m, n⟩ : ℂ).im = w.im / 4 + n := by simp
  rw [h1] at h h'
  obtain ⟨h2, h3⟩ := abs_le.1 ((Complex.abs_im_le_norm w).trans (mem_closedBall_zero_iff.1 hw))
  have h4 : (0 : ℝ) < n := by linarith
  have h5 : (n : ℝ) < 1 := by linarith
  have h6 : 0 < n := by exact_mod_cast h4
  have h7 : n < 1 := by exact_mod_cast h5
  omega

theorem handleMap_torusMap_eq_half_iff {z : ℂ} :
    handleMap (torusMap z) = FlatTorus.proj (.single 0 (1 / 2)) ↔ ∃ n : ℤ, z.im = n + 1 / 2 := by
  rw [handleMap_torusMap, FlatTorus.proj_eq_proj_iff]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h 0
    refine ⟨-n, staircase_eq_half_iff.1 ?_⟩
    have h1 : 1 / 2 - staircase z.im = n := by simpa using hn
    push_cast
    linarith
  · rintro ⟨n, hn⟩ i
    refine ⟨-n, ?_⟩
    rw [Subsingleton.elim i 0]
    simp [staircase_eq_half_iff.2 hn]

/-! ### The circles and the zero -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {B : Type*} [TopologicalSpace B] [ChartedSpace H B]

/-- The second coordinate on the torus. -/
private def secondAngle (q : FlatTorus 2) : FlatTorus 1 := fun _ => q 1

private theorem contMDiff_secondAngle : ContMDiff (𝓡 2) (𝓡 1) ∞ secondAngle := by
  refine ((FlatTorus.isLocalDiffeomorph_proj ∞).contMDiff_comp_iff FlatTorus.proj_surjective).1 ?_
  exact (FlatTorus.contMDiff_proj ∞).comp (ContDiff.contMDiff (f := fun y : EuclideanSpace ℝ (Fin 2)
    => WithLp.toLp 2 fun _ : Fin 1 => y 1) (by fun_prop))

private theorem secondAngle_secondCircle (u : FlatTorus 1) : secondAngle (secondCircle u) = u :=
  funext fun k => by rw [Subsingleton.elim k 0]; rfl

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {m n : ℕ}
  {c : BoundaryCoordinates X m} {i : Fin m} {d : BoundaryCoordinates Y n} {j : Fin n} {r : ℝ}
  {S : HoledMetric c i r 1} {S' : HoledMetric d j r (-1)} {a : holedSurface c i → B}
  {a' : holedSurface d j → B} {γ : ℝ × FlatTorus 1 → B}

/-- Every point is on one of the two surfaces or on the circle between them. -/
theorem IsJoined.mem_range_or
    (h : IsJoined I (fun _ : Unit => S.toEnd (one_mul 1)) (fun _ => S'.toEnd (by norm_num))
      (fun _ => .refl (FlatTorus 1)) a a' fun _ => γ) (x : B) :
    x ∈ range a ∨ x ∈ range a' ∨ ∃ y, γ (0, y) = x := by
  by_contra! h1
  have h2 : x ∈ (range a ∪ range a')ᶜ := fun h => h.elim h1.1 h1.2.1
  rw [h.compl_eq] at h2
  obtain ⟨_, y, h3⟩ := mem_iUnion.1 h2
  exact h1.2.2 y h3

/-- A simple zero of a section over the right surface is the only one on the closed surface. -/
theorem IsJoined.isSimpleZero
    (h : IsJoined I (fun _ : Unit => S.toEnd (one_mul 1)) (fun _ => S'.toEnd (by norm_num))
      (fun _ => .refl (FlatTorus 1)) a a' fun _ => γ) {Q : B → Matrix (Fin 2) (Fin 2) ℂ}
    (hQ : IsLineField I Q) (ha : ∀ x, Q (a x) = .single 0 0 1)
    (hγ : ∀ y, Q (γ (0, y)) = .single 0 0 1) {Q' : holedSurface d j → Matrix (Fin 2) (Fin 2) ℂ}
    (ha' : ∀ y, Q (a' y) = Q' y) {y₀ : holedSurface d j}
    (hs : IsSimpleZero 𝓘(ℝ, ℂ) Q' (fun y => Q' y *ᵥ ![1, 1]) y₀) :
    IsSimpleZero I Q (fun x => Q x *ᵥ ![1, 1]) (a' y₀) := by
  have h1 (k : Fin 2) : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => (Q x *ᵥ ![1, 1]) k := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one]
    exact (hQ.contMDiff k 0).add (hQ.contMDiff k 1)
  have h2 {x : B} (hx : Q x = .single 0 0 1) : Q x *ᵥ ![1, 1] ≠ 0 := fun h => by
    have h3 := congrFun h 0
    rw [hx] at h3
    simp [Matrix.mulVec, dotProduct] at h3
  refine ⟨h1, fun x => ?_, fun x => ?_, ?_⟩
  · obtain ⟨v, hv⟩ := hQ.exists_projectsOnto x
    rw [Matrix.mulVec_mulVec, hv.mul_self]
  · by_cases hx : x ∈ range a'
    · obtain ⟨y, rfl⟩ := hx
      rw [ha', h.injective_right.eq_iff]
      exact hs.eq_zero_iff y
    · have h3 : Q x = .single 0 0 1 := by
        obtain ⟨x, rfl⟩ | h3 | ⟨y, rfl⟩ := h.mem_range_or x
        exacts [ha x, (hx h3).elim, hγ y]
      refine iff_of_false (h2 h3) ?_
      rintro rfl
      exact hx (mem_range_self _)
  · obtain ⟨k, hk, h3⟩ := hs.exists_surjective
    refine ⟨k, by rwa [ha'], ?_⟩
    rw [show (fun y => (Q' y *ᵥ ![1, 1]) k) = (fun x => (Q x *ᵥ ![1, 1]) k) ∘ a' from
      funext fun y => by rw [comp_apply, ha'], mfderiv_comp y₀ ((h1 k).mdifferentiable (by simp) _)
        (h.isLocalDiffeomorph_right.mdifferentiable (by simp) y₀)] at h3
    exact Surjective.of_comp h3

/-- **A closed surface with handles is a twisted surface.**  The handles `b k` have the coordinates
`p k`, and the translations turn along them.  The middle circles of the handles are apart, and the
zero of the section is on the first axis of all of them. -/
theorem IsJoined.isTwistedSurface [T2Space B]
    (h : IsJoined I (fun _ : Unit => S.toEnd (one_mul 1)) (fun _ => S'.toEnd (by norm_num))
      (fun _ => .refl (FlatTorus 1)) a a' fun _ => γ) {g : ℕ} (hB : Surface.IsOfType B g 0 0)
    {Q : B → Matrix (Fin 2) (Fin 2) ℂ} (hQ : IsLineField I Q) (ha : ∀ x, Q (a x) = .single 0 0 1)
    (hγ : ∀ y, Q (γ (0, y)) = .single 0 0 1) {Q' : holedSurface d j → Matrix (Fin 2) (Fin 2) ℂ}
    (ha' : ∀ y, Q (a' y) = Q' y) (hQ' : S'.IsCollarLine Q') {f : B → FlatTorus 2}
    (hf : ContMDiff I (𝓡 2) ∞ f) {N : ℕ} {b : Fin (N + 1) → holedSurface originCoordinates 0 → B}
    {p : Fin (N + 1) → ℂ → B} (hp : ∀ k, IsHoledTorus I (p k))
    (hb : ∀ k x z, PropertyP.torusMap z = Subtype.val x → p k z = b k x)
    (h1 : ∀ k x, f (b k x) = handleShift x)
    (h2 : ∀ x, (∀ k, x ∉ range (b k)) → f x = 0)
    (h3 : ∀ k l, k ≠ l → ∀ t : ℝ, p l ⟨t, 1 / 2⟩ ∉ p k '' holedPlane)
    (h4 : ∀ t, -2 < -1 * t → ∀ k, ∃ s : ℝ, (|s| ≤ 3 / 8 ∧ (⟨s, 0⟩ : ℂ) ∈ holedPlane) ∧
      p k ⟨s, 0⟩ = a' (S'.map (t, FlatTorus.proj (.single 0 (1 / 2))))) :
    IsTwistedSurface I Q f g := by
  obtain ⟨t, ht, hs⟩ := hQ'.exists_isSimpleZero
  have h5 (k : Fin (N + 1)) (x : holedSurface originCoordinates 0) :
      secondAngle (f (b k x)) = handleMap x := by
    rw [h1, handleShift, secondAngle_secondCircle]
  have h6 (x : B) (hx : ∀ k, x ∉ range (b k)) : secondAngle (f x) = 0 := by
    rw [h2 x hx]
    rfl
  have h7 (k : Fin (N + 1)) {z : ℂ} (hz : 1 / 4 < z.im) (hz' : z.im < 3 / 4) :
      secondAngle (f (p k z)) = handleMap (torusMap z) := by
    rw [hb k ⟨_, torusMap_mem_holedSurface hz hz'⟩ z rfl, h5]
  have h8 (z : ℂ) (hz : z.im = 1 / 2) :
      PropertyP.torusMap z ∈ holedSurface originCoordinates 0 :=
    torusMap_mem_holedSurface (by rw [hz]; norm_num) (by rw [hz]; norm_num)
  have h9 (x : B) : secondAngle (f x) = FlatTorus.proj (.single 0 (1 / 2)) ↔
      ∃ k, ∃ t : ℝ, p k ⟨t, 1 / 2⟩ = x := by
    constructor
    · intro hx
      by_cases hx' : ∀ k, x ∉ range (b k)
      · rw [h2 x hx'] at hx
        obtain ⟨n, hn⟩ := FlatTorus.proj_eq_proj_iff.1 ((FlatTorus.proj_zero).trans hx) 0
        have h9 : (1 / 2 : ℝ) = n := by simpa using hn
        have h10 : 1 = 2 * n := by exact_mod_cast (by linarith : (1 : ℝ) = 2 * n)
        omega
      · push Not at hx'
        obtain ⟨k, x, rfl⟩ := hx'
        obtain ⟨z, hz⟩ := torusMap_surjective (x : AngleTorus)
        rw [h5, ← hz, handleMap_torusMap_eq_half_iff] at hx
        obtain ⟨n, hn⟩ := hx
        refine ⟨k, z.re, hb k x _ (Eq.trans ?_ hz)⟩
        exact torusMap_eq_iff.2 ⟨0, n, Complex.ext (by simp) (by simp [hn, add_comm])⟩
    · rintro ⟨k, t, rfl⟩
      rw [h7 k (by norm_num) (by norm_num), handleMap_torusMap_eq_half_iff]
      exact ⟨0, by simp⟩
  obtain ⟨β, φ, hθ, hφ⟩ := exists_isCircleSystem hp (contMDiff_secondAngle.comp hf) h9
    (fun k t => by
      filter_upwards [Ioo_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 3 / 4)] with s hs
      refine (h7 k (z := ⟨t, s⟩) hs.1 hs.2).trans ((handleMap_torusMap _).trans
        (congrArg FlatTorus.proj ?_))
      ext k
      simp [Subsingleton.elim k 0]) h3
  refine ⟨hB, _, _, _, N, β, φ, h.isSimpleZero hQ ha hγ ha' hs, hθ, fun x => ?_, ?_, fun k =>
    hφ k _ fun _ => (h4 t ht k).imp fun _ h => ⟨h.1.1, h.1.2, h.2⟩⟩
  · by_cases hx : ∀ k, x ∉ range (b k)
    · rw [comp_apply, h2 x hx]
      exact funext fun i => (ite_self _).symm
    · push Not at hx
      obtain ⟨k, x, rfl⟩ := hx
      rw [comp_apply, h5, h1, handleShift]
  · by_cases hx : ∀ k, a' (S'.map (t, FlatTorus.proj (.single 0 (1 / 2)))) ∉ range (b k)
    · rw [comp_apply, h2 _ hx]
      rfl
    · push Not at hx
      obtain ⟨k, x, hx⟩ := hx
      obtain ⟨s, ⟨-, hs⟩, h10⟩ := h4 t ht k
      obtain ⟨z, hz, h11⟩ := exists_torusMap_eq (mem_discCompl x)
      rw [comp_apply, ← hx, h5, ← h11, torusMap_eq_iff.2 (((hp k).eq_iff z ⟨s, 0⟩ hz hs).1
        ((hb k x z h11).trans (hx.trans h10.symm))), handleMap_torusMap,
        staircase_eq_zero (by simp)]
      exact FlatTorus.proj_zero

/-! ### Sewn surfaces -/

/-- The coordinates of the second torus in a surface sewn to it. -/
theorem isHoledTorus_toRight_symm (hc : ball 0 2 ⊆ (c.coord i).target) :
    IsHoledTorus 𝓘(ℝ, ℂ) fun z => (ConformalSewing.toRight : OpenPartialHomeomorph
      (ConformalSewing c i originCoordinates 0) AngleTorus).symm (PropertyP.torusMap z) := by
  have : RiemannSurface (ConformalSewing c i originCoordinates 0) :=
    (ConformalSewing.sewnSurface c i originCoordinates 0).2
  have h1 (z : ℂ) (hz : z ∈ holedPlane) : PropertyP.torusMap z ∈ (ConformalSewing.toRight :
      OpenPartialHomeomorph (ConformalSewing c i originCoordinates 0) AngleTorus).target :=
    ⟨torusMap_mem_target hc hz, mem_univ _⟩
  exact ⟨fun z hz => isLocalDiffeomorphAt_symm_torusMap
    (X := ConformalSewing c i originCoordinates 0) (fun p => Or.inr
      ⟨chartAt ℂ p, chart_mem_atlas ℂ p, rfl⟩) (h1 z hz), fun z z' hz hz' =>
        (ConformalSewing.toRight.symm.injOn.eq_iff (h1 z hz) (h1 z' hz')).trans torusMap_eq_iff⟩

/-- The half turns on the cylinder near a hole have negative coordinates. -/
theorem HoledMetric.exists_map_half_eq (hr : 0 < r) (hr' : r ≤ 1 / 16) (S : HoledMetric d j r (-1))
    {t : ℝ} (ht : -2 < -1 * t) : ∃ ρ : ℝ, 1 < ρ ∧ ρ < 5 / 4 ∧
      (S.map (t, FlatTorus.proj (.single 0 (1 / 2))) : Y) = (d.coord j).symm (-ρ : ℝ) := by
  refine ⟨Real.exp (r * holeRadius (-1 * t)), Real.one_lt_exp_iff.2 (mul_pos hr (holeRadius_pos _)),
    exp_mul_holeRadius_lt hr hr' ht.le, (S.apply_eq t _ ht).trans (congrArg _ ?_)⟩
  have h1 : (r : ℂ) * holeRadius (-1 * t) - (-1 : ℝ) * (2 * Real.pi * (EuclideanSpace.single
      (0 : Fin 1) (1 / 2 : ℝ)) 0) * Complex.I =
        (r * holeRadius (-1 * t) : ℝ) + Real.pi * Complex.I := by
    simp
    ring
  rw [h1, Complex.exp_add, Complex.exp_pi_mul_I]
  simp

private theorem exists_neg_mem {u : ℝ} (h : 1 / 8 < u) (h' : u ≤ 3 / 8) :
    |-u| ≤ 3 / 8 ∧ (⟨-u, 0⟩ : ℂ) ∈ holedPlane := by
  refine ⟨by rwa [abs_neg, abs_of_pos (by linarith)], fun m n => Or.inl ?_⟩
  have h1 := lt_abs_sub_intCast ⟨h, by linarith⟩ (-m)
  rwa [← abs_neg, Int.cast_neg, sub_neg_eq_add, neg_add'] at h1

/-- The half turns near the hole of a second torus are on its first axis. -/
theorem HoledMetric.exists_map_half_eq_right (hr : 0 < r) (hr' : r ≤ 1 / 16)
    (S : HoledMetric originCoordinates 0 r (-1)) {t : ℝ} (ht : -2 < -1 * t) :
    ∃ s : ℝ, (|s| ≤ 3 / 8 ∧ (⟨s, 0⟩ : ℂ) ∈ holedPlane) ∧
      PropertyP.torusMap ⟨s, 0⟩ = S.map (t, FlatTorus.proj (.single 0 (1 / 2))) := by
  obtain ⟨ρ, h1, h2, h3⟩ := S.exists_map_half_eq hr hr' ht
  refine ⟨-(ρ / 4), exists_neg_mem (by linarith) (by linarith), ?_⟩
  refine Eq.trans (congrArg _ ?_) ((originCoord_symm _).symm.trans h3.symm)
  apply Complex.ext <;> simp [neg_div]

/-- The half turns near the hole of a surface are on the first axis of a torus sewn to it. -/
theorem HoledMetric.exists_map_half_eq_left (hr : 0 < r) (hr' : r ≤ 1 / 16)
    (S : HoledMetric d j r (-1)) (hd : ball 0 2 ⊆ (d.coord j).target) {t : ℝ} (ht : -2 < -1 * t) :
    ∃ s : ℝ, (|s| ≤ 3 / 8 ∧ (⟨s, 0⟩ : ℂ) ∈ holedPlane) ∧
      (ConformalSewing.toLeft : OpenPartialHomeomorph (ConformalSewing originCoordinates 0 d j)
        AngleTorus).symm (PropertyP.torusMap ⟨s, 0⟩) =
        ConformalSewing.toRight.symm (S.map (t, FlatTorus.proj (.single 0 (1 / 2))) : Y) := by
  obtain ⟨ρ, h1, h2, h3⟩ := S.exists_map_half_eq hr hr' ht
  have h4 : 4 / 5 < ρ⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) (by linarith)]
    linarith
  have h5 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  have h6 {x : ℝ} (hx : 0 < x) : ‖((-x : ℝ) : ℂ)‖ = x := by
    rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg hx.le]
  have h7 : ((-ρ⁻¹ : ℝ) : ℂ)⁻¹ = (-ρ : ℝ) := by
    push_cast
    rw [inv_neg, inv_inv]
  have h8 := toLeft_symm_coord_symm (c := originCoordinates) (i := 0) (d := d) (j := j)
    (w := (-ρ⁻¹ : ℝ)) (Complex.ofReal_ne_zero.2 (by linarith)) ((h6 (by linarith)).trans_le h5.le)
    (h7 ▸ hd (mem_ball_zero_iff.2 ((h6 (by linarith)).trans_lt (by linarith))))
  refine ⟨-(ρ⁻¹ / 4), exists_neg_mem (by linarith) (by linarith), ?_⟩
  rw [h3, ← h7, ← h8]
  refine congrArg _ (Eq.trans (congrArg _ ?_) (originCoord_symm _).symm)
  apply Complex.ext <;> simp [neg_div]

end FurtherProofs.InstantonKnot
