/-
Rectilinear data along the spine.
-/
import Canon.Lemmas.Knot.RectSurface.Homotopy

/-!
# Rectilinear spine data

A *rail* divides the parameter of a closed curve in space into intervals on which the curve runs
alternately over a vertical and a horizontal line of the plane of the first two coordinates,
changing its height at the joints: upwards where a vertical interval begins, downwards where one
ends (`Knot.SpineModel.Rail.IsRailOf`).  Spine data are *rectilinear* if all their curves have
rails, the lines are different, the vertices are crossings of a horizontal interval with a
vertical one, and the other crossings have different heights
(`Knot.SpineModel.IsRectilinear`).  Such data embed the spine if the normal fields are
independent of the velocities (`Knot.SpineModel.IsRectilinear.isEmbedded`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Complex
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace Knot.SpineModel

variable {g : ℕ} {a : ℕ → ℝ} {δ : ℝ}

/-- Times and lines of a rectilinear closed curve. -/
structure Rail where
  /-- The number of vertical intervals in one period. -/
  m : ℕ
  /-- The times of the joints. -/
  τ : ℤ → ℝ
  /-- The first coordinates of the vertical lines. -/
  X : ℤ → ℝ
  /-- The second coordinates of the horizontal lines. -/
  Y : ℤ → ℝ

namespace Rail

/-- The vertical interval number `q`. -/
def vertI (r : Rail) (q : ℤ) : Set ℝ := Icc (r.τ (2 * q)) (r.τ (2 * q + 1))

/-- The horizontal interval number `q`. -/
def horI (r : Rail) (q : ℤ) : Set ℝ := Icc (r.τ (2 * q + 1)) (r.τ (2 * q + 2))

/-- The rail fits the curve `c`. -/
structure IsRailOf (r : Rail) (c : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  pos : 0 < r.m
  strictMono : StrictMono r.τ
  period : ∀ i, r.τ (i + 2 * r.m) = r.τ i + 2 * π
  periodic_X : ∀ q, r.X (q + r.m) = r.X q
  periodic_Y : ∀ q, r.Y (q + r.m) = r.Y q
  vertical : ∀ q, ∀ θ ∈ r.vertI q, c θ 0 = r.X q
  horizontal : ∀ q, ∀ θ ∈ r.horI q, c θ 1 = r.Y q
  deriv_vertical : ∀ q, ∀ θ ∈ Ioo (r.τ (2 * q)) (r.τ (2 * q + 1)),
    0 < (r.Y q - r.Y (q - 1)) * deriv c θ 1
  deriv_horizontal : ∀ q, ∀ θ ∈ Ioo (r.τ (2 * q + 1)) (r.τ (2 * q + 2)),
    0 < (r.X (q + 1) - r.X q) * deriv c θ 0
  up : ∀ q, 0 < deriv c (r.τ (2 * q)) 2
  down : ∀ q, deriv c (r.τ (2 * q + 1)) 2 < 0

theorem hasDerivAt_coord {c : ℝ → EuclideanSpace ℝ (Fin 3)} {θ : ℝ}
    (h : DifferentiableAt ℝ c θ) (i : Fin 3) : HasDerivAt (fun s => c s i) (deriv c θ i) θ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt θ h.hasDerivAt

variable {r : Rail} {c : ℝ → EuclideanSpace ℝ (Fin 3)}

theorem IsRailOf.period_int (h : r.IsRailOf c) (i n : ℤ) :
    r.τ (i + n * (2 * r.m)) = r.τ i + n * (2 * π) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show i + ((n : ℤ) + 1) * (2 * r.m) = i + n * (2 * r.m) + 2 * r.m by ring, h.period, ih]
    push_cast
    ring
  | pred n ih =>
    have h1 := h.period (i + (-(n : ℤ) - 1) * (2 * r.m))
    rw [show i + (-(n : ℤ) - 1) * (2 * r.m) + 2 * r.m = i + -(n : ℤ) * (2 * r.m) by ring, ih] at h1
    push_cast at h1 ⊢
    linarith

/-- Every time lies in a vertical or in a horizontal interval. -/
theorem IsRailOf.exists_mem (h : r.IsRailOf c) (θ : ℝ) :
    ∃ q, θ ∈ r.vertI q ∨ θ ∈ r.horI q := by
  have hm : (0 : ℝ) < r.m := Nat.cast_pos.2 h.pos
  obtain ⟨n, hn⟩ := exists_int_gt ((θ - r.τ 0) / (2 * π))
  obtain ⟨n', hn'⟩ := exists_int_lt ((θ - r.τ 0) / (2 * π))
  rw [div_lt_iff₀ Real.two_pi_pos] at hn
  rw [lt_div_iff₀ Real.two_pi_pos] at hn'
  have e := h.period_int 0
  simp only [zero_add] at e
  obtain ⟨i, hi, hmax⟩ := Int.exists_greatest_of_bdd (P := fun i => r.τ i ≤ θ)
    ⟨n * (2 * r.m), fun i hi => (h.strictMono.lt_iff_lt.1
      (hi.trans_lt (by rw [e]; linarith))).le⟩
    ⟨n' * (2 * r.m), by rw [e]; linarith⟩
  have hlt : θ < r.τ (i + 1) := not_le.1 fun h' => by linarith [hmax _ h']
  rcases Int.even_or_odd i with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · exact ⟨q, Or.inl ⟨by rw [two_mul]; exact hi, by rw [two_mul]; exact hlt.le⟩⟩
  · exact ⟨q, Or.inr ⟨hi, by rw [show 2 * q + 2 = 2 * q + 1 + 1 by ring]; exact hlt.le⟩⟩

theorem IsRailOf.vertI_shift (h : r.IsRailOf c) {q : ℤ} {θ : ℝ} (hθ : θ ∈ r.vertI q) (n : ℤ) :
    θ + n * (2 * π) ∈ r.vertI (q + n * r.m) := by
  have e1 := h.period_int (2 * q) n
  have e2 := h.period_int (2 * q + 1) n
  rw [show 2 * q + n * (2 * r.m) = 2 * (q + n * r.m) by ring] at e1
  rw [show 2 * q + 1 + n * (2 * r.m) = 2 * (q + n * r.m) + 1 by ring] at e2
  constructor
  · rw [e1]; linarith [hθ.1]
  · rw [e2]; linarith [hθ.2]

theorem IsRailOf.horI_shift (h : r.IsRailOf c) {q : ℤ} {θ : ℝ} (hθ : θ ∈ r.horI q) (n : ℤ) :
    θ + n * (2 * π) ∈ r.horI (q + n * r.m) := by
  have e1 := h.period_int (2 * q + 1) n
  have e2 := h.period_int (2 * q + 2) n
  rw [show 2 * q + 1 + n * (2 * r.m) = 2 * (q + n * r.m) + 1 by ring] at e1
  rw [show 2 * q + 2 + n * (2 * r.m) = 2 * (q + n * r.m) + 2 by ring] at e2
  constructor
  · rw [e1]; linarith [hθ.1]
  · rw [e2]; linarith [hθ.2]

theorem IsRailOf.start_vertI (h : r.IsRailOf c) (q : ℤ) :
    c (r.τ (2 * q)) 0 = r.X q ∧ c (r.τ (2 * q)) 1 = r.Y (q - 1) :=
  ⟨h.vertical q _ (left_mem_Icc.2 (h.strictMono (lt_add_one _)).le),
    h.horizontal (q - 1) _ ⟨(h.strictMono.monotone (by omega)),
      (congrArg r.τ (show 2 * q = 2 * (q - 1) + 2 by ring)).le⟩⟩

theorem IsRailOf.end_vertI (h : r.IsRailOf c) (q : ℤ) :
    c (r.τ (2 * q + 1)) 0 = r.X q ∧ c (r.τ (2 * q + 1)) 1 = r.Y q :=
  ⟨h.vertical q _ (right_mem_Icc.2 (h.strictMono (lt_add_one _)).le),
    h.horizontal q _ (left_mem_Icc.2 (h.strictMono (by omega)).le)⟩

/-- On a vertical interval the second coordinate is strictly monotone. -/
theorem IsRailOf.strictMonoOn_vertI (h : r.IsRailOf c) (hs : Differentiable ℝ c) (q : ℤ) :
    StrictMonoOn (fun θ => (r.Y q - r.Y (q - 1)) * c θ 1) (r.vertI q) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
  · exact (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp
      hs.continuous)).continuousOn
  · intro θ hθ
    simp only [interior_Icc] at hθ
    rw [((hasDerivAt_coord (hs θ) 1).const_mul _).deriv]
    exact h.deriv_vertical q θ hθ

/-- On a horizontal interval the first coordinate is strictly monotone. -/
theorem IsRailOf.strictMonoOn_horI (h : r.IsRailOf c) (hs : Differentiable ℝ c) (q : ℤ) :
    StrictMonoOn (fun θ => (r.X (q + 1) - r.X q) * c θ 0) (r.horI q) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
  · exact (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp
      hs.continuous)).continuousOn
  · intro θ hθ
    simp only [interior_Icc] at hθ
    rw [((hasDerivAt_coord (hs θ) 0).const_mul _).deriv]
    exact h.deriv_horizontal q θ hθ

/-- The velocity of a rectilinear curve is nowhere zero. -/
theorem IsRailOf.deriv_ne_zero (h : r.IsRailOf c) (θ : ℝ) : deriv c θ ≠ 0 := by
  intro h0
  obtain ⟨q, hq | hq⟩ := h.exists_mem θ
  · rcases eq_or_lt_of_le hq.1 with e | h1
    · simpa [e ▸ h0] using h.up q
    rcases eq_or_lt_of_le hq.2 with e | h2
    · simpa [← e, h0] using h.down q
    · simpa [h0] using h.deriv_vertical q θ ⟨h1, h2⟩
  · rcases eq_or_lt_of_le hq.1 with e | h1
    · simpa [e ▸ h0] using h.down q
    rcases eq_or_lt_of_le hq.2 with e | h2
    · have h3 := h.up (q + 1)
      rw [show 2 * (q + 1) = 2 * q + 2 by ring, ← e, h0] at h3
      simp at h3
    · simpa [h0] using h.deriv_horizontal q θ ⟨h1, h2⟩

/-- An end of a horizontal interval lies in a vertical one. -/
theorem mem_vertI_or_mem_Ioo (hr : StrictMono r.τ) {q : ℤ} {θ : ℝ} (h : θ ∈ r.horI q) :
    (∃ q', θ ∈ r.vertI q') ∨ θ ∈ Ioo (r.τ (2 * q + 1)) (r.τ (2 * q + 2)) := by
  rcases eq_or_lt_of_le h.1 with e | h1
  · exact Or.inl ⟨q, e ▸ right_mem_Icc.2 (hr.monotone (by omega))⟩
  rcases eq_or_lt_of_le h.2 with e | h2
  · refine Or.inl ⟨q + 1, ?_⟩
    rw [e, vertI, show 2 * (q + 1) = 2 * q + 2 by ring]
    exact left_mem_Icc.2 (hr.monotone (by omega))
  · exact Or.inr ⟨h1, h2⟩

end Rail

/-- Smaller windows are windows. -/
theorem IsWindow.mono {δ' : ℝ} (h : IsWindow g a δ) (h0 : 0 < δ') (hle : δ' ≤ δ) :
    IsWindow g a δ' :=
  ⟨h0, fun k hk => lt_of_le_of_lt (by linarith) (h.2 k hk)⟩

/-- Data remain data for smaller windows. -/
theorem IsData.mono {δ' : ℝ} {d : SpineData} (h : IsData g a δ d) (hle : δ' ≤ δ) :
    IsData g a δ' d :=
  { h with
    compat_fst := fun k hk θ hθ => h.compat_fst k hk θ (hθ.trans hle)
    compat_snd := fun k hk θ hθ => h.compat_snd k hk θ (hθ.trans hle) }

/-- The windows do not matter for the knots. -/
theorem spineIsotopic_realise_mono (hr : IsRoots g a) {δ' : ℝ} (hδ : IsWindow g a δ) (h0 : 0 < δ')
    (hle : δ' ≤ δ) {d : SpineData} (hd : IsData g a δ d) (he : IsEmbedded g a d) :
    SpineIsotopic g a (realise g a δ d) (realise g a δ' d) := by
  have hs : ∀ ε, IsData g a ε d → IsWindow g a ε →
      ContDiffOn ℝ ∞ (realise g a ε d) (realiseDomain g a ε) := fun ε hε hw => by
    have h1 := contDiffOn_realise hr hw (d := fun _ => d)
      { smooth_c := fun k => (hε.smooth_c k).comp contDiff_snd
        smooth_ν := fun k => (hε.smooth_ν k).comp contDiff_snd
        periodic_c := fun k _ => hε.periodic_c k
        periodic_ν := fun k _ => hε.periodic_ν k
        smooth_p := fun _ => contDiff_const
        smooth_A := fun _ => contDiff_const
        smooth_B := fun _ => contDiff_const
        smooth_D := fun _ => contDiff_const }
    exact ContDiffOn.comp (g := uncurry fun (_ : ℝ) => realise g a ε d)
      (f := fun q => ((0 : ℝ), q)) h1 (contDiff_const.prodMk contDiff_id).contDiffOn
      fun q hq => ⟨mem_univ _, hq⟩
  have hw := hδ.mono h0 hle
  have hd' := hd.mono hle
  refine spineIsotopic_of_jets hr ((isOpen_realiseDomain hr).inter (isOpen_realiseDomain hr))
    (subset_inter (spine_subset_realiseDomain hr hδ) (spine_subset_realiseDomain hr hw))
    ((hs δ hd hδ).mono inter_subset_left) ((hs δ' hd' hw).mono inter_subset_right)
    (isSpineEmbedding_realise hr hδ hd he) fun k hk θ => ?_
  obtain ⟨e, f⟩ := hasFDerivAt_realise_comp_loop hr hδ hd hk θ
  obtain ⟨e', f'⟩ := hasFDerivAt_realise_comp_loop hr hw hd' hk θ
  exact ⟨e'.trans e.symm, f'.fderiv.trans f.fderiv.symm⟩

/-- The data `d` are rectilinear with the rails `r`. -/
structure IsRectilinear (g : ℕ) (a : ℕ → ℝ) (δ : ℝ) (d : SpineData) (r : ℕ → Rail) : Prop where
  data : IsData g a δ d
  rail : ∀ k < 2 * g, (r k).IsRailOf (d.c k)
  inj_X : ∀ k < 2 * g, ∀ j < 2 * g, ∀ q q', (r k).X q = (r j).X q' →
    k = j ∧ ((r k).m : ℤ) ∣ q - q'
  inj_Y : ∀ k < 2 * g, ∀ j < 2 * g, ∀ q q', (r k).Y q = (r j).Y q' →
    k = j ∧ ((r k).m : ℤ) ∣ q - q'
  window_fst : ∀ k, k + 1 < 2 * g → ∀ θ : ℝ, |(loopX a k θ).re - a (k + 1)| ≤ δ →
    ∃ q, θ ∈ Ioo ((r k).τ (2 * q + 1)) ((r k).τ (2 * q + 2))
  window_snd : ∀ k, k + 1 < 2 * g → ∀ θ : ℝ, |(loopX a (k + 1) θ).re - a (k + 1)| ≤ δ →
    ∃ q, θ ∈ Ioo ((r (k + 1)).τ (2 * q)) ((r (k + 1)).τ (2 * q + 1))
  joint_ne : ∀ k < 2 * g, ∀ i, ∀ n : ℤ, (r k).τ i ≠ n * π
  axis_A : ∀ k, k + 1 < 2 * g → d.A k 1 = 0 ∧ d.A k 2 = 0
  axis_B : ∀ k, k + 1 < 2 * g → d.B k 0 = 0 ∧ d.B k 2 = 0
  axis_D : ∀ k, k + 1 < 2 * g → d.D k 0 = 0 ∧ d.D k 1 = 0
  crossing : ∀ k < 2 * g, ∀ j < 2 * g, ∀ q q', ∀ θ ∈ Ioo ((r k).τ (2 * q + 1))
    ((r k).τ (2 * q + 2)), ∀ φ ∈ (r j).vertI q', d.c k θ 0 = d.c j φ 0 →
      d.c k θ 1 = d.c j φ 1 → loop g a k θ = loop g a j φ ∨ d.c k θ 2 ≠ d.c j φ 2

/-- The normal field is independent of the velocity if it crosses the lines. -/
structure IsSignFramed (g : ℕ) (d : SpineData) (r : ℕ → Rail) : Prop where
  vertical : ∀ k < 2 * g, ∀ q, ∀ θ ∈ (r k).vertI q, d.ν k θ 0 ≠ 0
  horizontal : ∀ k < 2 * g, ∀ q, ∀ θ ∈ (r k).horI q, d.ν k θ 1 ≠ 0

/-- At the crossings the vertical intervals are above the horizontal ones. -/
def IsOrdered (g : ℕ) (a : ℕ → ℝ) (d : SpineData) (r : ℕ → Rail) : Prop :=
  ∀ k < 2 * g, ∀ j < 2 * g, ∀ q q', ∀ θ ∈ Ioo ((r k).τ (2 * q + 1)) ((r k).τ (2 * q + 2)),
    ∀ φ ∈ (r j).vertI q', d.c k θ 0 = d.c j φ 0 → d.c k θ 1 = d.c j φ 1 →
      loop g a k θ = loop g a j φ ∨ d.c k θ 2 < d.c j φ 2

/-- Apart from the vertices the vertical intervals lie above the plane and the horizontal ones
below. -/
structure IsLevelled (g : ℕ) (a : ℕ → ℝ) (d : SpineData) (r : ℕ → Rail) : Prop where
  joint : ∀ k < 2 * g, ∀ i, d.c k ((r k).τ i) 2 = 0
  vertical : ∀ k < 2 * g, ∀ q, ∀ θ ∈ Ioo ((r k).τ (2 * q)) ((r k).τ (2 * q + 1)),
    0 < d.c k θ 2 ∨ d.c k θ 2 = 0 ∧ ∃ j, j + 1 = k ∧ loop g a k θ = loop g a j π
  horizontal : ∀ k < 2 * g, ∀ q, ∀ θ ∈ Ioo ((r k).τ (2 * q + 1)) ((r k).τ (2 * q + 2)),
    d.c k θ 2 < 0 ∨ d.c k θ 2 = 0 ∧ k + 1 < 2 * g ∧ loop g a k θ = loop g a k π
  axis : ∀ k, k + 1 < 2 * g → d.p k 2 = 0 ∧ d.D k 2 < 0

namespace IsRectilinear

variable {d : SpineData} {r : ℕ → Rail}

/-- A normal field crossing the lines is independent of the velocities. -/
theorem independent (h : IsRectilinear g a δ d r) (hf : IsSignFramed g d r) {k : ℕ}
    (hk : k < 2 * g) (θ : ℝ) : Injective (tangentMap (deriv (d.c k) θ) (d.ν k θ)) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  have hc : Differentiable ℝ (d.c k) := (h.data.smooth_c k).differentiable (by simp)
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) hz
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) hz
  simp only [tangentMap_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
    at h0 h1
  have hkill : z.im = 0 → z = 0 := fun him => by
    rw [tangentMap_apply, him, zero_smul, add_zero, smul_eq_zero] at hz
    exact Complex.ext (hz.resolve_right ((h.rail k hk).deriv_ne_zero θ)) him
  obtain ⟨q, hq | hq⟩ := (h.rail k hk).exists_mem θ
  · have hd : deriv (d.c k) θ 0 = 0 := by
      have e : HasDerivWithinAt (fun s => d.c k s 0) 0 ((r k).vertI q) θ :=
        (hasDerivWithinAt_const θ _ ((r k).X q)).congr (fun s hs => (h.rail k hk).vertical q s hs)
          ((h.rail k hk).vertical q θ hq)
      exact (uniqueDiffOn_Icc ((h.rail k hk).strictMono (lt_add_one (2 * q))) θ hq).eq_deriv _
        (Rail.hasDerivAt_coord (hc θ) 0).hasDerivWithinAt e
    rw [hd, mul_zero, zero_add, mul_eq_zero] at h0
    exact hkill (h0.resolve_right (hf.vertical k hk q θ hq))
  · have hd : deriv (d.c k) θ 1 = 0 := by
      have e : HasDerivWithinAt (fun s => d.c k s 1) 0 ((r k).horI q) θ :=
        (hasDerivWithinAt_const θ _ ((r k).Y q)).congr (fun s hs => (h.rail k hk).horizontal q s hs)
          ((h.rail k hk).horizontal q θ hq)
      exact (uniqueDiffOn_Icc ((h.rail k hk).strictMono
        (show 2 * q + 1 < 2 * q + 2 by omega)) θ hq).eq_deriv _
        (Rail.hasDerivAt_coord (hc θ) 1).hasDerivWithinAt e
    rw [hd, mul_zero, zero_add, mul_eq_zero] at h1
    exact hkill (h1.resolve_right (hf.horizontal k hk q θ hq))

/-- Rectilinear data remain so for smaller windows. -/
theorem mono {δ' : ℝ} (h : IsRectilinear g a δ d r) (hle : δ' ≤ δ) :
    IsRectilinear g a δ' d r :=
  { h with
    data := h.data.mono hle
    window_fst := fun k hk θ hθ => h.window_fst k hk θ (hθ.trans hle)
    window_snd := fun k hk θ hθ => h.window_snd k hk θ (hθ.trans hle) }

/-- The rectilinear curves meet at the vertices only. -/
theorem inj (h : IsRectilinear g a δ d r) {k j : ℕ} (hk : k < 2 * g) (hj : j < 2 * g) {θ φ : ℝ}
    (he : d.c k θ = d.c j φ) : loop g a k θ = loop g a j φ := by
  have hd : ∀ l, Differentiable ℝ (d.c l) := fun l => (h.data.smooth_c l).differentiable (by simp)
  have hper : ∀ (l : ℕ) (x : ℝ) (n : ℤ), loop g a l ((x + n * (2 * π) : ℝ) : ℂ) = loop g a l x :=
    fun l x n => by
      have hp : Periodic (fun x : ℝ => loop g a l x) (2 * π) := fun x => by
        push_cast
        exact loop_add_two_pi g a l x
      simpa using hp.int_mul n x
  have hcper : ∀ (l : ℕ) (x : ℝ) (n : ℤ), d.c l (x + n * (2 * π)) = d.c l x := fun l x n => by
    simpa using (h.data.periodic_c l).int_mul n x
  have key : ∀ {k j : ℕ}, k < 2 * g → j < 2 * g → ∀ {θ φ : ℝ} {q q' : ℤ}, θ ∈ (r k).vertI q →
      φ ∈ (r j).vertI q' → d.c k θ = d.c j φ → loop g a k θ = loop g a j φ := by
    intro k j hk hj θ φ q q' hθ hφ he
    obtain ⟨rfl, n, hn⟩ := h.inj_X k hk j hj q q' (by
      rw [← (h.rail k hk).vertical q θ hθ, ← (h.rail j hj).vertical q' φ hφ, he])
    have hφ' := (h.rail k hk).vertI_shift hφ n
    rw [show q' + n * ((r k).m : ℤ) = q by linarith] at hφ'
    rw [((h.rail k hk).strictMonoOn_vertI (hd k) q).injOn hθ hφ'
      (by simp only [he, hcper]), hper]
  have cross : ∀ {k j : ℕ}, k < 2 * g → j < 2 * g → ∀ {θ φ : ℝ} {q q' : ℤ}, θ ∈ (r k).horI q →
      φ ∈ (r j).vertI q' → d.c k θ = d.c j φ → loop g a k θ = loop g a j φ := by
    intro k j hk hj θ φ q q' hθ hφ he
    rcases Rail.mem_vertI_or_mem_Ioo (h.rail k hk).strictMono hθ with ⟨q₁, h₁⟩ | h₁
    · exact key hk hj h₁ hφ he
    · exact (h.crossing k hk j hj q q' θ h₁ φ hφ (by rw [he]) (by rw [he])).resolve_right
        fun h2 => h2 (by rw [he])
  obtain ⟨q, hq | hq⟩ := (h.rail k hk).exists_mem θ <;>
    obtain ⟨q', hq' | hq'⟩ := (h.rail j hj).exists_mem φ
  · exact key hk hj hq hq' he
  · exact (cross hj hk hq' hq he.symm).symm
  · exact cross hk hj hq hq' he
  · obtain ⟨rfl, n, hn⟩ := h.inj_Y k hk j hj q q' (by
      rw [← (h.rail k hk).horizontal q θ hq, ← (h.rail j hj).horizontal q' φ hq', he])
    have hφ' := (h.rail k hk).horI_shift hq' n
    rw [show q' + n * ((r k).m : ℤ) = q by linarith] at hφ'
    rw [((h.rail k hk).strictMonoOn_horI (hd k) q).injOn hq hφ'
      (by simp only [he, hcper]), hper]

theorem isEmbedded (h : IsRectilinear g a δ d r) (hf : IsSignFramed g d r) : IsEmbedded g a d :=
  ⟨fun _ hk _ hj _ _ he => h.inj hk hj he, fun _ hk θ => h.independent hf hk θ⟩

end IsRectilinear

end Knot.SpineModel

end
