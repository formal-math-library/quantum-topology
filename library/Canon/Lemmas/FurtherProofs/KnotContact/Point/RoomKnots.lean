/-
Knots along one strand that see one room of a thin knot.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.WindowIsotopy
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.Speeds
import Canon.Lemmas.FurtherProofs.KnotContact.Point.Angles
import Canon.Lemmas.FurtherProofs.KnotContact.Point.WindowKnots
import Canon.Lemmas.FurtherProofs.KnotContact.Point.WindowStrand
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.CommonParts
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ExistsFamily

/-!
# A knot for one room

Near the room between two neighbouring slices of one strand, a thin knot is also part of a knot
along one strand alone.  The chords between the origin and this second knot at the two slices can be
cancelled by moving the knot, while its other chords keep off their lengths.

## Main result

* `KnotContact.Thin.IsSliced.exists_roomKnot`: the second knot.
-/

open Braid Filter Set Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact.Thin

variable {n m : ℕ} {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ} {R Z : ℝ → ℝ}

/-- For small `ε` the distance from the origin is in a window at a slice if the radius is. -/
private theorem eventually_norm_mem_iff (hm : 0 < m)
    (h : IsConfLoop 1 (fun _ : Fin 1 => R) fun _ => Z) {B₁ B₂ : ℝ}
    (hB : ∀ j : ℤ, R (j * (Real.pi / (2 * m))) ≠ B₁ ∧ R (j * (Real.pi / (2 * m))) ≠ B₂) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ j : ℤ,
      (‖point (fun _ : Fin 1 => R) (fun _ => Z) ε 0 (j * (Real.pi / (2 * m)))‖ ∈
        Ico (√(1 + 2 * ε * B₁)) (√(1 + 2 * ε * B₂)) ↔ R (j * (Real.pi / (2 * m))) ∈ Ico B₁ B₂) := by
  have key (θ : ℝ) (h0 : R θ ≠ B₁ ∧ R θ ≠ B₂) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (‖point (fun _ : Fin 1 => R) (fun _ => Z) ε 0 θ‖ ∈
        Ico (√(1 + 2 * ε * B₁)) (√(1 + 2 * ε * B₂)) ↔ R θ ∈ Ico B₁ B₂) := by
    have h1 : Tendsto (fun ε : ℝ => R θ + ε * ((R θ ^ 2 + Z θ ^ 2) / 2)) (𝓝 0) (𝓝 (R θ)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have h2 : ∀ᶠ ε : ℝ in 𝓝 0, (R θ + ε * ((R θ ^ 2 + Z θ ^ 2) / 2) ∈ Ico B₁ B₂ ↔
        R θ ∈ Ico B₁ B₂) := by
      by_cases h2 : R θ ∈ Icc B₁ B₂
      · have h3 := h2.2.lt_of_ne h0.2
        exact (h1.eventually (Ico_mem_nhds (h2.1.lt_of_ne' h0.1) h3)).mono
          fun _ h4 => iff_of_true h4 ⟨h2.1, h3⟩
      · exact (h1.eventually (isClosed_Icc.isOpen_compl.mem_nhds h2)).mono fun _ h3 =>
          iff_of_false (fun h4 => h3 (Ico_subset_Icc_self h4)) fun h4 => h2 (Ico_subset_Icc_self h4)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h2] with ε (hε : 0 < ε) h3
    have h4 : ‖point (fun _ : Fin 1 => R) (fun _ => Z) ε 0 θ‖ ^ 2 =
        1 + 2 * ε * (R θ + ε * ((R θ ^ 2 + Z θ ^ 2) / 2)) := by
      rw [point, norm_cyl_sq]
      ring
    have h5 := h.pos 0 θ
    have h6 : 0 < ‖point (fun _ : Fin 1 => R) (fun _ => Z) ε 0 θ‖ :=
      (norm_nonneg _).lt_of_ne' (sq_pos_iff.1 (by rw [h4]; positivity))
    rw [← h3, mem_Ico, mem_Ico, Real.sqrt_le_left h6.le, Real.lt_sqrt h6.le, h4,
      add_le_add_iff_left, add_lt_add_iff_left, mul_le_mul_iff_right₀ (by positivity),
      mul_lt_mul_iff_right₀ (by positivity)]
  filter_upwards [eventually_all.2 fun k : Fin (4 * m) => key _ (hB k)] with ε h1 j
  have h2 : (0 : ℤ) < 4 * m := by omega
  obtain ⟨k, hk⟩ : ∃ k : Fin (4 * m), (k : ℤ) = j % (4 * m) := by
    have h3 := Int.emod_nonneg j h2.ne'
    have h4 := Int.emod_lt_of_pos j h2
    exact ⟨⟨(j % (4 * m)).toNat, by omega⟩, by simp [h3]⟩
  have h3 : (j : ℝ) * (Real.pi / (2 * m)) =
      k * (Real.pi / (2 * m)) + (j / (4 * m) : ℤ) * (2 * Real.pi) := by
    have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
    have h4 : (j : ℝ) = k + 4 * m * (j / (4 * m) : ℤ) := by
      exact_mod_cast hk ▸ (Int.emod_add_mul_ediv j (4 * m)).symm
    rw [h4]
    field_simp
    ring
  rw [h3, point_add h, h.shift_r_int _ 0]
  simpa using h1 k

/-- A knot along one strand agrees with a thin knot over an arc, if the strand is a strand of the
thin knot there and the speeds are the same. -/
private theorem agreesOver_arc (h : IsConfLoop ρ r z) (hρ : ∀ i j, ρ.SameCycle i j)
    (h' : IsConfLoop 1 (fun _ : Fin 1 => R) fun _ => Z) {φ : ℝ → ℝ} (hφ0 : ∀ s, 0 < deriv φ s)
    (hφ1 : ∀ s, φ (s + 2 * Real.pi) = φ s + 2 * Real.pi) {i : Fin n} {a b : ℝ}
    (hφ2 : ∀ s ∈ Icc (a / n) (b / n), φ s = n * s)
    (hRZ : ∀ θ ∈ Ioo a b, R θ = r i θ ∧ Z θ = z i θ) {ε : ℝ} (hε : 0 < ε) {K K' : SpaceKnot}
    (hK : IsKnot r z ε K) (hK' : ∀ s, K' 0 s = point (fun _ : Fin 1 => R) (fun _ => Z) ε 0 (φ s))
    (hne : ∀ s, K' 0 s ≠ 0) :
    AgreesOver ({0} ∪ point r z ε i '' Ioo a b) K K' ∧
      AgreesOver ({0} ∪ point r z ε i '' Ioo a b) K' K := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
  have h1 {θ : ℝ} (hθ : θ ∈ Ioo a b) : ∀ᶠ x in 𝓝 (0 : ℝ), φ (θ / n + x) = θ + n * x ∧
      point (fun _ : Fin 1 => R) (fun _ => Z) ε 0 (θ + n * x) = point r z ε i (θ + n * x) := by
    have h1 : Tendsto (fun x : ℝ => θ + n * x) (𝓝 0) (𝓝 θ) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [h1.eventually (isOpen_Ioo.mem_nhds hθ)] with x hx
    rw [show θ / n + x = (θ + n * x) / n by field_simp,
      hφ2 _ ⟨div_le_div_of_nonneg_right hx.1.le hn.le, div_le_div_of_nonneg_right hx.2.le hn.le⟩,
      mul_div_cancel₀ _ hn.ne', point, point, (hRZ _ hx).1, (hRZ _ hx).2]
    exact ⟨rfl, rfl⟩
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩ <;> obtain hs | ⟨θ, hθ, hs⟩ := hs
  · exact absurd hs (hK.ne_zero h hε s)
  · refine ⟨θ / n, (h1 hθ).mono fun x hx => ?_⟩
    rw [hK', hx.1, hx.2, hK.isAt_of_eq h hε hs.symm]
    ring_nf
  · exact absurd hs (hne s)
  · obtain ⟨s', hs'⟩ := hK.exists_parameter h hρ i θ
    have h2 := (h1 hθ).self_of_nhds
    rw [add_zero, mul_zero, add_zero] at h2
    obtain ⟨-, q, hq⟩ := eq_of_point_eq h' hε ((hK' s).symm.trans (hs.symm.trans h2.2.symm))
    obtain rfl : s = θ / n + q * (2 * Real.pi) := (strictMono_of_deriv_pos hφ0).injective (by
      rw [Knot.Link.add_int_mul_two_pi_of_add_two_pi hφ1, h2.1]
      linarith)
    refine ⟨s', (h1 hθ).mono fun x hx => ?_⟩
    rw [hK', add_right_comm, Knot.Link.add_int_mul_two_pi_of_add_two_pi hφ1, point_add h',
      Subsingleton.elim ((1 ^ q : Equiv.Perm (Fin 1)) 0) 0, hx.1, hx.2, hs']
    ring_nf

/-- **A knot for one room.**  It is the thin knot near the room between the slices `k` and `k + 1`
of the strand `i`, and its chords there are alone in a window of lengths that can be emptied. -/
theorem IsSliced.exists_roomKnot (hm : 2 ≤ m) (h : IsSliced m ρ r z)
    (hρ : ∀ i j, ρ.SameCycle i j) (i : Fin n) (hi : IsWave m (r i)) (k : ℤ) :
    ∃ (δ : ℝ) (R Z : ℝ → ℝ), 0 < δ ∧ IsSliced m 1 (fun _ : Fin 1 => R) (fun _ => Z) ∧
      IsWave m R ∧ (∀ θ, Real.sin (2 * m * θ) = 0 → Z θ + Z (θ + Real.pi) ≠ 0) ∧
      (∀ θ ∈ Ioo (k * (Real.pi / (2 * m)) - δ) ((k + 1) * (Real.pi / (2 * m)) + δ),
        R θ = r i θ ∧ Z θ = z i θ) ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ (K₀ K' : SpaceKnot) (L₁ L₂ : ℝ),
        IsKnot (fun _ : Fin 1 => R) (fun _ => Z) ε K₀ ∧ unitConormal K' = unitConormal K₀ ∧
        conormalCone K' = conormalCone K₀ ∧ HasMorseLinkChords K' 0 ∧
        HasSimpleLines (unitConormal K' ∪ unitFibre 0) ∧ (∀ s, ‖K' 0 s‖ < 2) ∧ L₁ ≤ L₂ ∧
        (∀ K, IsKnot r z ε K → ∀ U, U = {0} ∪ point r z ε i ''
            Ioo (k * (Real.pi / (2 * m)) - δ) ((k + 1) * (Real.pi / (2 * m)) + δ) →
          AgreesOver U K K' ∧ AgreesOver U K' K) ∧
        (∀ D : LinkChoices K', D.point = 0 → ∀ (A : Type) [CommRing A],
          D.IsWindowTrivial A L₁ L₂) ∧
        ∀ c : LinkChord K' 0, ¬ c.IsPure → (c.length ∈ Ico L₁ L₂ ↔
          ∃ j : ℤ, (j = k ∨ j = k + 1) ∧ (c.start.1 = point r z ε i (j * (Real.pi / (2 * m))) ∨
            c.finish.1 = point r z ε i (j * (Real.pi / (2 * m))))) := by
  have hm0 : 0 < m := by omega
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
  have hπ := Real.pi_pos
  have hslice (j : ℤ) : Real.sin (2 * m * (j * (Real.pi / (2 * m)))) = 0 := by
    rw [show 2 * m * (j * (Real.pi / (2 * m))) = j * Real.pi by field_simp, Real.sin_int_mul_pi]
  have hρ' (i j : Fin 1) : Equiv.Perm.SameCycle 1 i j := by rw [Subsingleton.elim i j]
  obtain ⟨R, Z, B₁, B₂, hR, hRZ, hsl, hwave, hZ, hnear, hB, hB', hcrit, hroom, hend⟩ :=
    exists_window_strand hm (h.contDiff_r i) (h.contDiff_z i) (h.pos i) hi (h.deriv_z i) k
  have hlen0 : (k : ℝ) * (Real.pi / (2 * m)) ≤ (k + 1) * (Real.pi / (2 * m)) := by
    gcongr
    linarith
  have hlen : ((k + 1 : ℝ) * (Real.pi / (2 * m))) - k * (Real.pi / (2 * m)) ≤ Real.pi / 4 := by
    rw [← sub_mul, add_sub_cancel_left, one_mul]
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    gcongr
    linarith
  -- the strands agree a little beyond the ends of the room
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ > 0, δ ≤ Real.pi / 4 ∧
      ∀ θ ∈ Ioo (k * (Real.pi / (2 * m)) - δ) ((k + 1) * (Real.pi / (2 * m)) + δ),
        R 0 θ = r i θ ∧ Z θ = z i θ := by
    obtain ⟨η, hη, h1⟩ :=
      (Metric.hasBasis_nhdsSet_thickening isCompact_Icc).eventually_iff.1 hnear
    refine ⟨min η (Real.pi / 4), by positivity, min_le_right _ _, fun θ hθ =>
      h1 (Metric.mem_thickening_iff.2 ⟨projIcc _ _ hlen0 θ, Subtype.coe_prop _, ?_⟩)⟩
    rw [Real.dist_eq, abs_lt, coe_projIcc]
    grind
  have hends {j : ℤ} (hj : j = k ∨ j = k + 1) (ε : ℝ) :
      R 0 (j * (Real.pi / (2 * m))) ∈ Ico B₁ B₂ ∧ point r z ε i (j * (Real.pi / (2 * m))) =
        point (fun _ : Fin 1 => R 0) (fun _ => Z) ε 0 (j * (Real.pi / (2 * m))) := by
    have h1 : (j : ℝ) * (Real.pi / (2 * m)) ∈ Ioo (k * (Real.pi / (2 * m)) - δ)
        ((k + 1) * (Real.pi / (2 * m)) + δ) ∧ r i (j * (Real.pi / (2 * m))) ∈ Ioo B₁ B₂ := by
      obtain rfl | rfl := hj
      · exact ⟨⟨by linarith, by linarith⟩, hB⟩
      · push_cast
        exact ⟨⟨by linarith, by linarith⟩, hB'⟩
    obtain ⟨e1, e2⟩ := hδ2 _ h1.1
    rw [e1, point, point, e1, e2]
    exact ⟨Ioo_subset_Ico_self h1.2, rfl⟩
  -- the speed of the new knot
  obtain ⟨φ, hφ, hφ0, hφ1, hφ2⟩ := exists_angle i.pos
    (a := (k * (Real.pi / (2 * m)) - δ) / n) (b := ((k + 1) * (Real.pi / (2 * m)) + δ) / n) (by
      rw [← sub_div, mul_div_cancel₀ _ hn.ne']
      linarith)
  have hφs : Function.Surjective φ := fun y => by
    obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos y (φ 0)
    have h1 := Knot.Link.add_int_mul_two_pi_of_add_two_pi hφ1 0
    rw [zsmul_eq_mul] at hk
    refine mem_range_of_exists_le_of_exists_ge hφ.continuous
      ⟨0 + k * (2 * Real.pi), by linarith [h1 k, hk.1]⟩ ⟨0 + (k + 1 : ℤ) * (2 * Real.pi), ?_⟩
    rw [h1]
    push_cast
    linarith [hk.2]
  have hL : ∀ᶠ ε : ℝ in 𝓝[>] 0, √(1 + 2 * ε * B₂) < 3 / 2 :=
    nhdsWithin_le_nhds ((Continuous.tendsto' (by fun_prop) 0 1 (by simp)).eventually_lt_const
      (by norm_num))
  refine ⟨δ, R 0, Z, hδ, hsl, hwave, hZ, hδ2, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hL, eventually_exists_window hR hRZ hcrit hend hφ hφ0 hφ1,
    hsl.exists_isAxisNaming hm0 hρ' (fun _ => hwave) (fun _ _ => hZ) 1,
    hsl.eventually_slice_axis hm0 (i := 0) hwave, eventually_norm_lt hsl.toIsConfLoop,
    eventually_norm_mem_iff hm0 hsl.toIsConfLoop fun j =>
      hcrit 0 (by simp) _ (hsl.deriv_r 0 _ (hslice j))]
    with ε (hε : 0 < ε) hL ⟨F, hF, hF0, hne, hpure, hmixed, hempty⟩ h1 h2 h3 h4
  obtain ⟨K₀, hK₀⟩ := exists_isKnot hsl.toIsConfLoop hρ' one_pos hε
  have hFK (s : ℝ) : F 0 0 s = K₀ 0 (φ s) := by
    obtain ⟨i, hi⟩ := hK₀
    simp [hF0, hi, Subsingleton.elim i 0]
  obtain ⟨h5, h6, -⟩ := h1 K₀ hK₀
  have h7 := unitConormal_eq_of_comp hφ hφ0 hφs hFK
  have hB12 : √(1 + 2 * ε * B₁) ≤ √(1 + 2 * ε * B₂) := by
    have := hB.1.trans hB.2
    gcongr
  refine ⟨K₀, F 0, √(1 + 2 * ε * B₁), √(1 + 2 * ε * B₂), hK₀, h7,
    conormalCone_eq_of_comp hφ hφ0 hφs hFK,
    (hasMorseLinkChords_iff_of_comp hφ hφ0 hφs hFK).2 h5, h7 ▸ h6, fun s => hF0 s ▸ h3 0 _,
    hB12, ?_, fun D hD A _ => ?_, fun c hc => ?_⟩
  · rintro K hK _ rfl
    exact agreesOver_arc h.toIsConfLoop hρ hsl.toIsConfLoop hφ0 hφ1 hφ2 hδ2 hε hK hF0 (hne 0)
  · exact D.isWindowTrivial_of_family hB12 hF (P := fun _ => 0) contDiff_const (fun t _ => hne t)
      (fun t _ c => ⟨fun hc => hL.trans (hpure t c hc), fun hc =>
        ⟨abs_pos.2 (sub_ne_zero.2 (hmixed t c hc).1), abs_pos.2 (sub_ne_zero.2 (hmixed t c hc).2)⟩⟩)
      hempty hD A
  · -- the chord meets the knot at a slice
    obtain ⟨s, h8, h9, h10⟩ := LinkChord.exists_foot (hne 0) hc
    have h11 : deriv (F 0 0) s = deriv φ s •
        deriv (point (fun _ : Fin 1 => R 0) (fun _ => Z) ε 0) (φ s) := by
      rw [show F 0 0 = point (fun _ : Fin 1 => R 0) (fun _ => Z) ε 0 ∘ φ from funext hF0]
      exact ((hasDerivAt_point hsl.toIsConfLoop ε 0 (φ s)).differentiableAt.hasDerivAt.scomp s
        (hφ.differentiable (by simp) s).hasDerivAt).deriv
    rw [sub_zero, h11, hF0, real_inner_smul_right, mul_eq_zero, or_iff_right (hφ0 s).ne'] at h8
    obtain ⟨j, hj⟩ : ∃ j : ℤ, φ s = j * (Real.pi / (2 * m)) := by
      obtain ⟨j, hj⟩ := Real.sin_eq_zero_iff.1 (h2 _ h8)
      exact ⟨j, by field_simp; linarith⟩
    rw [h9, sub_zero, hF0, hj, h4 j]
    rw [hF0, hj] at h10
    refine ⟨fun h13 => ?_, ?_⟩
    · obtain ⟨j', hj', q, rfl⟩ : ∃ j', (j' = k ∨ j' = k + 1) ∧ ∃ q : ℤ, j = j' + 4 * m * q := by
        obtain ⟨q, hq | hq⟩ := hroom j (Ico_subset_Icc_self h13)
        exacts [⟨k, .inl rfl, q, hq⟩, ⟨k + 1, .inr rfl, q, hq⟩]
      have h14 : ((j' + 4 * m * q : ℤ) : ℝ) * (Real.pi / (2 * m)) =
          j' * (Real.pi / (2 * m)) + q * (2 * Real.pi) := by
        push_cast
        field_simp
        ring
      rw [h14, point_add hsl.toIsConfLoop, Subsingleton.elim ((1 ^ q : Equiv.Perm (Fin 1)) 0) 0,
        ← (hends hj' ε).2] at h10
      exact ⟨j', hj', h10.symm.imp And.left And.right⟩
    · rintro ⟨j', hj', h13⟩
      obtain ⟨h14, h15⟩ := hends hj' ε
      rw [h15] at h13
      have h16 : point (fun _ : Fin 1 => R 0) (fun _ => Z) ε 0 (j' * (Real.pi / (2 * m))) ≠ 0 := by
        obtain ⟨s', hs'⟩ := hφs (j' * (Real.pi / (2 * m)))
        exact hs' ▸ hF0 s' ▸ hne 0 s'
      have h17 : point (fun _ : Fin 1 => R 0) (fun _ => Z) ε 0 (j * (Real.pi / (2 * m))) =
          point (fun _ : Fin 1 => R 0) (fun _ => Z) ε 0 (j' * (Real.pi / (2 * m))) := by
        grind
      rwa [(eq_of_point_eq hsl.toIsConfLoop hε h17).1.1]

end KnotContact.Thin
