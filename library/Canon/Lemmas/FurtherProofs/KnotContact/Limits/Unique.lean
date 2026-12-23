/-
The building of two levels to which discs converge is unique.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.OnePositiveEnd
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Places
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.StarPoints
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.NearMoved
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Buildings are unique

Discs with positive ends that converge to a building of two levels may also be near another
building: seen from some places they converge to a disc with their cylinder at infinity, and zoomed
in at points of the boundary to further discs.  Then these are the discs of the first building, up
to affine maps of the half plane and scalings of the covectors.

## Main results

* `KnotContact.Compactness.StarLimit.exists_symmetry`.
-/

open Set Filter Topology UpperHalfPlane
open scoped MatrixGroups ContDiff

noncomputable section

namespace KnotContact.Compactness

variable {ι : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι}

/-- The weight of a limit of scaled targets. -/
theorem TendstoTarget.eqOn_weight {S : ℕ → Target} {T T' : Target} (h : TendstoTarget S T)
    (hT : ContDiffOn ℝ ∞ T.weight punctured) {c : ℕ → ℝ} {c₀ : ℝ} (hc : Tendsto c atTop (𝓝 c₀))
    (hc₀ : c₀ ≠ 0) (h' : TendstoTarget (fun n => (S n).scale (c n)) T')
    (hT' : ContDiffOn ℝ ∞ T'.weight punctured) :
    EqOn T'.weight (T.scale c₀).weight punctured := by
  intro x hx
  have hx' : scaleFibre c₀ x ∈ punctured := smul_ne_zero hc₀ hx
  have h1 : Tendsto (fun n => (n, scaleFibre (c n) x)) atTop (atTop ×ˢ 𝓝 (scaleFibre c₀ x)) :=
    tendsto_id.prodMk (tendsto_const_nhds.prodMk_nhds (hc.smul_const x.2))
  have h2 := hc.mul ((h.tendsto_weight hT hx').1.comp h1)
  exact tendsto_nhds_unique ((h'.tendsto_weight hT' hx).1.comp
    (tendsto_id.prodMk (tendsto_const_pure.mono_right (pure_le_nhds x)))) h2

/-- Symmetries that tend to an affine map, at points that may tend to the boundary. -/
theorem tendsto_smul_of_eq_zero {g : ℕ → SL(2, ℝ)} {g₀ : SL(2, ℝ)} (hg : Tendsto g atTop (𝓝 g₀))
    (hg₀ : g₀ 1 0 = 0) {z : ℕ → ℍ} {y : ℂ} (hz : Tendsto (fun n => (z n : ℂ)) atTop (𝓝 y)) :
    Tendsto (fun n => ((g n • z n : ℍ) : ℂ)) atTop
      (𝓝 ((g₀ 0 0 * g₀ 0 1 : ℝ) + (g₀ 0 0 ^ 2 : ℝ) * y)) := by
  have h1 : g₀ 0 0 * g₀ 1 1 = 1 := by
    have h2 := g₀.det_coe
    rwa [Matrix.det_fin_two, hg₀, mul_zero, sub_zero] at h2
  have h2 : (g₀ 1 1 : ℂ) ≠ 0 := by exact_mod_cast right_ne_zero_of_mul_eq_one h1
  have h3 (i j : Fin 2) : Tendsto (fun n => (g n i j : ℂ)) atTop (𝓝 (g₀ i j)) := by
    have h4 : Continuous fun x : SL(2, ℝ) => (x i j : ℂ) := by fun_prop
    exact (h4.tendsto g₀).comp hg
  have h4 : (g₀ 0 0 * y + g₀ 0 1) / (g₀ 1 0 * y + g₀ 1 1) =
      (g₀ 0 0 * g₀ 0 1 : ℝ) + (g₀ 0 0 ^ 2 : ℝ) * y := by
    have h5 : (g₀ 0 0 * g₀ 1 1 : ℂ) = 1 := by exact_mod_cast h1
    rw [hg₀, Complex.ofReal_zero, zero_mul, zero_add, div_eq_iff h2]
    push_cast
    linear_combination (-g₀ 0 0 * y - g₀ 0 1) * h5
  rw [← h4]
  refine ((((h3 0 0).mul hz).add (h3 0 1)).div (((h3 1 0).mul hz).add (h3 1 1)) (by
    simpa [hg₀] using right_ne_zero_of_mul_eq_one h1)).congr fun n => ?_
  rw [coe_specialLinearGroup_apply]
  rfl

/-- Discs that agree up to an affine map and a scaling have the same action at infinity. -/
theorem IsEndDisc.action_eq (h : IsSetting 𝒯 L R V) {T T' : Target} (hT : T ∈ 𝒯) {κ κ' : Type*}
    {b : κ → ℝ} {b' : κ' → ℝ} {c c' : ι} {e : κ → ι} {e' : κ' → ι} {u u' : ℂ → Phase} {s : ℝ}
    (hs : 0 < s) (hTT' : EqOn T'.weight (T.scale s⁻¹).weight punctured)
    (hu : IsEndDisc T L R V b c e u) (hu' : IsEndDisc T' L R V b' c' e' u') {g : SL(2, ℝ)}
    (hg : g 1 0 = 0) (heq : ∀ z : ℍ, u' z = scaleFibre s (u ↑(g • z))) :
    V.action c' = V.action c := by
  have h0 : g 0 0 ≠ 0 := fun h0 => by
    have h1 := g.det_coe
    rw [Matrix.det_fin_two, hg, h0, zero_mul, mul_zero, sub_zero] at h1
    exact zero_ne_one h1
  have hz (z : ℍ) := tendsto_nhds_unique tendsto_const_nhds
    (tendsto_smul_of_eq_zero tendsto_const_nhds hg (tendsto_const_nhds (x := (z : ℂ))))
  obtain ⟨-, Z, f, -, -, hv⟩ := hu.comp_affine h hT (sq_pos_of_ne_zero h0) (g 0 0 * g 0 1) hs
  obtain ⟨-, Z', f', -, -, hv'⟩ := id hu'
  refine tendsto_nhds_unique (hv'.top_action.congr' ?_) hv.top_action
  filter_upwards [eventually_gt_atTop 0] with r hr
  refine intervalIntegral.integral_congr_Ioo_of_le Real.pi_pos.le fun t ht => ?_
  have h1 : 0 < ((0 : ℝ) + r * Complex.exp (t * Complex.I)).im := by
    simpa [Complex.exp_ofReal_mul_I_im] using mul_pos hr (Real.sin_pos_of_mem_Ioo ht)
  have h2 (z : ℂ) (hz' : 0 < z.im) : u' z =
      scaleFibre s (u ((g 0 0 * g 0 1 : ℝ) + (g 0 0 ^ 2 : ℝ) * z)) := by
    rw [← hz ⟨z, hz'⟩]
    exact heq ⟨z, hz'⟩
  have h3 : u' =ᶠ[𝓝[upperHalf] ((0 : ℝ) + r * Complex.exp (t * Complex.I))]
      fun z => scaleFibre s (u ((g 0 0 * g 0 1 : ℝ) + (g 0 0 ^ 2 : ℝ) * z)) :=
    mem_nhdsWithin_of_mem_nhds (mem_of_superset
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds h1) h2)
  beta_reduce
  rw [h3.fderivWithin_eq (h2 _ h1), ← h2 _ h1, Target.form, Target.form,
    hTT' (hu'.snd_ne_zero ⟨_, h1⟩)]

/-- A limit of symmetries that are nearly affine is affine. -/
theorem apply_eq_zero_of_tendsto {g l : ℕ → SL(2, ℝ)} {g₀ : SL(2, ℝ)}
    (hg : Tendsto g atTop (𝓝 g₀)) (hl : Tendsto (fun n => (g n)⁻¹ * l n) atTop (𝓝 1))
    (h0 : ∀ n, l n 1 0 = 0) : g₀ 1 0 = 0 := by
  have h1 := hg.mul hl
  simp only [mul_inv_cancel_left, mul_one] at h1
  have h2 : Continuous fun x : SL(2, ℝ) => x 1 0 := by fun_prop
  exact tendsto_nhds_unique ((h2.tendsto g₀).comp h1)
    (tendsto_const_nhds.congr fun n => (h0 n).symm)

theorem TendstoTarget.comp {S : ℕ → Target} {T : Target} (h : TendstoTarget S T) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : TendstoTarget (fun n => S (φ n)) T :=
  ⟨h.1.comp hφ, h.2.comp hφ⟩

theorem TendstoDisc.comp {κ : Type*} {D : ℕ → Set ℂ} {a : ℕ → κ → ℝ} {u : ℕ → ℂ → Phase}
    {b : κ → ℝ} {w : ℂ → Phase} (h : TendstoDisc D a u b w) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) :
    TendstoDisc (fun n => D (φ n)) (fun n => a (φ n)) (fun n => u (φ n)) b w where
  tendsto_point i := (h.tendsto_point i).comp hφ
  near t ht ε hε := hφ.eventually (h.near t ht ε hε)
  near_point := by
    obtain ⟨t, ht, h1⟩ := h.near_point
    exact ⟨t, ht, fun ε hε => hφ.eventually (h1 ε hε)⟩

/-- Subsequences converge to the same building. -/
theorem TendstoStar.comp {κ κ₁ : Type*} {f : κ → κ₁} {A : Set κ₁} {a : ℕ → κ → ℝ}
    {u : ℕ → ℂ → Phase} {b : κ₁ → ℝ} {w : ℂ → Phase} {b' : κ → ℝ} {w' : κ₁ → ℂ → Phase}
    {q t s r : ℕ → κ₁ → ℝ} (h : TendstoStar f A a u b w b' w' q t s r) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) :
    TendstoStar f A (fun n => a (φ n)) (fun n => u (φ n)) b w b' w' (fun n => q (φ n))
      (fun n => t (φ n)) (fun n => s (φ n)) fun n => r (φ n) where
  pos n := h.pos (φ n)
  tendsto_radius i hi := ⟨(h.tendsto_radius i hi).1.comp hφ, (h.tendsto_radius i hi).2.comp hφ⟩
  existsUnique := h.existsUnique
  free j hj n := h.free j hj (φ n)
  top := h.top.comp hφ
  lower i hi := (h.lower i hi).comp hφ

variable {k : ℕ} {T : ℕ → Target} {a : ℕ → Fin k → ℝ} {u : ℕ → ℂ → Phase} {c : ι} {e : Fin k → ι}

/-- **What a place sees of a building**, for a subsequence of a given one. -/
theorem StarLimit.exists_place (s : StarLimit 𝒯 L R V T a u c e) (h : IsSetting 𝒯 L R V)
    (hu : ∀ n, T n ∈ 𝒯 ∧ IsEndDisc (T n) L R V (a n) c e (u n)) (he : ∀ i, 0 < V.action (e i))
    {U : ℕ → HalfMap} (hU : ∀ n (z : ℍ), U n z = u n z) {A : ℕ → SL(2, ℝ)}
    (hA : ∀ n, ∀ z : ℍ, ((A n • z : ℍ) : ℂ) = s.shift n + s.unit n * z) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) {T₀ : Target} (hT₀ : T₀ ∈ 𝒯) {m : ℕ} {b₀ : Fin m → ℝ} {c₀ : ι}
    {e₀ : Fin m → ι} {w₀ : ℂ → Phase} (hw₀ : IsEndDisc T₀ L R V b₀ c₀ e₀ w₀)
    (hc₀ : 0 < V.action c₀) (hne : m = 1 → ∑ i, V.action (e₀ i) < V.action c₀) {W : HalfMap}
    (hW : ∀ z : ℍ, W z = w₀ z) {g : ℕ → SL(2, ℝ)} {p : ℕ → ℝ} (hp : ∀ n, 0 < p n)
    (hT : TendstoTarget (fun n => (T (s.index n)).scale (p n)⁻¹) T₀)
    (hlim : Tendsto (fun n => (U (s.index n)).move (g n) (p n)) atTop (𝓝 W)) :
    ∃ (ψ : ℕ → ℕ) (g₀ : SL(2, ℝ)) (p₀ : ℝ), StrictMono ψ ∧ g₀ 1 0 = 0 ∧ 0 < p₀ ∧
      (Tendsto (fun n => (A (φ (ψ n)))⁻¹ * g (φ (ψ n))) atTop (𝓝 g₀) ∧
          Tendsto (fun n => p (φ (ψ n)) / s.factor (φ (ψ n))) atTop (𝓝 p₀) ∧
          (∀ z : ℍ, W z = scaleFibre p₀ (s.map ↑(g₀ • z))) ∨
        ∃ i ∈ s.broken, EqOn T₀.weight ((s.lowerTarget i).scale p₀⁻¹).weight punctured ∧
          Tendsto (fun n => p (φ (ψ n)) / (s.factor (φ (ψ n)) * s.lowerFactor (φ (ψ n)) i)) atTop
            (𝓝 p₀) ∧
          (∀ z : ℍ, W z = scaleFibre p₀ (s.lower i ↑(g₀ • z))) ∧
          ∀ z : ℍ, Tendsto (fun n => ((((A (φ (ψ n)))⁻¹ * g (φ (ψ n))) • z : ℍ) : ℂ)) atTop
            (𝓝 (s.point i))) := by
  have hφ' := hφ.tendsto_atTop
  have hmem (n : ℕ) := (hu (s.index (φ n))).1
  have hsc (n : ℕ) : ((T (s.index (φ n))).scale (s.factor (φ n))⁻¹).scale
      (p (φ n) / s.factor (φ n))⁻¹ = (T (s.index (φ n))).scale (p (φ n))⁻¹ := by
    have := (s.pos (φ n)).2.ne'
    rw [Target.scale_scale]
    congr 1
    field_simp
  have hmove (n : ℕ) : ((U (s.index (φ n))).move (A (φ n)) (s.factor (φ n))).move
      ((A (φ n))⁻¹ * g (φ n)) (p (φ n) / s.factor (φ n)) =
        (U (s.index (φ n))).move (g (φ n)) (p (φ n)) := by
    rw [HalfMap.move_move, mul_inv_cancel_left, div_mul_cancel₀ _ (s.pos (φ n)).2.ne']
  have hTu (n : ℕ) := And.intro (h.isFamily.scale_mem _ (hmem n) _ (inv_pos.2 (s.pos (φ n)).2))
    ((hu (s.index (φ n))).2.comp_affine h (hmem n) (s.pos (φ n)).1 (s.shift (φ n)) (s.pos (φ n)).2)
  have hU' (n : ℕ) (z : ℍ) : (U (s.index (φ n))).move (A (φ n)) (s.factor (φ n)) z =
      scaleFibre (s.factor (φ n)) (u (s.index (φ n)) (s.shift (φ n) + s.unit (φ n) * z)) := by
    rw [← hA, ← hU]
    rfl
  have hp' (n : ℕ) : 0 < p (φ n) / s.factor (φ n) := div_pos (hp _) (s.pos _).2
  have hT' : TendstoTarget (fun n => ((T (s.index (φ n))).scale (s.factor (φ n))⁻¹).scale
      (p (φ n) / s.factor (φ n))⁻¹) T₀ := by
    simp only [hsc]
    exact ⟨hT.1.comp hφ', hT.2.comp hφ'⟩
  have hlim' : Tendsto (fun n => ((U (s.index (φ n))).move (A (φ n)) (s.factor (φ n))).move
      ((A (φ n))⁻¹ * g (φ n)) (p (φ n) / s.factor (φ n))) atTop (𝓝 W) := by
    simp only [hmove]
    exact hlim.comp hφ'
  obtain ⟨l, hl0, hl⟩ := h.exists_affine (κ₁ := fun _ => Fin k) hTu (fun _ i => he i) ⟨hT₀, hw₀⟩ hc₀
    hU' hW hp' hT' hlim'
  obtain ⟨ψ, g₀, p₀, hψ, hp₀, h1⟩ := h.exists_seen_move hTu ⟨s.mem_target, s.isEndDisc⟩
    ⟨s.tendsto_target.1.comp hφ', s.tendsto_target.2.comp hφ'⟩ s.isEndDisc_lower
    (fun i hi => ⟨(s.tendsto_lowerTarget i hi).1.comp hφ', (s.tendsto_lowerTarget i hi).2.comp hφ'⟩)
    (fun j hj => (s.chord_source j hj).symm) (s.tendstoStar.comp hφ') hU' hT₀ hw₀ hne hW hp' hT'
    hlim'
  have hl' := hl.comp hψ.tendsto_atTop
  have hv (i : Fin s.arity) (hi : i ∈ s.broken) : ∃ v : ℕ → ℍ, (∀ n, (v n).re = s.place (φ n) i ∧
      (v n).im = s.size (φ n) i) ∧ ∀ n, (v n : ℂ) =
        s.place (φ n) i + s.size (φ n) i * Complex.I := by
    have hpos (n : ℕ) : 0 < (s.place (φ n) i + s.size (φ n) i * Complex.I : ℂ).im := by
      simpa using (s.tendstoStar.pos (φ n) i hi).1
    exact ⟨fun n => ⟨_, hpos n⟩,
      fun n => ⟨by simp [UpperHalfPlane.re], by simp [UpperHalfPlane.im]⟩, fun n => rfl⟩
  refine ⟨ψ, g₀, p₀, hψ, ?_, hp₀, h1.imp id fun ⟨i, hi, h2, h3, h4⟩ => ⟨i, hi, ?_, ?_, h3,
    fun z => ?_⟩⟩
  · rcases h1 with ⟨h1, -, -⟩ | ⟨i, hi, -, -, h4⟩
    · exact apply_eq_zero_of_tendsto h1 hl' fun n => hl0 _
    · obtain ⟨v, -, hv⟩ := hv i hi
      refine apply_eq_zero_of_tendsto (h4 v hv) (l := fun n => (toSL2R (v (ψ n)))⁻¹ * l (ψ n)) ?_
        fun n => ?_
      · simpa [mul_assoc, Function.comp_def] using hl'
      · simp [Matrix.mul_apply, Matrix.adjugate_fin_two, hl0]
  · refine TendstoTarget.eqOn_weight (S := fun n => ((T (s.index (φ (ψ n)))).scale
      (s.factor (φ (ψ n)))⁻¹).scale (s.lowerFactor (φ (ψ n)) i)⁻¹) ?_
      (h.isFamily.contDiffOn_weight _ (s.isEndDisc_lower i hi).1) (h2.inv₀ hp₀.ne')
      (inv_ne_zero hp₀.ne') ?_ (h.isFamily.contDiffOn_weight _ hT₀)
    · exact (s.tendsto_lowerTarget i hi).comp (hφ.comp hψ).tendsto_atTop
    · refine (congrArg (TendstoTarget · T₀) (funext fun n => ?_)).mpr
        (hT.comp (hφ.comp hψ).tendsto_atTop)
      have h5 := (s.pos (φ (ψ n))).2.ne'
      have h6 := (s.tendstoStar.pos (φ (ψ n)) i hi).2.1.ne'
      rw [Target.scale_scale, Target.scale_scale]
      congr 1
      simp only [Function.comp_apply]
      field_simp
  · simpa only [div_div] using h2
  · obtain ⟨v, hv', hv⟩ := hv i hi
    have h5 := UpperHalfPlane.continuous_coe.continuousAt.tendsto.comp ((h4 v hv).smul_const z)
    have h6 := (s.tendstoStar.top.tendsto_point i).comp (hφ.comp hψ).tendsto_atTop
    have h7 := (s.tendstoStar.tendsto_size hi).comp (hφ.comp hψ).tendsto_atTop
    have h8 := (h7.ofReal.mul h5).add h6.ofReal
    rw [Complex.ofReal_zero, zero_mul, zero_add] at h8
    refine h8.congr fun n => ?_
    have h9 := coe_toSL2R_smul (v (ψ n))
      ((toSL2R (v (ψ n)))⁻¹ • ((A (φ (ψ n)))⁻¹ * g (φ (ψ n))) • z)
    rw [smul_inv_smul, (hv' _).1, (hv' _).2, ← mul_smul] at h9
    exact h9.symm

/-- The actions at the punctures of a disc are together at most that at infinity. -/
theorem IsEndDisc.sum_action_le (h : IsSetting 𝒯 L R V) {T : Target} (hT : T ∈ 𝒯) {κ : Type*}
    [Fintype κ] {b : κ → ℝ} {e : κ → ι} {w : ℂ → Phase} (hw : IsEndDisc T L R V b c e w) :
    ∑ i, V.action (e i) ≤ V.action c := by
  obtain ⟨hb, Z, e', hZ, he, hw⟩ := hw
  rw [sum_eq_sum_of_range_eq hb hZ he]
  exact hw.sum_action_le h hT

/-- A cylinder of the upper disc has positive action if those of the discs beneath it have. -/
theorem StarLimit.action_chord_pos (s : StarLimit 𝒯 L R V T a u c e) (h : IsSetting 𝒯 L R V)
    {i : Fin s.arity} (he : ∀ j, s.source j = i → 0 < V.action (e j)) :
    0 < V.action (s.chord i) := by
  by_cases hi : i ∈ s.broken
  · classical
    have h1 := s.isEndDisc_lower i hi
    exact lt_of_le_of_ne ((Finset.sum_nonneg fun j _ => (he _ j.2).le).trans
      (h1.2.sum_action_le h h1.1)) (h.action_ne_zero _).symm
  · obtain ⟨j, rfl, -⟩ := s.tendstoStar.existsUnique i hi
    rw [s.chord_source j hi]
    exact he j rfl

/-- The cylinders of the upper disc have positive action if those of the discs have. -/
theorem StarLimit.action_pos (s : StarLimit 𝒯 L R V T a u c e) (h : IsSetting 𝒯 L R V)
    (he : ∀ i, 0 < V.action (e i)) (i : Fin s.arity) : 0 < V.action (s.chord i) :=
  s.action_chord_pos h fun j _ => he j

/-- **Buildings are unique.**  Let discs with positive ends converge to a building of two levels.
If they converge, seen from some places, to a disc `D` with their cylinder at infinity, and zoomed
in at points `y j` to discs `E j`, none of them a cylinder, then `D` is the upper disc of the
building, and the `E j` are lower discs at the corresponding punctures, up to symmetries, seen at
scalings of the same order. -/
theorem StarLimit.exists_symmetry (h : IsSetting 𝒯 L R V) (s : StarLimit 𝒯 L R V T a u c e)
    (hu : ∀ n, T n ∈ 𝒯 ∧ IsEndDisc (T n) L R V (a n) c e (u n)) (hc : 0 < V.action c)
    (he : ∀ i, 0 < V.action (e i)) {U : ℕ → HalfMap} (hU : ∀ n (z : ℍ), U n z = u n z)
    {T₀ : Target} (hT₀ : T₀ ∈ 𝒯) {m : ℕ} {b₀ : Fin m → ℝ} {e₀ : Fin m → ι} {w₀ : ℂ → Phase}
    (hw₀ : IsEndDisc T₀ L R V b₀ c e₀ w₀) (hne : m = 1 → ∑ i, V.action (e₀ i) < V.action c)
    {D : HalfMap} (hD : ∀ z : ℍ, D z = w₀ z) {g : ℕ → SL(2, ℝ)} {p : ℕ → ℝ} (hp : ∀ n, 0 < p n)
    (hTp : TendstoTarget (fun n => (T (s.index n)).scale (p n)⁻¹) T₀)
    (hlim : Tendsto (fun n => (U (s.index n)).move (g n) (p n)) atTop (𝓝 D)) {α : Type*}
    {T₁ : α → Target} (hT₁ : ∀ j, T₁ j ∈ 𝒯) {m₁ : α → ℕ} {b₁ : ∀ j, Fin (m₁ j) → ℝ} {c₁ : α → ι}
    {e₁ : ∀ j, Fin (m₁ j) → ι} {w₁ : α → ℂ → Phase}
    (hw₁ : ∀ j, 0 < V.action (c₁ j) ∧ IsEndDisc (T₁ j) L R V (b₁ j) (c₁ j) (e₁ j) (w₁ j))
    (hne₁ : ∀ j, m₁ j = 1 → ∑ i, V.action (e₁ j i) < V.action (c₁ j)) {E : α → HalfMap}
    (hE : ∀ j (z : ℍ), E j z = w₁ j z) {h' : ℕ → α → SL(2, ℝ)} {p' : ℕ → α → ℝ}
    (hp' : ∀ n j, 0 < p' n j)
    (hTp' : ∀ j, TendstoTarget (fun n => (T (s.index n)).scale (p' n j)⁻¹) (T₁ j))
    (hlim' : ∀ j, Tendsto (fun n => (U (s.index n)).move (g n * h' n j) (p' n j)) atTop (𝓝 (E j)))
    {y : α → ℝ} (hy : ∀ j, Tendsto (fun n => ((h' n j • I : ℍ) : ℂ)) atTop (𝓝 (y j : ℂ))) :
    ∃ (g₀ : SL(2, ℝ)) (r₀ : ℝ), g₀ 1 0 = 0 ∧ 0 < r₀ ∧
      (∀ z : ℍ, D z = scaleFibre r₀ (s.map ↑(g₀ • z))) ∧
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => p (φ n) / s.factor (φ n)) atTop (𝓝 r₀)) ∧
      ∀ j, ∃ i ∈ s.broken, s.point i = g₀ 0 0 ^ 2 * y j + g₀ 0 0 * g₀ 0 1 ∧
        ∃ (g₁ : SL(2, ℝ)) (r₁ : ℝ), g₁ 1 0 = 0 ∧ 0 < r₁ ∧
          (∀ z : ℍ, E j z = scaleFibre r₁ (s.lower i ↑(g₁ • z))) ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
            Tendsto (fun n => p' (φ n) j / (s.factor (φ n) * s.lowerFactor (φ n) i)) atTop
              (𝓝 r₁) := by
  choose A hA using fun n => exists_smul_eq_add_mul (s.shift n) (s.pos n).1
  obtain ⟨φ, g₀, r₀, hφ, hg₀, hr₀, h1⟩ :=
    s.exists_place h hu he hU (fun n => (hA n).2) strictMono_id hT₀ hw₀ hc hne hD hp hTp hlim
  obtain ⟨h2, h3, h4⟩ := h1.resolve_right fun ⟨i, hi, hT, _, hi', _⟩ => by
    -- else the upper disc would be a cylinder
    have h2 := IsEndDisc.action_eq h (s.isEndDisc_lower i hi).1 hr₀ hT (s.isEndDisc_lower i hi).2
      hw₀ hg₀ fun z => (hD z).symm.trans (hi' z)
    have h3 := s.isEndDisc.sum_action_le h s.mem_target
    have h4 (i' : Fin s.arity) : i' = i := by
      by_contra h5
      have h6 := Finset.add_le_sum (s := Finset.univ) (f := fun j => V.action (s.chord j))
        (fun j _ => (s.action_pos h he j).le) (Finset.mem_univ i) (Finset.mem_univ i') (Ne.symm h5)
      linarith [s.action_pos h he i']
    have h5 := s.action_lt ((Fintype.card_fin _).symm.trans (Fintype.card_eq_one_iff.2 ⟨i, h4⟩))
    rw [Fintype.sum_eq_single i fun j hj => absurd (h4 j) hj, h2] at h5
    exact h5.false
  refine ⟨g₀, r₀, hg₀, hr₀, h4, ⟨φ, hφ, h3⟩, fun j => ?_⟩
  obtain ⟨ψ, g₁, r₁, hψ, hg₁, hr₁, h5⟩ := s.exists_place h hu he hU (fun n => (hA n).2) hφ (hT₁ j)
    (hw₁ j).2 (hw₁ j).1 (hne₁ j) (hE j) (fun n => hp' n j) (hTp' j) (hlim' j)
  have h6 := h2.comp hψ.tendsto_atTop
  have h7 := (hy j).comp (hφ.comp hψ).tendsto_atTop
  rcases h5 with ⟨h5, -, -⟩ | ⟨i, hi, -, h10, h8, h9⟩
  · -- the places would stay in the open half plane
    have h8 := UpperHalfPlane.continuous_coe.continuousAt.tendsto.comp
      ((h6.inv.mul h5).smul_const I)
    have h9 := tendsto_nhds_unique h7 (h8.congr fun n => by simp)
    exact absurd (congrArg Complex.im h9) (by simpa using ((g₀⁻¹ * g₁) • I).im_pos.ne)
  refine ⟨i, hi, Complex.ofReal_injective (tendsto_nhds_unique (h9 I) ?_), g₁, r₁, hg₁, hr₁, h8, _,
    hφ.comp hψ, h10⟩
  refine ((tendsto_smul_of_eq_zero h6 hg₀ h7).congr fun n => ?_).trans_eq ?_
  · rw [← mul_smul]
    exact congrArg (fun x : SL(2, ℝ) => ((x • I : ℍ) : ℂ)) (mul_assoc _ _ _)
  · push_cast
    rw [add_comm]

end KnotContact.Compactness

end
