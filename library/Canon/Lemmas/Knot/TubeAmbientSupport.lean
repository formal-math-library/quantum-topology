/-
Two tubes of a link are carried onto one another by a diffeomorphism that moves only the tubes.
-/
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.TubeAmbient
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Knot.TubeScale
import Canon.Lemmas.Knot.TubeSqueeze

/-!
# Uniqueness of tubes, with support

The diffeomorphism that carries the meridians of one tube of a link to those of another moves only
points of the two tubes.  A tube can be thinned near its exterior, so two tubes with one exterior
differ by a diffeomorphism that moves only points close to the common solid tori.

## Main results

* `Knot.Tube.exists_homotopic_id_of_eqOn_exterior`: maps that move only a tube.
* `Knot.Tube.exists_diffeomorph_meridians`: the diffeomorphism.
* `Knot.Tube.exists_thin`: tubes close to their solid tori.
-/

open Set Metric
open scoped ContDiff Manifold Topology

noncomputable section

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Link (𝓡 3) M n}

/-- A continuous map of the manifold that keeps the complement of a link and fixes the exterior of a
tube is homotopic to the identity on the complement. -/
theorem exists_homotopic_id_of_eqOn_exterior [T2Space M] (T : Tube L) {Ξ : M → M}
    (hΞ : Continuous Ξ) (hL : ∀ x ∈ L.complement, Ξ x ∈ L.complement)
    (hT : ∀ x ∈ T.exterior, Ξ x = x) :
    ∃ f : C(L.complement, L.complement), (∀ x, (f x : M) = Ξ x) ∧ f.Homotopic (.id _) := by
  let f : C(L.complement, L.complement) :=
    ⟨fun x => ⟨Ξ x, hL x x.2⟩, (hΞ.comp continuous_subtype_val).subtype_mk _⟩
  have h : (T.exteriorInclusion.comp T.exteriorRetraction).Homotopic (.id _) :=
    T.exteriorHomotopyEquiv.right_inv
  have h1 : f.comp (T.exteriorInclusion.comp T.exteriorRetraction) =
      T.exteriorInclusion.comp T.exteriorRetraction :=
    ContinuousMap.ext fun x => Subtype.ext (hT _ (T.exteriorRetraction x).2)
  have h2 := (ContinuousMap.Homotopic.refl f).comp h
  rw [h1] at h2
  exact ⟨f, fun _ => rfl, h2.symm.trans h⟩

/-- Isotopies of the solid tori of a tube extend to the manifold, by a diffeomorphism that is
homotopic to the identity on the complement of the link. -/
private theorem exists_diffeomorph_of_isCoreFamily_homotopic [T2Space M] [IsManifold (𝓡 3) ∞ M]
    (T : Tube L) {Γ : Fin n → ℝ → ℝ × ℂ → ℝ × ℂ} (hΓ : ∀ i, IsCoreFamily (Γ i)) :
    ∃ Ξ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M, (∀ o : Manifold.Orientation (𝓡 3) M, o.Preserves o Ξ) ∧
      (∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → Ξ (T i (Γ i 0 p)) = T i (Γ i 1 p)) ∧
      (∀ x, (∀ i p, T i p ≠ x) → Ξ x = x) ∧
      (∃ f : C(L.complement, L.complement), (∀ x, (f x : M) = Ξ x) ∧ f.Homotopic (.id _)) ∧
      ∃ f : C(L.complement, L.complement), (∀ x, (f x : M) = Ξ.symm x) ∧ f.Homotopic (.id _) := by
  obtain ⟨Φ, R, hsm, hΦ0, hΦ1, hΦR⟩ := T.exists_diffeomorph_family_of_isCoreFamily hΓ
  have hL (i t) : Φ 1 (L i t) = L i t := by
    have h1 := hΦ1 i (t, 0) (by simp)
    rwa [(hΓ i).core, (hΓ i).core, T.core] at h1
  have hc : 0 < 1 + ∑ i, |R i| := by positivity
  have hS : ∀ x ∈ (T.scale _ hc.ne').exterior, Φ 1 x = x := fun x hx => hΦR 1 x fun h => by
    obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 h
    have h1 : ‖w‖ < 1 + ∑ i, |R i| := (mem_closedBall_zero_iff.1 hw).trans_lt <| by
      have := Finset.single_le_sum (fun i _ => abs_nonneg (R i)) (Finset.mem_univ i)
      linarith [le_abs_self (R i)]
    refine hx (mem_iUnion.2 ⟨i, (t, w / (1 + ∑ i, |R i| : ℝ)), ⟨trivial, ?_⟩, ?_⟩)
    · rwa [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le, div_lt_one hc]
    · rw [scale_apply, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hc.ne')]
  refine ⟨Φ 1, fun o => o.preserves_of_diffeomorph_family Φ hsm hΦ0 1, hΦ1, fun x hx => hΦR 1 x ?_,
    (T.scale _ hc.ne').exists_homotopic_id_of_eqOn_exterior (Φ 1).continuous (fun x hx => ?_) hS,
    (T.scale _ hc.ne').exists_homotopic_id_of_eqOn_exterior (Φ 1).symm.continuous (fun x hx => ?_)
      fun x hx => ?_⟩
  · simp only [mem_iUnion, mem_image, not_exists, not_and]
    exact fun i p _ => hx i p
  · refine (L.mem_complement _).2 fun i t h => (L.mem_complement _).1 hx i t ?_
    exact (Φ 1).injective ((hL i t).trans h)
  · refine (L.mem_complement _).2 fun i t h => (L.mem_complement _).1 hx i t ?_
    rw [← hL, h, (Φ 1).apply_symm_apply]
  · exact (Φ 1).injective (((Φ 1).apply_symm_apply x).trans (hS x hx).symm)

/-- **Uniqueness of tubes, with support.**  A diffeomorphism of the manifold carries the points of
the tube `A` with given circle coordinates and radii, up to radius one, to those of the tube `B`,
and fixes every point outside both tubes.  It is homotopic to the identity on the complement of the
link. -/
theorem exists_diffeomorph_meridians [T2Space M] [IsManifold (𝓡 3) ∞ M] (A B : Tube L) :
    ∃ Ξ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M, (∀ o : Manifold.Orientation (𝓡 3) M, o.Preserves o Ξ) ∧
      (∀ i (U s : Set ℝ), s ⊆ Iic 1 →
        Ξ '' (A i '' (U ×ˢ (norm ⁻¹' s))) = B i '' (U ×ˢ (norm ⁻¹' s))) ∧
      (∀ x, (∀ i p, A i p ≠ x) → (∀ i p, B i p ≠ x) → Ξ x = x) ∧
      ∃ f : C(L.complement, L.complement), (∀ x, (f x : M) = Ξ x) ∧ f.Homotopic (.id _) := by
  choose S G k ε Γ₃ Γ₄ hS hG hAG _ hΓ₃ hΓ₄ h3G h43 h4 using A.exists_isCoreFamily_change B
  obtain ⟨Ξ₄, ho₄, hΞ₄, hs₄, -, f₄, hf₄, hh₄⟩ := A.exists_diffeomorph_of_isCoreFamily_homotopic hΓ₄
  obtain ⟨Ξ₃, ho₃, hΞ₃, hs₃, ⟨f₃, hf₃, hh₃⟩, -⟩ :=
    A.exists_diffeomorph_of_isCoreFamily_homotopic hΓ₃
  obtain ⟨Ξ₁, ho₁, hΞ₁, hs₁, -, f₁, hf₁, hh₁⟩ :=
    B.exists_diffeomorph_of_isCoreFamily_homotopic fun i => isCoreFamily_radialShrink (hS i)
  let e (i : Fin n) (t : ℝ) : ℂ := Complex.exp (k i * t * Complex.I)
  have he (i t) : ‖e i t‖ = 1 := by
    simp [e, Complex.norm_exp]
  let u (i : Fin n) (t : ℝ) (w : ℂ) : ℂ := e i t * (if ε i then w else (starRingEnd ℂ) w)
  have hn (i t w) : ‖u i t w‖ = ‖w‖ := by
    simp only [u, norm_mul, he, one_mul]
    split_ifs <;> simp
  have hu (i t) (v : ℂ) : ∃ w, u i t w = v := by
    have h0 : e i t ≠ 0 := Complex.exp_ne_zero _
    refine ⟨if ε i then v / e i t else (starRingEnd ℂ) (v / e i t), ?_⟩
    by_cases hε : ε i <;> simp [u, hε, mul_div_cancel₀ v h0]
  have hmove (i t) (w : ℂ) (hw : ‖w‖ ≤ 1) :
      Ξ₄.symm.trans (Ξ₃.trans Ξ₁.symm) (A i (t, u i t w)) = B i (t, w) := by
    show Ξ₁.symm (Ξ₃ (Ξ₄.symm _)) = _
    have e4 := hΞ₄ i (t, w) hw
    rw [h4, h43] at e4
    have e1 := hΞ₁ i (t, w) hw
    simp only [Real.smoothTransition.zero, mul_zero, radialShrink_zero_left,
      Real.smoothTransition.one, mul_one] at e1
    rw [← e4, Ξ₄.symm_apply_apply, hΞ₃ i (t, w) hw, h3G, hAG, ← e1, Ξ₁.symm_apply_apply]
  refine ⟨Ξ₄.symm.trans (Ξ₃.trans Ξ₁.symm), fun o => (ho₄ o).diffeomorph_symm.diffeomorph_trans
    ((ho₃ o).diffeomorph_trans (ho₁ o).diffeomorph_symm), fun i U s hs => ?_, fun x hA hB => ?_,
    f₁.comp (f₃.comp f₄), fun x => ?_, hh₁.comp (hh₃.comp hh₄)⟩
  · refine subset_antisymm ?_ ?_
    · rintro _ ⟨_, ⟨⟨t, v⟩, ⟨ht, hv⟩, rfl⟩, rfl⟩
      obtain ⟨w, rfl⟩ := hu i t v
      rw [mem_preimage, hn] at hv
      exact ⟨(t, w), ⟨ht, hv⟩, (hmove i t w (hs hv)).symm⟩
    · rintro _ ⟨⟨t, w⟩, ⟨ht, hw⟩, rfl⟩
      exact ⟨_, ⟨(t, u i t w), ⟨ht, by rwa [mem_preimage, hn]⟩, rfl⟩, hmove i t w (hs hw)⟩
  · have e4 : Ξ₄.symm x = x := Ξ₄.injective ((Ξ₄.apply_symm_apply x).trans (hs₄ x hA).symm)
    have e1 : Ξ₁.symm x = x := Ξ₁.injective ((Ξ₁.apply_symm_apply x).trans (hs₁ x hB).symm)
    show Ξ₁.symm (Ξ₃ (Ξ₄.symm x)) = x
    rw [e4, hs₃ x hA, e1]
  · exact (hf₁ _).trans (congrArg Ξ₁.symm ((hf₃ _).trans (congrArg Ξ₃ (hf₄ x))))

/-- A neighbourhood of the solid tori of a tube contains those of a radius above one. -/
theorem exists_one_lt_forall_mem_of_closedTube_subset (T : Tube L) {U : Set M} (hU : IsOpen U)
    (hTU : T.closedTube ⊆ U) : ∃ r : ℝ, 1 < r ∧ ∀ i t (w : ℂ), ‖w‖ ≤ r → T i (t, w) ∈ U := by
  have h (i : Fin n) : ∀ᶠ r : ℝ in 𝓝 1, ∀ p ∈ Icc 0 (2 * Real.pi) ×ˢ closedBall (0 : ℂ) 1,
      T i (p.1, (r : ℂ) * p.2) ∈ U := by
    have hc : Continuous fun q : ℝ × ℝ × ℂ => T i (q.2.1, (q.1 : ℂ) * q.2.2) :=
      (T.continuous i).comp (by fun_prop)
    refine IsCompact.eventually_forall_of_forall_eventually
      (isCompact_Icc.prod (isCompact_closedBall _ _)) fun p hp => hc.continuousAt.eventually_mem
        (hU.mem_nhds (hTU (mem_iUnion.2 ⟨i, p, ⟨trivial, hp.2⟩, ?_⟩)))
    simp
  obtain ⟨r, hr, hr1 : 1 < r⟩ := Filter.Eventually.exists (f := 𝓝[>] (1 : ℝ))
    (.and (nhdsWithin_le_nhds (Filter.eventually_all.2 h)) self_mem_nhdsWithin)
  refine ⟨r, hr1, fun i t w hw => ?_⟩
  obtain ⟨t₀, ht₀, k, rfl⟩ := exists_mem_Icc_add_int_mul t
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have h1 : ‖w / r‖ ≤ 1 := by
    rwa [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith), div_le_one (by linarith)]
  rw [show T i (t₀ + k * (2 * Real.pi), w) = T i (t₀, (r : ℂ) * (w / r)) from
    T.apply_eq_iff.2 ⟨rfl, (mul_div_cancel₀ _ hr0).symm, k, by ring⟩]
  exact hr i (t₀, w / r) ⟨ht₀, mem_closedBall_zero_iff.2 h1⟩

/-- **Thin tubes.**  In a neighbourhood of the solid tori of a tube there is a tube with the same
exterior and the same meridians on its boundary. -/
theorem exists_thin (T : Tube L) {U : Set M} (hU : IsOpen U) (hTU : T.closedTube ⊆ U) :
    ∃ S : Tube L, S.exterior = T.exterior ∧
      (∀ i (t : ℝ), S i '' ({t} ×ˢ sphere (0 : ℂ) 1) = T i '' ({t} ×ˢ sphere (0 : ℂ) 1)) ∧
      ∀ i p, S i p ∈ U := by
  obtain ⟨r, hr, hrU⟩ := T.exists_one_lt_forall_mem_of_closedTube_subset hU hTU
  have hr2 : 0 < r ^ 2 - 1 := by nlinarith
  set s : ℝ := (r ^ 2 - 1)⁻¹ with hs
  have hs0 : 0 < s := inv_pos.2 hr2
  have hsr : s * r ^ 2 = 1 + s := by linarith [inv_mul_cancel₀ hr2.ne', mul_sub s (r ^ 2) 1]
  have hc : 0 < √(1 + s) := Real.sqrt_pos.2 (by linarith)
  have hc2 : √(1 + s) ^ 2 = 1 + s := Real.sq_sqrt (by linarith)
  let φ : ℂ → ℂ := fun w => (√(1 + s) : ℂ) * radialShrink s w
  have hpos (w : ℂ) : 0 < 1 + s * ‖w‖ ^ 2 := by positivity
  have hφ (w : ℂ) : ‖φ w‖ ^ 2 * (1 + s * ‖w‖ ^ 2) = (1 + s) * ‖w‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hc.le, hc2,
      Complex.sq_norm, normSq_radialShrink hs0.le, ← Complex.sq_norm, mul_assoc,
      div_mul_cancel₀ _ (hpos w).ne']
  have hball (w : ℂ) : φ w ∈ ball (0 : ℂ) 1 ↔ w ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _),
      ← sq_lt_one_iff₀ (norm_nonneg w), ← mul_lt_mul_iff_left₀ (hpos w), hφ]
    constructor <;> intro h <;> linarith
  have hsphere (w : ℂ) : φ w ∈ sphere (0 : ℂ) 1 ↔ w ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm,
      ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      ← pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero, ← mul_left_inj' (hpos w).ne', hφ]
    constructor <;> intro h <;> linarith
  have hsurj {v : ℂ} (hv : ‖v‖ ≤ 1) : ∃ w, φ w = v := by
    have hv2 : ‖v‖ ^ 2 ≤ 1 := (sq_le_one_iff₀ (norm_nonneg v)).2 hv
    set ρ : ℝ := 1 + s - s * ‖v‖ ^ 2 with hρ'
    have hρ : 0 < ρ := by nlinarith
    have hρ0 := Real.sqrt_pos.2 hρ
    refine ⟨(√ρ)⁻¹ • v, ?_⟩
    have h1 : 1 + s * Complex.normSq ((√ρ)⁻¹ • v) = (1 + s) / ρ := by
      rw [← Complex.sq_norm, norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg hρ0.le, inv_pow,
        Real.sq_sqrt hρ.le]
      field_simp
      ring
    have h2 : √(1 + s) * ((√(1 + s) / √ρ)⁻¹ * (√ρ)⁻¹) = 1 := by field_simp
    show (√(1 + s) : ℂ) * radialShrink s _ = v
    rw [radialShrink, h1, Real.sqrt_div (by linarith), smul_smul, Complex.real_smul, ← mul_assoc,
      ← Complex.ofReal_mul, h2, Complex.ofReal_one, one_mul]
  let S : Tube L := (T.scale (√(1 + s)) hc.ne').squeeze (fun _ => s) fun _ => hs0.le
  have himage (i : Fin n) (A : Set ℝ) {B : Set ℂ} (hB : ∀ v ∈ B, ‖v‖ ≤ 1)
      (hφB : ∀ w, φ w ∈ B ↔ w ∈ B) : S i '' (A ×ˢ B) = T i '' (A ×ˢ B) := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨⟨t, w⟩, ⟨ht, hw⟩, rfl⟩
      exact ⟨(t, φ w), ⟨ht, (hφB w).2 hw⟩, rfl⟩
    · rintro _ ⟨⟨t, v⟩, ⟨ht, hv⟩, rfl⟩
      obtain ⟨w, rfl⟩ := hsurj (hB v hv)
      exact ⟨(t, w), ⟨ht, (hφB w).1 hv⟩, rfl⟩
  refine ⟨S, congrArg compl (iUnion_congr fun i => himage i _ (fun v hv => ?_) hball),
    fun i t => himage i _ (fun v hv => (mem_sphere_zero_iff_norm.1 hv).le) hsphere,
    fun i p => hrU i p.1 (φ p.2) (lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_).le⟩
  · exact (mem_ball_zero_iff.1 hv).le
  · rw [← mul_lt_mul_iff_left₀ (hpos p.2), hφ, ← hsr]
    nlinarith [sq_nonneg r]

end Knot.Tube
