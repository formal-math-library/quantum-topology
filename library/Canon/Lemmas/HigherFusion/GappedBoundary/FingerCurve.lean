import Canon.Lemmas.HigherFusion.GappedBoundary.FingerBump

/-!
# Pushing the product of a closed curve with a half-interval

Let `M ⊂ ℝ^r × ℝ^2` be a framed surface over one interval in the direction `1` and strictly
between two cuts in the direction `0`.  At any point a translation in the direction `0` by a
small function makes the box directions coordinates, and the pushed products with `t₁` as the new
direction are cells as soon as their free boundary avoids or crosses the cuts in that direction.

## Main results

* `HigherFusion.Push.exists_shift_curve`: the translation.
* `HigherFusion.Push.isCell_curve`: the cells.
* `HigherFusion.Push.exists_mem_verticalSpace_height_ne_zero`: the bump off its crest.
-/

open Bundle Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion.Push

open HigherBord

variable {r : ℕ} {K : Fin 2 → ℕ}

/-- A triple with the middle entry inserted. -/
theorem insertNth_one_eq (a : ℝ) (f : Fin 2 → ℝ) :
    (1 : Fin 3).insertNth a f = ![f 0, a, f 1] := by
  funext i
  fin_cases i <;> rfl

variable (σ : StrSimplex (EuclideanSpace ℝ (Fin 2))
  (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) r 2 2 K 0)

/-- Over one interval in the direction `1` every number is the component in that direction of a
tangent vector. -/
theorem exists_mem_verticalSpace_snd (hK : K 1 = 0) {y : (Fin r → ℝ) × (Fin 2 → ℝ)}
    (hy : atVertex y ∈ σ.M) (t : ℝ) :
    ∃ v ∈ verticalSpace σ.M (atVertex y), v.2 1 = t := by
  have hbox := σ.subset_box _ hy
  obtain ⟨-, d, F, -, hF, -, hT⟩ := σ.cut_submersive 1 0 _ hy (hbox 1).1.le
    ((Fin.ext (by simp [hK]) : Fin.last (K 1) = 0) ▸ (hbox 1).2.le)
  obtain ⟨e, he, hpe⟩ := hT (fun _ => t, 0) ⟨trivial, Submodule.zero_mem _⟩
  refine ⟨(e.1, e.2.1), ?_, congrFun (congrArg Prod.fst hpe) ⟨1, le_rfl⟩⟩
  show (e.1, e.2.1, (0 : Fin 1 → ℝ)) ∈ tangentSpace _ _
  rw [tangentSpace_eq_ker hF (Set.mem_image_of_mem _ hy),
    show (0 : Fin 1 → ℝ) = e.2.2 from (congrArg Prod.snd hpe).symm]
  exact LinearMap.mem_ker.2 he

/-- The translation: near a given point the box directions after it are coordinates, and it keeps
the surface strictly between the cuts of the direction `0`. -/
theorem exists_shift_curve (hK : K 1 = 0) {B A : ℝ}
    (hB : (σ.I 0).b 0 (ExtSimplex.vertex 0) = B)
    (hA : (σ.I 0).a (Fin.last _) (ExtSimplex.vertex 0) = A)
    (hclosed : ∀ y, atVertex y ∈ σ.M → B < y.2 0 ∧ y.2 0 < A)
    {y₀ : (Fin r → ℝ) × (Fin 2 → ℝ)} (hy : atVertex y₀ ∈ σ.M) :
    ∃ P : Push 2 r, (∀ y, P.shift y 1 = 0) ∧
      (∀ y, atVertex y ∈ σ.M → ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        B < y.2 0 + τ * P.shift y 0 ∧ y.2 0 + τ * P.shift y 0 < A) ∧
      ∀ v ∈ verticalSpace σ.M (atVertex y₀), v.2 + fderiv ℝ P.shift y₀ v = 0 → v = 0 := by
  obtain ⟨hbox₀, hbox₁⟩ := (σ.subset_box _ hy) 1
  set α := (σ.I 1).a 0 (ExtSimplex.vertex 0)
  set β := (σ.I 1).b (Fin.last _) (ExtSimplex.vertex 0)
  set z := y₀.2 1
  change α < z at hbox₀
  change z < β at hbox₁
  obtain ⟨ρ, hρ, hρα, hρβ⟩ : ∃ ρ, 0 < ρ ∧ α < z - ρ ∧ z + ρ < β :=
    ⟨min (z - α) (β - z) / 2, by have := lt_min (sub_pos.2 hbox₀) (sub_pos.2 hbox₁); linarith,
      by linarith [min_le_left (z - α) (β - z)], by linarith [min_le_right (z - α) (β - z)]⟩
  let slab : Set (Fin 2 → ℝ) := Set.univ.pi ![Set.Icc B A, Set.Icc (z - ρ) (z + ρ)]
  have hslab : IsCompact slab :=
    isCompact_univ_pi fun i => by fin_cases i <;> exact isCompact_Icc
  have hsub : slab ×ˢ ({ExtSimplex.vertex 0} : Set (ExtSimplex 0)) ⊆ boxFamily σ.I := by
    rintro ⟨t, s⟩ ⟨ht, rfl⟩ i
    fin_cases i
    · exact ⟨((σ.I 0).lt 0 _).trans_le (hB.trans_le (ht 0 trivial).1),
        ((ht 0 trivial).2.trans_eq hA.symm).trans_lt ((σ.I 0).lt _ _)⟩
    · exact ⟨hρα.trans_le (ht 1 trivial).1, (ht 1 trivial).2.trans_lt hρβ⟩
  have hcpt := σ.proper _ hsub (hslab.prod isCompact_singleton)
  have hne : (σ.M ∩ Prod.snd ⁻¹' (slab ×ˢ {ExtSimplex.vertex 0})).Nonempty := by
    refine ⟨_, hy, fun i _ => ?_, rfl⟩
    obtain ⟨h, h'⟩ := hclosed y₀ hy
    fin_cases i
    · exact ⟨h.le, h'.le⟩
    · exact ⟨show z - ρ ≤ z by linarith, show z ≤ z + ρ by linarith⟩
  obtain ⟨x₁, hx₁, hmin⟩ := hcpt.exists_isMinOn hne
    (f := fun x : Total r 2 0 => min (x.2.1 0 - B) (A - x.2.1 0)) (by fun_prop)
  set μ₀ := min (x₁.2.1 0 - B) (A - x₁.2.1 0)
  have hμ₀ : 0 < μ₀ := by
    obtain ⟨h, h'⟩ := hclosed (x₁.1, x₁.2.1) ((atVertex_fst x₁).symm ▸ hx₁.1)
    exact lt_min (sub_pos.2 h) (sub_pos.2 h')
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 σ.isBounded
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC _ ⟨_, hy, rfl⟩)
  -- the small linear function
  obtain ⟨L, hLn, hL⟩ : ∃ L : (Fin r → ℝ) →L[ℝ] ℝ, (∀ x, |L x| ≤ μ₀ / (2 * (C + 1)) * ‖x‖) ∧
      ∀ v ∈ verticalSpace σ.M (atVertex y₀), v.2 1 = 0 → v.2 0 + L v.1 = 0 → v = 0 := by
    have hc : 0 < μ₀ / (2 * (C + 1)) := by positivity
    let V := verticalSpace σ.M (atVertex y₀)
    let f : V →ₗ[ℝ] ℝ :=
      (LinearMap.proj 1).comp ((LinearMap.snd ℝ _ _).comp V.subtype)
    have hf : Function.Surjective f := fun t => by
      obtain ⟨v, hv, hv'⟩ := exists_mem_verticalSpace_snd σ hK hy t
      exact ⟨⟨v, hv⟩, hv'⟩
    have hker : Module.finrank ℝ (LinearMap.ker f) = 1 := by
      have := LinearMap.finrank_range_add_finrank_ker f
      rw [LinearMap.range_eq_top.2 hf, finrank_top, Module.finrank_self,
        σ.finrank_verticalSpace hy] at this
      omega
    have hW : Module.finrank ℝ ((LinearMap.ker f).map V.subtype) = 1 :=
      (Submodule.finrank_map_subtype_eq V _).trans hker
    obtain ⟨⟨v₁, hv₁⟩, hne₁, hspan⟩ := finrank_eq_one_iff'.1 hW
    obtain ⟨⟨v₁', hv₁V⟩, hv₁', rfl⟩ := hv₁
    change v₁'.2 1 = 0 at hv₁'
    set v₁ := v₁'
    have hall : ∀ v ∈ V, v.2 1 = 0 → ∃ c : ℝ, c • v₁ = v := fun v hv hv' => by
      obtain ⟨c, hc⟩ := hspan ⟨v, ⟨v, hv⟩, hv', rfl⟩
      exact ⟨c, congrArg Subtype.val hc⟩
    have hv₁0 : v₁ ≠ 0 := fun h => hne₁ (Subtype.ext h)
    suffices h : ∃ L : (Fin r → ℝ) →L[ℝ] ℝ, (∀ x, |L x| ≤ μ₀ / (2 * (C + 1)) * ‖x‖) ∧
        v₁.2 0 + L v₁.1 ≠ 0 by
      obtain ⟨L, h₁, h₂⟩ := h
      refine ⟨L, h₁, fun v hv hv' he => ?_⟩
      obtain ⟨c, rfl⟩ := hall v hv hv'
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, smul_eq_mul] at he
      rw [← mul_add, mul_eq_zero] at he
      rw [he.resolve_right h₂, zero_smul]
    by_cases h0 : v₁.2 0 = 0
    · obtain ⟨i, hi⟩ : ∃ i, v₁.1 i ≠ 0 := by
        by_contra hall'
        push Not at hall'
        refine hv₁0 (Prod.ext (funext hall') (funext fun j => ?_))
        fin_cases j
        · exact h0
        · exact hv₁'
      refine ⟨(μ₀ / (2 * (C + 1))) • ContinuousLinearMap.proj i, fun x => ?_, ?_⟩
      · simp only [smul_eq_mul, abs_mul, abs_of_pos hc, smul_apply,
          ContinuousLinearMap.proj_apply]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) hc.le
      · simpa [h0, hc.ne'] using hi
    · exact ⟨0, fun x => by simpa using mul_nonneg hc.le (norm_nonneg x), by simpa using h0⟩
  let χ : ContDiffBump z := ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩
  refine ⟨⟨fun y => Pi.single 0 (χ (y.2 1) * L y.1), fun _ => 0, ?_, contDiff_const,
    fun y y' s => by simp⟩, fun y => by simp, fun y hyM τ hτ => ?_, fun v hv he => ?_⟩
  · refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · simpa using (χ.contDiff.comp (by fun_prop)).mul (L.contDiff.comp contDiff_fst)
    · simpa using contDiff_const
  · simp only [Pi.single_eq_same]
    obtain ⟨h, h'⟩ := hclosed y hyM
    by_cases hz : |y.2 1 - z| < ρ
    · have hL' : |L y.1| ≤ μ₀ / 2 := by
        refine (hLn _).trans ?_
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
        nlinarith [mul_le_mul_of_nonneg_left
          (show ‖y.1‖ ≤ C + 1 by linarith [show ‖y.1‖ ≤ C from hC _ ⟨_, hyM, rfl⟩]) hμ₀.le]
      have hτL : |τ * (χ (y.2 1) * L y.1)| ≤ μ₀ / 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg hτ.1, abs_of_nonneg χ.nonneg]
        calc τ * (χ (y.2 1) * |L y.1|) ≤ 1 * (1 * |L y.1|) :=
              mul_le_mul hτ.2 (mul_le_mul_of_nonneg_right χ.le_one (abs_nonneg _))
                (mul_nonneg χ.nonneg (abs_nonneg _)) zero_le_one
          _ ≤ μ₀ / 2 := by simpa using hL'
      obtain ⟨h₁, h₂⟩ := abs_le.1 hτL
      obtain ⟨hz₁, hz₂⟩ := abs_lt.1 hz
      have hm := hmin (a := atVertex y) ⟨hyM, fun i _ => by
        fin_cases i
        · exact ⟨h.le, h'.le⟩
        · exact ⟨show z - ρ ≤ y.2 1 by linarith, show y.2 1 ≤ z + ρ by linarith⟩, rfl⟩
      obtain ⟨hm₁, hm₂⟩ := le_min_iff.1 (show μ₀ ≤ min (y.2 0 - B) (A - y.2 0) from hm)
      constructor <;> linarith
    · rw [χ.zero_of_le_dist (by rw [Real.dist_eq]; exact not_lt.1 hz)]
      simpa using ⟨h, h'⟩
  · have hev : (fun y : (Fin r → ℝ) × (Fin 2 → ℝ) => (Pi.single 0 (χ (y.2 1) * L y.1) :
        Fin 2 → ℝ)) =ᶠ[𝓝 y₀] fun y => Pi.single 0 (L y.1) := by
      filter_upwards [((continuous_apply (1 : Fin 2)).comp continuous_snd).continuousAt
        |>.preimage_mem_nhds (Metric.ball_mem_nhds z (half_pos hρ))] with y hy'
      simp only [Set.mem_preimage, Function.comp_apply] at hy'
      rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy'), one_mul]
    have hd : HasFDerivAt (fun y : (Fin r → ℝ) × (Fin 2 → ℝ) => (Pi.single 0 (L y.1) : Fin 2 → ℝ))
        ((ContinuousLinearMap.single ℝ (fun _ : Fin 2 => ℝ) 0).comp
          (L.comp (ContinuousLinearMap.fst ℝ _ _))) y₀ :=
      HasFDerivAt.congr_of_eventuallyEq
        (((ContinuousLinearMap.single ℝ (fun _ : Fin 2 => ℝ) 0).comp
          (L.comp (ContinuousLinearMap.fst ℝ _ _))).hasFDerivAt (x := y₀))
        (.of_forall fun y => rfl)
    rw [(hd.congr_of_eventuallyEq hev).fderiv] at he
    have h₁ : v.2 1 = 0 := by simpa using congrFun he 1
    exact hL v hv h₁ (by simpa using congrFun he 0)

variable {σ} {P : Push 2 r} {c : ℝ} {kk : Fin 3 → ℕ} {T : Set ℝ}
  {J J' : ∀ i, IntSimplex (kk i) 0}

/-- The pushed products of the curve with the new direction `1` are cells. -/
theorem isCell_curve (hK : K 1 = 0) (hη : ∀ y, P.shift y 1 = 0) {B A : ℝ}
    (hB : (σ.I 0).b 0 (ExtSimplex.vertex 0) = B)
    (hA : (σ.I 0).a (Fin.last _) (ExtSimplex.vertex 0) = A)
    (hclosed : ∀ y, atVertex y ∈ σ.M → B < y.2 0 ∧ y.2 0 < A)
    (hbetween : ∀ y, atVertex y ∈ σ.M → ∀ τ ∈ T,
      B < y.2 0 + τ * P.shift y 0 ∧ y.2 0 + τ * P.shift y 0 < A)
    (hT : T ⊆ Set.Icc (0 : ℝ) 1) (hbd : ∃ C, ∀ y, atVertex y ∈ σ.M → |P.height y| ≤ C)
    (h₀ : ∀ τ ∈ T, ∀ j, BdryChart.intB J J' τ 0 j ≤ B ∨ A ≤ BdryChart.intA J J' τ 0 j)
    (h₂ : ∀ τ ∈ T, (σ.I 1).a 0 (ExtSimplex.vertex 0) ≤ BdryChart.intA J J' τ 2 0 ∧
      BdryChart.intB J J' τ 2 (Fin.last _) ≤ (σ.I 1).b (Fin.last _) (ExtSimplex.vertex 0))
    (h₁ : ∀ j, ∀ τ ∈ T, ∀ y, atVertex y ∈ σ.M → ∀ a,
      BdryChart.intA J J' τ 2 0 < y.2 1 → y.2 1 < BdryChart.intB J J' τ 2 (Fin.last _) →
      BdryChart.intA J J' τ 1 j ≤ a → a ≤ BdryChart.intB J J' τ 1 j →
      a - c + τ * P.height y = 0 →
        ∃ v ∈ verticalSpace σ.M (atVertex y), v.2 1 = 0 ∧ τ * fderiv ℝ P.height y v ≠ 0) :
    P.IsCell (1 : Fin 3) c σ T J J' := by
  have hpos : ∀ τ y a, (P.pos (1 : Fin 3) c (τ, y, a)).2 =
      ![y.2 0 + τ * P.shift y 0, a, y.2 1] := fun τ y a => by
    simp [pos, insertNth_one_eq, hη]
  have hη' : ∀ y v, fderiv ℝ P.shift y v 1 = 0 := fun y v => by
    have h : HasFDerivAt (fun y => P.shift y 1)
        ((ContinuousLinearMap.proj 1).comp (fderiv ℝ P.shift y)) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasFDerivAt.comp y
        (P.contDiff_shift.differentiable (by simp) y).hasFDerivAt
    simp only [hη] at h
    exact DFunLike.congr_fun (h.unique (hasFDerivAt_const 0 y)) v
  have hd : ∀ τ y a v b, P.deriv (1 : Fin 3) c (τ, y, a) (v, b) =
      (Fin.cons (b + τ * fderiv ℝ P.height y v) v.1,
        ![v.2 0 + τ * fderiv ℝ P.shift y v 0, b, v.2 1]) := fun τ y a v b => by
    simp [deriv_apply, insertNth_one_eq, hη']
  refine ⟨hT, hbd, fun τ hτ y hy a ha => ?_, fun i j τ hτ y hy a ha h h' t => ?_,
    fun i j τ hτ y hy a ha hx h h' => ?_⟩
  · rw [hpos] at ha
    have hcl : atVertex y ∈ {x : Total r 2 0 | B ≤ x.2.1 0 ∧ x.2.1 0 ≤ A} :=
      (closure_minimal (t := {x : Total r 2 0 | B ≤ x.2.1 0 ∧ x.2.1 0 ≤ A}) (fun x hx => by
        obtain ⟨e, e'⟩ := hclosed (x.1, x.2.1) ((atVertex_fst x).symm ▸ hx)
        exact ⟨e.le, e'.le⟩)
        ((isClosed_le (f := fun _ : Total r 2 0 => B) (g := fun x => x.2.1 0) continuous_const
          (by fun_prop)).inter (isClosed_le (f := fun x : Total r 2 0 => x.2.1 0) (g := fun _ => A)
            (by fun_prop) continuous_const))) hy
    intro i
    fin_cases i
    · exact ⟨((σ.I 0).lt 0 _).trans_le (hB.trans_le hcl.1),
        (hcl.2.trans_eq hA.symm).trans_lt ((σ.I 0).lt _ _)⟩
    · exact ⟨(h₂ τ hτ).1.trans_lt (ha 2).1, (ha 2).2.trans_le (h₂ τ hτ).2⟩
  · rw [hpos] at h h'
    fin_cases i
    · obtain ⟨e, e'⟩ := hbetween y hy τ hτ
      rcases h₀ τ hτ j with hj | hj
      · exact absurd (h'.trans hj) (not_le.2 e)
      · exact absurd (hj.trans h) (not_le.2 e')
    all_goals
      obtain ⟨v, hv, hv'⟩ := exists_mem_verticalSpace_snd σ hK hy (t 2)
      refine ⟨v, hv, t 1, fun m hm => ?_⟩
      rw [hd]
      fin_cases m
      · exact absurd hm (by decide)
      · rfl
      · exact hv'
  · rw [hpos] at h h' ha
    fin_cases i
    · obtain ⟨e, e'⟩ := hbetween y hy τ hτ
      rcases h₀ τ hτ j with hj | hj
      · exact absurd (h'.trans hj) (not_le.2 e)
      · exact absurd (hj.trans h) (not_le.2 e')
    · obtain ⟨v, hv, hv₁, hv₂⟩ := h₁ j τ hτ y hy a (ha 2).1 (ha 2).2 h h'
        (by simpa [pos] using hx)
      refine ⟨v, hv, 0, by simpa [hd] using hv₂, fun m hm => ?_⟩
      rw [hd]
      fin_cases m
      · exact absurd hm (by decide)
      · rfl
      · exact hv₁
    · refine ⟨0, Submodule.zero_mem _, 1, by simp [hd], fun m hm => ?_⟩
      rw [hd]
      fin_cases m
      · exact absurd hm (by decide)
      · exact absurd hm (by decide)
      · simp

/-- The bump takes its supremum, so this is no larger than its bound. -/
theorem le_of_bump {n : ℕ} {γ : (Fin n → ℝ) → (Fin r → ℝ) × (Fin n → ℝ)}
    {R : (Fin r → ℝ) × (Fin n → ℝ) → ℝ} {S : (Fin r → ℝ) × (Fin n → ℝ) → Fin n → ℝ} {k : ℕ}
    {z : Fin n → ℝ} {κ μ : ℝ} (hS : S (γ z) = z)
    (hev : R =ᶠ[𝓝 (γ z)] fun y => κ - sideSq k z (S y)) (hR : ∀ y, |R y| ≤ μ) : κ ≤ μ := by
  have h : R (γ z) = κ - sideSq k z (S (γ z)) := hev.self_of_nhds
  rw [hS] at h
  simp [sideSq] at h
  exact h ▸ (le_abs_self _).trans (hR _)

/-- Inside the bump, off its crest, it changes along the fibres of the direction `1`. -/
theorem exists_mem_verticalSpace_height_ne_zero {R : (Fin r → ℝ) × (Fin 2 → ℝ) → ℝ}
    (hR : ContDiff ℝ ∞ R) (hη : ∀ y, P.shift y 1 = 0)
    {γ : (Fin 2 → ℝ) → (Fin r → ℝ) × (Fin 2 → ℝ)} {z : Fin 2 → ℝ} {κ : ℝ}
    {y : (Fin r → ℝ) × (Fin 2 → ℝ)} (hγ : γ (y.2 + P.shift y) = y)
    (hev : R =ᶠ[𝓝 y] fun y => κ - sideSq 1 z (y.2 + P.shift y)) (hy : R y ≠ κ)
    (hV : ∀ e, fderiv ℝ γ (y.2 + P.shift y) e ∈
        verticalSpace σ.M (atVertex (γ (y.2 + P.shift y))) ∧
      (fderiv ℝ γ (y.2 + P.shift y) e).2 + fderiv ℝ P.shift (γ (y.2 + P.shift y))
        (fderiv ℝ γ (y.2 + P.shift y) e) = e) :
    ∃ v ∈ verticalSpace σ.M (atVertex y), v.2 1 = 0 ∧ fderiv ℝ R y v ≠ 0 := by
  obtain ⟨hv, hv'⟩ := hV (Pi.single 0 1)
  rw [hγ] at hv hv'
  set v := fderiv ℝ γ (y.2 + P.shift y) (Pi.single 0 1)
  have hη' : fderiv ℝ P.shift y v 1 = 0 := by
    have h : HasFDerivAt (fun y => P.shift y 1)
        ((ContinuousLinearMap.proj 1).comp (fderiv ℝ P.shift y)) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasFDerivAt.comp y
        (P.contDiff_shift.differentiable (by simp) y).hasFDerivAt
    simp only [hη] at h
    exact DFunLike.congr_fun (h.unique (hasFDerivAt_const 0 y)) v
  refine ⟨v, hv, by simpa [hη'] using congrFun hv' 1, ?_⟩
  have hline : HasDerivAt (fun ε : ℝ => y + ε • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have hu : HasDerivAt (fun ε : ℝ => ((y + ε • v).2 + P.shift (y + ε • v)) 0) 1 0 := by
    have h₁ : HasDerivAt (fun ε : ℝ => (y + ε • v).2) v.2 0 :=
      (ContinuousLinearMap.snd ℝ (Fin r → ℝ) (Fin 2 → ℝ)).hasFDerivAt.comp_hasDerivAt 0 hline
    have h₂ := h₁.add ((P.contDiff_shift.differentiable (by simp) y).hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0 hline (by simp))
    rw [hv'] at h₂
    simpa using hasDerivAt_pi.1 h₂ 0
  have hD := ((hu.sub_const (z 0)).pow 2).const_sub κ
  have hR' : HasDerivAt (fun ε : ℝ => R (y + ε • v)) (fderiv ℝ R y v) 0 :=
    (hR.differentiable (by simp) y).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have he := hR'.unique (hD.congr_of_eventuallyEq
    (((show Continuous fun ε : ℝ => y + ε • v by fun_prop).tendsto' 0 y (by simp)).eventually hev
      |>.mono fun ε hε => hε.trans (by simp [sideSq, Finset.sum_filter])))
  rw [he]
  intro h
  simp at h
  refine hy (hev.self_of_nhds.trans ?_)
  simp [sideSq, Finset.sum_filter, h]

end HigherFusion.Push
