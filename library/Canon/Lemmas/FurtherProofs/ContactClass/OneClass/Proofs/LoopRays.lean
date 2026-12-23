/-
Loops through the centre of a page and the radii of its skeleton.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.LoopDirections
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.PageInverse
import Canon.Lemmas.FurtherProofs.ContactClass.Slabs.GenericSystem

/-!
# Loops between the radii of the skeleton

Dual loops through the centre of a page leave it in different directions.  If some of them run
through the whole skeleton of the page, they take all its radii, and the others leave between them.

## Main results

* `FurtherProofs.ContactClass.IsBookPage.exists_smul_mfderiv_eq_ray`: a radius of the skeleton is
  the direction of a loop that runs through it.
* `FurtherProofs.ContactClass.IsBookPage.mfderiv_ne_smul_ray`: the other loops leave the centre
  between the radii.
-/

open Set Function Filter Topology ContactClass Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {w : M}
  {n n' d : ℕ} {L : Knot.Link (𝓡 3) M n} {L' : Knot.Link (𝓡 3) M n'} {T : Knot.Tube L}
  {π π' : M → ℂ} {κ : Type} {F : κ → ℝ × ℝ → M} {g : κ → ℝ → M}
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
  [Nonempty P] {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y] {H : ℝ → M → M} {j : P → M}
  {B : BandedPlane e Y} {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {φ : P → Y}

/-- If loops run through the whole skeleton of a page, one of them leaves or reaches its centre
along a given radius. -/
theorem IsBookPage.exists_smul_mfderiv_eq_ray [Finite κ] (h : IsBookPage o π T H j B lam φ) {C : ℝ}
    {W : Set M} {τ : M → ℝ} (hα : IsContactForm o α)
    (hW : B.IsSlabChart lam α C W τ (pageCoord π H j φ (-1))) (hwW : w ∈ W)
    (hw : ∃ p, j p = w ∧ φ p = B.disc 0) (hwL : w ∉ ⋃ i, range (L i)) (hg : IsDualLoops π' L' F w g)
    (hgα : ∀ k, IsLegendrianCurve α (g k)) {S : Set κ}
    (hS : ∀ p, φ p ∈ B.skeleton → j p = w ∨ ∃ k ∈ S, ∃ u ∈ Icc (0 : ℝ) 1, g k u = j p)
    (i : Fin (2 * d)) : ∃ k ∈ S, ∃ v r : ℝ, (v = 0 ∨ v = 1) ∧ 0 < r ∧
      (1 - 2 * v) • (show EuclideanSpace ℝ (Fin 2) from
        mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (pageCoord π H j φ (-1) ∘ g k) v (1 : ℝ)) =
      r • (show EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℂ) (𝓡 2) B.disc 0
          (Complex.exp ((Real.pi * i / d : ℝ) * Complex.I))) := by
  obtain ⟨p₀, rfl, hp₀⟩ := hw
  set q := pageCoord π H j φ (-1)
  set b : ℂ := Complex.exp ((Real.pi * i / d : ℝ) * Complex.I)
  have hb : ‖b‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hq : ∀ {p}, j p ∉ ⋃ i, range (L i) → q (j p) = φ p := fun {p} hp => h.pageCoord_eq (by
    have h1 : π (j p) = -1 := (h.range_page.subset ⟨p, rfl⟩).resolve_left hp
    rw [show seamAngle (-1) (π (j p)) = 0 by simp [seamAngle, h1], neg_zero, h.turn_zero])
  -- the radius
  have hB0 := B.isLocalDiffeomorphAt_disc 0 (by simp)
  let c : ℝ → Y := fun x => B.disc (x * b)
  have hc0 : c 0 = B.disc 0 := by simp [c]
  have hray : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun x : ℝ => (x : ℂ) * b) 0
      ((ContinuousLinearMap.id ℝ ℝ).smulRight b) :=
    (((ContinuousLinearMap.id ℝ ℝ).smulRight b).hasFDerivAt (x := 0)).hasMFDerivAt
  have h0b : ((0 : ℝ) : ℂ) * b = 0 := by simp
  have hc : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ c 0 :=
    ContMDiffAt.comp (g := B.disc) (0 : ℝ) (by rw [h0b]; exact hB0.contMDiffAt)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight b).contDiff.contMDiff.contMDiffAt
  let D : ℂ → ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun z => mfderiv 𝓘(ℝ, ℂ) (𝓡 2) B.disc z
  have hcD : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c 0 (1 : ℝ) = D 0 b := by
    have h1 := HasMFDerivAt.comp (0 : ℝ) (g := B.disc)
      (h0b.symm ▸ hB0.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt hray
    rw [show mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c 0 = _ from h1.mfderiv]
    show D (((0 : ℝ) : ℂ) * b) ((1 : ℝ) • b) = D 0 b
    rw [h0b, one_smul]
  have hD : D 0 b ≠ 0 := fun h0 => by
    have h1 := (hB0.mfderivToContinuousLinearEquiv (by simp)).injective
      (h0.trans (map_zero (D 0)).symm : D 0 b = D 0 0)
    rw [h1, norm_zero] at hb
    exact zero_ne_one hb
  by_contra! hno
  have hgu : ∀ k u, g k u = j p₀ → u ∈ Icc (0 : ℝ) 1 → u = 0 ∨ u = 1 := fun k u hu hu1 => by
    by_contra! h1
    exact h1.1 (hg.eq_of_eq k k u ⟨hu1.1.lt_of_ne h1.1.symm, hu1.2.lt_of_ne h1.2⟩ 0 (by simp)
      (hu.trans (hg.apply_zero k).symm)).2
  have hΘ := (contMDiffAt_pagePoint h hwL).1.continuousAt
  rw [hp₀, ← hc0] at hΘ
  have hΘ0 : (j ∘ invFun φ) (c 0) = j p₀ := by
    rw [hc0, ← hp₀, comp_apply, leftInverse_invFun h.injective_coord p₀]
  -- the loops do not meet the radius near its beginning
  have key : ∀ k ∈ S, ∀ u ∈ Icc (0 : ℝ) 1, ∀ᶠ z : ℝ × ℝ in 𝓝 (0, u), 0 < z.1 →
      z.2 ∈ Icc (0 : ℝ) 1 → g k z.2 = (j ∘ invFun φ) (c z.1) → q (g k z.2) ≠ c z.1 := by
    intro k hk u hu
    by_cases hw : g k u = j p₀
    · have hW' := hW.isOpen.mem_nhds (hw.symm ▸ hwW)
      have h1 := eventually_eq_of_inward (c := q ∘ g k) (c' := c) (u := u) (u' := 0)
        (((hW.contMDiffOn_snd.contMDiffAt hW').comp u (hg.contMDiff k u)).of_le (by simp))
        (hc.of_le (by simp)) (by rw [comp_apply, hw, hq hwL, hp₀, hc0]) rfl hcD
        (mfderiv_comp_ne_zero hW h.isLiouville hα (hgα k) (hw.symm ▸ hwW)).2 hD (s := 1 - 2 * u)
        (s' := 1) (by rcases hgu k u hw hu with rfl | rfl <;> norm_num) (one_mul 1) (fun r hr => by
          rw [one_smul]
          exact hno k hk u r (hgu k u hw hu) hr)
      filter_upwards [(continuous_swap.tendsto (0, u)).eventually h1] with z hz h2 h3 _ h4
      have h5 := hz (by
        rcases hgu k u hw hu with rfl | rfl
        · simpa using h3.1
        · simp only [Prod.fst_swap]
          exact mul_nonneg_of_nonpos_of_nonpos (by norm_num) (sub_nonpos.2 h3.2))
              (by simpa using h2.le) h4
      exact h2.ne' (congrArg Prod.snd h5)
    · have h1 : Tendsto (fun z : ℝ × ℝ => (g k z.2, (j ∘ invFun φ) (c z.1))) (𝓝 (0, u))
          (𝓝 (g k u, j p₀)) := by
        refine (((hg.contMDiff k).continuous.comp continuous_snd).tendsto (0, u)).prodMk_nhds ?_
        rw [← hΘ0]
        exact (hΘ.comp hc.continuousAt).tendsto.comp (continuous_fst.tendsto (0, u))
      filter_upwards [h1.eventually (isClosed_diagonal.isOpen_compl.mem_nhds hw)] with z hz _ _ h2
      exact absurd h2 hz
  have hev : ∀ᶠ x : ℝ in 𝓝 0, ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, k ∈ S → 0 < x →
      g k u = (j ∘ invFun φ) (c x) → q (g k u) ≠ c x := by
    refine eventually_all.2 fun k => ?_
    by_cases hk : k ∈ S
    · filter_upwards [isCompact_Icc.eventually_forall_of_forall_eventually (P := fun x u => 0 < x →
        u ∈ Icc (0 : ℝ) 1 → g k u = (j ∘ invFun φ) (c x) → q (g k u) ≠ c x) (key k hk)]
        with x hx u hu _ h0 using hx u hu h0 hu
    · exact Eventually.of_forall fun x u _ h0 => absurd h0 hk
  -- but the radius lies in the skeleton
  have hpos : 0 < B.height (c 0) := by
    rw [hc0, ← hp₀]
    exact (h.range_coord.subset ⟨p₀, rfl⟩ : 0 ≤ B.height (φ p₀)).lt_of_ne fun h0 =>
      hwL ((h.height_eq_zero_iff p₀).1 h0.symm)
  obtain ⟨x, ⟨hx, hxh, hx1⟩, hx0⟩ := ((eventually_nhdsWithin_of_eventually_nhds (s := Ioi 0)
    (hev.and (((B.contMDiff_height.continuous.continuousAt.comp hc.continuousAt).eventually
      (lt_mem_nhds hpos)).and (gt_mem_nhds one_pos)))).and self_mem_nhdsWithin).exists
  obtain ⟨p, hp⟩ := h.range_coord.symm.subset (show 0 ≤ B.height (c x) from le_of_lt hxh)
  have hx0' : (0 : ℝ) < x := hx0
  have hn : ‖(x : ℂ) * b‖ = x := by rw [norm_mul, hb, mul_one, Complex.norm_of_nonneg hx0'.le]
  have hn5 : Complex.normSq (x * b) < 5 := by
    rw [Complex.normSq_eq_norm_sq, hn]
    nlinarith
  have hΘp : (j ∘ invFun φ) (c x) = j p := by
    rw [← hp, comp_apply, leftInverse_invFun h.injective_coord p]
  rcases hS p (hp ▸ Or.inl ⟨x * b, ⟨hn5, Or.inr ⟨i, by rw [hn]⟩⟩, rfl⟩) with h1 | ⟨k, hk, u, hu, h1⟩
  · have h2 : c x = B.disc 0 := by rw [← hp, ← hp₀, h.injective_page h1]
    have h3 := B.injOn_disc hn5 (by simp) h2
    rw [h3, norm_zero] at hn
    exact hx0'.ne hn
  · refine hx k u hu hk hx0' (h1.trans hΘp.symm) ?_
    rw [h1, hq fun h2 => ?_, hp]
    have h3 := (h.height_eq_zero_iff p).2 h2
    rw [hp] at h3
    exact (ne_of_gt hxh) h3

/-- The opposite of a direction of the skeleton is one of its directions. -/
theorem exists_exp_eq_neg (i : Fin (2 * d)) : ∃ i' : Fin (2 * d),
    Complex.exp ((Real.pi * i' / d : ℝ) * Complex.I) =
      -Complex.exp ((Real.pi * i / d : ℝ) * Complex.I) := by
  have hd : (d : ℝ) ≠ 0 := by
    have := i.2
    exact Nat.cast_ne_zero.2 (by omega)
  rcases lt_or_ge (i : ℕ) d with h | h
  · refine ⟨⟨i + d, by omega⟩, ?_⟩
    rw [show (Real.pi * ((i + d : ℕ) : ℝ) / d : ℝ) = Real.pi * i / d + Real.pi by
      push_cast; field_simp, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I,
      mul_neg_one]
  · refine ⟨⟨i - d, by omega⟩, ?_⟩
    rw [show (Real.pi * ((i - d : ℕ) : ℝ) / d : ℝ) = Real.pi * i / d - Real.pi by
      rw [Nat.cast_sub h]; field_simp, Complex.ofReal_sub, sub_mul, Complex.exp_sub,
      Complex.exp_pi_mul_I, div_neg, div_one]

/-- **Loops leave the centre of a page between the radii of the skeleton**, if dual loops of the
same family run through the whole skeleton. -/
theorem IsBookPage.mfderiv_ne_smul_ray [Finite κ] (h : IsBookPage o π T H j B lam φ) {C : ℝ}
    (hα : IsContactForm o α) (hW : B.IsSlabChart lam α C
      {x | x ∉ (T.scale (1 / 2) (by norm_num)).closedTube ∧ |seamAngle (-1) (π x)| < 1 / 4}
      (fun x => seamAngle (-1) (π x)) (pageCoord π H j φ (-1)))
    (hw : ∃ p, j p = w ∧ φ p = B.disc 0)
    (hwT : w ∉ (T.scale (1 / 2) (by norm_num)).closedTube) (hg : IsDualLoops π' L' F w g)
    (hgα : ∀ k, IsLegendrianCurve α (g k)) {S : Set κ}
    (hS : ∀ p, φ p ∈ B.skeleton → j p = w ∨ ∃ k ∈ S, ∃ u ∈ Icc (0 : ℝ) 1, g k u = j p) {k : κ}
    (hk : k ∉ S) {u : ℝ} (hu : u = 0 ∨ u = 1) (i : Fin (2 * d)) (r : ℝ) :
    (show EuclideanSpace ℝ (Fin 2) from
      mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (pageCoord π H j φ (-1) ∘ g k) u (1 : ℝ)) ≠
        r • (show EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℂ) (𝓡 2) B.disc 0
          (Complex.exp ((Real.pi * i / d : ℝ) * Complex.I))) := by
  intro hr
  have hwL : w ∉ ⋃ i, range (L i) := fun h0 => by
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h0
    exact hwT (mem_iUnion.2 ⟨i, (t, 0), by simp, Knot.Tube.core _ i t⟩)
  have hwW : w ∈ {x | x ∉ (T.scale (1 / 2) (by norm_num)).closedTube ∧
      |seamAngle (-1) (π x)| < 1 / 4} := by
    obtain ⟨p, rfl, -⟩ := hw
    have h1 : π (j p) = -1 := (h.range_page.subset ⟨p, rfl⟩).resolve_left hwL
    exact ⟨hwT, by simp [seamAngle, h1]⟩
  have hgw : ∀ k (u : ℝ), u = 0 ∨ u = 1 → g k u = w := by
    rintro k u (rfl | rfl)
    exacts [hg.apply_zero k, hg.apply_one k]
  have hI : ∀ {u : ℝ}, u = 0 ∨ u = 1 → u ∈ Icc (0 : ℝ) 1 := by
    rintro u (rfl | rfl) <;> simp
  -- no loop of the family leaves in a positive multiple of the direction of another one
  have key : ∀ (i : Fin (2 * d)) (t : ℝ), 0 < t → (1 - 2 * u) • (show EuclideanSpace ℝ (Fin 2) from
      mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (pageCoord π H j φ (-1) ∘ g k) u (1 : ℝ)) ≠
        t • (show EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℂ) (𝓡 2) B.disc 0
          (Complex.exp ((Real.pi * i / d : ℝ) * Complex.I))) := by
    intro i t ht hti
    obtain ⟨k', hk', v, t', hv, ht', htv⟩ :=
      IsBookPage.exists_smul_mfderiv_eq_ray h hα hW hwW hw hwL hg hgα hS i
    rcases hg.eq_or_ne_smul (Diffeomorph.refl (𝓡 3) M ∞) (hI hu) (hI hv)
      (congrArg _ ((hgw k u hu).trans (hgw k' v hv).symm)) with
      h1 | ⟨s, s', hs, hs', hsx, hsx', hne⟩
    · exact hk (h1.1 ▸ hk')
    have hs1 : ∀ {s u : ℝ}, s * s = 1 → (u = 0 ∨ u = 1) → (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ s * (x - u)) →
        s = 1 - 2 * u := by
      rintro s u hs (rfl | rfl) hx
      · have := hx 1 (by simp)
        nlinarith
      · have := hx 0 (by simp)
        nlinarith
    rw [hs1 hs hu hsx, hs1 hs' hv hsx'] at hne
    have h2 := smul_mfderiv_comp_ne hW h.isLiouville hα (hgα k) (hgα k') ((hgw k u hu).symm ▸ hwW)
      ((hgw k u hu).trans (hgw k' v hv).symm) (s := 1 - 2 * u) (t := t / t' * (1 - 2 * v)) (by
        rw [mul_smul]
        exact hne _ (div_pos ht ht'))
    refine h2 ?_
    rw [mul_smul, htv, smul_smul, div_mul_cancel₀ _ ht'.ne']
    exact hti
  have hne := (mfderiv_comp_ne_zero hW h.isLiouville hα (hgα k) ((hgw k u hu).symm ▸ hwW)).2
  have hσ : (1 - 2 * u) * r ≠ 0 := by
    refine mul_ne_zero (by rcases hu with rfl | rfl <;> norm_num) fun h0 => hne ?_
    rw [h0, zero_smul] at hr
    exact hr
  rcases hσ.lt_or_gt with h0 | h0
  · obtain ⟨i', hi'⟩ := exists_exp_eq_neg i
    refine key i' _ (neg_pos.2 h0) ?_
    rw [hr, smul_smul, hi']
    let D : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℂ) (𝓡 2) B.disc 0
    show _ • D _ = _ • D _
    rw [map_neg, smul_neg, neg_smul, neg_neg]
  · exact key i _ h0 (by rw [hr, smul_smul])

end FurtherProofs.ContactClass

end
