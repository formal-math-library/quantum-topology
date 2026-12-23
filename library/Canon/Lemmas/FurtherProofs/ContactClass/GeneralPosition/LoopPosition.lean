/-
Legendrian loops at the centre of a page are put in general position.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.GeneralPosition.Bend

/-!
# General position of loops at the centre of a page

Finitely many Legendrian loops at the centre of a page are carried by a contact isotopy to loops on
which the critical points of the height are isolated.  The isotopy can rest on curves over the
skeleton.

## Main results

* `ContactClass.BandedPlane.IsLiouville.exists_isContactIsotopy_loops`: the isotopy.
-/

open Set Filter Complex Manifold3
open scoped Manifold ContDiff Topology

noncomputable section

namespace ContactClass

/-- The velocity of a reversed curve. -/
theorem mfderiv_const_sub {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
    {γ : ℝ → N} {a u : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (a - u)) :
    (show E from mfderiv 𝓘(ℝ, ℝ) I (fun u => γ (a - u)) u (1 : ℝ)) =
      -(show E from mfderiv 𝓘(ℝ, ℝ) I γ (a - u) (1 : ℝ)) := by
  let L : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ) I γ (a - u)
  refine (congrArg (fun L : ℝ →L[ℝ] E => L 1) (hγ.hasMFDerivAt.comp u
    ((hasDerivAt_id u).const_sub a).hasFDerivAt.hasMFDerivAt).mfderiv).trans ?_
  exact Eq.trans (congrArg L (one_smul ℝ (-1 : ℝ))) (map_neg L 1)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- Reversed Legendrian curves. -/
theorem IsLegendrianCurve.const_sub {γ : ℝ → M} (hγ : IsLegendrianCurve α γ) (a : ℝ) :
    IsLegendrianCurve α fun u => γ (a - u) := by
  have hd : ∀ u, _ := fun u => mfderiv_const_sub (a := a) (u := u)
    (hγ.contMDiff.mdifferentiable (by simp) _)
  refine ⟨hγ.contMDiff.comp (contDiff_const.sub contDiff_id).contMDiff, fun u => ?_, fun u h =>
    hγ.mfderiv_ne_zero (a - u) (neg_eq_zero.1 ((hd u).symm.trans h))⟩
  let η : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ := α (γ (a - u))
  refine (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => η ![v]) (hd u)).trans ?_
  refine (GrayTrick.toLinear_apply η _).symm.trans ((map_neg _ _).trans (neg_eq_zero.2 ?_))
  exact (GrayTrick.toLinear_apply η _).trans (hγ.apply_eq_zero (a - u))

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {C : ℝ} {τ : M → ℝ} {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y] {B : BandedPlane e Y}
  {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {W : Set M} {q : M → Y}

/-- **General position of loops at the centre of a page.**  A contact isotopy that rests on the
closed set `A`, which lies over the skeleton near the point `w` over the centre of the disc, carries
finitely many Legendrian loops at `w` to loops on which the critical points of the height are
isolated and, but for `w`, neither over the skeleton nor over the middle of a band. -/
theorem BandedPlane.IsLiouville.exists_isContactIsotopy_loops (hB : B.IsLiouville lam)
    (hW : B.IsSlabChart lam α C W τ q) (hα : IsContactForm o α) {N : Set M} (hN : IsOpen N)
    (hNW : N ⊆ W) {κ : Type*} [Finite κ] {γ : κ → ℝ → M} (hγ : ∀ k, IsLegendrianCurve α (γ k))
    (hγN : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, γ k u ∈ N) {w : M} (hqw : q w = B.disc 0)
    (hγw : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, γ k u = w ↔ u = 0 ∨ u = 1)
    (hdir : ∀ k (u : ℝ), u = 0 ∨ u = 1 → ∀ (i : Fin (2 * d)) (r : ℝ),
      (show EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (q ∘ γ k) u (1 : ℝ)) ≠
        r • (show EuclideanSpace ℝ (Fin 2) from
          mfderiv 𝓘(ℝ, ℂ) (𝓡 2) B.disc 0 (exp ((Real.pi * i / d : ℝ) * I))))
    {A : Set M} (hA : IsClosed A) (hAw : ∀ᶠ x in 𝓝 w, x ∈ A → q x ∈ B.skeleton)
    (hγA : ∀ k, ∀ u ∈ Ioo (0 : ℝ) 1, γ k u ∉ A) :
    ∃ Φ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsContactIsotopy α Φ ∧ (∀ x ∈ A, ∀ t, Φ t x = x) ∧
      ∀ k, (∀ t, Φ t (γ k 0) = γ k 0) ∧ (∀ u ∈ Icc (0 : ℝ) 1, Φ 1 (γ k u) ∈ N) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, ∀ᶠ r in 𝓝[≠] u, deriv (fun u => τ (Φ 1 (γ k u))) r ≠ 0) ∧
        ∀ u ∈ Ioo (0 : ℝ) 1, deriv (fun u => τ (Φ 1 (γ k u))) u = 0 →
          q (Φ 1 (γ k u)) ∉ B.skeleton ∪ B.cocores := by
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k₀⟩⟩
  · obtain ⟨Φ, hΦ, hΦA, -⟩ := hB.exists_isContactIsotopy hW hα hN hNW hγ isCompact_empty (by simp)
      hA (by simp)
    exact ⟨Φ, hΦ, hΦA, fun k => hκ.elim k⟩
  have h0 : ∀ k, γ k 0 = w := fun k => (hγw k 0 (by simp)).2 (Or.inl rfl)
  have h1 : ∀ k, γ k 1 = w := fun k => (hγw k 1 (by simp)).2 (Or.inr rfl)
  have hwN : w ∈ N := h0 k₀ ▸ hγN k₀ 0 (by simp)
  have hws : q w ∈ B.skeleton := Or.inl ⟨0, ⟨by simp, Or.inl rfl⟩, hqw.symm⟩
  obtain ⟨Φ, hΦ, hΦU, hΦs, hΦγ⟩ := hB.exists_isContactIsotopy_bend hW hα
    (γ := fun (p : κ × Bool) u => γ p.1 (bif p.2 then 1 - u else u))
    (by
      rintro ⟨k, _ | _⟩
      · exact hγ k
      · exact (hγ k).const_sub 1) (hNW hwN) hqw (by
      rintro ⟨k, _ | _⟩
      · exact h0 k
      · simpa using h1 k) (by
      rintro ⟨k, _ | _⟩ i r h
      · exact hdir k 0 (Or.inl rfl) i r h
      · have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (q ∘ γ k) (1 - 0) :=
          ((hW.contMDiffOn_snd.contMDiffAt (hW.isOpen.mem_nhds
            (hNW (hγN k _ (by simp))))).comp _ (hγ k).contMDiff.contMDiffAt).mdifferentiableAt
              (by simp)
        refine hdir k (1 - 0) (Or.inr (sub_zero 1)) i (-r) ?_
        rw [neg_smul]
        exact (neg_eq_iff_eq_neg.1 ((mfderiv_const_sub h2).symm.trans h)))
    (inter_mem (hN.mem_nhds hwN) hAw)
  have hΦw : ∀ t, Φ t w = w := hΦs w (hNW hwN) hws
  have hΦA : ∀ x ∈ A, ∀ t, Φ t x = x := fun x hx => by
    by_cases hxU : x ∈ N ∩ {x | x ∈ A → q x ∈ B.skeleton}
    · exact hΦs x (hNW hxU.1) (hxU.2 hx)
    · exact hΦU x hxU
  have hΦN : ∀ x ∈ N, Φ 1 x ∈ N := fun x hx => by
    by_contra h
    exact h (((Φ 1).injective (hΦU _ (fun h1 => h h1.1) 1)).symm ▸ hx)
  set c : κ → ℝ → M := fun k => Φ 1 ∘ γ k
  have hc : ∀ k, IsLegendrianCurve α (c k) := fun k => (hγ k).comp (hΦ.exists_pos 1)
  have hc0 : ∀ᶠ r in 𝓝[≠] (0 : ℝ), ∀ k, deriv (fun u => τ (c k u)) r ≠ 0 ∧
      deriv (fun u => τ (c k u)) (1 - r) ≠ 0 := by
    refine eventually_all.2 fun k => (hΦγ (k, false)).and ((hΦγ (k, true)).mono fun r hr h => hr ?_)
    exact (deriv_comp_const_sub (f := fun u => τ (c k u)) 1 r).trans (neg_eq_zero.2 h)
  obtain ⟨δ, hδ, hδc⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hc0)
  simp only [Real.dist_0_eq_abs, mem_compl_iff, mem_singleton_iff] at hδc
  obtain ⟨D, hDw, hD, hDc⟩ := exists_mem_nhds_isClosed_subset (x := w)
    (s := (⋃ k, c k '' Icc (δ / 2) (1 - δ / 2))ᶜ) ((isCompact_iUnion fun k =>
      isCompact_Icc.image (hc k).contMDiff.continuous).isClosed.isOpen_compl.mem_nhds fun h => by
        obtain ⟨k, u, hu, h⟩ := mem_iUnion.1 h
        rcases (hγw k u ⟨(div_nonneg hδ.le zero_le_two).trans hu.1, hu.2.trans
            (sub_le_self _ (div_nonneg hδ.le zero_le_two))⟩).1
          ((Φ 1).injective (h.trans (hΦw 1).symm)) with rfl | rfl
        · exact hu.1.not_gt (div_pos hδ zero_lt_two)
        · exact hu.2.not_gt (sub_lt_self _ (div_pos hδ zero_lt_two)))
  have hDev : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ k, D ∈ 𝓝 (c k r) ∧ D ∈ 𝓝 (c k (1 - r)) := by
    refine eventually_all.2 fun k => ?_
    have h2 : ∀ᶠ x in 𝓝 w, D ∈ 𝓝 x := eventually_mem_nhds_iff.2 hDw
    have h3 := (hc k).contMDiff.continuous
    have h4 : Tendsto (c k) (𝓝 0) (𝓝 w) :=
      h3.tendsto' _ _ ((congrArg (Φ 1) (h0 k)).trans (hΦw 1))
    have h5 : Tendsto (fun r => c k (1 - r)) (𝓝 0) (𝓝 w) :=
      (h3.comp (continuous_const.sub continuous_id)).tendsto' _ _
        ((congrArg (Φ 1 ∘ γ k) (sub_zero 1)).trans ((congrArg (Φ 1) (h1 k)).trans (hΦw 1)))
    exact (h4.eventually h2).and (h5.eventually h2)
  obtain ⟨ε, hε, hεD⟩ := Metric.eventually_nhds_iff.1 hDev
  simp only [Real.dist_0_eq_abs] at hεD
  have hcN : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, c k u ∈ N := fun k u hu => hΦN _ (hγN k u hu)
  set ρ := min ε δ / 2 with hρdef
  have hρ : 0 < ρ := half_pos (lt_min hε hδ)
  have hρε : 2 * ρ ≤ ε := by linarith [min_le_left ε δ]
  have hρδ : 2 * ρ ≤ δ := by linarith [min_le_right ε δ]
  have hKI : Icc ρ (1 - ρ) ⊆ Ioo 0 1 := fun u hu => ⟨hρ.trans_le hu.1, hu.2.trans_lt
      (sub_lt_self _ hρ)⟩
  obtain ⟨Ψ, hΨ, hΨQ, hΨc⟩ := hB.exists_isContactIsotopy hW hα hN hNW hc (isCompact_Icc (a := ρ)
    (b := 1 - ρ)) (fun k u hu => hcN k u (Ioo_subset_Icc_self (hKI hu))) (hA.union hD) (by
      rintro k u hu (hQ | hQ)
      · exact absurd ((Φ 1).injective (hΦA _ hQ 1) ▸ hQ) (hγA k u (hKI hu))
      · by_contra h2
        refine hDc hQ (mem_iUnion.2 ⟨k, u, ⟨?_, ?_⟩, rfl⟩)
        · by_contra! h3
          exact (hδc (abs_lt.2 ⟨by linarith [(hKI hu).1], h3.trans_le
              (half_le_self ((mul_nonneg zero_le_two hρ.le).trans hρδ))⟩) (hKI hu).1.ne' k).1 h2
        · by_contra! h3
          refine (hδc (y := 1 - u) (abs_lt.2 ⟨by linarith [(hKI hu).2], by linarith⟩)
            (sub_ne_zero.2 (hKI hu).2.ne') k).2 ?_
          rwa [sub_sub_cancel])
  have hrest : ∀ k r, D ∈ 𝓝 (c k r) →
      deriv (fun u => τ (Ψ 1 (c k u))) r = deriv (fun u => τ (c k u)) r := fun k r hr =>
    EventuallyEq.deriv_eq <| by
      filter_upwards [(hc k).contMDiff.continuous.continuousAt.eventually_mem hr] with u hu
      rw [hΨQ _ (Or.inr hu)]
  have hend : ∀ k r, |r| < 2 * ρ → r ≠ 0 → deriv (fun u => τ (Ψ 1 (c k u))) r ≠ 0 ∧
      deriv (fun u => τ (Ψ 1 (c k u))) (1 - r) ≠ 0 := fun k r hr hr0 => by
    rw [hrest k r (hεD (hr.trans_le hρε) k).1, hrest k _ (hεD (hr.trans_le hρε) k).2]
    exact hδc (hr.trans_le hρδ) hr0 k
  have hcases : ∀ u ∈ Icc (0 : ℝ) 1, u ∈ Ioo ρ (1 - ρ) ∨ |u| < 2 * ρ ∨ |1 - u| < 2 * ρ :=
    fun u hu => by
      rw [abs_of_nonneg hu.1, abs_of_nonneg (sub_nonneg.2 hu.2)]
      by_contra! h
      exact h.1 ⟨by linarith, lt_sub_comm.1 ((lt_mul_of_one_lt_left hρ one_lt_two).trans_le h.2.2)⟩
  refine ⟨_, hΦ.trans hΨ, fun x hx t => ?_, fun k => ⟨fun t => ?_, fun u hu => ?_, fun u hu => ?_,
    fun u hu h => ?_⟩⟩
  · exact (congrArg (Ψ t) (hΦA x hx t)).trans (hΨQ x (Or.inl hx) t)
  · exact (congrArg (Ψ t) ((congrArg (Φ t) (h0 k)).trans (hΦw t))).trans
      ((hΨQ w (Or.inr (mem_of_mem_nhds hDw)) t).trans (h0 k).symm)
  · rcases hcases u hu with h | h | h
    · exact (hΨc k).1 u (Ioo_subset_Icc_self h)
    · exact (hΨQ _ (Or.inr (mem_of_mem_nhds (hεD (h.trans_le hρε) k).1)) 1).symm ▸ hcN k u hu
    · have h2 := mem_of_mem_nhds (hεD (h.trans_le hρε) k).2
      rw [sub_sub_cancel] at h2
      exact (hΨQ _ (Or.inr h2) 1).symm ▸ hcN k u hu
  · rcases hcases u hu with h | h | h
    · filter_upwards [nhdsNE_of_nhdsNE_sdiff_finite (mem_nhdsWithin_of_mem_nhds
        (Icc_mem_nhds h.1 h.2)) (hΨc k).2.2.1] with r hr h2 using hr.2 ⟨hr.1, h2⟩
    · filter_upwards [nhdsNE_of_nhdsNE_sdiff_finite (mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_abs continuous_const).mem_nhds h)) (finite_singleton 0)] with r hr
        using (hend k r hr.1 hr.2).1
    · filter_upwards [nhdsNE_of_nhdsNE_sdiff_finite (mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt (continuous_const.sub continuous_id).abs continuous_const).mem_nhds h))
        (finite_singleton 1)] with r hr
      have h3 := (hend k (1 - r) hr.1 (sub_ne_zero.2 (Ne.symm hr.2))).2
      rwa [sub_sub_cancel] at h3
  · rcases hcases u (Ioo_subset_Icc_self hu) with h2 | h2 | h2
    · exact (hΨc k).2.2.2 u (Ioo_subset_Icc_self h2) h
    · exact absurd h (hend k u h2 hu.1.ne').1
    · have h3 := (hend k (1 - u) h2 (sub_ne_zero.2 hu.2.ne')).2
      rw [sub_sub_cancel] at h3
      exact absurd h h3

end ContactClass
