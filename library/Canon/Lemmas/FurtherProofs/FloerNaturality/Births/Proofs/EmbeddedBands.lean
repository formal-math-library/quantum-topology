/-
Embedded bands about closed curves of a surface.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SmallHandle
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.TubeGluing

/-!
# Embedded bands

A periodic map of the plane to a surface that embeds the first axis modulo its period, and is a
local diffeomorphism there, is pressed together to a band about the axis.

## Main results

* `FurtherProofs.FloerNaturality.exists_embedded_band`.
-/

noncomputable section

open Set Function Filter Topology Canon
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

/-- **An embedded band.** A periodic map that embeds the first axis modulo the period, and is a
local diffeomorphism at its points, agrees near the axis with a band in a given open set. -/
theorem exists_embedded_band {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {P : ℝ × ℝ → M}
    (hper : ∀ x s, P (x + 1, s) = P (x, s))
    (hP : ∀ x ∈ Ico (0 : ℝ) 1, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ P (x, 0))
    (hinj : InjOn (fun x => P (x, 0)) (Ico 0 1)) {O : Set M} (hO : IsOpen O)
    (hPO : ∀ x ∈ Ico (0 : ℝ) 1, P (x, 0) ∈ O) :
    ∃ B : ℝ × ℝ → M, IsAnnularBand (𝓡 2) B ∧ range B ⊆ O ∧
      ∃ δ > 0, ∀ q : ℝ × ℝ, |q.2| ≤ δ → B q = P q := by
  have hper' : ∀ s, Periodic (fun x => P (x, s)) 1 := fun s x => hper x s
  have hfract : ∀ x : ℝ, Int.fract x ∈ Ico (0 : ℝ) 1 := fun x =>
    ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  -- the strip in which the map is a local diffeomorphism
  set W : Set (ℝ × ℝ) := {q | IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ P q ∧ P q ∈ O} with hW
  have hWf : ∀ x s, (Int.fract x, s) ∈ W → (x, s) ∈ W := fun x s h => by
    have h1 : P ∘ Prod.map (fun t : ℝ => t - ⌊x⌋) id = P := funext fun q => by
      have h2 := (hper' q.2).sub_int_mul_eq (x := q.1) ⌊x⌋
      rwa [mul_one] at h2
    have h2 := isLocalDiffeomorph_prodMap (σ := fun t => t - ⌊x⌋) (by fun_prop) contDiff_id
      (by simp) (by simp) (x, s)
    have h3 := h2.comp _ _ (show IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ P (x - ⌊x⌋, s) from h.1)
    rw [h1] at h3
    exact ⟨h3, congrFun h1 (x, s) ▸ h.2⟩
  obtain ⟨r, hr, hrP⟩ := exists_pos_forall_mem_strip (isOpen_iff_eventually.2 fun q hq => by
      refine Eventually.and ?_ (hq.1.contMDiffAt.continuousAt.eventually_mem (hO.mem_nhds hq.2))
      obtain ⟨Φ, hΦ, he⟩ := hq.1
      exact eventually_of_mem (Φ.open_source.mem_nhds hΦ) fun p hp => ⟨Φ, hp, he⟩) hWf
    fun x => hWf x 0 ⟨hP _ (hfract x), hPO _ (hfract x)⟩
  -- the strip in which it is injective modulo the period
  let Q : AddCircle (1 : ℝ) × ℝ → M := fun z => (hper' z.2).lift z.1
  have hQ : ∀ q : ℝ × ℝ, Q (q.1, q.2) = P q := fun q => (hper' q.2).lift_coe q.1
  have hrep : ∀ a : AddCircle (1 : ℝ), ∃ x ∈ Ico (0 : ℝ) 1, ↑x = a := fun a => by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
    refine ⟨_, hfract x, QuotientAddGroup.eq.2 ⟨⌊x⌋, ?_⟩⟩
    rw [neg_add_eq_sub, Int.self_sub_fract]
    simp
  obtain ⟨ρ, hρ, hρP⟩ : ∃ ρ > 0, ∀ p q : ℝ × ℝ, |p.2| < ρ → |q.2| < ρ → P p = P q →
      p.2 = q.2 ∧ ∃ m : ℤ, q.1 = p.1 + m := by
    have hπ : IsOpenQuotientMap (Prod.map (fun x : ℝ => (x : AddCircle (1 : ℝ))) (id : ℝ → ℝ)) :=
      QuotientAddGroup.isOpenQuotientMap_mk.prodMap .id
    have hQP : Q ∘ Prod.map (fun x : ℝ => (x : AddCircle (1 : ℝ))) id = P := funext hQ
    obtain ⟨U, hU, hUi⟩ := InjOn.exists_mem_nhdsSet (f := Q) (s := univ ×ˢ {0}) (by
      rintro ⟨a, s⟩ ⟨-, rfl⟩ ⟨b, s'⟩ ⟨-, rfl⟩ h
      obtain ⟨x, hx, rfl⟩ := hrep a
      obtain ⟨y, hy, rfl⟩ := hrep b
      exact congrArg (fun x : ℝ => ((x : AddCircle (1 : ℝ)), (0 : ℝ))) (hinj hx hy h))
      (isCompact_univ.prod isCompact_singleton) (by
      rintro ⟨a, s⟩ ⟨-, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hrep a
      exact (hπ.continuousAt_comp_iff (x := (x, 0))).1
        (hQP ▸ (hP x hx).contMDiffAt.continuousAt)) (by
      rintro ⟨a, s⟩ ⟨-, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hrep a
      obtain ⟨Φ, hΦ, he⟩ := hP x hx
      refine ⟨_, hπ.isOpenMap.image_mem_nhds (Φ.open_source.mem_nhds hΦ), ?_⟩
      rintro - ⟨p, hp, rfl⟩ - ⟨q, hq, rfl⟩ h
      exact congrArg _ (he.injOn_iff.2 Φ.injOn hp hq ((hQ p).symm.trans (h.trans (hQ q)))))
    obtain ⟨V, hV, hV0, hVU⟩ := mem_nhdsSet_iff_exists.1 hU
    obtain ⟨u, v, -, hv, hu, hv0, huv⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton hV hV0
    obtain ⟨ρ, hρ, hρv⟩ := Metric.isOpen_iff.1 hv 0 (hv0 rfl)
    have hmem : ∀ q : ℝ × ℝ, |q.2| < ρ → ((q.1 : AddCircle (1 : ℝ)), q.2) ∈ U := fun q hq =>
      hVU (huv ⟨hu (mem_univ _), hρv (by simpa using hq)⟩)
    refine ⟨ρ, hρ, fun p q hp hq h => ?_⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1
      (hUi (hmem p hp) (hmem q hq) ((hQ p).trans (h.trans (hQ q).symm)))
    obtain ⟨m, hm⟩ := QuotientAddGroup.eq.1 h1
    refine ⟨h2, m, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hm
    linarith
  obtain ⟨τ, hτ, hτd, hτ1, hτ2⟩ := exists_squash (half_pos (lt_min hr hρ))
    (half_lt_self (lt_min hr hρ))
  have hm := isLocalDiffeomorph_prodMap contDiff_id hτ (fun t => by simp) fun t => (hτd t).ne'
  refine ⟨P ∘ Prod.map id τ, isAnnularBand_of_isLocalDiffeomorph (fun q => (hm q).comp _ _
    (hrP _ _ ((hτ2 _).le.trans (min_le_left _ _))).1) (fun x s => hper x _) fun p q h => ?_, ?_,
    _, half_pos (lt_min hr hρ), fun q hq => congrArg P (Prod.ext rfl (hτ1 _ hq))⟩
  · obtain ⟨h1, h2⟩ := hρP _ _ ((hτ2 _).trans_le (min_le_right _ _))
      ((hτ2 _).trans_le (min_le_right _ _)) h
    exact ⟨(strictMono_of_deriv_pos hτd).injective h1, h2⟩
  · rintro - ⟨q, rfl⟩
    exact (hrP _ _ ((hτ2 _).le.trans (min_le_left _ _))).2

end FurtherProofs.FloerNaturality

end
