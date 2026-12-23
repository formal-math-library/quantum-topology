/-
Balls with regular levels are made straight by height preserving diffeomorphisms, also along
paths.
-/
import Canon.Lemmas.HandleCalculus.Gamma4.LevelTransport
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Levels.Open

/-!
# Straightening at regular levels

Diffeomorphisms keeping all heights keep tangencies with their signs, regular levels, sheets and
validity. Along a path of balls with regular levels such diffeomorphisms, depending smoothly on
time and amount, make every ball straight in one width, and keep straight, in a width independent
of the amount, a ball which is straight already.

## Main results

* `HandleCalculus.Gamma4.isTangency_image_of_height`, `HandleCalculus.Gamma4.IsValid.image`
* `HandleCalculus.Gamma4.exists_straight_family`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

variable {A : Finset ℝ} {B : Set (ℂ × ℝ)}

/-- The inverse of a height preserving diffeomorphism preserves heights. -/
theorem symm_snd_of_height {L : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hL : ∀ p, (L p).2 = p.2) (p : ℂ × ℝ) :
    (L.symm p).2 = p.2 := by
  rw [← hL (L.symm p), L.apply_symm_apply]

/-- Tangencies are carried along by height preserving diffeomorphisms, with their signs. -/
theorem isTangency_image_of_height {L : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hL : ∀ p, (L p).2 = p.2)
    {x : ℂ × ℝ} {τ : ℝ} (h : IsTangency B x τ) : IsTangency (L '' B) (L x) τ := by
  obtain ⟨φ, rfl, hx, hh, hτ⟩ := h
  rw [← image_trans, isTangency_image_iff]
  have e : ∀ p, ballFun (φ.trans L) p = ballFun φ (L.symm p) := fun p => rfl
  have hLs : ContDiff ℝ ∞ L.symm := L.symm.contDiff
  have hd : HasFDerivAt (fun p => ballFun φ (L.symm p))
      ((fderiv ℝ (ballFun φ) x).comp (fderiv ℝ L.symm (L x))) (L x) := by
    have h1 : HasFDerivAt (ballFun φ) (fderiv ℝ (ballFun φ) x) (L.symm (L x)) := by
      rw [L.symm_apply_apply]
      exact ((contDiff_ballFun φ).differentiable (by simp) x).hasFDerivAt
    exact h1.comp (L x) (hLs.differentiable (by simp) (L x)).hasFDerivAt
  have hsnd : ∀ v, (fderiv ℝ L.symm (L x) v).2 = v.2 := fun v => by
    have h1 := (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp (L x)
      (hLs.differentiable (by simp) (L x)).hasFDerivAt
    have h2 : HasFDerivAt (Prod.snd ∘ L.symm) (ContinuousLinearMap.snd ℝ ℂ ℝ) (L x) :=
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℂ) (F := ℝ) (p := L x)).congr_of_eventuallyEq
        (.of_forall fun p => symm_snd_of_height hL p)
    exact DFunLike.congr_fun (h1.unique h2) v
  have key : ∀ v, fderiv ℝ (ballFun (φ.trans L)) (L x) v =
      v.2 * fderiv ℝ (ballFun φ) x (0, 1) := fun v => by
    rw [show ballFun (φ.trans L) = fun p => ballFun φ (L.symm p) from funext e, hd.fderiv,
      ContinuousLinearMap.comp_apply]
    set u := fderiv ℝ L.symm (L x) v with hu
    rw [show u = (u.1, 0) + u.2 • ((0 : ℂ), (1 : ℝ)) by simp, map_add, map_smul, hh, zero_add,
      smul_eq_mul, hu, hsnd]
  refine ⟨?_, fun a => by rw [key]; simp, by rw [key]; simpa using hτ⟩
  rw [e, L.symm_apply_apply]
  exact hx

/-- A tangency of the image comes from one. -/
theorem isTangency_of_image_of_height {L : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hL : ∀ p, (L p).2 = p.2)
    {y : ℂ × ℝ} {τ : ℝ} (h : IsTangency (L '' B) y τ) : IsTangency B (L.symm y) τ := by
  have := isTangency_image_of_height (symm_snd_of_height hL) h
  rwa [symm_image_image] at this

/-- Validity is kept by height preserving diffeomorphisms. -/
theorem IsValid.image {L : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hL : ∀ p, (L p).2 = p.2) (h : IsValid A B) :
    IsValid A (L '' B) := by
  refine ⟨fun a ha y τ hy hz => h.1 a ha _ τ (isTangency_of_image_of_height hL hy)
    (by rw [symm_snd_of_height hL]; exact hz), ?_⟩
  have hfr : L '' frontier B = frontier (L '' B) := L.toHomeomorph.image_frontier B
  rw [← hfr]
  rintro _ ⟨x, hx, rfl⟩ hxA
  rw [hL] at hxA
  obtain ⟨σ, hσ⟩ := h.2 x hx hxA
  refine ⟨σ, fun y hy τ hτ => ?_⟩
  rw [← image_sheet (fun p a _ => by rw [hL]) hfr hx hxA] at hy
  obtain ⟨q, hq, rfl⟩ := hy
  refine hσ q hq τ ?_
  have := isTangency_of_image_of_height hL hτ
  rwa [L.symm_apply_apply] at this

/-- **Straightening along a path.** Height preserving diffeomorphisms `L t s`, smooth in time and
amount, make the balls of a path with regular levels straight at amount one; a ball which is
straight stays straight for all amounts. -/
theorem exists_straight_family {Φ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hΦ : IsDiffeoPath Φ)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a ∈ A, IsRegularLevel (Φ t '' unitBall) a) :
    ∃ L : ℝ → ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ),
      ContDiff ℝ ∞ (fun q : ℝ × ℝ × (ℂ × ℝ) => L q.1 q.2.1 q.2.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × ℝ × (ℂ × ℝ) => (L q.1 q.2.1).symm q.2.2) ∧
      (∀ t p, L t 0 p = p) ∧ (∀ t s p, (L t s p).2 = p.2) ∧
      (∃ C, IsCompact C ∧ ∀ t s, ∀ p ∉ C, L t s p = p) ∧
      (∃ r > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ a ∈ A, ∀ (y : ℂ) (z : ℝ), |z - a| ≤ r →
        ((y, z) ∈ frontier (L t 1 '' (Φ t '' unitBall)) ↔
          (y, a) ∈ frontier (L t 1 '' (Φ t '' unitBall)))) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ w > 0,
        (∀ a ∈ A, ∀ (y : ℂ) (z : ℝ), |z - a| ≤ w →
          ((y, z) ∈ frontier (Φ t '' unitBall) ↔ (y, a) ∈ frontier (Φ t '' unitBall))) →
        ∃ w' > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ A, ∀ (y : ℂ) (z : ℝ), |z - a| ≤ w' →
          ((y, z) ∈ frontier (L t s '' (Φ t '' unitBall)) ↔
            (y, a) ∈ frontier (L t s '' (Φ t '' unitBall))) := by
  obtain ⟨K, hK, hKmem⟩ := hΦ.exists_compact (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  obtain ⟨r, σ, L, Li, hr, hσa, -, hL, hLi, hl, hr', h0, hz, hsupp, hsign⟩ :=
    exists_straightening hΦ.contDiff_ballFun A hK (fun t ht p hp => hKmem t ht p hp.le)
      fun t ht p hp hpA => by
        obtain ⟨a, ha⟩ := isRegularLevel_image_iff.1 (hreg t ht _ hpA) p.1 hp
        exact ⟨a, by rwa [fderiv_ballFun_path hΦ]⟩
  let D : ℝ → ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := fun t s =>
    { toEquiv := ⟨L t s, Li t s, hl t s, hr' t s⟩
      contMDiff_toFun :=
        (hL.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).contMDiff
      contMDiff_invFun :=
        (hLi.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).contMDiff }
  have hfr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ (y : ℂ) (z : ℝ),
      (y, z) ∈ frontier (D t s '' (Φ t '' unitBall)) ↔
        (y, z + s * σ z) ∈ frontier (Φ t '' unitBall) := by
    intro t ht s hs y z
    rw [← image_trans, frontier_image_unitBall, frontier_image_unitBall]
    show ballFun (Φ t) (Li t s (y, z)) = 0 ↔ _
    have h := (hsign t ht s hs (Li t s (y, z))).1
    rwa [hr', show (Li t s (y, z)).2 = z by rw [← hz t s, hr']] at h
  refine ⟨D, hL, hLi, h0, hz, hsupp, ⟨r, hr, fun t ht a ha y z hza => ?_⟩,
    fun t ht w hw hwa => ⟨min w r, lt_min hw hr, fun s hs a ha y z hza => ?_⟩⟩
  · rw [hfr t ht 1 ⟨zero_le_one, le_rfl⟩, hfr t ht 1 ⟨zero_le_one, le_rfl⟩, hσa a ha z hza,
      hσa a ha a (by simp [hr.le])]
    simp
  · rw [hfr t ht s hs, hfr t ht s hs, hσa a ha z (hza.trans (min_le_right _ _)),
      hσa a ha a (by simp [hr.le]), sub_self, mul_zero, add_zero]
    refine hwa a ha y _ ?_
    rw [show z + s * (a - z) - a = (1 - s) * (z - a) by ring, abs_mul,
      abs_of_nonneg (sub_nonneg.2 hs.2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hs.1])).trans
      (hza.trans (min_le_left _ _))

end HandleCalculus.Gamma4

end
