/-
Level links of a regular slab of a concordance.
-/
import Canon.Lemmas.Knot.Concordance.LevelLink
import Canon.Lemmas.Knot.Concordance.RaisingFlow
import Canon.Lemmas.Knot.CurveFamily

/-!
# Level links of a regular slab

Let `F` be a concordance in a normed space, or more generally a slab map (`Knot.IsSlabMap`)
over a set of heights containing `[a, b]`, whose height has no critical point with value in
`[a, b]`.  The raising flow of the slab (`Knot.IsAnnulusHeight.exists_raising_flow`) carries the
level `a` to the level `b`.  Pushed through `F`, it moves a level link at the height `a` through
level links to a level link at the height `b`; this is an isotopy which keeps the numbering of
the components.

## Main results

* `Knot.IsLevelLink.exists_isLevelLink_of_regular`: the flowed level link, the isotopy and the
  paths of the flow.
-/

open Set Filter Topology
open scoped NNReal ContDiff Manifold

noncomputable section

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ × ℝ → E × ℝ} {S : Set ℝ}

/-- **Level links of a regular slab.**  If the height of a slab map has no critical point with
value in `[a, b]`, a slab of its set of heights, a level link at the height `a` is carried by
the raising flow of the slab to a level link at the height `b`, which is isotopic to it with the
same numbering of the components; corresponding points of the lifts are joined by a path inside
the slab. -/
theorem IsLevelLink.exists_isLevelLink_of_regular (hF : IsSlabMap F S) {a b : ℝ}
    (hab : a ≤ b) (hS : Icc a b ⊆ S)
    (hreg : ∀ p, (F p).2 ∈ Icc a b → fderiv ℝ (fun p => (F p).2) p ≠ 0)
    {n : ℕ} {L : Link 𝓘(ℝ, E) E n} {γ : Fin n → ℝ → ℝ × ℝ} (h : IsLevelLink F a L γ) :
    ∃ (L' : Link 𝓘(ℝ, E) E n) (γ' : Fin n → ℝ → ℝ × ℝ), IsLevelLink F b L' γ' ∧
      L.IsotopicB L' ∧
      ∀ i s, ∃ δ : ℝ → ℝ × ℝ, Continuous δ ∧ (∀ r ∈ Icc (0 : ℝ) 1, (F (δ r)).2 ∈ Icc a b) ∧
        δ 0 = γ i s ∧ δ 1 = γ' i s := by
  set g : ℝ × ℝ → ℝ := fun p => (F p).2 with hgdef
  have hg : IsAnnulusHeight g := hF.isAnnulusHeight
  obtain ⟨ψ, hψ, hψ0, hψadd, hψdeck, hraise, hlower⟩ := hg.exists_raising_flow hreg
  have hFsm : ContDiff ℝ ∞ F := hF.contDiff
  have hgsm : ContDiff ℝ ∞ g := hg.contDiff
  have hba : 0 ≤ b - a := sub_nonneg.2 hab
  -- the lifts lie on the level `a`, and the flow raises them
  have hγa : ∀ i s, g (γ i s) = a := fun i s => by
    simp only [hgdef, h.apply i s]
  have hlevel : ∀ r ∈ Icc 0 (b - a), ∀ i s, g (ψ r (γ i s)) = a + r := fun r hr i s => by
    have := hraise (γ i s) r (hγa i s).ge hr.1 (by rw [hγa]; linarith [hr.2])
    rw [this, hγa]
  have hψinj : ∀ r, Function.Injective (ψ r) := fun r x y hxy => by
    have := congrArg (ψ (-r)) hxy
    rwa [← hψadd, ← hψadd, neg_add_cancel, hψ0, hψ0] at this
  have hψr : ∀ r, ContDiff ℝ ∞ (ψ r) := fun r =>
    hψ.comp (contDiff_const.prodMk contDiff_id)
  have hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => ψ q.1 (γ i q.2) := fun i =>
    hψ.comp (contDiff_fst.prodMk ((h.contDiff i).comp contDiff_snd))
  have hcr : ∀ r i, ContDiff ℝ ∞ fun s => ψ r (γ i s) := fun r i =>
    (hψr r).comp (h.contDiff i)
  -- the velocity of the lifts
  have hγne : ∀ i s, deriv (γ i) s ≠ 0 := fun i s => by
    obtain ⟨ρ, hρ, hρe⟩ := h.direction i s
    rw [hρe]
    refine smul_ne_zero hρ.ne' fun h0 => ?_
    exact hreg (γ i s) (by rw [show (F (γ i s)).2 = a from hγa i s]; exact ⟨le_rfl, hab⟩)
      ((hamiltonian_eq_zero_iff _ _).1 h0)
  have hcd : ∀ r i s, HasDerivAt (fun s => ψ r (γ i s)) (deriv (fun s => ψ r (γ i s)) s) s :=
    fun r i s => ((hcr r i).differentiable (by simp) s).hasDerivAt
  have hwne : ∀ r i s, deriv (fun s => ψ r (γ i s)) s ≠ 0 := fun r i s h0 => by
    have h1 : HasFDerivAt (ψ (-r)) (fderiv ℝ (ψ (-r)) (ψ r (γ i s))) (ψ r (γ i s)) :=
      ((hψr (-r)).differentiable (by simp) _).hasFDerivAt
    have h2 := h1.comp_hasDerivAt s (hcd r i s)
    have h3 : (ψ (-r) ∘ fun s => ψ r (γ i s)) = γ i := funext fun s => by
      show ψ (-r) (ψ r (γ i s)) = γ i s
      rw [← hψadd, neg_add_cancel, hψ0]
    rw [h3, h0, map_zero] at h2
    exact hγne i s h2.deriv
  have hwtan : ∀ r ∈ Icc 0 (b - a), ∀ i s,
      fderiv ℝ g (ψ r (γ i s)) (deriv (fun s => ψ r (γ i s)) s) = 0 := fun r hr i s => by
    have h1 : HasFDerivAt g (fderiv ℝ g (ψ r (γ i s))) (ψ r (γ i s)) :=
      (hgsm.differentiable (by simp) _).hasFDerivAt
    have h2 := h1.comp_hasDerivAt s (hcd r i s)
    have h3 : (g ∘ fun s => ψ r (γ i s)) = fun _ => a + r := funext fun s => hlevel r hr i s
    rw [h3] at h2
    exact h2.unique (hasDerivAt_const s (a + r))
  -- the family of curves
  set Γ : ℝ → Fin n → ℝ → E := fun u i s => (F (ψ (u * (b - a)) (γ i s))).1 with hΓ
  have hur : ∀ u ∈ Icc (0 : ℝ) 1, u * (b - a) ∈ Icc 0 (b - a) := fun u hu =>
    ⟨mul_nonneg hu.1 hba, by nlinarith [hu.2]⟩
  have hlevelS : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, (F (ψ (u * (b - a)) (γ i s))).2 ∈ S :=
    fun u hu i s => by
      rw [show (F (ψ (u * (b - a)) (γ i s))).2 = a + u * (b - a) from hlevel _ (hur u hu) i s]
      exact hS ⟨by linarith [(hur u hu).1], by linarith [(hur u hu).2]⟩
  have hΓsm : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Γ q.1 i q.2 := fun i =>
    contDiff_fst.comp (hFsm.comp (hψ.comp ((contDiff_fst.mul contDiff_const).prodMk
      ((h.contDiff i).comp contDiff_snd))))
  have hΓu : ∀ u i, ContDiff ℝ ∞ (Γ u i) := fun u i =>
    contDiff_fst.comp (hFsm.comp (hcr _ i))
  have hper : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, Function.Periodic (Γ u i) (2 * Real.pi) := by
    intro u _ i s
    obtain ⟨k, hk⟩ : ∃ k : ℤ, γ i (s + 2 * Real.pi) = γ i s + deck k :=
      hF.exists_eq_add_deck (by rw [h.snd_apply]; exact hS ⟨le_rfl, hab⟩)
        (by rw [h.apply, h.apply, L.periodic i s])
    show (F (ψ (u * (b - a)) (γ i (s + 2 * Real.pi)))).1 = (F (ψ (u * (b - a)) (γ i s))).1
    rw [hk, hψdeck, hF.apply_add_deck]
  have hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t, Γ u i s = Γ u j t →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro u hu i j s t hst
    have h2 : F (ψ (u * (b - a)) (γ i s)) = F (ψ (u * (b - a)) (γ j t)) :=
      Prod.ext hst ((hlevel _ (hur u hu) i s).trans (hlevel _ (hur u hu) j t).symm)
    obtain ⟨k, hk⟩ := hF.exists_eq_add_deck (hlevelS u hu i s) h2
    rw [← hψdeck] at hk
    have h3 := hψinj _ hk
    have h4 : L i s = L j t := by
      have := congrArg F h3
      rw [hF.apply_add_deck, h.apply, h.apply] at this
      exact congrArg Prod.fst this
    exact L.injective h4
  have hderiv : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, deriv (Γ u i) t ≠ 0 := fun u hu i t =>
    hF.deriv_fst_ne_zero (hcd (u * (b - a)) i t) (hwne _ i t) (hlevelS u hu i t) fun s =>
      (hlevel _ (hur u hu) i s).trans (hlevel _ (hur u hu) i t).symm
  -- the link at the top of the slab and its lifts
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨Link.ofContDiff (Γ 1) (hΓu 1) (hper 1 h1mem) (hderiv 1 h1mem) (hinj 1 h1mem),
    fun i s => ψ (b - a) (γ i s), ⟨fun i => hcr _ i, fun i s => ?_, fun p hp => ?_,
      fun i s => ?_⟩, ?_, fun i s => ?_⟩
  · refine Prod.ext ?_ ?_
    · simp only [Link.ofContDiff_apply, hΓ, one_mul]
    · have := hlevel (b - a) ⟨hba, le_rfl⟩ i s
      simp only [hgdef] at this
      rw [this]
      ring
  · -- every point of the level `b` is reached
    have hp' : g p = b := hp
    have h1 : g (ψ (-(b - a)) p) = a := by
      rw [hlower p (b - a) hp'.le hba (by rw [hp']; linarith), hp']
      ring
    obtain ⟨i, s, k, hk⟩ := h.surj _ h1
    refine ⟨i, s, k, ?_⟩
    rw [← hψdeck, ← hk, ← hψadd, add_neg_cancel, hψ0]
  · -- the direction of the flowed lifts
    set N : ℝ → ℝ := fun r => gradSq g (ψ r (γ i s)) with hN
    set Λ : ℝ → ℝ := fun r =>
      (deriv (fun s => ψ r (γ i s)) s).1 * fderiv ℝ g (ψ r (γ i s)) (0, 1) -
        (deriv (fun s => ψ r (γ i s)) s).2 * fderiv ℝ g (ψ r (γ i s)) (1, 0) with hΛ
    have hregr : ∀ r ∈ Icc 0 (b - a), fderiv ℝ g (ψ r (γ i s)) ≠ 0 := fun r hr =>
      hreg _ (by
        rw [show (F (ψ r (γ i s))).2 = a + r from hlevel r hr i s]
        exact ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    have hNpos : ∀ r ∈ Icc 0 (b - a), 0 < N r := fun r hr =>
      lt_of_le_of_ne (gradSq_nonneg _ _) fun h0 => hregr r hr ((gradSq_eq_zero_iff _ _).1 h0.symm)
    have hrep : ∀ r ∈ Icc 0 (b - a), deriv (fun s => ψ r (γ i s)) s =
        (Λ r / N r) • hamiltonian g (ψ r (γ i s)) := fun r hr =>
      eq_smul_hamiltonian (hregr r hr) (hwtan r hr i s)
    have hΛne : ∀ r ∈ Icc 0 (b - a), Λ r ≠ 0 := fun r hr h0 => by
      have := hrep r hr
      rw [h0, zero_div, zero_smul] at this
      exact hwne r i s this
    have hΛcont : Continuous Λ := by
      have hd : ∀ r, deriv (fun s => ψ r (γ i s)) s =
          fderiv ℝ (fun q : ℝ × ℝ => ψ q.1 (γ i q.2)) (r, s) (0, 1) := fun r => by
        have e1 : HasFDerivAt (fun q : ℝ × ℝ => ψ q.1 (γ i q.2))
            (fderiv ℝ (fun q : ℝ × ℝ => ψ q.1 (γ i q.2)) (r, s)) (r, s) :=
          ((hc i).differentiable (by simp) _).hasFDerivAt
        have e2 : HasDerivAt (fun s : ℝ => (r, s)) ((0 : ℝ), (1 : ℝ)) s :=
          (hasDerivAt_const s r).prodMk (hasDerivAt_id s)
        exact (e1.comp_hasDerivAt s e2).deriv
      have hw : Continuous fun r => deriv (fun s => ψ r (γ i s)) s := by
        simp only [hd]
        exact (((hc i).continuous_fderiv (by simp)).comp
          (continuous_id.prodMk continuous_const)).clm_apply continuous_const
      have hpt : Continuous fun r => ψ r (γ i s) :=
        hψ.continuous.comp (continuous_id.prodMk continuous_const)
      have hdg : Continuous fun r => fderiv ℝ g (ψ r (γ i s)) :=
        (hgsm.continuous_fderiv (by simp)).comp hpt
      exact ((continuous_fst.comp hw).mul (hdg.clm_apply continuous_const)).sub
        ((continuous_snd.comp hw).mul (hdg.clm_apply continuous_const))
    have hΛ0 : 0 < Λ 0 := by
      obtain ⟨ρ, hρ, hρe⟩ := h.direction i s
      have e1 : deriv (fun s => ψ 0 (γ i s)) s = ρ • hamiltonian g (γ i s) := by
        rw [← hρe]
        congr 1
        funext s
        rw [hψ0]
      have e2 : Λ 0 = ρ * N 0 := by
        show (deriv (fun s => ψ 0 (γ i s)) s).1 * fderiv ℝ g (ψ 0 (γ i s)) (0, 1) -
          (deriv (fun s => ψ 0 (γ i s)) s).2 * fderiv ℝ g (ψ 0 (γ i s)) (1, 0) =
            ρ * gradSq g (ψ 0 (γ i s))
        rw [e1, hψ0]
        simp only [hamiltonian, gradSq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [e2]
      exact mul_pos hρ (hNpos 0 ⟨le_rfl, hba⟩)
    have hΛpos : 0 < Λ (b - a) := by
      by_contra hcon
      rw [not_lt] at hcon
      obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hba hΛcont.continuousOn ⟨hcon, hΛ0.le⟩
      exact hΛne r hr hr0
    exact ⟨Λ (b - a) / N (b - a), div_pos hΛpos (hNpos _ ⟨hba, le_rfl⟩), hrep _ ⟨hba, le_rfl⟩⟩
  · -- the isotopy
    refine Link.isotopic_of_curveFamily L _ Γ hΓsm hper hderiv hinj (fun i t => ?_)
      fun i t => rfl
    simp only [hΓ, zero_mul, hψ0, h.apply]
  · -- the paths
    refine ⟨fun r => ψ (r * (b - a)) (γ i s), hψ.continuous.comp
      ((continuous_id.mul continuous_const).prodMk continuous_const), fun r hr => ?_, ?_, ?_⟩
    · rw [show (F (ψ (r * (b - a)) (γ i s))).2 = a + r * (b - a) from hlevel _ (hur r hr) i s]
      have := hur r hr
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · simp only [zero_mul, hψ0]
    · simp only [one_mul]

end Knot
