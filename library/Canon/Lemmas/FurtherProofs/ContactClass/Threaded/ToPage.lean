/-
An isotopy that pushes an unfolded set to a page of an open book.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.CommonGerm.GermIsotopy
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.Unfolded

/-!
# Unfolded sets lie on a page after an isotopy

A compact set on which the angle of an open book is `exp (i φ)` for a small phase `φ` is pushed to
the page of angle `0` by the page turn, if this does not fold it.  By isotopy extension the push is
the end of an isotopy of the manifold.

## Main results

* `ContactClass.exists_isotopy_toPage`: the isotopy.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {B : Set M} {π : M → ℂ} {v : (x : M) → TangentSpace (𝓡 3) x} {φ : M → ℝ} {Γ : Set M}

/-- **An unfolded set is pushed to a page.**  Let `Γ` be a compact set on which the angle is
`exp (i φ)`, except on the binding and at points of the page of angle `π`, where `φ` is zero.  If
the part off these points is unfolded, an isotopy pushes it to the page of angle `0`.  The end of
the isotopy turns the angle near `Γ` by `-φ` and keeps the turning field along `Γ`, and the isotopy
fixes the points near `Γ` at which `φ` is zero. -/
theorem exists_isotopy_toPage (hv : IsTurningField B π v) (hΓ : IsCompact Γ)
    (hφ : ∀ᶠ x in 𝓝ˢ Γ, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ x) (hφ1 : ∀ q ∈ Γ, |φ q| < 1 / 2)
    (hφv : ∀ q ∈ Γ, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) φ q (v q)) = 0)
    (hP : IsUnfolded v (positivePart B π φ Γ))
    (hΓπ : ∀ q ∈ Γ, q ∈ B ∨ π q = Complex.exp (φ q * Complex.I) ∨ φ q = 0 ∧ π q = -1) :
    ∃ ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧
      (∀ q ∈ positivePart B π φ Γ, ψ 1 q ∉ B ∧ π (ψ 1 q) = 1) ∧
      (∀ᶠ x in 𝓝ˢ Γ, x ∉ B → ψ 1 x ∉ B ∧ π (ψ 1 x) = Complex.exp ((-φ x : ℝ) * Complex.I) * π x) ∧
      (∀ᶠ x in 𝓝ˢ Γ, φ x = 0 → ∀ t, ψ t x = x) ∧
      ∀ q ∈ Γ, mfderiv (𝓡 3) (𝓡 3) (ψ 1) q (v q) = v (ψ 1 q) := by
  obtain ⟨Θ, hΘ, hΘ0, hΘc, hΘadd, -, hΘB, hΘπ⟩ := hv.exists_flow
  let F : ℝ × M → M := fun p => Θ (-(p.1 * φ p.2)) p.2
  have hFat : ∀ p : ℝ × M, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ p.2 →
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ F p := fun p hp => by
    have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => -(p.1 * φ p.2)) p :=
      (contMDiffAt_fst.mul (hp.comp p contMDiffAt_snd)).neg
    exact hΘ.contMDiffAt.comp p (h1.prodMk contMDiffAt_snd)
  have hF : ∀ᶠ p in 𝓝ˢ (Icc (0 : ℝ) 1 ×ˢ Γ),
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ F p :=
    ((continuous_snd.tendsto_nhdsSet fun _ h => h.2).eventually hφ).mono hFat
  have hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (fun x => F (s, x)) Γ := by
    intro s hs q hq q' hq' he
    replace he : Θ (-(s * φ q)) q = Θ (-(s * φ q')) q' := he
    by_cases hqB : q ∈ B
    · by_cases hqB' : q' ∈ B
      · rwa [hΘB _ q hqB, hΘB _ q' hqB'] at he
      · exact absurd (by rwa [← he, hΘB _ q hqB]) (hΘπ _ q' hqB').1
    · by_cases hqB' : q' ∈ B
      · exact absurd (by rwa [he, hΘB _ q' hqB']) (hΘπ _ q hqB).1
      have h1 := abs_lt.1 (hφ1 q hq)
      have h2 := abs_lt.1 (hφ1 q' hq')
      have hpi := Real.pi_gt_three
      have hs1 : ∀ x : ℝ, -(1 / 2) < x → x < 1 / 2 →
          -(1 / 2) ≤ (1 - s) * x ∧ (1 - s) * x ≤ 1 / 2 := fun x h h' => by
        constructor <;> nlinarith [hs.1, hs.2]
      have hturn : ∀ x ∈ Γ, x ∉ B → π x = Complex.exp (φ x * Complex.I) →
          π (Θ (-(s * φ x)) x) = Complex.exp (((1 - s) * φ x : ℝ) * Complex.I) :=
        fun x _ hxB hx => by
          rw [(hΘπ _ x hxB).2, hx, ← Complex.exp_add]
          congr 1
          push_cast
          ring
      have hneg : ∀ x ∈ Γ, x ∉ B → π x = Complex.exp (φ x * Complex.I) → -(1 / 2) < φ x →
          φ x < 1 / 2 → π (Θ (-(s * φ x)) x) ≠ -1 := fun x hx hxB hxπ h h' h0 => by
        have h6 := hs1 _ h h'
        refine exp_mul_I_ne_neg (a := (1 - s) * φ x) (b := 0)
          (abs_lt.2 ⟨by linarith [h6.1], by linarith [h6.2]⟩) ?_
        rw [← hturn x hx hxB hxπ, h0]
        simp
      rcases (hΓπ q hq).resolve_left hqB with h3 | ⟨h3, h3'⟩ <;>
        rcases (hΓπ q' hq').resolve_left hqB' with h4 | ⟨h4, h4'⟩
      · have h5 : (1 - s) * φ q = (1 - s) * φ q' := by
          refine eq_of_exp_mul_I_eq ?_ (by rw [← hturn q hq hqB h3, ← hturn q' hq' hqB' h4, he])
          have h6 := hs1 _ h1.1 h1.2
          have h7 := hs1 _ h2.1 h2.2
          exact abs_lt.2 ⟨by linarith [h6.1, h7.2], by linarith [h6.2, h7.1]⟩
        have h8 : Θ (s * φ q' - s * φ q) q = q' := by
          rw [sub_eq_add_neg, hΘadd, he, ← hΘadd, add_neg_cancel, hΘ0]
        have h9 := hP (fun r => Θ r q) (hΘc q) (by simpa [hΘ0] using ⟨hq, hqB, h3⟩)
          (s * φ q' - s * φ q) ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
          (by simpa [h8] using ⟨hq', hqB', h4⟩)
        simpa [h8, hΘ0] using h9.symm
      · exact (hneg q hq hqB h3 h1.1 h1.2 (by rw [he, h4, mul_zero, neg_zero, hΘ0, h4'])).elim
      · exact (hneg q' hq' hqB' h4 h2.1 h2.2 (by rw [← he, h3, mul_zero, neg_zero, hΘ0, h3'])).elim
      · rwa [h3, h4, mul_zero, neg_zero, hΘ0, hΘ0] at he
  have hder : ∀ s, ∀ x ∈ Γ, ∀ w : TangentSpace (𝓡 3) x,
      mfderiv (𝓡 3) (𝓡 3) (fun y => F (s, y)) x w =
        mfderiv (𝓡 3) (𝓡 3) (Θ (-(s * φ x))) x
          (w - (s * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) φ x w)) • v x) := by
    intro s x hx w
    have hφx := ((hφ.self_of_nhdsSet x hx).mdifferentiableAt (by simp)).hasMFDerivAt
    have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => -(s * φ y)) x
        (-(s • mfderiv (𝓡 3) 𝓘(ℝ, ℝ) φ x)) := (hφx.const_smul s).neg
    have h2 := h1.prodMk (hasMFDerivAt_id x)
    have h3 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) (fun p : ℝ × M => Θ p.1 p.2)
        (-(s * φ x), x) := hΘ.contMDiffAt.mdifferentiableAt (by simp)
    have h4 := DFunLike.congr_fun (HasMFDerivAt.comp (f := fun y : M => (-(s * φ y), y))
      (g := fun p : ℝ × M => Θ p.1 p.2) x h3.hasMFDerivAt h2).mfderiv w
    refine h4.trans ((mfderiv_prod_eq_add_apply h3).trans ?_)
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 3) (𝓡 3) (Θ (-(s * φ x))) x
    let a : ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) φ x w
    let u : EuclideanSpace ℝ (Fin 3) := v x
    let z : EuclideanSpace ℝ (Fin 3) := w
    have h5 : D u = v (Θ (-(s * φ x)) x) := mfderiv_flow_apply hΘ hΘ0 hΘc hΘadd _ x
    have h6 := DFunLike.congr_fun (hΘc x (-(s * φ x))).mfderiv (-(s * a))
    have h7 : D (z - (s * a) • u) = (-(s * a)) • D u + D z := by
      rw [map_sub, map_smul, neg_smul]
      abel
    refine Eq.trans (congrArg (· + D z) ?_) h7.symm
    rw [h5]
    exact h6
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ Γ,
      Bijective (mfderiv (𝓡 3) (𝓡 3) (fun y => F (s, y)) x) := by
    intro s _ x hx
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 3) (𝓡 3) (fun y => F (s, y)) x
    have hD : Injective D := by
      refine (injective_iff_map_eq_zero D).2 fun w hw => ?_
      let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
        mfderiv (𝓡 3) (𝓡 3) (Θ (-(s * φ x))) x
      let d : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) φ x
      let u : EuclideanSpace ℝ (Fin 3) := v x
      have h1 : A (w - (s * d w) • u) = 0 := (hder s x hx w).symm.trans hw
      have hΘt : ∀ t, ContMDiff (𝓡 3) (𝓡 3) ∞ (Θ t) := fun t =>
        hΘ.comp (contMDiff_const.prodMk contMDiff_id)
      have h2 : ∀ z, mfderiv (𝓡 3) (𝓡 3) (Θ (s * φ x)) (Θ (-(s * φ x)) x) (A z) = z := fun z => by
        have h3 := mfderiv_comp_apply x ((hΘt (s * φ x)).mdifferentiableAt (by simp))
          ((hΘt (-(s * φ x))).mdifferentiableAt (by simp)) z
        rw [show Θ (s * φ x) ∘ Θ (-(s * φ x)) = id from funext fun y => by
          rw [comp_apply, ← hΘadd, add_neg_cancel, hΘ0, id], mfderiv_id] at h3
        exact h3.symm
      have h4 : w - (s * d w) • u = 0 := by
        rw [← h2 (w - (s * d w) • u), h1]
        exact map_zero _
      have h5 : d w = 0 := by
        have h6 := congrArg d (sub_eq_zero.1 h4)
        rwa [map_smul, show d u = 0 from hφv x hx, smul_zero] at h6
      rwa [h5, mul_zero, zero_smul, sub_zero] at h4
    exact ⟨hD, (LinearMap.injective_iff_surjective
      (f := (D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)))).1 hD⟩
  obtain ⟨ψ, r, hψ, -, hr0, hr1, hr, hψF⟩ := Manifold.exists_isotopy_extending_germ hΓ isOpen_univ
    hF (Eventually.of_forall fun x => by simp [F, hΘ0]) hinj hd fun _ _ _ _ => mem_univ _
  refine ⟨ψ, hψ, fun q hq => ?_, hψF.mono fun x hx hxB => ?_,
    hψF.mono fun x hx h0 t => by rw [hx]; simp [F, h0, hΘ0], fun q hq => ?_⟩
  · rw [hψF.self_of_nhdsSet q hq.1, hr1]
    obtain ⟨h1, h2⟩ := hΘπ (-(1 * φ q)) q hq.2.1
    refine ⟨h1, h2.trans ?_⟩
    rw [hq.2.2, ← Complex.exp_add]
    simp
  · rw [hx, hr1]
    exact one_mul (φ x) ▸ hΘπ (-(1 * φ x)) x hxB
  · have h1 : ψ 1 =ᶠ[𝓝 q] fun y => F (1, y) :=
      (hψF.filter_mono (nhds_le_nhdsSet hq)).mono fun x hx => by rw [hx, hr1]
    rw [h1.mfderiv_eq, h1.eq_of_nhds, hder 1 q hq, hφv q hq, mul_zero, zero_smul, sub_zero]
    exact mfderiv_flow_apply hΘ hΘ0 hΘc hΘadd _ q

end FurtherProofs.ContactClass
