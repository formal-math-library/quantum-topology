/-
The cap beside a circle, and the cap seen from the side.
-/
import Canon.Knot.Standard
import Canon.Lemmas.FloerApplications.HaydenSundberg.ImageCobordism
import Canon.Lemmas.FloerApplications.HaydenSundberg.OpenSpaceMap
import Canon.Lemmas.Knot.Beside.Cobordism
import Canon.Lemmas.Knot.Translate
import Canon.Lemmas.Links3.Knot.CollarSlice
import Canon.Lemmas.Links3.Knot.HandleParts
import Canon.Lemmas.Links3.Knot.StandardCritical
import Canon.Published3.LinkCobordism.CriticalPoint

/-!
# The cap beside a circle, and the cap seen from the side

Three link cobordisms with one critical point of the time, of index `0`.

## Main results

* `Knot.hasMorseIndex_cap`: the cap.
* `Knot.exists_capBeside`: the cap with the cylinder over a circle beside it.
* `Knot.exists_sideCap`: the cap in the plane `x₁ = 0`; its slices are projected to segments.
-/

open scoped Manifold ContDiff Topology

open Diagram Set Filter Published3.LinkCobordism

noncomputable section

namespace Knot

variable {n₀ n₁ m : ℕ}
  {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- The time has no critical point on the cylinder over a link. -/
theorem fderiv_time_ne_zero_of_cylinder {V : Set (ℝ × ℝ)}
    {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} {q : ℝ × ℝ}
    {co : EuclideanSpace ℝ (Fin 3) × ℝ →
      ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)}
    (h : IsPositiveChart {p | p.1 ∈ K.carrier} co V φ) (hq : q ∈ V) :
    fderiv ℝ (fun r => (φ r).2) q ≠ 0 := by
  intro hc
  have hg : ContDiffAt ℝ ∞ (fun r : ℝ × ℝ => ((φ q).1, (φ q).2 + r.1)) 0 :=
    (contDiff_const.prodMk (contDiff_const.add contDiff_fst)).contDiffAt
  obtain ⟨ψ, hψ, hψ0, he⟩ := h.exists_eventuallyEq_comp hq hg
    (Eventually.of_forall fun r => h.mapsTo hq) (by simp)
  have h1 : HasFDerivAt (fun r : ℝ × ℝ => (φ q).2 + r.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) 0 :=
    hasFDerivAt_fst.const_add _
  have h2 : HasFDerivAt (fun r : ℝ × ℝ => (φ (ψ r)).2)
      ((0 : ℝ × ℝ →L[ℝ] ℝ).comp (fderiv ℝ ψ 0)) 0 := by
    have h3 := ((h.contDiffAt_time hq).differentiableAt (by simp)).hasFDerivAt
    rw [hc, ← hψ0] at h3
    exact h3.comp (0 : ℝ × ℝ) (hψ.differentiableAt (by simp)).hasFDerivAt
  have h4 := h1.unique (h2.congr_of_eventuallyEq (he.mono fun r hr => congrArg Prod.snd hr))
  simpa using DFunLike.congr_fun h4 (1, 0)

/-- A surface with a cylinder beside it has no critical points on the cylinder, and those on the
surface stay. -/
theorem LinkCobordism.isCriticalPoint_beside_iff {S : LinkCobordism L₀ L₁} (h : S.AvoidsLink K)
    {p : EuclideanSpace ℝ (Fin 3) × ℝ} :
    IsCriticalPoint (S.beside K h) p ↔ IsCriticalPoint S p := by
  constructor
  · rintro ⟨V, φ, hφ, q, hq, rfl, hc⟩
    rcases hφ.mapsTo hq with hm | hm
    · obtain ⟨W, ξ, hξ, hξ', r, hr, hrq⟩ := LinkCobordism.exists_chart_beside_left h hm
      exact ⟨W, ξ, hξ, r, hr, hrq, (hξ'.isCriticalPoint_iff hφ hr hq hrq.symm).1 hc⟩
    · obtain ⟨W, ξ, hξ, hξ', r, hr, hrq⟩ := LinkCobordism.exists_chart_beside_right h hm
      have hc' := (hξ'.isCriticalPoint_iff hφ hr hq hrq.symm).1 hc
      exact absurd (Manifold.isCriticalPoint_iff_fderiv.1 hc').2
        (fderiv_time_ne_zero_of_cylinder hξ hr)
  · rintro ⟨V, φ, hφ, q, hq, rfl, hc⟩
    obtain ⟨W, ξ, hξ, hξ', r, hr, hrq⟩ := LinkCobordism.exists_chart_beside_left h (hφ.mapsTo hq)
    exact ⟨W, ξ, hξ', r, hr, hrq, (hξ.isCriticalPoint_iff hφ hr hq hrq.symm).1 hc⟩

/-- The cap has one critical point, of index `0`. -/
theorem hasMorseIndex_cap :
    HasMorseIndex capCobordism (0, 1 / 2) 0 ∧
      ∀ p, IsCriticalPoint capCobordism p → p = (0, 1 / 2) := by
  constructor
  · obtain ⟨V, φ, hφ, q, hq, hp⟩ := capCobordism.exists_chart' (0, 1 / 2)
      ((mem_capCobordism_half_iff 0).2 rfl)
    have hc := (cap_critical_iff hφ hq).2 hp
    have h := hφ.morseIndex_of_hessian hq (fun x hx => hx.1) hc (by norm_num) (by norm_num)
      (cap_critical_hessian hφ hq hc)
    exact ⟨V, φ, hφ, q, hq, hp, h.1, h.2.trans (by norm_num)⟩
  · rintro _ ⟨V, φ, hφ, q, hq, rfl, hc⟩
    exact (cap_critical_iff hφ hq).1 (Manifold.isCriticalPoint_iff_fderiv.1 hc).2

/-- The cap with the cylinder over a circle beside it has one critical point, of index `0`. -/
theorem exists_capBeside :
    ∃ (n₀ n₁ : ℕ) (L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀)
      (L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁)
      (S : LinkCobordism L₀ L₁),
      S.carrier = capCarrier ∪ {p | p.1 ∈ (unknot.translate !₂[4, 0, 0]).carrier} ∧
        HasMorseIndex S (0, 1 / 2) 0 ∧ ∀ p, IsCriticalPoint S p → p = (0, 1 / 2) := by
  have hav : capCobordism.AvoidsLink (unknot.translate !₂[4, 0, 0]) := by
    rintro ⟨x, t⟩ ⟨-, h1⟩ h2
    obtain ⟨i, θ, rfl⟩ := Link.mem_carrier.1 h2
    have h3 : capProfile t ≤ 2 := by
      rcases le_total t 1 with ht | ht
      · exact capProfile_le_two ht
      · rw [capProfile_of_ge (by linarith)]; norm_num
    have h4 : (unknot.translate !₂[4, 0, 0] i θ) 0 = Real.cos θ + 4 := rfl
    have h5 := Real.neg_one_le_cos θ
    simp only [h4] at h1
    nlinarith [sq_nonneg ((unknot.translate !₂[4, 0, 0] i θ) 1)]
  refine ⟨_, _, _, _, capCobordism.beside _ hav, rfl, ?_, fun p hp => ?_⟩
  · obtain ⟨V, φ, hφ, hφ', q, hq, hp⟩ := LinkCobordism.exists_chart_beside_left hav
      (p := (0, 1 / 2)) ((mem_capCobordism_half_iff 0).2 rfl)
    have hc := (cap_critical_iff hφ hq).2 hp
    have h := hφ.morseIndex_of_hessian hq (fun x hx => hx.1) hc (by norm_num) (by norm_num)
      (cap_critical_hessian hφ hq hc)
    exact ⟨V, φ, hφ', q, hq, hp, h.1, h.2.trans (by norm_num)⟩
  · exact hasMorseIndex_cap.2 p ((LinkCobordism.isCriticalPoint_beside_iff hav).1 hp)

/-- Every non-degenerate critical point of the cap has index `0`. -/
theorem eq_zero_of_hasMorseIndex_cap {p : EuclideanSpace ℝ (Fin 3) × ℝ} {k : ℕ}
    (h : HasMorseIndex capCobordism p k) : k = 0 := by
  obtain ⟨V, φ, hφ, q, hq, -, hc, rfl⟩ := h
  have h1 := (Manifold.isCriticalPoint_iff_fderiv.1 hc.2.1).2
  exact (hφ.morseIndex_of_hessian hq (fun x hx => hx.1) h1 (by norm_num) (by norm_num)
    (cap_critical_hessian hφ hq h1)).2.trans (by norm_num)

/-- Every non-degenerate critical point of the cup has index `2`. -/
theorem eq_two_of_hasMorseIndex_cup {p : EuclideanSpace ℝ (Fin 3) × ℝ} {k : ℕ}
    (h : HasMorseIndex cupCobordism p k) : k = 2 := by
  obtain ⟨V, φ, hφ, q, hq, -, hc, rfl⟩ := h
  have h1 := (Manifold.isCriticalPoint_iff_fderiv.1 hc.2.1).2
  exact (hφ.morseIndex_of_hessian (u := -(1 / 2)) (w := -(1 / 2)) hq
    (fun x hx => ((mem_image_capFlip_iff x.1 x.2).1 hx).1) h1 (by norm_num) (by norm_num)
    fun v v' => (cup_critical_hessian hφ hq h1 v v').trans (by ring)).2.trans (by norm_num)

/-- The reflection of space that exchanges the last two coordinates. -/
private def flipSide : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 1 2)

private theorem flipSide_flipSide (x : EuclideanSpace ℝ (Fin 3)) : flipSide (flipSide x) = x := by
  ext i
  simp [flipSide, LinearIsometryEquiv.piLpCongrLeft_apply]

private theorem contDiff_flipSide : ContDiff ℝ ∞ flipSide :=
  flipSide.toContinuousLinearEquiv.contDiff

private theorem injective_mfderiv_flipSide (x : EuclideanSpace ℝ (Fin 3)) :
    Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      flipSide x) := by
  rw [mfderiv_eq_fderiv]
  have h : fderiv ℝ flipSide x = (flipSide.toContinuousLinearEquiv : _ →L[ℝ] _) :=
    flipSide.toContinuousLinearEquiv.fderiv
  rw [h]
  exact flipSide.injective

/-- The cap in the plane `x₁ = 0` has one critical point, of index `0`. -/
theorem exists_sideCap :
    ∃ (n₀ n₁ : ℕ) (L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀)
      (L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁)
      (S : LinkCobordism L₀ L₁),
      S.carrier = {p | p.1 1 = 0 ∧ p.1 0 ^ 2 + p.1 2 ^ 2 = capProfile p.2} ∧
        HasMorseIndex S (0, 1 / 2) 0 ∧ ∀ p, IsCriticalPoint S p → p = (0, 1 / 2) := by
  obtain ⟨S, hS, -⟩ := FarFloer.HaydenSundberg.exists_spaceMapOn capCobordism isOpen_univ
    isOpen_univ contDiff_flipSide.contDiffOn contDiff_flipSide.contDiffOn (mapsTo_univ _ _)
    (fun x _ => flipSide_flipSide x) (fun _ _ => mem_univ _)
    (L₀' := (unlink 0).map flipSide contDiff_flipSide.contMDiff flipSide.injective
      injective_mfderiv_flipSide)
    (L₁' := unknot.map flipSide contDiff_flipSide.contMDiff flipSide.injective
      injective_mfderiv_flipSide) (fun _ _ => rfl) (fun _ _ => rfl)
  set Φ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ :=
    fun p => (flipSide p.1, p.2) with hΦ
  have hΦΦ : ∀ p, Φ (Φ p) = p := fun p => Prod.ext (flipSide_flipSide p.1) rfl
  have hΦs : ContDiff ℝ ∞ Φ := (contDiff_flipSide.comp contDiff_fst).prodMk contDiff_snd
  have himg : Φ '' S.carrier = capCarrier := by
    rw [hS, ← image_comp]
    exact (image_congr fun p _ => hΦΦ p).trans (image_id _)
  have hchart : ∀ {V φ}, IsPositiveChart S.carrier S.coframe V φ →
      ∃ co, IsPositiveChart capCarrier co V (Φ ∘ φ) := fun h => ⟨_, himg ▸
    FarFloer.HaydenSundberg.isPositiveChart_comp_of_isOpen h isOpen_univ isOpen_univ
      (subset_univ _) hΦs.contDiffOn hΦs.contDiffOn (mapsTo_univ _ _) fun p _ => hΦΦ p⟩
  have h0 : Φ (0, 1 / 2) = (0, 1 / 2) := Prod.ext (map_zero flipSide) rfl
  refine ⟨_, _, _, _, S, ?_, ?_, ?_⟩
  · ext p
    rw [hS]
    constructor
    · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Φ p, ⟨h1, h2⟩, hΦΦ p⟩
  · obtain ⟨V, φ, hφ, q, hq, hp⟩ := S.exists_chart' (0, 1 / 2) (by
      rw [hS]
      exact ⟨(0, 1 / 2), (mem_capCobordism_half_iff 0).2 rfl, h0⟩)
    obtain ⟨co, hco⟩ := hchart hφ
    have hc := (cap_critical_iff hco hq).2 ((congrArg Φ hp).trans h0)
    have h := hco.morseIndex_of_hessian hq (fun x hx => hx.1) hc (by norm_num) (by norm_num)
      (cap_critical_hessian hco hq hc)
    exact ⟨V, φ, hφ, q, hq, hp, h.1, h.2.trans (by norm_num)⟩
  · rintro _ ⟨V, φ, hφ, q, hq, rfl, hc⟩
    obtain ⟨co, hco⟩ := hchart hφ
    have h := (cap_critical_iff hco hq).1 (Manifold.isCriticalPoint_iff_fderiv.1 hc).2
    rw [← hΦΦ (φ q)]
    exact (congrArg Φ h).trans h0

/-- Between the times `2 / 5` and `27 / 50` the cap in the plane `x₁ = 0` is a disc. -/
theorem nonempty_homeomorph_sidePart :
    Nonempty ({p : EuclideanSpace ℝ (Fin 3) × ℝ |
      (p.1 1 = 0 ∧ p.1 0 ^ 2 + p.1 2 ^ 2 = capProfile p.2) ∧
      p.2 ∈ Icc (2 / 5 : ℝ) (27 / 50) ∧ vertProj p.1 ∈ Metric.closedBall 0 (1 / 2)} ≃ₜ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  obtain ⟨e⟩ := nonempty_homeomorph_capPart
  refine ⟨((flipSide.toHomeomorph.prodCongr (Homeomorph.refl ℝ)).subtype fun p => ?_).trans e⟩
  refine and_congr_right fun h => and_congr_right fun ht => iff_of_true ?_ ?_
  · refine mem_closedBall_zero_iff.2 (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
    have h1 := h.2
    rw [capProfile_of_le (by linarith [ht.2])] at h1
    rw [norm_vertProj_sq, h.1]
    nlinarith [sq_nonneg (p.1 2), ht.2]
  · refine mem_closedBall_zero_iff.2 (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
    have h1 : p.1 0 ^ 2 + p.1 2 ^ 2 = capProfile p.2 := h.2
    rw [capProfile_of_le (by linarith [ht.2])] at h1
    rw [norm_vertProj_sq]
    show p.1 0 ^ 2 + p.1 2 ^ 2 ≤ _
    nlinarith [ht.2]

end Knot
