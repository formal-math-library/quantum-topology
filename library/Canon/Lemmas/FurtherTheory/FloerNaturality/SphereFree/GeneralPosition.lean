/-
General position of points along complex lines and in smooth families of complex structures.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.SurfaceFamily
import Canon.Lemmas.FloerAnalysis.Diag.GeneralPosition.Dense
import Canon.Lemmas.FloerAnalysis.Diag.GeneralPosition.Family

/-!
# General position in smooth families of complex structures

Points that are not in general position get there when they move along a complex line that leads
to points in general position, as the determinants of the forms have isolated zeros on it.  The
charts with the parameter of a smooth family of complex structures are coordinates of the family,
so points in general position for one structure are so for all nearby ones.

## Main results

* `FurtherTheory.FloerNaturality.exists_forall_add_smul_mem_goodPositions`: the complex lines.
* `FurtherTheory.FloerNaturality.IsSurfaceFamily.hasFamilyCharts`: coordinates of the family.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module RiemannSurface FloerAnalysis FloerAnalysis.Beltrami
  FloerAnalysis.Diag

noncomputable section

namespace FurtherTheory.FloerNaturality

section Line

variable {R : Type*} [TopologicalSpace R] [ChartedSpace ℂ R] [RiemannSurface R] {d : ℕ}
  {ι : Type*} {e : ι → atlas ℂ R} {B : ι → Set ℂ} {C : Set (Fin d → ι)}

/-- From every position of a box a complex line leads to good positions at once. -/
theorem exists_forall_add_smul_mem_goodPositions [Finite ι]
    (b : Basis (Fin d) ℂ (holomorphicOneForms R)) (hB : ∀ i, IsOpen (B i) ∧ Convex ℝ (B i))
    (hsub : ∀ i, B i ⊆ (e i).1.target) {p q : ι → ℂ} (hp : ∀ i, p i ∈ B i)
    (hq : q ∈ goodPositions e B C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Ioc 0 ε, p + s • (q - p) ∈ goodPositions e B C := by
  rw [mem_goodPositions_iff b hsub] at hq
  set L : ℂ → ι → ℂ := fun τ i => p i + τ * (q - p) i with hL
  set Ω : Set ℂ := {τ | ∀ i, L τ i ∈ B i}
  have hΩo : IsOpen Ω := (isOpen_setOf_forall_mem_box fun i => (hB i).1).preimage
    (by fun_prop : Continuous L)
  have hΩc : Convex ℝ Ω := fun x hx y hy s t hs ht hst i => by
    have h := (hB i).2 (hx i) (hy i) hs ht hst
    convert h using 1
    have hst' : (s : ℂ) + t = 1 := by exact_mod_cast hst
    simp only [L, Complex.real_smul]
    linear_combination (-(p i)) * hst'
  have h0 : (0 : ℂ) ∈ Ω := fun i => by simpa [L] using hp i
  have h1 : (1 : ℂ) ∈ Ω := fun i => by simpa [L] using hq.1 i
  set g : ℂ → ℂ := fun τ => ∏ c ∈ C.toFinite.toFinset, positionDet b e c (L τ)
  have hgd : DifferentiableOn ℂ g Ω := DifferentiableOn.fun_finsetProd fun c _ =>
    differentiableOn_positionDet_line b hsub c p (q - p)
  have hg1 : g 1 ≠ 0 := Finset.prod_ne_zero_iff.2 fun c hc => by
    simpa [L] using hq.2 c (C.toFinite.mem_toFinset.1 hc)
  have hne : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), g τ ≠ 0 :=
    (hgd.analyticAt (hΩo.mem_nhds h0)).eventually_eq_zero_or_eventually_ne_zero.resolve_left
      fun h => hg1 ((hgd.analyticOnNhd hΩo).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        hΩc.isPreconnected h0 h h1)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 hne)
  refine ⟨min (r / 2) 1, lt_min (half_pos hr) one_pos, fun s hs => ?_⟩
  have hs1 : s ≤ 1 := hs.2.trans (min_le_right _ _)
  have hsr : s < r := (hs.2.trans (min_le_left _ _)).trans_lt (half_lt_self hr)
  have hsΩ : (s : ℂ) ∈ Ω := by
    have h := hΩc h0 h1 (sub_nonneg.2 hs1) hs.1.le (sub_add_cancel 1 s)
    simpa [Complex.real_smul] using h
  have hLs : p + s • (q - p) = L s := funext fun i => by simp [L, Complex.real_smul]
  rw [hLs, mem_goodPositions_iff b hsub]
  refine ⟨hsΩ, fun c hc =>
    Finset.prod_ne_zero_iff.1 (hball s ?_ ?_) c (C.toFinite.mem_toFinset.2 hc)⟩
  · simpa [abs_of_pos hs.1] using hsr
  · exact Complex.ofReal_ne_zero.2 hs.1.ne'

end Line

namespace IsSurfaceFamily

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {R : ℝ → Type*} [∀ t, TopologicalSpace (R t)] [∀ t, ChartedSpace ℂ (R t)]
  {h : ∀ t, S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R t}

/-- A smooth family of complex structures has coordinates of the family. -/
theorem hasFamilyCharts (hh : IsSurfaceFamily univ h) :
    Diag.HasFamilyCharts fun t => (h t).toHomeomorph := fun t₀ p₀ => by
  obtain ⟨J, V, φ, ht₀, -, hp₀, hφ, hol⟩ := hh.exists_isFamilyChart isOpen_univ (mem_univ t₀) p₀
  refine ⟨hφ.toFibred, ⟨fun _ _ => rfl, fun t p hp => ?_, fun t z hz => ?_⟩, ht₀, hp₀⟩
  · refine (hol t hp.1).mdifferentiableAt ((hφ.isOpen_domain.preimage
      (h t).symm.continuous).mem_nhds ?_)
    exact mem_preimage.2 (((h t).symm_apply_apply p).symm ▸ hp.2)
  · have ht : t ∈ J := hφ.mem_times hz
    obtain ⟨p, hp, rfl⟩ : ∃ p ∈ V, φ t p = z := ⟨_, hφ.inv_mem hz, hφ.apply_inv hz⟩
    obtain ⟨hL, hLz, hLb⟩ := exists_mfderiv_eq_mul hφ ht (hol t ht) hp
    have hinv : (h t).symm (h t p) = p := (h t).symm_apply_apply p
    set F : R t → ℂ := fun q => φ t ((h t).symm q) with hF
    set G : ℂ → R t := fun w => h t (hφ.inv t w) with hG
    have hFp : F (h t p) = φ t p := congrArg (φ t) hinv
    have hGd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) G (φ t p) :=
      (((h t).contMDiff _).comp (φ t p) (ContMDiffAt.comp (g := fun y : ℝ × ℂ => hφ.inv y.1 y.2)
        (φ t p) (hφ.contMDiffOn_inv.contMDiffAt (hφ.toFibred.open_target.mem_nhds hz))
          (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt)).mdifferentiableAt (by simp)
    have hev : G ∘ F =ᶠ[𝓝 (h t p)] id := by
      filter_upwards [(hφ.isOpen_domain.preimage (h t).symm.continuous).mem_nhds
        (mem_preimage.2 (hinv.symm ▸ hp))] with q hq
      exact (congrArg (h t) (hφ.inv_apply ht hq)).trans ((h t).apply_symm_apply q)
    have h1 := mfderiv_comp (h t p) (g := G) (f := F) (by rw [hFp]; exact hGd) hL
    rw [hev.mfderiv_eq, mfderiv_id, hFp] at h1
    refine mdifferentiableAt_of_dbarMap hGd (dbarMap_eq_zero_of_comp (ν := 0) (by simp)
      (hLb.trans (zero_mul _).symm) (M := ContinuousLinearMap.id ℝ ℂ) ?_ hLz fun ζ =>
        ContinuousLinearMap.ext_iff.1 h1 ζ)
    rw [zero_mul]
    exact (dz_dbar_of_eq (a := 1) fun ζ => by simp).2

end IsSurfaceFamily

end FurtherTheory.FloerNaturality
