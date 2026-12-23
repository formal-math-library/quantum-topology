/-
Limits of polar maps by holomorphic maps of their curves.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.JoinLimit
import Canon.Lemmas.GromovWitten.VirtualClass.RootLimit
import Canon.Lemmas.RiemannSurface.InjectiveMap
import Canon.Lemmas.RiemannSurface.InjectiveMaps

/-!
# Limits by holomorphic maps

Nodal curves are near another one when a holomorphic map is injective off discs at the nodes and
leaves out necks.  Polar maps tend to a polar map when their curves do so by holomorphic maps, the
values of the polar maps converge, and the derivatives of the roots at the poles agree in the limit.

## Main results

* `StableMappingClass.Moduli.exists_isCoordinateSystem_of_discs`: coordinates from discs.
* `StableMappingClass.Moduli.NodalCurve.isNearlyWithinBy_of_injOn`: near nodal curves.
* `GromovWitten.PolarMap.IsLimit.of_tendsto`: limits of polar maps.
-/

open Function Set OnePoint Metric Manifold Filter Topology StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint StableMappingClass.Recon
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace StableMappingClass.Moduli

/-- Coordinates given by disjoint embedded discs. -/
theorem exists_isCoordinateSystem_of_discs {X σ : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] {f : σ → ℂ → X} (hf : ∀ s, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (f s))
    (hi : ∀ s, Injective (f s)) (hd : Pairwise (Disjoint on fun s => f s '' closedBall 0 1)) :
    ∃ z : σ → OpenPartialHomeomorph X ℂ, IsCoordinateSystem (fun s => f s 0) z ∧
      ∀ s, ⇑(z s).symm = f s := by
  choose z hzs hzt hzf hz0 hzd hzd' using fun s =>
    RiemannSurfaceInjective.exists_chart isOpen_univ (hf s).mdifferentiableOn (hi s).injOn
  refine ⟨z, ⟨fun s => ⟨?_, hzs s ▸ mem_image_of_mem _ (mem_univ 0), hz0 s 0 (mem_univ 0),
    hzt s ▸ subset_univ _⟩, fun s t hst => ?_⟩, hzf⟩
  · exact OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
      (contMDiffOn_omega_of_mdifferentiableOn (z s).open_source (hzd s))
      (contMDiffOn_omega_of_mdifferentiableOn (z s).open_target (hzd' s))
  · simpa only [onFun, hzf] using hd hst

namespace NodalCurve

section Pieces

variable {n : ℕ} {C : NodalCurve n} {f : ℂ → C.carrier} {r s : ℝ}

/-- The branches are the ends of the nodes. -/
theorem mem_branchSet_iff {x : C.carrier} : x ∈ C.branchSet ↔ ∃ e ∈ C.nodePairs, x ∈ e := by
  simp only [branchSet, branch, nodePairs, mem_range, exists_exists_eq_and, Prod.exists,
    Bool.exists_bool, Sym2.mem_iff, Bool.false_eq_true, if_false, if_true, eq_comm (b := x)]

/-- An embedded annulus without special points. -/
theorem isNeck_image (hs : 0 < s) (hsr : s < r) (hf : ContinuousOn f {w | s ≤ ‖w‖ ∧ ‖w‖ ≤ r})
    (hi : InjOn f {w | s ≤ ‖w‖ ∧ ‖w‖ ≤ r})
    (hd : Disjoint (f '' {w | s ≤ ‖w‖ ∧ ‖w‖ ≤ r}) C.specialSet) :
    C.IsNeck (f '' sphere 0 r) (f '' sphere 0 s) (f '' {w | s ≤ ‖w‖ ∧ ‖w‖ ≤ r}) := by
  let ρ : unitInterval → ℝ := fun t => (1 - t) * r + t * s
  have hρ : ∀ t, s ≤ ρ t ∧ ρ t ≤ r := fun t => by
    have := t.2.1
    have := t.2.2
    constructor <;> simp only [ρ] <;> nlinarith
  have hn : ∀ x : Circle × unitInterval, ‖(ρ x.2 : ℂ) * x.1‖ = ρ x.2 := fun x => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hs.le.trans (hρ _).1)]
  have hmem : ∀ x : Circle × unitInterval, (ρ x.2 : ℂ) * x.1 ∈ {w : ℂ | s ≤ ‖w‖ ∧ ‖w‖ ≤ r} :=
    fun x => by
      rw [mem_ofPred_eq, hn]
      exact hρ x.2
  have hρi : ∀ t t', ρ t = ρ t' → t = t' := fun t t' h => Subtype.ext <| by
    have h1 : ((t : ℝ) - t') * (s - r) = 0 := by
      simp only [ρ] at h
      linear_combination h
    exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right (sub_ne_zero.2 hsr.ne))
  have hsurj : ∀ v : ℂ, s ≤ ‖v‖ → ‖v‖ ≤ r → ∃ x : Circle × unitInterval,
      (ρ x.2 : ℂ) * x.1 = v := fun v h1 h2 => by
    have hv : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hs.trans_le h1).ne'
    have hrs : 0 < r - s := sub_pos.2 hsr
    refine ⟨(⟨v / ‖v‖, mem_sphere_zero_iff_norm.2 ?_⟩, ⟨(r - ‖v‖) / (r - s), ?_, ?_⟩), ?_⟩
    · rw [norm_div, Complex.norm_real, norm_norm, div_self (hs.trans_le h1).ne']
    · exact div_nonneg (sub_nonneg.2 h2) hrs.le
    · exact (div_le_one hrs).2 (by linarith)
    · have h3 : ρ ⟨(r - ‖v‖) / (r - s), div_nonneg (sub_nonneg.2 h2) hrs.le,
          (div_le_one hrs).2 (by linarith)⟩ = ‖v‖ := by
        simp only [ρ]
        field_simp
        ring
      rw [h3]
      exact mul_div_cancel₀ v hv
  have hend : ∀ t (v : ℂ), ‖v‖ = ρ t → ∃ x : Circle × unitInterval, x.2 = t ∧
      (ρ x.2 : ℂ) * x.1 = v := fun t v hv => by
    obtain ⟨x, rfl⟩ := hsurj v (hv ▸ (hρ t).1) (hv ▸ (hρ t).2)
    exact ⟨x, hρi _ _ ((hn x).symm.trans hv), rfl⟩
  have h0 : ρ 0 = r := by simp [ρ]
  have h1 : ρ 1 = s := by simp [ρ]
  refine .inl ⟨⟨fun x => f (ρ x.2 * x.1), hf.comp_continuous (by fun_prop) hmem⟩, fun x y h => ?_,
    ?_, ?_, ?_, hd⟩
  · have h2 := hi (hmem x) (hmem y) h
    have h3 := hρi _ _ (((hn x).symm.trans (congrArg norm h2)).trans (hn y))
    refine Prod.ext (Subtype.ext ?_) h3
    rw [h3] at h2
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hs.trans_le (hρ y.2).1).ne') h2
  · refine Subset.antisymm (range_subset_iff.2 fun x => mem_image_of_mem _ (hmem x)) ?_
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨x, hx⟩ := hsurj v hv.1 hv.2
    exact ⟨x, congrArg f hx⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, mem_sphere_zero_iff_norm.2 (by rw [hn, show x.2 = 0 from hx, h0]), rfl⟩
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨x, hx, hxv⟩ := hend 0 v ((mem_sphere_zero_iff_norm.1 hv).trans h0.symm)
      exact ⟨x, hx, congrArg f hxv⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, mem_sphere_zero_iff_norm.2 (by rw [hn, show x.2 = 1 from hx, h1]), rfl⟩
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨x, hx, hxv⟩ := hend 1 v ((mem_sphere_zero_iff_norm.1 hv).trans h1.symm)
      exact ⟨x, hx, congrArg f hxv⟩

end Pieces

variable {n : ℕ} {C : NodalCurve n} {X ι : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [RiemannSurface X] {z : ι × Bool → OpenPartialHomeomorph X ℂ} {r ε : ℝ}

/-- **Nearness by a holomorphic map.** -/
theorem isNearlyWithinBy_of_injOn {h : X → C.carrier} {U : Set X} (hU : IsOpen U)
    (hK : core z r ⊆ U) (hh : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h U) (hi : InjOn h U) (hε : 0 ≤ ε)
    (hd : Disjoint (h '' core z r) C.branchSet) {neck : ι → Set C.carrier}
    (hn : ∀ k, C.unmarked.IsNeck (h '' rim (z (k, false)) r) (h '' rim (z (k, true)) r) (neck k) ∧
      neck k ∩ h '' core z r = h '' rim (z (k, false)) r ∪ h '' rim (z (k, true)) r)
    (hnd : Pairwise (Disjoint on neck)) (hc : h '' core z r ∪ ⋃ k, neck k = univ) :
    C.unmarked.IsNearlyWithinBy (Sum.elim z Fin.elim0) r ε h := by
  have hcore : core (Sum.elim z Fin.elim0 : (ι × Bool) ⊕ Fin 0 → _) r = core z r := by
    ext x
    exact ⟨fun hx s => hx (.inl s), fun hx s => s.rec (fun k => hx k) fun i => i.elim0⟩
  refine ⟨U, neck, Fin.elim0, hU, hcore ▸ hK, ?_, hi, ?_, ?_, ?_, fun i => i.elim0, ?_, ?_⟩
  · exact (contMDiffOn_real_of_mdifferentiableOn hU hh).of_le (by exact_mod_cast le_top)
  · rw [hcore]
    intro x hx
    exact (hasDilatationLE_of_isLocalDiffeomorphAt
      (isLocalDiffeomorphAt_of_injOn hU hh hi (hK hx))).mono Subset.rfl hε x rfl
  · rwa [hcore, specialSet_unmarked]
  · rw [hcore]
    exact hn
  · rintro (k | i) (k' | i') hkk
    · exact hnd fun h => hkk (congrArg _ h)
    · exact i'.elim0
    · exact i.elim0
    · exact i.elim0
  · rw [hcore, hc, univ_union]

/-- **Nearness by a biholomorphism** of curves without nodes. -/
theorem isNearlyWithinBy_of_bijective [IsEmpty ι] (hC : C.nodes = 0) {h : X → C.carrier}
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) (hb : Bijective h) (hε : 0 ≤ ε) :
    C.unmarked.IsNearlyWithinBy (Sum.elim z Fin.elim0) r ε h := by
  have : IsEmpty (Fin C.nodes × Bool) := by
    rw [hC]
    infer_instance
  have hcore : core z r = univ := eq_univ_of_forall fun x s => isEmptyElim s.1
  refine isNearlyWithinBy_of_injOn isOpen_univ (subset_univ _) hh.mdifferentiableOn hb.1.injOn hε
    ?_ (neck := isEmptyElim) isEmptyElim (fun k => isEmptyElim k) ?_
  · rw [branchSet, range_eq_empty]
    exact disjoint_empty _
  · rw [hcore, image_univ, hb.2.range_eq, univ_union]

end NodalCurve

end StableMappingClass.Moduli

namespace GromovWitten

/-- The derivative of a composite depends on the derivative only. -/
theorem curveDeriv_comp_congr {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] {A A' : ℂ → X} {h : X → Y}
    (hA : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) A 0) (hA' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) A' 0)
    (h0 : A 0 = A' 0) (hd : curveDeriv A 0 1 = curveDeriv A' 0 1)
    (hh : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) h (A 0)) :
    curveDeriv (fun u => h (A u)) 0 1 = curveDeriv (fun u => h (A' u)) 0 1 := by
  refine (curveDeriv_comp_at (f := A) hh hA 1).trans ?_
  refine Eq.trans ?_ (curveDeriv_comp_at (f := A') (f' := h) (h0 ▸ hh) hA' 1).symm
  rw [hd, h0]

/-- The derivative of a map with a multiple of the parameter. -/
theorem curveDeriv_comp_mul {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {F : ℂ → X}
    (hF : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F 0) (s : ℂ) :
    curveDeriv (fun u => F (s * u)) 0 1 = s * curveDeriv F 0 1 := by
  have hd : HasDerivAt (fun u : ℂ => s * u) s 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul s
  have h0 : s * 0 = 0 := mul_zero s
  have h := curveDeriv_comp_at (f := fun u : ℂ => s * u) (f' := F) (x := (0 : ℂ)) (by rwa [h0])
    hd.differentiableAt.mdifferentiableAt 1
  rw [h0] at h
  refine h.trans ?_
  have h1 : curveDeriv (fun u : ℂ => s * u) 0 1 = s := by
    rw [curveDeriv, mfderiv_eq_fderiv]
    exact (fderiv_eq_smul_deriv (1 : ℂ)).trans (by rw [hd.deriv, one_smul])
  rw [h1]
  simpa using (curveDeriv F 0).map_smul s (1 : ℂ)

variable {n : ℕ} {μ : Fin n → ℕ} {α : Type*} {l : Filter α} {R₁ R : ℝ} {P₀ : PolarMap μ}
  {D₀ : Fin n → ℂ → P₀.curve.carrier} {P : α → PolarMap μ}
  {D : ∀ a, Fin n → ℂ → (P a).curve.carrier}

/-- **Limits by holomorphic maps of curves.**  Let holomorphic maps `h a` show that the curves of
polar maps `P a` are near that of `P₀`.  If they carry poles to poles, with the derivatives of the
roots up to a factor near one, and if the values of `P a` tend to those of `P₀` near the poles, then
`P a` tends to `P₀`. -/
theorem PolarMap.IsLimit.of_tendsto (h1 : 1 ≤ R₁) (h2 : R₁ < R) (hD₀ : P₀.IsRoots R D₀)
    (hD : ∀ a, (P a).IsRoots R (D a))
    {z : Fin P₀.curve.nodes × Bool → OpenPartialHomeomorph P₀.curve.carrier ℂ}
    (hz : IsCoordinateSystem P₀.curve.branch z)
    {h : ∀ a, P₀.curve.carrier → (P a).curve.carrier}
    (hh : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ ε > 0, ∀ᶠ a in l,
      (P a).curve.unmarked.IsNearlyWithinBy (Sum.elim z Fin.elim0) r ε (h a))
    (hd : ∀ᶠ a in l, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (h a))
    (hm : ∀ᶠ a in l, ∀ i, h a (P₀.curve.mark i) = (P a).curve.mark i)
    {c : Fin n → α → ℂ} (hc : ∀ i, Tendsto (c i) l (𝓝 1))
    (hcD : ∀ᶠ a in l, ∀ i,
      curveDeriv (fun u => h a (D₀ i u)) 0 1 = c i a * curveDeriv (D a i) 0 1)
    (hP : ∀ i, ∀ u ∈ rootDisc (μ i) R,
      Tendsto (fun y : α × P₀.curve.carrier => (P y.1).toFun (h y.1 y.2)) (l ×ˢ 𝓝 (D₀ i u))
        (𝓝 (P₀.toFun (D₀ i u)))) :
    P₀.IsLimit l R₁ D₀ P D := by
  have hR₁ : 0 < R₁ := one_pos.trans_le h1
  have hR : 0 < R := hR₁.trans h2
  obtain ⟨R₂, h3, h4⟩ := exists_between h2
  obtain ⟨R₃, h5, h6⟩ := exists_between h4
  have hR₂ : 0 < R₂ := hR₁.trans h3
  have hR₃ : 0 < R₃ := hR₂.trans h5
  have hμ : ∀ i, μ i ≠ 0 := fun i => (hD₀.pos (h1.trans_lt h2) i).ne'
  have key : ∀ i, ∃ g : α → ℂ → ℂ, TendstoUniformlyOn g id l (rootDisc (μ i) R₂) ∧ ∀ᶠ a in l,
      DifferentiableOn ℂ (g a) (rootDisc (μ i) R₂) ∧
        ∀ u ∈ rootDisc (μ i) R₂, h a (D₀ i u) = D a i (g a u) := by
    intro i
    set s : ℝ := R₃ ^ ((μ i : ℝ)⁻¹)
    have hs : s ^ μ i = R₃ := Real.rpow_inv_natCast_pow hR₃.le (hμ i)
    have hs0 : 0 < s := Real.rpow_pos_of_pos hR₃ _
    have hsR : closedBall (0 : ℂ) s ⊆ rootDisc (μ i) R := fun u hu => by
      rw [mem_rootDisc]
      exact (pow_le_pow_left₀ (norm_nonneg u) (mem_closedBall_zero_iff.1 hu) _).trans_lt (hs ▸ h6)
    have hts : R₂ ^ ((μ i : ℝ)⁻¹) < s := Real.rpow_lt_rpow hR₂.le h5
      (inv_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero (hμ i))))
    have hDc : ∀ u ∈ rootDisc (μ i) R, ContinuousAt (D₀ i) u := fun u hu =>
      (hD₀.isLocalDiffeomorphAt i u hu).contMDiffAt.continuousAt
    -- the limit of the coordinate `1 / P`
    have hlim : ∀ u ∈ closedBall (0 : ℂ) s, Tendsto (fun y : α × ℂ =>
        (P y.1).toFun (h y.1 (D₀ i y.2))) (l ×ˢ 𝓝 u)
          (𝓝 (sphereInv ((u ^ μ i : ℂ) : OnePoint ℂ))) := fun u hu => by
      rw [← hD₀.toFun_apply i u (hsR hu)]
      exact (hP i u (hsR hu)).comp (tendsto_id.prodMap (hDc u (hsR hu)))
    have hsrc : ∀ u : ℂ, sphereInv (u : OnePoint ℂ) ∈ chartInfty.source := fun u => by
      rw [chartInfty_source, mem_preimage, sphereInv_sphereInv]
      exact mem_range_self u
    have hch : ∀ u : ℂ, chartInfty (sphereInv (u : OnePoint ℂ)) = u := fun u => by
      rw [chartInfty_apply, sphereInv_sphereInv, chartZero_coe]
    have huni : ∀ ε > 0, ∀ᶠ a in l, ∀ u ∈ closedBall (0 : ℂ) s,
        (P a).toFun (h a (D₀ i u)) ∈ chartInfty.source ∧
          dist (u ^ μ i) (chartInfty ((P a).toFun (h a (D₀ i u)))) < ε := fun ε hε => by
      have h7 := (isCompact_closedBall (0 : ℂ) s).mem_prod_nhdsSet_of_forall (l := l)
        (s := {y | (P y.1).toFun (h y.1 (D₀ i y.2)) ∈ chartInfty.source ∧
          dist (y.2 ^ μ i) (chartInfty ((P y.1).toFun (h y.1 (D₀ i y.2)))) < ε}) fun u hu => by
          refine inter_mem (hlim u hu (chartInfty.open_source.mem_nhds (hsrc _))) ?_
          have h8 := ((chartInfty.continuousAt (hsrc (u ^ μ i))).tendsto.comp (hlim u hu))
          rw [hch] at h8
          have h9 : Tendsto (fun y : α × ℂ => y.2 ^ μ i) (l ×ˢ 𝓝 u) (𝓝 (u ^ μ i)) :=
            tendsto_snd.pow _
          have h10 := h9.dist h8
          rw [dist_self] at h10
          exact h10.eventually (gt_mem_nhds hε)
      exact (Filter.Eventually.curry h7).mono fun a ha => ha.self_of_nhdsSet
    obtain ⟨g, hg, hgD⟩ := PolarMap.exists_tendsto_root hR hD hs0 (hs ▸ h6) hts
      (k := fun a u => h a (D₀ i u)) (c := c i)
      (G := fun a u => chartInfty ((P a).toFun (h a (D₀ i u))))
      (by
        filter_upwards [hd, hm] with a hda hma
        refine ⟨fun u hu => ?_, by rw [hD₀.apply_zero, hma i]⟩
        exact ((hda _).comp u ((hD₀.isLocalDiffeomorphAt i u
          (hsR (ball_subset_closedBall hu))).contMDiffAt.mdifferentiableAt
            (by simp))).mdifferentiableWithinAt)
      (hc i) (hcD.mono fun a ha => ha i)
      ((huni 1 one_pos).mono fun a ha u hu =>
        (chartInfty.left_inv (ha u (ball_subset_closedBall hu)).1).symm)
      (Metric.tendstoUniformlyOn_iff.2 fun ε hε => (huni ε hε).mono fun a ha u hu =>
        (ha u (ball_subset_closedBall hu)).2)
    rw [rootDisc_eq_ball (hμ i) hR₂.le]
    have hsub := ball_subset_ball (x := (0 : ℂ)) hts.le
    exact ⟨g, hg, hgD.mono fun a ha => ⟨ha.1.mono hsub, fun u hu => (ha.2 u (hsub hu)).2.symm⟩⟩
  choose g hg hgD using key
  refine IsLimit.of_discs hR₁ h3 h4 hD₀ (.of_forall hD) hz (hh.mono fun r hr ε hε => ?_)
  filter_upwards [hr ε hε, hm, eventually_all.2 hgD,
    eventually_all.2 fun i => Metric.tendstoUniformlyOn_iff.1 (hg i) ε hε] with a ha hma hDa hga
  refine ⟨h a, ha, hma, fun i => ⟨g i a, (hDa i).1.mono sdiff_subset, fun u hu =>
    ⟨?_, (hDa i).2 u hu.1⟩⟩⟩
  have h7 := (hga i u hu.1).le
  rwa [dist_comm, dist_eq_norm] at h7

/-- **Limits of polar maps on one sphere**, embedded by maps `j a`. -/
theorem PolarMap.IsLimit.of_sphere (h1 : 1 ≤ R₁) (h2 : R₁ < R) (hD₀ : P₀.IsRoots R D₀)
    (hD : ∀ a, (P a).IsRoots R (D a)) {j₀ : OnePoint ℂ → P₀.curve.carrier}
    (hj₀ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) j₀) (hb₀ : Bijective j₀) (hn₀ : P₀.curve.nodes = 0)
    {j : ∀ a, OnePoint ℂ → (P a).curve.carrier} (hj : ∀ᶠ a in l,
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (j a) ∧ Bijective (j a) ∧ (P a).curve.nodes = 0)
    {A : Fin n → ℂ → OnePoint ℂ} (hA : ∀ i, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (A i) 0)
    (hA₀ : ∀ i, P₀.curve.mark i = j₀ (A i 0) ∧
      curveDeriv (fun u => j₀ (A i u)) 0 1 = curveDeriv (D₀ i) 0 1)
    {c : Fin n → α → ℂ} (hc : ∀ i, Tendsto (c i) l (𝓝 1))
    (hAa : ∀ᶠ a in l, ∀ i, (P a).curve.mark i = j a (A i 0) ∧
      curveDeriv (fun u => j a (A i u)) 0 1 = c i a * curveDeriv (D a i) 0 1)
    (hP : ∀ x, Tendsto (fun y : α × OnePoint ℂ => (P y.1).toFun (j y.1 y.2)) (l ×ˢ 𝓝 x)
      (𝓝 (P₀.toFun (j₀ x)))) : P₀.IsLimit l R₁ D₀ P D := by
  have he : IsOpenEmbedding j₀ :=
    (isHomeomorph_iff_continuous_bijective.2 ⟨hj₀.continuous, hb₀⟩).isOpenEmbedding
  obtain ⟨e, rfl⟩ := exists_biholomorph_of_bijective hj₀ he hb₀
  obtain ⟨z, hz⟩ := exists_isCoordinateSystem P₀.curve.injective_branch
  have : IsEmpty (Fin P₀.curve.nodes) := hn₀ ▸ inferInstance
  have hR : 1 < R := h1.trans_lt h2
  refine IsLimit.of_tendsto h1 h2 hD₀ hD hz (h := fun a x => j a (e.toEquiv.symm x)) ?_ ?_ ?_ hc ?_
    ?_
  · refine .of_forall fun r ε hε => hj.mono fun a ha => ?_
    exact NodalCurve.isNearlyWithinBy_of_bijective ha.2.2 (ha.1.comp e.mdifferentiable_invFun)
      (ha.2.1.comp e.toEquiv.symm.bijective) hε.le
  · exact hj.mono fun a ha => ha.1.comp e.mdifferentiable_invFun
  · filter_upwards [hAa] with a ha i
    rw [(hA₀ i).1, e.toEquiv.symm_apply_apply, (ha i).1]
  · filter_upwards [hAa, hj] with a ha hja i
    rw [← (ha i).2]
    have h3 := curveDeriv_comp_congr (A := fun u => e.toEquiv (A i u)) (A' := D₀ i)
      (h := fun x => j a (e.toEquiv.symm x)) ((hj₀ _).comp 0 (hA i))
      (((hD₀.isLocalDiffeomorphAt i 0 (zero_mem_rootDisc hR)).contMDiffAt.mdifferentiableAt
        (by simp))) (by rw [hD₀.apply_zero, (hA₀ i).1]) (hA₀ i).2
        ((hja.1 _).comp _ (e.mdifferentiable_invFun _))
    simp only [Equiv.symm_apply_apply] at h3
    exact h3.symm
  · intro i u hu
    have h3 := (hP (e.toEquiv.symm (D₀ i u))).comp
      (tendsto_id.prodMap (e.mdifferentiable_invFun.continuous.tendsto (D₀ i u)))
    rwa [Equiv.apply_symm_apply] at h3

end GromovWitten
