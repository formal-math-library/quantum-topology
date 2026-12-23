/-
The lifted holonomies of a tube end span the plane.
-/
import Canon.Hyperbolic.GeneralizedDehnSurgery
import Canon.Lemmas.Hyperbolic.CuspEnds
import Canon.Lemmas.Hyperbolic.CuspTube
import Canon.Lemmas.Hyperbolic.HoroballNest
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Homotopy.Lifting

/-!
# The lifted holonomies of a tube end span the plane

The universal cover of the deleted neighbourhood of radius `r` of a geodesic is the convex set
`{(ζ, t) | exp (re ζ) < sinh r * t}`, by `(ζ, t) ↦ (exp ζ, t)` in the coordinate of the geodesic.
At a tube end the developing map is a covering of the deleted neighbourhood, so this map lifts
to the neighbourhood `N` of the end. On a horoball inside `N` the lift inverts the lifted
developing map, so a sequence of elements of the group of the end with lifted holonomies tending
to `0` moves a point of the horoball by amounts tending to `0`. Hence the lifted holonomy has
rank two.

* `Hyperbolic.exists_continuous_lift_of_isCoveringMapOn_tube`: the section over the universal
  cover of the deleted neighbourhood.
* `Hyperbolic.exists_ne_zero_norm_lt_of_map_eq_zero`: a linear map of the plane with a kernel
  takes small values at nonzero integral points.
* `Hyperbolic.DevelopingPair.IsTubeEndAlong.injective`: the lifted holonomy of a tube end is
  injective.
* `Hyperbolic.DevelopingPair.IsTubeEndAlong.existsUnique_apply_eq`: every complex number, in
  particular `2 π i`, is the lifted holonomy of exactly one point of the plane.
-/

noncomputable section

open Complex Matrix Filter Topology

namespace Hyperbolic

/-- A covering map of the deleted neighbourhood of radius `r` of the geodesic with coordinate `g`
has a continuous section over the universal cover of this neighbourhood through any point, with
the given logarithm `ζ₀` of the complex coordinate of its image. -/
theorem exists_continuous_lift_of_isCoveringMapOn_tube {E : Type*} [TopologicalSpace E]
    {f : E → UpperHalfSpace} {g : SpecialLinearGroup (Fin 2) ℂ} {r : ℝ}
    (hf : IsCoveringMapOn f (Metric.thickening r ((fun p => g • p) '' {p | p.z = 0}) \
      ((fun p => g • p) '' {p | p.z = 0})))
    {e₀ : E} (he₀ : f e₀ ∈ Metric.thickening r ((fun p => g • p) '' {p | p.z = 0}) \
      ((fun p => g • p) '' {p | p.z = 0}))
    {ζ₀ : ℂ} (hζ₀ : (g⁻¹ • f e₀).z = exp ζ₀) :
    ∃ F : {x : ℂ × ℝ // Real.exp x.1.re < Real.sinh r * x.2} → E, Continuous F ∧
      (∀ x, (g⁻¹ • f (F x)).z = exp x.1.1 ∧ (g⁻¹ • f (F x)).t = x.1.2) ∧
      ∀ h : Real.exp ζ₀.re < Real.sinh r * (g⁻¹ • f e₀).t,
        F ⟨(ζ₀, (g⁻¹ • f e₀).t), h⟩ = e₀ := by
  have h0 : Real.exp ζ₀.re < Real.sinh r * (g⁻¹ • f e₀).t := by
    have h := (mem_thickening_smul_setOf_z_eq_zero_iff g r (f e₀)).1 he₀.1
    rwa [hζ₀, Complex.norm_exp] at h
  have hs : 0 < Real.sinh r := by
    by_contra h
    push Not at h
    nlinarith [Real.exp_pos ζ₀.re, (g⁻¹ • f e₀).t_pos]
  set D : Set (ℂ × ℝ) := {x | Real.exp x.1.re < Real.sinh r * x.2} with hD
  have hDo : IsOpen D := isOpen_lt (by fun_prop) (by fun_prop)
  have hDc : Convex ℝ D := by
    intro x hx y hy a b ha hb hab
    simp only [hD, Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      Complex.add_re, Complex.smul_re, smul_eq_mul] at hx hy ⊢
    have h1 := convexOn_exp.2 (Set.mem_univ x.1.re) (Set.mem_univ y.1.re) ha hb hab
    simp only [smul_eq_mul] at h1
    refine lt_of_le_of_lt h1 ?_
    rcases ha.eq_or_lt with rfl | ha'
    · obtain rfl : b = 1 := by linarith
      simpa using hy
    · nlinarith [mul_lt_mul_of_pos_left hx ha', mul_le_mul_of_nonneg_left hy.le hb]
  have hpos : ∀ x : D, 0 < x.1.2 := fun x => by
    have h : Real.exp x.1.1.re < Real.sinh r * x.1.2 := x.2
    exact (pos_iff_pos_of_mul_pos ((Real.exp_pos _).trans h)).1 hs
  have : ContractibleSpace D := hDc.contractibleSpace ⟨(ζ₀, (g⁻¹ • f e₀).t), h0⟩
  have : LocallyPathConnectedSpace D := hDo.locallyPathConnectedSpace
  let c : C(D, UpperHalfSpace) :=
    ⟨fun x => g • UpperHalfSpace.mk (exp x.1.1) x.1.2 (hpos x), by
      refine ((isometry_smul UpperHalfSpace g).continuous).comp ?_
      rw [UpperHalfSpace.isOpenEmbedding_coords.isInducing.continuous_iff]
      show Continuous fun x : D => ((exp x.1.1, x.1.2) : ℂ × ℝ)
      fun_prop⟩
  have hc : ∀ x, c x ∈ Metric.thickening r ((fun p => g • p) '' {p | p.z = 0}) \
      ((fun p => g • p) '' {p | p.z = 0}) := fun x => by
    refine ⟨(mem_thickening_smul_setOf_z_eq_zero_iff g r _).2 ?_, ?_⟩
    · show ‖(g⁻¹ • g • _ : UpperHalfSpace).z‖ < Real.sinh r * (g⁻¹ • g • _ : UpperHalfSpace).t
      rw [inv_smul_smul, UpperHalfSpace.mk_z, UpperHalfSpace.mk_t, Complex.norm_exp]
      exact x.2
    · rintro ⟨y, hy, hyx⟩
      have h1 : y.z = exp x.1.1 := congrArg UpperHalfSpace.z (smul_left_cancel g hyx)
      exact Complex.exp_ne_zero _ (h1.symm.trans hy)
  have hbase : f e₀ = c ⟨(ζ₀, (g⁻¹ • f e₀).t), h0⟩ := by
    show f e₀ = g • _
    rw [← inv_smul_eq_iff]
    exact UpperHalfSpace.ext hζ₀ rfl
  obtain ⟨F, ⟨hF0, hFf⟩, -⟩ := hf.existsUnique_continuousMap_lifts c hbase hc
  refine ⟨F, F.continuous, fun x => ?_, fun h => hF0⟩
  have h1 : f (F x) = g • UpperHalfSpace.mk (exp x.1.1) x.1.2 (hpos x) := congrFun hFf x
  rw [h1, inv_smul_smul]
  exact ⟨rfl, rfl⟩

/-- A linear map of the plane to the complex numbers that is not injective takes arbitrarily
small values at nonzero integral points. -/
theorem exists_ne_zero_norm_lt_of_map_eq_zero (L : ℝ × ℝ →ₗ[ℝ] ℂ) {v : ℝ × ℝ} (hv : v ≠ 0)
    (hLv : L v = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : ℤ × ℤ, w ≠ 0 ∧ ‖L ((w.1 : ℝ), (w.2 : ℝ))‖ < δ := by
  by_cases h1 : v.1 = 0
  · have h2 : v.2 ≠ 0 := fun h => hv (Prod.ext h1 h)
    have e : ((0 : ℝ), (1 : ℝ)) = v.2⁻¹ • v := by
      ext <;> simp [h1, h2]
    exact ⟨(0, 1), by decide, by simp [e, hLv, hδ]⟩
  set y : ℝ := v.2 / v.1
  have hy : L ((1 : ℝ), y) = 0 := by
    have e : ((1 : ℝ), y) = v.1⁻¹ • v := by
      ext <;> simp [y, h1, div_eq_inv_mul]
    rw [e, map_smul, hLv, smul_zero]
  obtain ⟨f, -, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq
    (x := fun n : ℕ => Int.fract ((n : ℝ) * y))
    fun n => (⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ : _ ∈ Set.Icc (0 : ℝ) 1)
  have hcont : Continuous fun s : ℝ => L ((0 : ℝ), s) :=
    L.continuous_of_finiteDimensional.comp (continuous_const.prodMk continuous_id)
  have hdiff : Tendsto (fun k : ℕ => L ((0 : ℝ),
      Int.fract ((φ k : ℝ) * y) - Int.fract ((φ (k + 1) : ℝ) * y))) atTop (𝓝 0) := by
    have h := hcont.continuousAt.tendsto.comp
      (hlim.sub (hlim.comp (tendsto_add_atTop_nat 1)))
    rw [sub_self, show L ((0 : ℝ), (0 : ℝ)) = 0 from map_zero L] at h
    exact h
  obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.1 hdiff δ hδ).exists
  refine ⟨((φ (k + 1) : ℤ) - φ k, ⌊(φ (k + 1) : ℝ) * y⌋ - ⌊(φ k : ℝ) * y⌋), fun h => ?_, ?_⟩
  · have h' := congrArg Prod.fst h
    have := hφ (Nat.lt_add_one k)
    simp only [Prod.fst_zero] at h'
    omega
  · have e : ((((φ (k + 1) : ℤ) - φ k : ℤ) : ℝ),
        ((⌊(φ (k + 1) : ℝ) * y⌋ - ⌊(φ k : ℝ) * y⌋ : ℤ) : ℝ)) =
        ((φ (k + 1) : ℝ) - φ k) • ((1 : ℝ), y) + ((0 : ℝ),
          Int.fract ((φ k : ℝ) * y) - Int.fract ((φ (k + 1) : ℝ) * y)) := by
      simp only [Int.fract, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, add_zero, mul_one,
        Prod.mk.injEq]
      constructor <;> push_cast <;> ring
    rw [e, map_add, map_smul, hy, smul_zero, zero_add]
    rwa [dist_zero_right] at hk

namespace DevelopingPair

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
  {P : DevelopingPair S.homeomorph} {m l : S.Γ} {g : SpecialLinearGroup (Fin 2) ℂ}
  {L : ℝ × ℝ →ₗ[ℝ] ℂ}

/-- At a tube end an element of the group of the end with small lifted holonomy is trivial. -/
theorem IsTubeEndAlong.exists_pos_forall_norm_lt (hg : S.IsCuspGenerators m l)
    (h : P.IsTubeEndAlong m l g L) :
    ∃ δ > 0, ∀ w : ℤ × ℤ, ‖L ((w.1 : ℝ), (w.2 : ℝ))‖ < δ → w = 0 := by
  obtain ⟨g₀, a, b, hab, hm, hl, -⟩ := hg
  obtain ⟨g₁, g₂, r, N, ζ, h1, h2, h3, -, himg, hcov, hc, he, hs⟩ := h
  obtain ⟨T, hT0, hT⟩ := exists_forall_lt_t_smul_mem_horoball (hab.ne_zero 0) hm h1 h2 h3
  set B : Set UpperHalfSpace := (fun p : UpperHalfSpace => g₀ • p) '' {p | T < p.t} with hB
  have hBpre : IsPreconnected B := isPreconnected_image_smul_setOf_lt_t g₀ hT0
  have hBN : B ⊆ N := by
    rintro _ ⟨p, hp, rfl⟩
    exact h1 (hT p hp)
  set y₀ : UpperHalfSpace := UpperHalfSpace.mk 0 (T + 1) (by linarith) with hy₀
  have hp₀ : g₀ • y₀ ∈ B := ⟨y₀, show T < T + 1 by linarith, rfl⟩
  set p₀ : UpperHalfSpace := g₀ • y₀ with hp₀'
  have hmem : ∀ p ∈ N, P.dev p ∈ Metric.thickening r ((fun p => g • p) '' {p | p.z = 0}) \
      ((fun p => g • p) '' {p | p.z = 0}) := fun p hp => himg ▸ Set.mem_image_of_mem _ hp
  rw [himg] at hcov
  obtain ⟨F, hF, hFd, hF0⟩ := exists_continuous_lift_of_isCoveringMapOn_tube
    (f := N.domRestrict P.dev) (e₀ := (⟨p₀, hBN hp₀⟩ : N)) hcov (hmem _ (hBN hp₀))
    (ζ₀ := ζ p₀) (he _ (hBN hp₀))
  -- the lifted developing map on `B`
  have hΦmem : ∀ p ∈ N, Real.exp (ζ p).re < Real.sinh r * (g⁻¹ • P.dev p).t := fun p hp => by
    have h := (mem_thickening_smul_setOf_z_eq_zero_iff g r _).1 (hmem p hp).1
    rwa [he p hp, Complex.norm_exp] at h
  let Φ : B → {x : ℂ × ℝ // Real.exp x.1.re < Real.sinh r * x.2} := fun p =>
    ⟨(ζ p.1, (g⁻¹ • P.dev p.1).t), hΦmem _ (hBN p.2)⟩
  have hcoords : Continuous fun q : UpperHalfSpace => q.t :=
    continuous_snd.comp UpperHalfSpace.isOpenEmbedding_coords.continuous
  have hΦ : Continuous Φ := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact (hc.mono hBN).domRestrict
    · exact hcoords.comp ((isometry_smul UpperHalfSpace g⁻¹).continuous.comp
        (P.continuous_dev.comp continuous_subtype_val))
  -- it inverts the section
  have : PreconnectedSpace B := Subtype.preconnectedSpace hBpre
  let T' : Set UpperHalfSpace := Metric.thickening r ((fun p => g • p) '' {p | p.z = 0}) \
      ((fun p => g • p) '' {p | p.z = 0})
  let G₁ : B → (N.domRestrict P.dev) ⁻¹' T' := fun p => ⟨F (Φ p), hmem _ (F (Φ p)).2⟩
  let G₂ : B → (N.domRestrict P.dev) ⁻¹' T' := fun p => ⟨⟨p.1, hBN p.2⟩, hmem _ (hBN p.2)⟩
  have hG : G₁ = G₂ := by
    refine hcov.isCoveringMap_restrictPreimage.eq_of_comp_eq
      ((hF.comp hΦ).subtype_mk _) ((continuous_subtype_val.subtype_mk _).subtype_mk _) ?_
      ⟨p₀, hp₀⟩ (Subtype.ext (hF0 _))
    funext p
    refine Subtype.ext ?_
    show N.domRestrict P.dev (F (Φ p)) = P.dev p.1
    apply smul_left_cancel g⁻¹
    exact UpperHalfSpace.ext ((hFd (Φ p)).1.trans (he _ (hBN p.2)).symm) (hFd (Φ p)).2
  -- a translation small in the coordinate `g₀` is trivial
  obtain ⟨e, he0, hlow⟩ : ∃ e : ℝ, 0 < e ∧
      ∀ v : ℝ × ℝ, e * ‖v‖ ≤ ‖(v.1 : ℂ) * a + v.2 * b‖ := by
    let A : ℝ × ℝ →ₗ[ℝ] ℂ :=
      ((LinearMap.toSpanSingleton ℝ ℂ a).coprod (LinearMap.toSpanSingleton ℝ ℂ b))
    have hA : Function.Injective A := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨x, y⟩ hxy
      have h := LinearIndependent.pair_iff.1 hab x y hxy
      exact Prod.ext h.1 h.2
    obtain ⟨K, hK, hAK⟩ := A.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hA)
    have hK' : 0 < (K : ℝ) := NNReal.coe_pos.2 hK
    refine ⟨(K : ℝ)⁻¹, inv_pos.2 hK', fun v => ?_⟩
    rw [inv_mul_le_iff₀ hK']
    have h := hAK.le_mul_norm_sub v 0
    rw [map_zero, add_zero, add_zero, norm_neg, norm_neg] at h
    simpa [A] using h
  -- continuity of the section and of the horizontal coordinate at the base point
  set x₀ : {x : ℂ × ℝ // Real.exp x.1.re < Real.sinh r * x.2} :=
    ⟨(ζ p₀, (g⁻¹ • P.dev p₀).t), hΦmem _ (hBN hp₀)⟩ with hx₀
  have hz : Continuous fun q : UpperHalfSpace => (g₀⁻¹ • q).z :=
    (continuous_fst.comp UpperHalfSpace.isOpenEmbedding_coords.continuous).comp
      (isometry_smul UpperHalfSpace g₀⁻¹).continuous
  have hshift : ∀ u : ℂ, Real.exp (ζ p₀ + u).re <
      Real.sinh r * (Real.exp u.re * (g⁻¹ • P.dev p₀).t) := fun u => by
    rw [Complex.add_re, Real.exp_add]
    nlinarith [mul_lt_mul_of_pos_right (hΦmem _ (hBN hp₀)) (Real.exp_pos u.re)]
  let sh : ℂ → {x : ℂ × ℝ // Real.exp x.1.re < Real.sinh r * x.2} := fun u =>
    ⟨(ζ p₀ + u, Real.exp u.re * (g⁻¹ • P.dev p₀).t), hshift u⟩
  have hsh : Continuous fun u => (g₀⁻¹ • (F (sh u)).1).z :=
    hz.comp (continuous_subtype_val.comp (hF.comp (Continuous.subtype_mk (by fun_prop) _)))
  have hsh0 : (g₀⁻¹ • (F (sh 0)).1).z = 0 := by
    have e : sh 0 = x₀ := Subtype.ext (by simp [sh, x₀])
    rw [e, show F x₀ = ⟨p₀, hBN hp₀⟩ from hF0 _]
    show (g₀⁻¹ • g₀ • y₀).z = 0
    rw [inv_smul_smul, hy₀, UpperHalfSpace.mk_z]
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 hsh.continuousAt e he0
  refine ⟨δ, hδ, fun w hw => ?_⟩
  obtain ⟨hhol, hshiftζ⟩ := hs w.1 w.2
  set u : ℂ := L ((w.1 : ℝ), (w.2 : ℝ))
  set γ : S.Γ := m ^ w.1 * l ^ w.2 with hγ
  have hmove : (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p₀ =
      g₀ • UpperHalfSpace.shift (w.1 * a + w.2 * b) y₀ :=
    zpow_mul_zpow_apply_smul hm hl w.1 w.2 y₀
  have hq : (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p₀ ∈ B := by
    rw [hmove]
    exact ⟨_, show T < T + 1 by linarith, rfl⟩
  have hFq : (F (sh u)).1 = (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p₀ := by
    have h := congrArg (fun q => q.1.1) (congrFun hG ⟨_, hq⟩)
    refine Eq.trans ?_ h
    congr 2
    refine Subtype.ext (Prod.ext (hshiftζ p₀ (hBN hp₀)).symm ?_)
    show Real.exp u.re * (g⁻¹ • P.dev p₀).t =
      (g⁻¹ • P.dev ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p₀)).t
    have hd : P.dev ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p₀) = P.hol γ (P.dev p₀) :=
      P.dev_apply γ p₀
    rw [hd, ← smul_inv_smul g (P.dev p₀), hhol, inv_smul_smul, inv_smul_smul]
    rfl
  have hsmall := hδ' (x := u) (by rwa [dist_zero_right])
  rw [hsh0, dist_zero_right, hFq, hmove, inv_smul_smul] at hsmall
  have hlow' := hlow ((w.1 : ℝ), (w.2 : ℝ))
  have hnorm : ‖((w.1 : ℝ), (w.2 : ℝ))‖ < 1 := by
    have hzz : (UpperHalfSpace.shift ((w.1 : ℂ) * a + w.2 * b) y₀).z =
        (w.1 : ℂ) * a + w.2 * b := by
      simp [UpperHalfSpace.shift, y₀]
    rw [hzz] at hsmall
    simp only [Complex.ofReal_intCast] at hlow'
    exact lt_of_mul_lt_mul_left (by linarith) he0.le
  rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hnorm
  obtain ⟨n1, n2⟩ := hnorm
  simp only at n1 n2
  exact Prod.ext (Int.abs_lt_one_iff.1 (by exact_mod_cast n1))
    (Int.abs_lt_one_iff.1 (by exact_mod_cast n2))

/-- **The lifted holonomy of a tube end has rank two.** At a tube end of a rank two cusp the
linear extension of the lifted holonomy to `ℝ²` is injective: the lifted holonomies of the two
generators are linearly independent over `ℝ`. -/
theorem IsTubeEndAlong.injective (hg : S.IsCuspGenerators m l) (h : P.IsTubeEndAlong m l g L) :
    Function.Injective L := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  by_contra hne
  obtain ⟨δ, hδ, hδ'⟩ := h.exists_pos_forall_norm_lt hg
  obtain ⟨w, hw, hwL⟩ := exists_ne_zero_norm_lt_of_map_eq_zero L hne hv hδ
  exact hw (hδ' w hwL)

/-- At a tube end every complex number, in particular `2 π i`, is the lifted holonomy of exactly
one point of the plane. -/
theorem IsTubeEndAlong.existsUnique_apply_eq (hg : S.IsCuspGenerators m l)
    (h : P.IsTubeEndAlong m l g L) (z : ℂ) : ∃! v : ℝ × ℝ, L v = z :=
  Function.Bijective.existsUnique ⟨h.injective hg,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex])).1
      (h.injective hg)⟩ z

end DevelopingPair

end Hyperbolic
