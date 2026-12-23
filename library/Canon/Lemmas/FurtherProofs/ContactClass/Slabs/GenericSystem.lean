/-
Legendrian curves in a slab chart as a system in general position.
-/
import Canon.Lemmas.Manifold.CurveCrossings
import Canon.Lemmas.FurtherProofs.ContactClass.GeneralPosition.ContactIsotopy
import Canon.Lemmas.FurtherProofs.ContactClass.Slabs.Levels

/-!
# Legendrian curves in a slab chart

Finitely many Legendrian curves in a slab chart, whose heights have isolated critical points, none
over the skeleton or the middles of the bands, are a system in general position over the disc with
bands.

## Main results

* `FurtherProofs.ContactClass.eventually_eq_of_ray`: curves that leave a point in different
  directions do not meet again near it.
* `FurtherProofs.ContactClass.exists_isGenericSystem`: the system.
-/

open Set Filter Function Manifold3 ContactClass
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.ContactClass

/-- **Rays.**  Two curves that leave a point in directions that are no positive multiples of each
other do not meet again near it. -/
theorem eventually_eq_of_ray {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E}
    {v w : E} (hf : HasDerivAt f v 0) (hg : HasDerivAt g w 0) (h0 : f 0 = g 0) (hv : v ≠ 0)
    (hw : w ≠ 0) (hvw : ∀ r : ℝ, 0 < r → v ≠ r • w) :
    ∀ᶠ x : ℝ × ℝ in 𝓝 0, 0 ≤ x.1 → 0 ≤ x.2 → f x.1 = g x.2 → x = 0 := by
  let L : ℝ × ℝ →L[ℝ] E := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v -
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w
  have hL : ∀ x : ℝ × ℝ, L x = x.1 • v - x.2 • w := fun x => rfl
  let K : Set (ℝ × ℝ) := {x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 | x.1 + x.2 = 1}
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_eq (continuous_fst.add continuous_snd) continuous_const)
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_forall_le' (a := 0) (f := fun x => ‖L x‖)
    L.continuous.norm.continuousOn fun x hx => norm_pos_iff.2 fun h => by
      rw [hL, sub_eq_zero] at h
      rcases hx.1.1.1.eq_or_lt with h1 | h1
      · rw [← h1, zero_smul] at h
        have h2 : x.2 = 1 := by linarith [hx.2]
        rw [h2, one_smul] at h
        exact hw h.symm
      · rcases hx.1.2.1.eq_or_lt with h2 | h2
        · rw [← h2, zero_smul] at h
          exact hv ((smul_eq_zero.1 h).resolve_left h1.ne')
        · refine hvw (x.1⁻¹ * x.2) (mul_pos (inv_pos.2 h1) h2) ?_
          rw [mul_smul, ← h, smul_smul, inv_mul_cancel₀ h1.ne', one_smul]
  have hd : HasFDerivAt (fun x : ℝ × ℝ => f x.1 - g x.2) L 0 := by
    have h1 : HasFDerivAt (fun x : ℝ × ℝ => f x.1) _ 0 :=
      HasFDerivAt.comp (0 : ℝ × ℝ) (g := f) hf.hasFDerivAt hasFDerivAt_fst
    have h2 : HasFDerivAt (fun x : ℝ × ℝ => g x.2) _ 0 :=
      HasFDerivAt.comp (0 : ℝ × ℝ) (g := g) hg.hasFDerivAt hasFDerivAt_snd
    refine (h1.sub h2).congr_fderiv ?_
    ext <;> simp [hL]
  filter_upwards [hd.isLittleO.def (half_pos hδ)] with x hx h1 h2 h3
  by_contra hx0
  have ht : 0 < x.1 + x.2 := (add_nonneg h1 h2).lt_of_ne fun h => hx0
    (Prod.ext (by simp only [Prod.fst_zero]; linarith) (by simp only [Prod.snd_zero]; linarith))
  have h4 : δ * (x.1 + x.2) ≤ ‖L x‖ := by
    have h5 := hδK ((x.1 + x.2)⁻¹ • x) ⟨⟨⟨mul_nonneg (inv_nonneg.2 ht.le) h1,
      inv_mul_le_one_of_le₀ (by linarith) ht.le⟩, ⟨mul_nonneg (inv_nonneg.2 ht.le) h2,
      inv_mul_le_one_of_le₀ (by linarith) ht.le⟩⟩, by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ← mul_add]
        exact inv_mul_cancel₀ ht.ne'⟩
    rwa [map_smul, norm_smul, norm_inv, Real.norm_of_nonneg ht.le, ← div_eq_inv_mul,
      le_div_iff₀ ht] at h5
  have h5 : ‖x‖ ≤ x.1 + x.2 := by
    rw [Prod.norm_def, Real.norm_of_nonneg h1, Real.norm_of_nonneg h2]
    exact max_le (by linarith) (by linarith)
  simp only [Prod.fst_zero, Prod.snd_zero, h0, h3, sub_self, sub_zero, zero_sub, norm_neg] at hx
  nlinarith

/-- **Inward directions.**  Two curves in a manifold that leave a point in directions that are no
positive multiples of each other do not meet again near it. -/
theorem eventually_eq_of_inward {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
    {c c' : ℝ → N} {u u' : ℝ} (hc : ContMDiffAt 𝓘(ℝ, ℝ) I 1 c u)
    (hc' : ContMDiffAt 𝓘(ℝ, ℝ) I 1 c' u') (h : c u = c' u') {v w : E}
    (hv : mfderiv 𝓘(ℝ, ℝ) I c u (1 : ℝ) = v) (hw : mfderiv 𝓘(ℝ, ℝ) I c' u' (1 : ℝ) = w)
    (hv0 : v ≠ 0) (hw0 : w ≠ 0) {s s' : ℝ} (hs : s * s = 1) (hs' : s' * s' = 1)
    (hvw : ∀ r : ℝ, 0 < r → s • v ≠ r • s' • w) :
    ∀ᶠ x : ℝ × ℝ in 𝓝 (u, u'), 0 ≤ s * (x.1 - u) → 0 ≤ s' * (x.2 - u') → c x.1 = c' x.2 →
      x = (u, u') := by
  have key : ∀ {c : ℝ → N} {u : ℝ} {v : E} {y : N} {s : ℝ}, ContMDiffAt 𝓘(ℝ, ℝ) I 1 c u → c u = y →
      mfderiv 𝓘(ℝ, ℝ) I c u (1 : ℝ) = v →
      HasDerivAt (fun r : ℝ => extChartAt I y (c (u + s * r))) (s • v) 0 := by
    intro c u v y s hc hy hv
    have h1 := (Manifold.contDiffAt_extChartAt_comp_curve hy hc).differentiableAt one_ne_zero
    have h2 : fderiv ℝ (extChartAt I y ∘ c) u 1 = v :=
      (congrArg (fun A : ℝ →L[ℝ] E => A 1)
        (Manifold.mfderiv_curve_eq_fderiv hy (hc.mdifferentiableAt one_ne_zero)).symm).trans hv
    have h3 : HasDerivAt (fun r : ℝ => u + s * r) s 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul s).const_add u
    have h4 : HasDerivAt (extChartAt I y ∘ c) v (u + s * 0) := by
      rw [mul_zero, add_zero, ← h2]
      exact h1.hasFDerivAt.hasDerivAt
    exact HasDerivAt.scomp (0 : ℝ) h4 h3
  have h1 := eventually_eq_of_ray (key hc rfl hv (s := s)) (key hc' h.symm hw (s := s'))
    (by simp [h]) (smul_ne_zero (left_ne_zero_of_mul_eq_one hs) hv0)
    (smul_ne_zero (left_ne_zero_of_mul_eq_one hs') hw0) hvw
  have h2 : Tendsto (fun x : ℝ × ℝ => (s * (x.1 - u), s' * (x.2 - u'))) (𝓝 (u, u')) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [h2.eventually h1] with x hx h3 h4 h5
  have h6 := hx h3 h4 (by
    simp only [← mul_assoc, hs, hs', one_mul, add_sub_cancel, h5])
  obtain ⟨h7, h8⟩ := Prod.ext_iff.1 h6
  exact Prod.ext (sub_eq_zero.1 ((mul_eq_zero.1 h7).resolve_left (left_ne_zero_of_mul_eq_one hs)))
    (sub_eq_zero.1 ((mul_eq_zero.1 h8).resolve_left (left_ne_zero_of_mul_eq_one hs')))

variable {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y] {B : BandedPlane e Y}
  {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {C : ℝ} {W : Set M} {τ : M → ℝ} {q : M → Y}

/-- The curve in the page below an immersed Legendrian curve in a slab is immersed. -/
theorem mfderiv_comp_ne_zero (hW : B.IsSlabChart lam α C W τ q) (hlam : B.IsLiouville lam)
    (hα : IsContactForm o α) {γ : ℝ → M} (hγ : IsLegendrianCurve α γ) {u : ℝ} (hu : γ u ∈ W) :
    C * deriv (τ ∘ γ) u = -lam (q (γ u)) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (q ∘ γ) u (1 : ℝ)] ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (q ∘ γ) u (1 : ℝ) ≠ (0 : EuclideanSpace ℝ (Fin 2)) := by
  have hn := hW.isOpen.mem_nhds hu
  have hγu := hγ.contMDiff.mdifferentiableAt (x := u) (by simp)
  have h1 := mfderiv_comp_apply u ((hW.contMDiffOn_fst.contMDiffAt hn).mdifferentiableAt (by simp))
    hγu (1 : ℝ)
  have h2 := mfderiv_comp_apply u ((hW.contMDiffOn_snd.contMDiffAt hn).mdifferentiableAt (by simp))
    hγu (1 : ℝ)
  have h3 := hW.apply_eq _ hu (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ u (1 : ℝ))
  rw [hγ.apply_eq_zero u, ← h2, ← h1, mfderiv_eq_fderiv] at h3
  have h4 : C * deriv (τ ∘ γ) u =
      -lam (q (γ u)) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (q ∘ γ) u (1 : ℝ)] := by
    refine eq_neg_of_add_eq_zero_left (Eq.trans ?_ h3.symm)
    rw [← fderiv_apply_one_eq_deriv]
    rfl
  refine ⟨h4, fun h5 => hγ.mfderiv_ne_zero u ((hW.bijective hα hlam.isSmoothForm hu).1 ?_)⟩
  have h6 : deriv (τ ∘ γ) u = 0 := by
    rw [h5] at h4
    have h7 : lam (q (γ u)) ![(0 : EuclideanSpace ℝ (Fin 2))] = 0 :=
      (lam (q (γ u))).map_coord_zero 0 rfl
    rw [h7, neg_zero] at h4
    exact (mul_eq_zero.1 h4).resolve_left hW.pos.ne'
  refine Eq.trans (Prod.ext ?_ ?_) (map_zero _).symm
  · refine h1.symm.trans ?_
    rw [mfderiv_eq_fderiv]
    exact (show fderiv ℝ (τ ∘ γ) u (1 : ℝ) = _ from fderiv_apply_one_eq_deriv).trans h6
  · exact h2.symm.trans h5

/-- The page sees different directions of Legendrian curves through one point. -/
theorem smul_mfderiv_comp_ne (hW : B.IsSlabChart lam α C W τ q) (hlam : B.IsLiouville lam)
    (hα : IsContactForm o α) {γ δ : ℝ → M} (hγ : IsLegendrianCurve α γ) (hδ : IsLegendrianCurve α δ)
    {u v : ℝ} (hu : γ u ∈ W) (h : γ u = δ v) {s t : ℝ}
    (hst : s • (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ u (1 : ℝ)) ≠
      t • (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) δ v (1 : ℝ))) :
    s • (show EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (q ∘ γ) u (1 : ℝ)) ≠
      t • (show EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (q ∘ δ) v (1 : ℝ)) := by
  intro h0
  let A : M → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 2) := fun x =>
    (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) τ x).prod (mfderiv (𝓡 3) (𝓡 2) q x)
  have hA : ∀ {γ : ℝ → M} {u : ℝ}, IsLegendrianCurve α γ → γ u ∈ W →
      A (γ u) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ u (1 : ℝ)) =
        (deriv (τ ∘ γ) u, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (q ∘ γ) u (1 : ℝ)) := fun {γ u} hγ hu => by
    have hn := hW.isOpen.mem_nhds hu
    have hγu := hγ.contMDiff.mdifferentiableAt (x := u) (by simp)
    refine Prod.ext ?_ ?_
    · refine (mfderiv_comp_apply u ((hW.contMDiffOn_fst.contMDiffAt hn).mdifferentiableAt
        (by simp)) hγu (1 : ℝ)).symm.trans ?_
      rw [mfderiv_eq_fderiv]
      exact (show fderiv ℝ (τ ∘ γ) u (1 : ℝ) = _ from fderiv_apply_one_eq_deriv)
    · exact (mfderiv_comp_apply u ((hW.contMDiffOn_snd.contMDiffAt hn).mdifferentiableAt
        (by simp)) hγu (1 : ℝ)).symm
  have h1 := (mfderiv_comp_ne_zero hW hlam hα hγ hu).1
  have h2 := (mfderiv_comp_ne_zero hW hlam hα hδ (h ▸ hu)).1
  have hlin : ∀ (η : EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ) (r : ℝ) (v),
      η ![r • v] = r * η ![v] := fun η r v => by
    rw [← GrayTrick.toLinear_apply, map_smul, GrayTrick.toLinear_apply, smul_eq_mul]
  have hpoint : ∀ {y y' : Y}, y = y' → ∀ w : EuclideanSpace ℝ (Fin 2),
      lam y ![w] = lam y' ![w] := by
    rintro y _ rfl w
    rfl
  have h3 : s * deriv (τ ∘ γ) u = t * deriv (τ ∘ δ) v := by
    refine mul_left_cancel₀ hW.pos.ne' ?_
    rw [mul_left_comm, h1, mul_left_comm, h2, mul_neg, mul_neg]
    exact congrArg Neg.neg ((hlin _ _ _).symm.trans ((hpoint (congrArg q h) _).trans
      ((congrArg (fun w : EuclideanSpace ℝ (Fin 2) => lam (q (δ v)) ![w]) h0).trans (hlin _ _ _))))
  refine hst ((hW.bijective hα hlam.isSmoothForm hu).1 ?_)
  show A (γ u) _ = A (γ u) _
  have h4 : A (γ u) = A (δ v) := congrArg A h
  rw [map_smul, map_smul, hA hγ hu]
  nth_rw 1 [h4]
  rw [hA hδ (h ▸ hu)]
  exact Prod.ext h3 h0

/-- **Legendrian curves in a slab chart are a system in general position**, if their heights have
isolated critical points, none over the skeleton or the middles of the bands but for the centre, and
if they meet in their ends only, which they leave in different directions. -/
theorem exists_isGenericSystem [T2Space Y] (hW : B.IsSlabChart lam α C W τ q)
    (hlam : B.IsLiouville lam) (hα : IsContactForm o α) {κ : Type*} [Finite κ] {γ : κ → ℝ → M}
    {a b : ℝ} (hγ : ∀ k, IsLegendrianCurve α (γ k)) (hγW : ∀ k, ∀ u ∈ Icc a b, γ k u ∈ W)
    (hend : ∀ k k', ∀ u ∈ Icc a b, ∀ u' ∈ Icc a b, γ k u = γ k' u' → k = k' ∧ u = u' ∨
      ∃ s s' : ℝ, s * s = 1 ∧ s' * s' = 1 ∧ (∀ x ∈ Icc a b, 0 ≤ s * (x - u)) ∧
        (∀ x ∈ Icc a b, 0 ≤ s' * (x - u')) ∧ ∀ r : ℝ, 0 < r →
          s • (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (γ k) u (1 : ℝ)) ≠
            r • s' • (show EuclideanSpace ℝ (Fin 3) from
              mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (γ k') u' (1 : ℝ)))
    (hiso : ∀ k, ∀ u ∈ Icc a b, ∀ᶠ r in 𝓝[≠] u, deriv (τ ∘ γ k) r ≠ 0)
    (hcrit : ∀ k, ∀ u ∈ Icc a b, deriv (τ ∘ γ k) u = 0 →
      q (γ k u) ∉ B.skeleton ∪ B.cocores ∨ q (γ k u) = B.disc 0) :
    ∃ η > 0, IsGenericSystem B lam C η (fun k => q ∘ γ k) (fun k => τ ∘ γ k) a b := by
  have hn : ∀ k, ∀ u ∈ Icc a b, W ∈ 𝓝 (γ k u) := fun k u hu => hW.isOpen.mem_nhds (hγW k u hu)
  have hp : ∀ k, ∀ u ∈ Icc a b, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ (q ∘ γ k) u := fun k u hu =>
    (hW.contMDiffOn_snd.contMDiffAt (hn k u hu)).comp u ((hγ k).contMDiff u)
  have ht : ∀ k, ∀ u ∈ Icc a b, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (τ ∘ γ k) u := fun k u hu =>
    (hW.contMDiffOn_fst.contMDiffAt (hn k u hu)).comp u ((hγ k).contMDiff u)
  have hev : ∀ k, ∀ u ∈ Icc a b, ∀ᶠ r in 𝓝 u, γ k r ∈ W := fun k u hu =>
    (hγ k).contMDiff.continuous.continuousAt.eventually (hn k u hu)
  -- near a common point the curves do not lie over each other
  have hloc : ∀ k k', ∀ u ∈ Icc a b, ∀ u' ∈ Icc a b, γ k u = γ k' u' →
      ∀ᶠ x in 𝓝[Icc a b ×ˢ Icc a b] (u, u'), q (γ k x.1) = q (γ k' x.2) →
        τ (γ k x.1) = τ (γ k' x.2) := fun k k' u hu u' hu' h => by
    have h1 := fun k u hu => (hp k u hu).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
    have h2 := fun k u hu => (mfderiv_comp_ne_zero hW hlam hα (hγ k) (hγW k u hu)).2
    rcases hend k k' u hu u' hu' h with ⟨rfl, rfl⟩ | ⟨s, s', hs, hs', hsx, hsx', hr⟩
    · obtain ⟨U, hU, hUinj⟩ := Manifold.exists_nhds_injOn_of_mfderiv_ne_zero (h1 k u hu)
        fun h0 => h2 k u hu (by rw [h0]; rfl)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (prod_mem_nhds hU hU)] with x hx hqx
      rw [hUinj hx.1 hx.2 hqx]
    · have h4 := eventually_eq_of_inward (h1 k u hu) (h1 k' u' hu') (congrArg q h) rfl rfl
        (h2 k u hu) (h2 k' u' hu') hs hs' fun r hr0 => by
          have h5 := smul_mfderiv_comp_ne hW hlam hα (hγ k) (hγ k') (hγW k u hu) h (s := s)
            (t := r * s') (by rw [mul_smul]; exact hr r hr0)
          rwa [mul_smul] at h5
      filter_upwards [mem_nhdsWithin_of_mem_nhds h4, self_mem_nhdsWithin] with x hx hxI hqx
      rw [hx (hsx _ hxI.1) (hsx' _ hxI.2) hqx, h]
  have hη : ∀ k k', ∃ η > 0, ∀ u ∈ Icc a b, ∀ u' ∈ Icc a b, q (γ k u) = q (γ k' u') →
      |τ (γ k u) - τ (γ k' u')| < η → τ (γ k u) = τ (γ k' u') := fun k k' => by
    let K : Set (ℝ × ℝ) := Icc a b ×ˢ Icc a b
    let A : Set (ℝ × ℝ) := {x ∈ K | q (γ k x.1) = q (γ k' x.2) ∧ τ (γ k x.1) ≠ τ (γ k' x.2)}
    have hA : IsCompact A := by
      refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
        (isClosed_iff_frequently.2 fun x hx => ?_) (sep_subset K _)
      have h1 : x ∈ K := (isClosed_Icc.prod isClosed_Icc).mem_of_frequently_of_tendsto
        (hx.mono fun y hy => hy.1) tendsto_id
      have h2 : q (γ k x.1) = q (γ k' x.2) := tendsto_nhds_unique_of_frequently_eq
        ((hp k _ h1.1).continuousAt.tendsto.comp continuousAt_fst)
        ((hp k' _ h1.2).continuousAt.tendsto.comp continuousAt_snd) (hx.mono fun y hy => hy.2.1)
      refine ⟨h1, h2, fun h3 => hx ?_⟩
      have h4 := hloc k k' x.1 h1.1 x.2 h1.2
        (hW.injOn (hγW k _ h1.1) (hγW k' _ h1.2) (Prod.ext h3 h2))
      filter_upwards [eventually_nhdsWithin_iff.1 h4] with y hy hyA
      exact hyA.2.2 (hy hyA.1 hyA.2.1)
    have hc : ContinuousOn (fun x : ℝ × ℝ => |τ (γ k x.1) - τ (γ k' x.2)|) A := fun x hx =>
      (((ht k _ hx.1.1).continuousAt.comp continuousAt_fst).sub
        ((ht k' _ hx.1.2).continuousAt.comp continuousAt_snd)).abs.continuousWithinAt
    obtain ⟨η, hη, hηA⟩ := hA.exists_forall_le' (a := 0) hc
      fun x hx => abs_pos.2 (sub_ne_zero.2 hx.2.2)
    refine ⟨η, hη, fun u hu u' hu' h1 h2 => ?_⟩
    by_contra h3
    exact (hηA (u, u') ⟨⟨hu, hu'⟩, h1, h3⟩).not_gt h2
  choose η hη hηeq using hη
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ k k', ε ∈ Ioo 0 (η k k') :=
    eventually_all.2 fun k => eventually_all.2 fun k' => Ioo_mem_nhdsGT (hη k k')
  obtain ⟨ε, hεη, hε⟩ := (hsmall.and self_mem_nhdsWithin).exists
  refine ⟨ε, hε, hp, fun k u hu => (ht k u hu).contDiffAt, fun k u hu => ?_, fun k u hu => ?_, hiso,
    fun k u hu h0 => (hcrit k u hu h0).imp_right fun h1 =>
      ⟨h1, (mfderiv_comp_ne_zero hW hlam hα (hγ k) (hγW k u hu)).2⟩,
    fun k k' u hu u' hu' h1 h2 => hηeq k k' u hu u' hu' h1 (h2.trans (hεη k k').2),
    fun k k' u hu u' hu' h1 h2 => (hend k k' u (Ioo_subset_Icc_self hu) u' hu' (hW.injOn
      (hγW k u (Ioo_subset_Icc_self hu)) (hγW k' u' hu') (Prod.ext h2 h1))).resolve_right ?_⟩
  · exact (hev k u hu).mono fun r hr => (hW.height_pos _ hr).le
  · exact (hev k u hu).mono fun r hr => (mfderiv_comp_ne_zero hW hlam hα (hγ k) hr).1
  · rintro ⟨s, -, hs, -, hsx, -, -⟩
    have h3 := hsx a ⟨le_rfl, (hu.1.trans hu.2).le⟩
    have h4 := hsx b ⟨(hu.1.trans hu.2).le, le_rfl⟩
    have h5 : s = 0 := by
      refine le_antisymm ?_ ?_
      · exact nonpos_of_mul_nonneg_left h3 (sub_neg.2 hu.1)
      · exact nonneg_of_mul_nonneg_left h4 (sub_pos.2 hu.2)
    rw [h5, mul_zero] at hs
    exact zero_ne_one hs

end FurtherProofs.ContactClass
