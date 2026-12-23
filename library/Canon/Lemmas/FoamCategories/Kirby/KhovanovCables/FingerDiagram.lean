/-
The projections of cables with a finger.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.DrawnCable
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Finger
import Canon.Lemmas.Knot.Cobordism.GeneralPosition
import Canon.Lemmas.Links3.Knot.CobordismTangent

/-!
# Cables with a finger, drawn

A cable with a finger along a narrow ribbon tube has a regular projection if the finger runs along
parallels wherever the projection passes other points of the link.

## Main results

* `Knot.Tube.IsRibbon.planeDet_ne_zero`: the ribbons are immersed in the plane of projection.
* `FoamCat.KirbyColour.exists_isProjectionOf_fingerSet`: the projection.
-/

open scoped Manifold ContDiff Topology
open Diagram Filter
open Lasagna.CableBraid.Winding (tubeOffset)

noncomputable section

/-- The velocity of a curve that runs among the parallels of a plane curve. -/
theorem Diagram.hasDerivAt_parallel_comp {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : ContDiff ℝ ∞ γ)
    {σ θ : ℝ → ℝ} {t σ' θ' : ℝ} (hσ : HasDerivAt σ σ' t) (hθ : HasDerivAt θ θ' t) :
    HasDerivAt (fun u => parallel γ (σ u) (θ u))
      (θ' • deriv (parallel γ (σ t)) (θ t) + σ' • quarter (deriv γ (θ t))) t := by
  have hF := ((contDiff_parallel hγ).differentiable (by simp) (σ t, θ t)).hasFDerivAt
  have h1 : fderiv ℝ (fun p : ℝ × ℝ => parallel γ p.1 p.2) (σ t, θ t) (0, 1) =
      deriv (parallel γ (σ t)) (θ t) :=
    (hF.comp_hasDerivAt (θ t)
      ((hasDerivAt_const (θ t) (σ t)).prodMk (hasDerivAt_id (θ t)))).deriv.symm
  have h2 : fderiv ℝ (fun p : ℝ × ℝ => parallel γ p.1 p.2) (σ t, θ t) (1, 0) =
      quarter (deriv γ (θ t)) := by
    have h3 : HasDerivAt (fun s : ℝ => parallel γ s (θ t)) (quarter (deriv γ (θ t))) (σ t) := by
      simpa [parallel] using ((hasDerivAt_id (σ t)).smul_const (quarter (deriv γ (θ t)))).const_add
        (γ (θ t))
    exact (HasFDerivAt.comp_hasDerivAt (f := fun s => (s, θ t)) (σ t) hF
      ((hasDerivAt_id (σ t)).prodMk (hasDerivAt_const (σ t) (θ t)))).unique h3
  refine (hF.comp_hasDerivAt t (hσ.prodMk hθ)).congr_deriv ?_
  rw [← h1, ← h2, ← map_smul, ← map_smul, ← map_add]
  simp

/-- The velocity of a curve in the points of a link is a multiple of the velocity of the link. -/
theorem Knot.Link.exists_smul_deriv_eq {N : ℕ} (X : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) N)
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} {w : EuclideanSpace ℝ (Fin 3)} {u : ℝ}
    (hc : HasDerivAt c w u) (hs : ∀ᶠ r in 𝓝 u, c r ∈ X.carrier) {a : Fin N} {t : ℝ}
    (h : c u = X a t) : ∃ r : ℝ, w = r • deriv (X a) t := by
  have h1 : (1 : ℝ) ∈ tangentConeAt ℝ {r | c r ∈ X.carrier} u := by
    rw [tangentConeAt_of_mem_nhds hs]
    trivial
  have h2 := tangentConeAt_mono (t := {p : EuclideanSpace ℝ (Fin 3) × ℝ | p.1 ∈ X.carrier})
    (Set.image_subset_iff.2 fun r hr => hr)
    ((hc.prodMk (hasDerivAt_const u (0 : ℝ))).hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone h1)
  rw [h] at h2
  simpa using (Published3.mem_tangentConeAt_cylinder_iff a t 0).1 h2

namespace Knot.Tube.IsRibbon

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {D : PlaneDiagram n} {T : Tube L}
  {ε : ℝ}

/-- The parametrizations of a ribbon tube are smooth. -/
theorem contDiff (hT : T.IsRibbon ε) (j : Fin n) : ContDiff ℝ ∞ (T j) := by
  rw [show T j = fun p => besidePoint L j (p.1, tubeOffset ε p.2) from
    funext fun p => hT.2 j p.1 p.2]
  exact (contDiff_besidePoint j).comp
    (contDiff_fst.prodMk ((contDiff_tubeOffset ε).comp contDiff_snd))

/-- The points of a ribbon lie over the parallels of the diagram. -/
theorem vertProj_apply (hT : T.IsRibbon ε) (hD : D.IsProjectionOf L) (j : Fin n) (θ : ℝ) (z : ℂ) :
    vertProj (T j (θ, z)) = Diagram.parallel (D j) (-(ε * Real.arctan z.re)) θ := by
  obtain ⟨h2, h3⟩ := hD.deriv_apply j θ
  rw [hT.2]
  ext k
  fin_cases k
  · simp [besidePoint, tubeOffset, Diagram.parallel, vertProj, hD.1 j θ, h2, h3]
  · simp [besidePoint, tubeOffset, Diagram.parallel, vertProj, hD.1 j θ, h2, h3]
    ring

/-- **The ribbons are immersed** in the plane of projection. -/
theorem planeDet_ne_zero (hT : T.IsRibbon ε) (hD : D.IsProjectionOf L) (j : Fin n) (θ x : ℝ) :
    planeDet (deriv (Diagram.parallel (D j) (-(ε * Real.arctan x))) θ)
      (quarter (deriv (D j) θ)) ≠ 0 := by
  intro h0
  set A := deriv (Diagram.parallel (D j) (-(ε * Real.arctan x))) θ with hA
  set B := quarter (deriv (D j) θ) with hB
  have hx : 1 + x ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg one_pos (sq_nonneg x)).ne'
  obtain ⟨b, hb⟩ : ∃ b : ℝ, A = b • B := by
    have hB0 : B 0 ≠ 0 ∨ B 1 ≠ 0 := by
      by_contra! hc
      refine D.deriv_ne_zero j θ ?_
      ext k
      fin_cases k
      · exact hc.2
      · simpa [hB] using hc.1
    rcases hB0 with h | h
    · refine ⟨A 0 / B 0, ?_⟩
      ext k
      fin_cases k
      · simp [h]
      · simp only [planeDet] at h0
        simp
        field_simp
        linarith
    · refine ⟨A 1 / B 1, ?_⟩
      ext k
      fin_cases k
      · simp only [planeDet] at h0
        simp
        field_simp
        linarith
      · simp [h]
  set β := b * (1 + x ^ 2) / ε with hβ
  set κ := deriv (L j) θ 2 with hκ
  have h1 : HasDerivAt (fun u : ℝ => θ + u) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add θ
  have hre : HasDerivAt (fun u : ℝ => x + β * u) β 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul β).const_add x
  have him : HasDerivAt (fun u : ℝ => -κ * u) (-κ) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-κ)
  have h2 : HasDerivAt (fun u : ℝ => Complex.equivRealProdCLM.symm (x + β * u, -κ * u))
      (Complex.equivRealProdCLM.symm (β, -κ)) 0 :=
    Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hre.prodMk him)
  refine Knot.Tube.mfderiv_comp_ne_zero (T.contMDiff j) h1 h2 (Or.inl one_ne_zero)
    (T.mfderiv_injective j _) ?_
  set c : ℝ → EuclideanSpace ℝ (Fin 3) := fun u =>
    T j (θ + u, Complex.equivRealProdCLM.symm (x + β * u, -κ * u)) with hc
  have hcd : DifferentiableAt ℝ c 0 := (((hT.contDiff j).differentiable (by simp)) _).comp (0 : ℝ)
    (h1.differentiableAt.prodMk h2.differentiableAt)
  have hw : deriv c 0 = 0 := by
    refine eq_of_vertProj_eq ?_ ?_
    · have hσ : HasDerivAt (fun u : ℝ => -(ε * Real.arctan (x + β * u)))
          (-(ε * (1 / (1 + (x + β * 0) ^ 2) * β))) 0 := (hre.arctan.const_mul ε).neg
      have h3 := hasDerivAt_parallel_comp (D.contDiff j) hσ h1
      rw [mul_zero, add_zero, add_zero, one_smul, ← hA, ← hB, hb, ← add_smul,
        show b + -(ε * (1 / (1 + x ^ 2) * β)) = 0 by
          rw [hβ]
          field_simp [hT.1.ne']
          ring, zero_smul] at h3
      rw [← deriv_vertProj_comp hcd, ← vertProjL_apply, map_zero]
      refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)).deriv
      rw [hc, hT.vertProj_apply hD]
      rfl
    · have h3 : HasDerivAt (fun u : ℝ => L j (θ + u) 2 + ε * Real.arctan (-κ * u / ε)) 0 0 := by
        have h4 : HasDerivAt (fun u : ℝ => L j (θ + u) 2) κ 0 := by
          have h5 : HasDerivAt (fun u : ℝ => L j u 2) κ (θ + 0) := by
            rw [add_zero, hκ]
            exact (EuclideanSpace.proj (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt θ
              ((L.contDiff j).differentiable (by simp) θ).hasDerivAt
          exact (h5.comp (0 : ℝ) h1).congr_deriv (mul_one κ)
        refine (h4.add ((him.div_const ε).arctan.const_mul ε)).congr_deriv ?_
        field_simp [hT.1.ne']
        simp
      rw [deriv_euclidean_apply hcd]
      refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)).deriv
      simp [hc, hT.2, besidePoint, tubeOffset]
  rw [mfderiv_eq_fderiv]
  exact (hw ▸ hcd.hasDerivAt : HasDerivAt c 0 0).hasFDerivAt.fderiv.trans
    (ContinuousLinearMap.ext fun r => smul_zero r)

end Knot.Tube.IsRibbon

namespace FoamCat.KirbyColour

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {m : Fin n → ℕ}

/-- **A cable with a finger along a narrow ribbon tube has a regular projection** if at each point
of the finger either its half width is constant nearby or no other point of the link has the same
projection. -/
theorem exists_isProjectionOf_fingerSet {D : PlaneDiagram n} (hD : D.IsProjectionOf L) {ε₀ δ ε : ℝ}
    (hg : IsFamilyGrid D (fun i t => L i t 2) ε₀ δ) {T : Knot.Tube L} (hT : T.IsRibbon ε)
    (hε : 2 * ε ≤ ε₀) {i : Fin n} {y : Parallel m → ℝ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (hreg : ∀ θ, v θ = 0 → deriv v θ ≠ 0)
    (hclear : ∀ θ x, Real.arctan x ^ 2 = v θ → (∀ᶠ θ' in 𝓝 θ, v θ' = v θ) ∨
      ∀ p ∈ fingerSet T i y v, vertProj p = vertProj (T i (θ, (x : ℂ))) → p = T i (θ, (x : ℂ)))
    {N : ℕ} {X : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) N}
    (hX : X.carrier = fingerSet T i y v) : ∃ E : PlaneDiagram N, E.IsProjectionOf X := by
  have hσ : ∀ x : ℝ, |-(ε * Real.arctan x)| ≤ ε₀ := fun x => by
    rw [abs_neg, abs_mul, abs_of_pos hT.1, mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) hT.1.le) hε
    · linarith [Real.neg_pi_div_two_lt_arctan x, Real.pi_le_four]
    · linarith [Real.arctan_lt_pi_div_two x, Real.pi_le_four]
  have hmem : ∀ a t, X a t ∈ fingerSet T i y v := fun a t => hX ▸ Set.mem_iUnion.2 ⟨a, t, rfl⟩
  -- the velocity of the link, from a curve in its points
  have curve : ∀ {a : Fin N} {t : ℝ} {j : Fin n} {θ x : ℝ → ℝ} {θ' x' u : ℝ},
      HasDerivAt θ θ' u → HasDerivAt x x' u →
      (∀ᶠ r in 𝓝 u, T j (θ r, (x r : ℂ)) ∈ fingerSet T i y v) → T j (θ u, (x u : ℂ)) = X a t →
      (θ' ≠ 0 ∨ x' ≠ 0) → vertProj (deriv (X a) t) ≠ 0 ∧ (x' = 0 → ∃ r : ℝ, r ≠ 0 ∧
        vertProj (deriv (X a) t) =
          r • deriv (parallel (D j) (-(ε * Real.arctan (x u)))) (θ u)) := by
    intro a t j θ x θ' x' u hθ hx hs h hne
    have hcd : DifferentiableAt ℝ (fun r => T j (θ r, (x r : ℂ))) u :=
      ((hT.contDiff j).differentiable (by simp) _).comp u
        (hθ.differentiableAt.prodMk hx.ofReal_comp.differentiableAt)
    obtain ⟨r, hr⟩ := X.exists_smul_deriv_eq hcd.hasDerivAt (by rwa [hX]) h
    have hdet := hT.planeDet_ne_zero hD j (θ u) (x u)
    have hF := hasDerivAt_parallel_comp (D.contDiff j) (hx.arctan.const_mul ε).neg hθ
    set A := deriv (parallel (D j) (-(ε * Real.arctan (x u)))) (θ u)
    set B := quarter (deriv (D j) (θ u))
    have hx0 : 1 + x u ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).ne'
    have h1 : r • vertProj (deriv (X a) t) =
        θ' • A + (-(ε * (1 / (1 + x u ^ 2) * x'))) • B := by
      rw [← vertProjL_apply, ← map_smul, ← hr, vertProjL_apply, ← deriv_vertProj_comp hcd]
      refine (hF.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)).deriv
      exact (hT.vertProj_apply hD j (θ r) (x r)).trans (by rw [Complex.ofReal_re]; rfl)
    have h2 : r • vertProj (deriv (X a) t) ≠ 0 := by
      intro h0
      rw [h0] at h1
      have h3 : θ' * planeDet A B = 0 := by
        have h4 := congrArg (fun v => planeDet v B) h1
        simp only [planeDet, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h4 ⊢
        linear_combination -h4
      have h4 := (mul_eq_zero.1 h3).resolve_right hdet
      rw [h4, zero_smul, zero_add] at h1
      have h5 := hne.resolve_left (not_not.2 h4)
      rcases smul_eq_zero.1 h1.symm with h6 | h6
      · have h7 : ε * (1 / (1 + x u ^ 2) * x') ≠ 0 :=
          mul_ne_zero hT.1.ne' (mul_ne_zero (one_div_ne_zero hx0) h5)
        exact h7 (neg_eq_zero.1 h6)
      · exact hdet (by rw [h6]; simp [planeDet])
    obtain ⟨h3, h4⟩ := smul_ne_zero_iff.1 h2
    refine ⟨h4, fun h5 => ⟨r⁻¹ * θ', mul_ne_zero (inv_ne_zero h3) (hne.resolve_right
      (not_not.2 h5)), ?_⟩⟩
    rw [h5, mul_zero, mul_zero, neg_zero, zero_smul, add_zero] at h1
    rw [mul_smul, ← h1, inv_smul_smul₀ h3]
  have key : ∀ a t, ∃ (j : Fin n) (θ x : ℝ), T j (θ, (x : ℂ)) = X a t ∧
      vertProj (deriv (X a) t) ≠ 0 ∧
      ((∃ p ∈ fingerSet T i y v, vertProj p = vertProj (X a t) ∧ p ≠ X a t) → ∃ r : ℝ, r ≠ 0 ∧
        vertProj (deriv (X a) t) = r • deriv (parallel (D j) (-(ε * Real.arctan x))) θ) := by
    intro a t
    rcases hmem a t with ⟨b, θ, h⟩ | ⟨θ, x, hx, h⟩
    · obtain ⟨h1, h2⟩ := curve (hasDerivAt_id θ) (hasDerivAt_const θ (y b))
        (Eventually.of_forall fun r => Or.inl ⟨b, r, rfl⟩) h (Or.inl one_ne_zero)
      exact ⟨_, _, _, h, h1, fun _ => h2 rfl⟩
    · have hflat : (∃ p ∈ fingerSet T i y v, vertProj p = vertProj (X a t) ∧ p ≠ X a t) →
          deriv v θ = 0 := by
        rintro ⟨p, hp, h1, h2⟩
        rw [← h] at h1 h2
        rw [EventuallyEq.deriv_eq ((hclear θ x hx).resolve_right fun h3 => h2 (h3 p hp h1))]
        exact deriv_const θ (v θ)
      have hv' := (hv.differentiable (by simp) θ).hasDerivAt
      rcases eq_or_ne x 0 with rfl | h0
      · rw [Real.arctan_zero, zero_pow two_ne_zero] at hx
        have hs : HasStrictDerivAt v (deriv v θ) θ := hv.contDiffAt.hasStrictDerivAt (by simp)
        have h0 := hreg θ hx.symm
        set g := hs.localInverse v _ θ h0
        have hg0 : g 0 = θ := by
          rw [hx]
          exact (hs.eventually_left_inverse h0).self_of_nhds
        have hsq : HasDerivAt (fun r : ℝ => Real.arctan r ^ 2) 0 0 := by
          exact ((Real.hasDerivAt_arctan 0).pow 2).congr_deriv (by simp)
        have hg' : HasDerivAt g (deriv v θ)⁻¹ (Real.arctan 0 ^ 2) := by
          rw [Real.arctan_zero, zero_pow two_ne_zero, hx]
          exact (hs.to_localInverse h0).hasDerivAt
        obtain ⟨h1, -⟩ := curve (hg'.comp (0 : ℝ) hsq) (hasDerivAt_id (0 : ℝ)) (j := i) (a := a)
          (t := t) (by
            have h2 : ∀ᶠ r in 𝓝 (Real.arctan 0 ^ 2), v (g r) = r := by
              rw [Real.arctan_zero, zero_pow two_ne_zero, hx]
              exact hs.eventually_right_inverse h0
            filter_upwards [hsq.continuousAt.eventually h2] with r hr
            exact Or.inr ⟨_, r, hr.symm, rfl⟩)
          (by simpa [hg0] using h) (Or.inr one_ne_zero)
        exact ⟨i, θ, 0, h, h1, fun h2 => absurd (hflat h2) h0⟩
      · have hpos : 0 < v θ := by
          have h1 : Real.arctan x ≠ 0 := fun h2 => h0 (by simpa using congrArg Real.tan h2)
          rw [← hx]
          positivity
        have hφ : HasDerivAt (fun r => Real.arctan x * √(v r / v θ))
            (Real.arctan x * (deriv v θ / v θ / (2 * √(v θ / v θ)))) θ :=
          ((hv'.div_const (v θ)).sqrt (by rw [div_self hpos.ne']; exact one_ne_zero)).const_mul _
        have hφ0 : Real.arctan x * √(v θ / v θ) = Real.arctan x := by
          rw [div_self hpos.ne', Real.sqrt_one, mul_one]
        have hx' := (Real.hasDerivAt_tan (x := Real.arctan x * √(v θ / v θ)) (by
          rw [hφ0]; exact (Real.cos_arctan_pos x).ne')).comp θ hφ
        have hxx : Real.tan (Real.arctan x * √(v θ / v θ)) = x := by rw [hφ0, Real.tan_arctan]
        obtain ⟨h1, h2⟩ := curve (hasDerivAt_id θ) hx' (j := i) (a := a) (t := t) (by
            have h3 : ∀ᶠ r in 𝓝 θ, Real.arctan x * √(v r / v θ) ∈
                Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
              hφ.continuousAt.eventually_mem (Ioo_mem_nhds
                (by rw [hφ0]; exact Real.neg_pi_div_two_lt_arctan x)
                (by rw [hφ0]; exact Real.arctan_lt_pi_div_two x))
            filter_upwards [h3, hv'.continuousAt.eventually (lt_mem_nhds hpos)] with r hr hr'
            refine Or.inr ⟨r, _, ?_, rfl⟩
            rw [Function.comp_apply, Real.arctan_tan hr.1 hr.2, mul_pow, hx,
              Real.sq_sqrt (div_pos hr' hpos).le, mul_div_cancel₀ _ hpos.ne'])
          (by simpa [hxx] using h) (Or.inl one_ne_zero)
        refine ⟨i, θ, x, h, h1, fun h3 => ?_⟩
        have h4 := h2 (by rw [hflat h3]; simp)
        simpa [hxx] using h4
  choose own θ x hpt hne hflat using key
  have hproj : ∀ a t, vertProj (X a t) =
      parallel (D (own a t)) (-(ε * Real.arctan (x a t))) (θ a t) := fun a t => by
    rw [← hpt, hT.vertProj_apply hD]
    rfl
  have hwin : ∀ {a b : Fin N} {s t : ℝ}, vertProj (X a s) = vertProj (X b t) →
      ¬ SameParam a b s t → ∃ p q, D.IsCrossingParam (own a s) (own b t) p q ∧
        |θ a s - p| < δ ∧ |θ b t - q| < δ := by
    intro a b s t h hst
    rw [hproj, hproj] at h
    rcases hg.complete _ _ _ _ _ _ (hσ _) (hσ _) h with ⟨hl, ho, k, hk⟩ | h'
    · refine absurd (X.injective ?_) hst
      have hx : x a s = x b t :=
        Real.arctan_injective (mul_left_cancel₀ hT.1.ne' (neg_injective hl))
      rw [← hpt, ← hpt, hx, ho, show θ a s = θ b t + k • (2 * Real.pi) by
        rw [zsmul_eq_mul]; linarith]
      exact Function.Periodic.zsmul (f := fun u => T (own b t) (u, (x b t : ℂ)))
        (fun u => T.periodic _ u _) k _
    · exact h'
  have heq : ∀ {i j j' : Fin n} {a b a' b' t : ℝ}, D.IsCrossingParam i j a b →
      D.IsCrossingParam i j' a' b' → |t - a| < δ → |t - a'| < δ → a = a' := by
    intro i j j' a b a' b' t h h' h1 h2
    by_contra hne
    have h3 := hg.separated _ _ _ _ _ _ _ h h' hne
    have h4 := abs_lt.1 h1
    have h5 := abs_lt.1 h2
    have h6 : |a - a'| < 2 * δ := by
      rw [abs_lt]
      constructor <;> linarith
    linarith [hg.δ_pos]
  have hder : ∀ a t, deriv (fun t => vertProj (X a t)) t = vertProj (deriv (X a) t) := fun a t =>
    deriv_vertProj_comp ((X.contDiff a).differentiable (by simp) t)
  refine (exists_isProjectionOf_iff X _ fun a t => rfl).2 ⟨fun a t => ?_, fun a b s t h hst => ?_,
    fun a b c s t u h h' => ?_⟩
  · rw [hder]
    exact hne a t
  · have hp : X a s ≠ X b t := fun h' => hst (X.injective h')
    obtain ⟨r, hr, h1⟩ := hflat a s ⟨_, hmem b t, h.symm, hp.symm⟩
    obtain ⟨r', hr', h2⟩ := hflat b t ⟨_, hmem a s, h, hp⟩
    obtain ⟨p, q, hpq, hs, ht⟩ := hwin h hst
    have h3 := left_ne_zero_of_mul (hg.planeDet_pos _ _ _ _ hpq _ _ _ _ (hσ (x a s)) (hσ (x b t))
      hs ht).ne'
    rw [hder, hder, h1, h2]
    convert mul_ne_zero (mul_ne_zero hr hr') h3 using 1
    simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
    ring
  · by_contra! hc
    obtain ⟨h1, h2, h3⟩ := hc
    obtain ⟨p, q, hpq, hs, ht⟩ := hwin h h1
    obtain ⟨p', q', hpq', ht', hu'⟩ := hwin h' h2
    obtain ⟨p'', q'', hpq'', hs'', hu''⟩ := hwin (h.trans h') h3
    have e1 : q = p' := heq hpq.symm hpq' ht ht'
    have e2 : p = p'' := heq hpq hpq'' hs hs''
    have e3 : q' = q'' := heq hpq'.symm hpq''.symm hu' hu''
    subst e1 e2 e3
    rcases D.no_triple hpq.1 hpq'.1 with h6 | h6 | h6
    · exact hpq.2 h6
    · exact hpq'.2 h6
    · exact hpq''.2 h6

end FoamCat.KirbyColour

end
