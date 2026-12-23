/-
A branch of an immersed closed curve near a point, as the zero set of a transversal coordinate.
-/
import Canon.Lemmas.Goldman.Loops.Velocity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Branches of an immersed closed curve

Near a point `β t` of a closed curve with nonzero velocity at `t` there are a coordinate `c`
along the branch of the curve through it and a transversal coordinate `w`, whose zero set is the
branch.  A curve which crosses the branch transversally changes the sign of `w`, in the direction
given by the crossing sign.

* `Goldman.exists_branch`: the two coordinates and the change of sign at a crossing.
* `Goldman.finite_preimage`: an immersed closed curve passes through a point finitely often.
-/

open Set Filter Topology
open scoped Manifold ContDiff Real
open Diagram (planeDet)

noncomputable section

namespace Goldman

/-- A function which vanishes at a point where its derivative is not zero has just before the
point the opposite sign to the derivative and just after the point the same sign. -/
theorem eventually_sign_eq_of_hasDerivAt {G : ℝ → ℝ} {τ m : ℝ} (hG : HasDerivAt G m τ)
    (h0 : G τ = 0) (hm : m ≠ 0) :
    (∀ᶠ a in 𝓝[<] τ, SignType.sign (G a) = -SignType.sign m) ∧
      ∀ᶠ b in 𝓝[>] τ, SignType.sign (G b) = SignType.sign m := by
  have hs := (hasDerivAt_iff_tendsto_slope.1 hG).eventually
    ((continuousAt_sign_of_ne_zero hm).preimage_mem_nhds
      ((isOpen_discrete {SignType.sign m}).mem_nhds rfl))
  have key : ∀ x, x ≠ τ → SignType.sign (slope G τ x) = SignType.sign m →
      SignType.sign (G x) = SignType.sign (x - τ) * SignType.sign m := fun x hx h => by
    rw [← h, ← sign_mul, slope_def_field, h0, sub_zero,
      mul_div_cancel₀ _ (sub_ne_zero.2 hx)]
  constructor
  · filter_upwards [hs.filter_mono (nhdsWithin_mono _ fun x hx => ne_of_lt hx),
      self_mem_nhdsWithin] with a h ha
    rw [key a (ne_of_lt ha) h, sign_neg (sub_neg.2 ha), neg_one_mul]
  · filter_upwards [hs.filter_mono (nhdsWithin_mono _ fun x hx => ne_of_gt hx),
      self_mem_nhdsWithin] with b h hb
    rw [key b (ne_of_gt hb) h, sign_pos (sub_pos.2 hb), one_mul]

/-- The linear coordinates of the plane in a basis `a`, `n`. -/
def planeCoordinates (a n : EuclideanSpace ℝ (Fin 2)) (h : planeDet a n ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    ({
      toFun := fun x => x.1 • a + x.2 • n
      map_add' := fun x y => by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
      map_smul' := fun r x => by simp [smul_add, mul_smul]
      invFun := fun x => (planeDet x n / planeDet a n, planeDet a x / planeDet a n)
      left_inv := fun x => by
        have e1 : planeDet (x.1 • a + x.2 • n) n = x.1 * planeDet a n := by
          simp only [planeDet, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have e2 : planeDet a (x.1 • a + x.2 • n) = x.2 * planeDet a n := by
          simp only [planeDet, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        simp only [e1, e2, mul_div_cancel_right₀ _ h]
      right_inv := fun x => by
        have key : planeDet x n • a + planeDet a x • n = planeDet a n • x := by
          ext i
          fin_cases i <;> simp [planeDet] <;> ring
        calc (planeDet x n / planeDet a n) • a + (planeDet a x / planeDet a n) • n
            = (planeDet a n)⁻¹ • (planeDet x n • a + planeDet a x • n) := by
              rw [smul_add, smul_smul, smul_smul, inv_mul_eq_div, inv_mul_eq_div]
          _ = x := by rw [key, inv_smul_smul₀ h] } : (ℝ × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- **A branch of an immersed curve.**  Near `p = β t`, where the velocity of `β` is not zero,
there are a coordinate `c` along the branch through `p` and a coordinate `w` vanishing exactly on
it, and at a transversal crossing of a curve with the branch the sign of `w` changes as the
crossing sign says. -/
theorem exists_branch (o : Manifold.Orientation (𝓡 2) S) (β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯) (t : Circle)
    {p : S} (hp : β t = p) (hv : circleVelocity β t ≠ 0) :
    ∃ (δ : ℝ) (W : Set S) (w c : S → ℝ), 0 < δ ∧ IsOpen W ∧ p ∈ W ∧ ContinuousOn w W ∧
      ContinuousOn c W ∧ c p = 0 ∧
      (∀ y ∈ W, w y = 0 → β (t * Circle.exp (c y)) = y) ∧
      (∀ u, |u| < δ → β (t * Circle.exp u) ∈ W →
        w (β (t * Circle.exp u)) = 0 ∧ c (β (t * Circle.exp u)) = u) ∧
      ∀ (g : ℝ → S) (τ : ℝ), g τ ∈ W → w (g τ) = 0 → MDifferentiableAt 𝓘(ℝ) (𝓡 2) g τ →
        planeDet (pathVelocity (𝓡 2) g τ) (circleVelocity β (t * Circle.exp (c (g τ)))) ≠ 0 →
        (∀ᶠ a in 𝓝[<] τ, (SignType.sign (w (g a)) : ℤ) =
          (orientSign o p : ℤ) * crossingSign o β (t * Circle.exp (c (g τ))) (pathVelocity (𝓡 2) g τ)) ∧
        ∀ᶠ b in 𝓝[>] τ, (SignType.sign (w (g b)) : ℤ) =
          -((orientSign o p : ℤ) * crossingSign o β (t * Circle.exp (c (g τ)))
            (pathVelocity (𝓡 2) g τ)) := by
  obtain ⟨V, hVsub, hV, hpV⟩ := eventually_nhds_iff.1 (eventually_sign_mul_sign_planeDet o p)
  set φ := chartAt (EuclideanSpace ℝ (Fin 2)) p with hφ
  have hpφ : p ∈ φ.source := mem_chart_source _ p
  set b : ℝ → S := fun u => β (t * Circle.exp u) with hb
  have hbs : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ b :=
    β.contMDiff.comp (contMDiff_const.mul contMDiff_circleExp)
  have hb0 : b 0 = p := by simp [hb, hp]
  have hbv : ∀ u, pathVelocity (𝓡 2) b u = circleVelocity β (t * Circle.exp u) := fun u =>
    pathVelocity_mul_circleExp β t u
  set O : Set ℝ := b ⁻¹' φ.source with hOdef
  have hO : IsOpen O := φ.open_source.preimage hbs.continuous
  have h0O : (0 : ℝ) ∈ O := by rw [hOdef, mem_preimage, hb0]; exact hpφ
  set Z : ℝ → EuclideanSpace ℝ (Fin 2) := fun u => φ (b u) with hZ
  have hZd : ∀ u ∈ O, HasDerivAt Z
      (tangentCoordChange (𝓡 2) (b u) p (b u) (circleVelocity β (t * Circle.exp u))) u := fun u hu =>
    hbv u ▸ hasDerivAt_chart_comp (hbs.mdifferentiableAt (by simp)) hu
  have hZc : ContDiffOn ℝ ∞ Z O :=
    ((contMDiffOn_chart (I := 𝓡 2)).comp hbs.contMDiffOn Subset.rfl).contDiffOn
  set v₀ := circleVelocity β t with hv₀
  have hZ0 : deriv Z 0 = v₀ := by
    rw [(hZd 0 h0O).deriv]
    simp only [Circle.exp_zero, mul_one, hb0]
    exact tangentCoordChange_self (mem_extChartAt_source p)
  set n : EuclideanSpace ℝ (Fin 2) := !₂[-v₀ 1, v₀ 0] with hn
  have hdet0 : 0 < planeDet v₀ n := by
    have h1 : planeDet v₀ n = v₀ 0 ^ 2 + v₀ 1 ^ 2 := by simp [planeDet, hn]; ring
    rw [h1]
    by_contra hle
    apply hv
    ext i
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (v₀ 0), sq_nonneg (v₀ 1)]
  -- the parametrisation of a neighbourhood by the two coordinates
  set Φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun x => Z x.1 + x.2 • n with hΦ
  set O' : Set ℝ := O ∩ (fun u => planeDet (deriv Z u) n) ⁻¹' Ioi 0 with hO'def
  have hO' : IsOpen O' := by
    have hd : ContinuousOn (deriv Z) O := hZc.continuousOn_deriv_of_isOpen hO (by simp)
    refine ContinuousOn.isOpen_inter_preimage ?_ hO isOpen_Ioi
    have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) => planeDet x n := by
      unfold planeDet
      fun_prop
    exact h1.comp_continuousOn hd
  have h0O' : (0 : ℝ) ∈ O' := ⟨h0O, by rw [mem_preimage, hZ0]; exact hdet0⟩
  have hΦd : ∀ (x : ℝ × ℝ) (hx : x.1 ∈ O'), HasFDerivAt Φ
      (planeCoordinates (deriv Z x.1) n (ne_of_gt hx.2)).toContinuousLinearMap x := by
    intro x hx
    exact ((hZd x.1 hx.1).differentiableAt.hasDerivAt.hasFDerivAt.comp x
      hasFDerivAt_fst).add (hasFDerivAt_snd.smul_const n)
  have hΦc : ContDiffAt ℝ 1 Φ (0, 0) := by
    refine ContDiffAt.add ?_ (contDiffAt_snd.smul contDiffAt_const)
    exact ContDiffAt.comp (g := Z) ((0, 0) : ℝ × ℝ)
      ((hZc.contDiffAt (hO.mem_nhds h0O)).of_le (by simp))
      contDiffAt_fst
  have hstrict := hΦc.hasStrictFDerivAt' (hΦd (0, 0) h0O') one_ne_zero
  set h := (hstrict.toOpenPartialHomeomorph Φ).restrOpen (O' ×ˢ univ) (hO'.prod isOpen_univ)
    with hh
  have hcoe : ∀ x, h x = Φ x := fun _ => rfl
  have h00 : ((0, 0) : ℝ × ℝ) ∈ h.source :=
    ⟨hstrict.mem_toOpenPartialHomeomorph_source, h0O', mem_univ _⟩
  have hsymm : ∀ x ∈ h.source, h.symm (Φ x) = x := fun x hx => by
    rw [← hcoe]
    exact h.left_inv hx
  have hφp : φ p = Φ (0, 0) := by simp [hΦ, hZ, hb0]
  -- a bound on the parameter
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    (((continuous_id.prodMk continuous_const : Continuous fun u : ℝ => (u, (0 : ℝ))).continuousAt)
      |>.preimage_mem_nhds (h.open_source.mem_nhds h00))
  set W : Set S := (φ.source ∩ φ ⁻¹' h.target) ∩ V with hWdef
  have hW : IsOpen W := (φ.isOpen_inter_preimage h.open_target).inter hV
  have hpW : p ∈ W := ⟨⟨hpφ, by rw [mem_preimage, hφp, ← hcoe]; exact h.map_source h00⟩, hpV⟩
  have hinvc : ContinuousOn (fun y => h.symm (φ y)) W :=
    h.continuousOn_symm.comp (φ.continuousOn.mono fun y hy => hy.1.1) fun y hy => hy.1.2
  refine ⟨δ, W, fun y => (h.symm (φ y)).2, fun y => (h.symm (φ y)).1, hδ, hW, hpW,
    continuous_snd.comp_continuousOn hinvc, continuous_fst.comp_continuousOn hinvc, ?_, ?_, ?_, ?_⟩
  · simp only [hφp, hsymm _ h00]
  · intro y hy hw
    have hs : h.symm (φ y) ∈ h.source := h.map_target hy.1.2
    have e : Φ (h.symm (φ y)) = φ y := h.right_inv hy.1.2
    simp only [hΦ, hw, zero_smul, add_zero] at e
    exact φ.injOn hs.2.1.1 hy.1.1 e
  · intro u hu hmem
    have hus : (u, (0 : ℝ)) ∈ h.source := hball (by simpa [Metric.mem_ball, dist_eq_norm] using hu)
    have e : φ (β (t * Circle.exp u)) = Φ (u, 0) := by simp [hΦ, hZ, hb]
    simp only [e, hsymm _ hus, and_self]
  intro g τ hgτ hw hg hdet
  set u := (h.symm (φ (g τ))).1 with hu
  have hs : h.symm (φ (g τ)) ∈ h.source := h.map_target hgτ.1.2
  have hx : h.symm (φ (g τ)) = (u, 0) := Prod.ext rfl hw
  have huO : u ∈ O' := hs.2.1
  have hbu : b u = g τ := by
    have e : Φ (h.symm (φ (g τ))) = φ (g τ) := h.right_inv hgτ.1.2
    simp only [hx, hΦ, zero_smul, add_zero] at e
    exact φ.injOn huO.1 hgτ.1.1 e
  set T := tangentCoordChange (𝓡 2) (g τ) p (g τ) with hT
  set v := pathVelocity (𝓡 2) g τ with hvdef
  set a := circleVelocity β (t * Circle.exp u) with hadef
  have hZu : deriv Z u = T a := by
    rw [(hZd u huO.1).deriv, hbu]
  -- the derivative of the transversal coordinate along the curve
  have hsymd : HasFDerivAt h.symm
      (((planeCoordinates (deriv Z u) n (ne_of_gt huO.2)).symm :
        EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (ℝ × ℝ)) : EuclideanSpace ℝ (Fin 2) →L[ℝ] (ℝ × ℝ))
      (φ (g τ)) := by
    refine h.hasFDerivAt_symm hgτ.1.2 ?_
    rw [hx]
    exact hΦd (u, 0) huO
  have hG : HasDerivAt (fun σ => (h.symm (φ (g σ))).2)
      (planeDet (deriv Z u) (T v) / planeDet (deriv Z u) n) τ :=
    HasFDerivAt.comp_hasDerivAt (l := fun z => (h.symm z).2) (f := fun σ => φ (g σ)) τ
      ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := h.symm (φ (g τ)))).comp (φ (g τ)) hsymd)
      (hasDerivAt_chart_comp hg hgτ.1.1)
  have hd : 0 < planeDet (deriv Z u) n := huO.2
  -- the sign of that derivative
  have hm : planeDet (deriv Z u) (T v) / planeDet (deriv Z u) n ≠ 0 := by
    refine div_ne_zero ?_ hd.ne'
    rw [hZu, planeDet_map]
    refine mul_ne_zero (fun h0 => hd.ne' ?_) ?_
    · obtain ⟨x, hx0⟩ : ∃ x, T x = n := by
        refine ⟨tangentCoordChange (𝓡 2) p (g τ) (g τ) n, ?_⟩
        have h1 : g τ ∈ (extChartAt (𝓡 2) p).source := by rw [extChartAt_source]; exact hgτ.1.1
        rw [hT, tangentCoordChange_comp ⟨⟨h1, mem_extChartAt_source _⟩, h1⟩,
          tangentCoordChange_self h1]
      rw [hZu, ← hx0, planeDet_map, h0, zero_mul]
    · intro h0
      exact hdet (by simp only [planeDet] at h0 ⊢; linarith)
  obtain ⟨hq, hsgn⟩ := hVsub (g τ) hgτ.2
  have hsign : (SignType.sign (planeDet (deriv Z u) (T v) / planeDet (deriv Z u) n) : ℤ) =
      -((orientSign o p : ℤ) * crossingSign o β (t * Circle.exp u) v) := by
    rw [div_eq_mul_inv, sign_mul, sign_pos (inv_pos.2 hd), mul_one, hZu,
      show planeDet (T a) (T v) = -planeDet (T v) (T a) by simp only [planeDet]; ring,
      Left.sign_neg, SignType.coe_neg, crossingSign, show β (t * Circle.exp u) = g τ from hbu,
      ← hsgn v a, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
  obtain ⟨hl, hr⟩ := eventually_sign_eq_of_hasDerivAt hG (by simpa using hw) hm
  constructor
  · filter_upwards [hl] with x hx
    rw [hx, SignType.coe_neg, hsign, neg_neg]
  · filter_upwards [hr] with x hx
    rw [hx, hsign]

/-- The parameters near `t` are `t * exp u` for small `u`. -/
theorem map_mul_circleExp_nhds (t : Circle) :
    Filter.map (fun u : ℝ => t * Circle.exp u) (𝓝 0) = 𝓝 t := by
  have h1 : Filter.map Circle.exp (𝓝 (0 : ℝ)) = 𝓝 (1 : Circle) := by
    rw [isLocalHomeomorph_circleExp.map_nhds_eq, Circle.exp_zero]
  have h2 : Filter.map (fun x : Circle => t * x) (𝓝 1) = 𝓝 t := by
    simp
  rw [← h2, ← h1, Filter.map_map]
  rfl

/-- An immersed closed curve passes only finitely often through a point. -/
theorem finite_preimage [T2Space S] (o : Manifold.Orientation (𝓡 2) S)
    (β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯)
    (hβ : ∀ t, circleVelocity β t ≠ 0) (p : S) : (β ⁻¹' {p}).Finite := by
  refine (isClosed_singleton.preimage β.contMDiff.continuous).isCompact.finite ?_
  rw [isDiscrete_iff_nhdsNE]
  intro t ht
  obtain ⟨δ, W, w, c, hδ, hW, hpW, -, -, hc0, -, hu, -⟩ := exists_branch o β t ht (hβ t)
  rw [inf_principal_eq_bot, mem_nhdsWithin_iff_eventually, ← map_mul_circleExp_nhds t,
    eventually_map]
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with u hu' hne
  intro hmem
  apply hne
  have hb : β (t * Circle.exp u) = p := hmem
  have h := (hu u (by simpa [Metric.mem_ball, dist_eq_norm] using hu') (hb ▸ hpW)).2
  rw [hb, hc0] at h
  simp [← h]

end Goldman

end
