/-
Lemmas only: maps to the circle that are angles in the tubes of a link give sheets in the
complement.
-/
import Canon.Lemmas.FloerLinks.Detection.Hierarchy.Proofs.FirstPieceExists
import Canon.Lemmas.FloerLinks.GrigsbyNi.Pair.Proofs.SheetTransfer
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.Sheet

/-!
# Sheets in the complement of a link

A smooth map to the circle of the complement of a link, regular at its value one in the exterior
and a non-zero power of the angle on every disc near the unit tori, is a sheet of the exterior
inside the complement.

## Main results

* `FloerLinks.GrigsbyNi.isSideSheet_of_angle`
* `FloerLinks.GrigsbyNi.eulerBound_of_val`
-/

noncomputable section

open Set Metric Function Filter Topology Canon Knot Canon.Sutured Manifold3.DoubleSum
open scoped Manifold ContDiff Real

namespace FloerLinks.GrigsbyNi

/-- An Euler bound of a compact set of an open subspace may be tested in the whole space. -/
theorem eulerBound_of_val {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {U : TopologicalSpace.Opens M} {S : Set U}
    {m : ℕ} (hS : IsCompact S) (h : EulerBound (Subtype.val '' S) m) : EulerBound S m := by
  rintro Z hZ ⟨W, hW, rfl⟩
  obtain ⟨χ, hχ, hle⟩ := h (Subtype.val '' (S ∩ W))
    ((hS.of_isClosed_subset hZ inter_subset_left).image continuous_subtype_val).isClosed
    ⟨Subtype.val '' W, U.isOpen.isOpenMap_subtype_val W hW, image_inter Subtype.val_injective⟩
  exact ⟨χ, hχ.of_homeomorph (IsEmbedding.subtypeVal.homeomorphImage (S ∩ W)).symm, hle⟩

variable {m : ℕ} {L : Link (𝓡 3) SphereThree m}

/-- **A map that is a power of the angle near the unit tori gives a sheet.** -/
theorem isSideSheet_of_angle (T : Tube L) {P : Piece SphereThree}
    (hside : P.side = (⋃ i, T.circleTube i '' (univ ×ˢ ball 0 1))ᶜ)
    (hh : ∀ i z, ∀ w : ℂ, ‖w‖ < 2 → P.height (T.circleTube i (z, w)) = ‖w‖ ^ 2 - 1)
    (hedge : ∀ x, P.height x = 0 → ∃ i θ, ∃ w : ℂ, ‖w‖ = 1 ∧ T i (θ, w) = x)
    (hcpt : Chartwise.IsCompactSide fun x : L.complement => P.height (x : SphereThree))
    {φ : SphereThree → ℂ} (hφ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ (L.complement : Set SphereThree))
    (hn : ∀ x ∈ (L.complement : Set SphereThree), ‖φ x‖ = 1)
    (hreg : ∀ x ∈ (⋃ i, T.circleTube i '' (univ ×ˢ ball 0 1))ᶜ, φ x = 1 →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x ≠ 0)
    (hang : ∀ i, ∃ e : ℤ, e ≠ 0 ∧ ∀ θ, ∃ C : ℂ, ∀ w : ℂ, 1 / 2 < ‖w‖ → ‖w‖ < 3 / 2 →
      φ (T i (θ, w)) = C * (w / (‖w‖ : ℂ)) ^ e) :
    IsSideSheet (fun x : L.complement => P.height (x : SphereThree))
      (fun x => φ (x : SphereThree)) := by
  have hd : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hat : ∀ x : L.complement, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ (x : SphereThree) := fun x =>
    hφ.contMDiffAt ((L.complement).isOpen.mem_nhds x.2)
  have hval : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (F : SphereThree → V)
      (x : L.complement), MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) F (x : SphereThree) →
      (mfderiv (𝓡 3) 𝓘(ℝ, V) (fun y : L.complement => F (y : SphereThree)) x :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] V) = mfderiv (𝓡 3) 𝓘(ℝ, V) F (x : SphereThree) := by
    intro V _ _ F x hF
    have h := mfderiv_comp x hF
      ((contMDiff_subtype_val (n := (∞ : ℕ∞ω))).mdifferentiableAt (x := x) hd)
    rw [Manifold.mfderiv_opens_subtype_val] at h
    exact h
  have hnt : ∀ x : L.complement, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => nearTurn (φ y))
      (x : SphereThree) := fun x =>
    ((contDiff_nearTurn.contMDiff.contMDiffAt).comp _ (hat x)).mdifferentiableAt hd
  refine ⟨hcpt, fun x => (hat x).comp x contMDiff_subtype_val.contMDiffAt, fun x => hn _ x.2,
    fun x hx h0 => ?_, fun x hx h0 => ?_⟩
  · have hX : (x : SphereThree) ∈ (⋃ i, T.circleTube i '' (univ ×ˢ ball 0 1))ᶜ := by
      rw [← hside]
      exact hx.1
    exact mfderiv_nearTurn_ne_zero (hat x)
      (eventually_of_mem ((L.complement).isOpen.mem_nhds x.2) hn) hx.2 (hreg _ hX hx.2)
      ((hval _ x (hnt x)).symm.trans h0)
  · obtain ⟨i, θ, v, hv, hiv⟩ := hedge _ h0
    obtain ⟨e, he, hC⟩ := hang i
    obtain ⟨C, hC⟩ := hC θ
    set F : SphereThree → ℝ × ℝ := fun y => (nearTurn (φ y), P.height y)
    have hF : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) F (x : SphereThree) :=
      (hnt x).prodMk_space (P.isCompactSide.contMDiff.mdifferentiableAt hd)
    let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) F (x : SphereThree)
    -- the derivative along a curve through the point
    have hcurve : ∀ (γ : ℝ → ℂ) (t : ℝ) (D : ℝ × ℝ), ContDiff ℝ ∞ γ → γ t = v →
        HasDerivAt (fun r => F (T i (θ, γ r))) D t →
        ∃ u, A u = D := by
      intro γ t D hγ ht hD
      have hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun r => T i (θ, γ r)) t :=
        (((T.contMDiff_self i).comp (contMDiff_const.prodMk_space hγ.contMDiff)).mdifferentiableAt hd)
      have hpt : T i (θ, γ t) = (x : SphereThree) := by rw [ht, hiv]
      have h := mfderiv_comp t (g := F) (f := fun r => T i (θ, γ r)) (by rw [hpt]; exact hF) hc
      rw [hpt, show F ∘ (fun r => T i (θ, γ r)) = fun r => F (T i (θ, γ r)) from rfl,
        hD.hasFDerivAt.hasMFDerivAt.mfderiv] at h
      exact ⟨mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun r => T i (θ, γ r)) t (1 : ℝ),
        (DFunLike.congr_fun h (1 : ℝ)).symm.trans (one_smul ℝ D)⟩
    have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (by rw [hv]; exact one_ne_zero)
    have hCv : C * v ^ e = 1 := by
      have h1 : φ (x : SphereThree) = 1 := hx.2
      rwa [← hiv, hC v (by rw [hv]; norm_num) (by rw [hv]; norm_num), hv, Complex.ofReal_one,
        div_one] at h1
    have hone : nearTurn (1 : ℂ) = 0 :=
      (eq_one_iff_nearTurn (by simp) (by norm_num)).1 rfl
    -- along the radius and along the circle
    have hheight : ∀ w : ℂ, ‖w‖ < 2 → P.height (T i (θ, w)) = ‖w‖ ^ 2 - 1 := fun w hw => by
      rw [← T.circleTube_exp, hh i _ w hw]
    obtain ⟨u₁, hu₁⟩ := hcurve (fun r => (r : ℂ) * v) 1 (0, 2)
      (Complex.ofRealCLM.contDiff.mul contDiff_const) (by simp) <| by
      refine ((hasDerivAt_const (1 : ℝ) (0 : ℝ)).prodMk
        (((hasDerivAt_pow 2 (1 : ℝ)).sub_const 1).congr_deriv (by norm_num))).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)
        (show (1 : ℝ) < 3 / 2 by norm_num)] with r hr
      have hrn : ‖(r : ℂ) * v‖ = r := by
        rw [norm_mul, hv, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr.1])]
      show (nearTurn (φ (T i (θ, _))), P.height (T i (θ, _))) = _
      rw [hheight _ (by rw [hrn]; linarith [hr.2]), hC _ (by rw [hrn]; exact hr.1)
        (by rw [hrn]; exact hr.2), hrn, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2
        (by linarith [hr.1])), hCv, hone]
    obtain ⟨u₂, hu₂⟩ := hcurve (fun r => (Circle.exp (2 * π * r) : ℂ) * v) 0 ((e : ℝ), 0)
      (by
        simp only [Circle.coe_exp]
        exact (((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
          contDiff_const).cexp).mul contDiff_const) (by simp) <| by
      refine ((((hasDerivAt_id (0 : ℝ)).const_mul (e : ℝ)).congr_deriv (mul_one _)).prodMk
        (hasDerivAt_const (0 : ℝ) (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_const.mul continuous_id).abs.continuousAt.eventually_lt_const
        (show |(e : ℝ) * id (0 : ℝ)| < 1 / 5 by simp)] with r hr
      change |(e : ℝ) * r| < 1 / 5 at hr
      have hrn : ‖(Circle.exp (2 * π * r) : ℂ) * v‖ = 1 := by
        rw [norm_mul, hv, mul_one, Circle.norm_coe]
      show (nearTurn (φ (T i (θ, _))), P.height (T i (θ, _))) = _
      rw [hheight _ (by rw [hrn]; norm_num), hC _ (by rw [hrn]; norm_num) (by rw [hrn]; norm_num),
        hrn, Complex.ofReal_one, div_one, mul_zpow, mul_left_comm, hCv, ← Circle.coe_zpow,
        ← Circle.exp_intCast_mul, mul_comm _ (1 : ℂ), mul_left_comm (e : ℝ),
        nearTurn_mul_exp (by simp) (by norm_num) (by rw [hone, zero_add]; exact hr), hone]
      simp
    intro (p : ℝ × ℝ)
    let u : EuclideanSpace ℝ (Fin 3) := (p.1 / e) • u₂ + (p.2 / 2) • u₁
    refine ⟨u, (DFunLike.congr_fun (hval F x hF) u).trans ?_⟩
    show A ((p.1 / e) • u₂ + (p.2 / 2) • u₁) = p
    rw [map_add, map_smul, map_smul, hu₁, hu₂]
    have : (e : ℝ) ≠ 0 := Int.cast_ne_zero.2 he
    exact Prod.ext (by simp [this]) (by simp)

end FloerLinks.GrigsbyNi

end
