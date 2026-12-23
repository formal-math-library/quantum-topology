/-
Seifert matrices of isotopic links in Euclidean 3-space.
-/
import Canon.Lemmas.Knot.SeifertMatrixPushOff
import Canon.Lemmas.Knot.SeifertMatrixTransport
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Seifert matrices and isotopy

A Seifert matrix of a link in `ℝ³` is a Seifert matrix of every link isotopic to it.  By the
isotopy extension theorem the two links differ by a diffeomorphism `Φ` of `ℝ³` that is the end of
a smooth family `ψ u` of diffeomorphisms starting at the identity.  The image under `Φ` of a
Seifert surface `F` of the first link, with the transported normal field, is a Seifert surface of
the second, the images of the curves of a basis of the first homology of `F` form a basis of the
first homology of the image, and the linking numbers of the curves with their push-offs are the
same on both surfaces.

For the last point, let `a`, `b` be closed curves of `F` and `b⁺` the push-off of `b` by a small
`ε` along the normal of `F`.  The family `ψ u` carries the pair `(a, b⁺)` to the pair
`(Φ ∘ a, Φ ∘ b⁺)` through pairs of disjoint curves.  The curve `Φ ∘ b⁺` is not the push-off of
`Φ ∘ b` along the normal of the image, but it lies on the same side of the image surface, and the
straight homotopy between the two stays in a cone around the normal, hence off the image surface
(`Knot.exists_pos_forall_add_notMem_of_cone`).  The Gauss integral is constant along both
families.

## Main results

* `FundamentalGroup.exists_basis_of_homeomorph`: a homeomorphism carries a basis of the
  abelianised fundamental group made of classes of free loops to such a basis.
* `Knot.exists_pos_forall_norm_sub_fderiv_le`: a first-order estimate that is uniform on a
  compact set.
* `Knot.eventually_linkingIntegral_image_pushOff_eq`: the Gauss integral of two curves in an
  image surface, one pushed off.
* `Knot.eventually_linkingIntegral_image_eq`: the Gauss integral of two curves of a surface, one
  pushed off, is the same for the image surface under the end of a smooth family of injective
  maps.
* `Knot.exists_image_surface_of_isotopic`: an isotopy of its boundary carries a surface along, with
  its normal field and its linking numbers.
* `Knot.exists_seifertSurface_of_isotopic`: a Seifert surface of a link with its normal field and
  a matrix of its Seifert form gives a Seifert surface of every isotopic link with the same
  matrix.

The hypotheses are those of the definition of a Seifert matrix, written out, so that the file
does not depend on the module of Seifert matrices.
-/

open scoped Manifold ContDiff Topology

namespace FundamentalGroup

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homeomorphism carries a basis of the abelianised fundamental group whose elements are the
classes of given free loops to a basis of the abelianised fundamental group of the image space
whose elements are the classes of the image loops. -/
theorem exists_basis_of_homeomorph (e : X ≃ₜ Y) {x₀ : X} {r : ℕ}
    (b : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup X x₀))))
    (a : Fin r → C(Circle, X))
    (hb : ∀ i, ∃ g : FundamentalGroup X x₀, RepresentsLoop g (a i) ∧
      b i = Additive.ofMul (Abelianization.of g)) :
    ∃ b' : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup Y (e x₀)))),
      ∀ i, ∃ g : FundamentalGroup Y (e x₀),
        RepresentsLoop g ((e : C(X, Y)).comp (a i)) ∧
          b' i = Additive.ofMul (Abelianization.of g) := by
  let M : FundamentalGroup X x₀ ≃* FundamentalGroup Y (e x₀) :=
    MulEquiv.ofBijective (map (e : C(X, Y)) x₀) (map_homeomorph_bijective e x₀)
  let A : Additive (Abelianization (FundamentalGroup X x₀)) ≃+
      Additive (Abelianization (FundamentalGroup Y (e x₀))) :=
    MulEquiv.toAdditive M.abelianizationCongr
  refine ⟨b.map A.toIntLinearEquiv, fun i => ?_⟩
  obtain ⟨g, hg, hbg⟩ := hb i
  refine ⟨map (e : C(X, Y)) x₀ g, hg.map (e : C(X, Y)), ?_⟩
  rw [Module.Basis.map_apply, hbg]
  show A (Additive.ofMul (Abelianization.of g)) = _
  simp [A, M]

end FundamentalGroup

namespace Knot

/-- A uniform first-order estimate.  For a continuously differentiable map `Φ` of a
finite-dimensional normed space and a compact set `F`, the error of the linear approximation of
`Φ` at the points of `F` is at most `η |v|` on all short enough vectors `v`, for any `η > 0`. -/
theorem exists_pos_forall_norm_sub_fderiv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {Φ : E → E} (hΦ : ContDiff ℝ 1 Φ) {F : Set E} (hF : IsCompact F) {η : ℝ}
    (hη : 0 < η) :
    ∃ ε > 0, ∀ p ∈ F, ∀ v : E, ‖v‖ < ε → ‖Φ (p + v) - Φ p - fderiv ℝ Φ p v‖ ≤ η * ‖v‖ := by
  have hK : IsCompact (Metric.cthickening 1 F) := hF.cthickening
  have hcont : Continuous (fderiv ℝ Φ) := hΦ.continuous_fderiv one_ne_zero
  have huc := hK.uniformContinuousOn_of_continuous hcont.continuousOn
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 huc η hη
  refine ⟨min δ 1, lt_min hδ one_pos, fun p hp v hv => ?_⟩
  have hpK : p ∈ Metric.cthickening 1 F := Metric.self_subset_cthickening F hp
  have hdiff : Differentiable ℝ Φ := hΦ.differentiable one_ne_zero
  have hball : ∀ x ∈ Metric.ball p (min δ 1), ‖fderiv ℝ Φ x - fderiv ℝ Φ p‖ ≤ η := by
    intro x hx
    have hx1 : dist x p < 1 := lt_of_lt_of_le hx (min_le_right _ _)
    have hxK : x ∈ Metric.cthickening 1 F :=
      Metric.mem_cthickening_of_dist_le x p 1 F hp hx1.le
    have h := hδ' x hxK p hpK (lt_of_lt_of_le hx (min_le_left _ _))
    rw [dist_eq_norm] at h
    exact h.le
  have hf : ∀ x ∈ Metric.ball p (min δ 1),
      DifferentiableAt ℝ (fun y => Φ y - fderiv ℝ Φ p y) x := fun x _ =>
    (hdiff x).sub (fderiv ℝ Φ p).differentiableAt
  have hfd : ∀ x ∈ Metric.ball p (min δ 1),
      ‖fderiv ℝ (fun y => Φ y - fderiv ℝ Φ p y) x‖ ≤ η := by
    intro x hx
    rw [fderiv_fun_sub (hdiff x) (fderiv ℝ Φ p).differentiableAt,
      ContinuousLinearMap.fderiv]
    exact hball x hx
  have hp0 : p ∈ Metric.ball p (min δ 1) := Metric.mem_ball_self (lt_min hδ one_pos)
  have hpv : p + v ∈ Metric.ball p (min δ 1) := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hv
  have key := (convex_ball p (min δ 1)).norm_image_sub_le_of_norm_fderiv_le hf hfd hp0 hpv
  simp only [map_add, add_sub_cancel_left] at key
  have e : Φ (p + v) - (fderiv ℝ Φ p p + fderiv ℝ Φ p v) - (Φ p - fderiv ℝ Φ p p) =
      Φ (p + v) - Φ p - fderiv ℝ Φ p v := by abel
  rwa [e] at key

/-- **Push-off linking numbers in an image surface.**  Let `Φ` be a smooth map of `ℝ³`, `ν` a
field of unit vectors on the compact set `F`, and let the image `Φ '' F` be a smooth surface with
unit normal field `ν'` such that `⟨ν' (Φ p), dΦ_p (ν p)⟩ > 0` on `F`.  For closed curves `a`, `b`
in `F`, the Gauss integral of `Φ ∘ a` with the push-off of `Φ ∘ b` along `ν'` is that with the
image of the push-off of `b` along `ν`. -/
theorem eventually_linkingIntegral_image_pushOff_eq
    {Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hΦ : ContDiff ℝ ∞ Φ)
    {F : Set (EuclideanSpace ℝ (Fin 3))} (hF : IsCompact F)
    {F' C' : Set (EuclideanSpace ℝ (Fin 3))} (hF' : F' = Φ '' F)
    (hint' : ∀ q ∈ F' \ C', IsSurfaceAt F' q) (hedge' : ∀ q ∈ C', IsSurfaceWithEdgeAt F' C' q)
    {ν ν' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hν : ContDiff ℝ ∞ ν) (hν' : ContDiff ℝ ∞ ν')
    (h1 : ∀ p ∈ F, ‖ν p‖ = 1) (h1' : ∀ q ∈ F', ‖ν' q‖ = 1)
    (ho' : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F') → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν' (γ 0)) w = 0)
    (hpos : ∀ p ∈ F, 0 < inner ℝ (ν' (Φ p)) (fderiv ℝ Φ p (ν p)))
    {a b : ℝ → EuclideanSpace ℝ (Fin 3)} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hpa : Function.Periodic a (2 * Real.pi)) (hpb : Function.Periodic b (2 * Real.pi))
    (haF : ∀ t, a t ∈ F) (hbF : ∀ t, b t ∈ F) :
    ∀ᶠ ε' in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      linkingIntegral (fun s => Φ (a s)) (fun t => Φ (b t) + ε' • ν' (Φ (b t))) =
        linkingIntegral (fun s => Φ (a s)) (fun t => Φ (b t + ε • ν (b t))) := by
  have hΦ1 : ContDiff ℝ 1 Φ := hΦ.of_le (by simp)
  have hdΦ : Continuous (fderiv ℝ Φ) := hΦ1.continuous_fderiv one_ne_zero
  have hΦF : ∀ p ∈ F, Φ p ∈ F' := fun p hp => hF' ▸ Set.mem_image_of_mem _ hp
  -- the constants
  have hgc : Continuous fun p => inner ℝ (ν' (Φ p)) (fderiv ℝ (Φ) p (ν p)) :=
    (hν'.continuous.comp hΦ.continuous).inner (hdΦ.clm_apply hν.continuous)
  obtain ⟨p₀, hp₀, hmin⟩ := hF.exists_isMinOn ⟨a 0, haF 0⟩ hgc.continuousOn
  set g₀ : ℝ := inner ℝ (ν' (Φ p₀)) (fderiv ℝ (Φ) p₀ (ν p₀)) with hg₀
  have hg₀pos : 0 < g₀ := hpos p₀ hp₀
  have hg₀le : ∀ p ∈ F, g₀ ≤ inner ℝ (ν' (Φ p)) (fderiv ℝ (Φ) p (ν p)) := fun p hp =>
    hmin hp
  obtain ⟨M, hM⟩ := hF.exists_bound_of_continuousOn
    (f := fun p => fderiv ℝ (Φ) p (ν p)) (hdΦ.clm_apply hν.continuous).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (a 0) (haF 0))
  obtain ⟨ε₁, hε₁, hUE⟩ := exists_pos_forall_norm_sub_fderiv_le hΦ1 hF (half_pos hg₀pos)
  set κ : ℝ := min 1 (g₀ / 2 / (M + g₀ / 2 + 1)) with hκ
  have hden : 0 < M + g₀ / 2 + 1 := by positivity
  have hκpos : 0 < κ := lt_min one_pos (div_pos (half_pos hg₀pos) hden)
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκ2 : κ ≤ g₀ / 2 / (M + g₀ / 2 + 1) := min_le_right _ _
  obtain ⟨δ, hδ, hcone⟩ := exists_pos_forall_add_notMem_of_cone (hF' ▸ hF.image hΦ.continuous)
    hint' hedge' hν'.continuous.continuousOn ho' hκpos
  -- the push-off of a point of `F`, seen in the image
  have hu₀ : ∀ p ∈ F, ∀ ε : ℝ, 0 < ε → ε < ε₁ →
      ε * (g₀ / 2) ≤ inner ℝ (ν' (Φ p)) (Φ (p + ε • ν p) - Φ p) ∧
        ‖Φ (p + ε • ν p) - Φ p‖ ≤ ε * (M + g₀ / 2) := by
    intro p hp ε hε0 hε1
    have hn : ‖ε • ν p‖ = ε := by
      rw [norm_smul, h1 p hp, mul_one, Real.norm_of_nonneg hε0.le]
    have hR := hUE p hp (ε • ν p) (by rw [hn]; exact hε1)
    rw [hn, map_smul] at hR
    set R := Φ (p + ε • ν p) - Φ p - ε • fderiv ℝ (Φ) p (ν p) with hRdef
    have hdec : Φ (p + ε • ν p) - Φ p = ε • fderiv ℝ (Φ) p (ν p) + R := by
      rw [hRdef]
      abel
    rw [hdec]
    constructor
    · rw [inner_add_right, inner_smul_right]
      have h2 : |inner ℝ (ν' (Φ p)) R| ≤ ‖ν' (Φ p)‖ * ‖R‖ := abs_real_inner_le_norm _ _
      rw [h1' _ (hΦF p hp), one_mul] at h2
      have h3 := (abs_le.1 h2).1
      have h4 := hg₀le p hp
      nlinarith
    · calc ‖ε • fderiv ℝ (Φ) p (ν p) + R‖ ≤ ‖ε • fderiv ℝ (Φ) p (ν p)‖ + ‖R‖ :=
            norm_add_le _ _
        _ ≤ ε * M + g₀ / 2 * ε := by
            rw [norm_smul, Real.norm_of_nonneg hε0.le]
            exact add_le_add (mul_le_mul_of_nonneg_left (hM p hp) hε0.le) hR
        _ = ε * (M + g₀ / 2) := by ring
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε' hε'
  have hε₂ : 0 < min ε₁ (δ / (M + g₀ / 2 + 1)) := lt_min hε₁ (div_pos hδ hden)
  filter_upwards [Ioo_mem_nhdsGT hε₂] with ε hε
  have hεε₁ : ε < ε₁ := lt_of_lt_of_le hε.2 (min_le_left _ _)
  have hεδ : ε * (M + g₀ / 2 + 1) < δ := by
    have h := lt_of_lt_of_le hε.2 (min_le_right _ _)
    rwa [lt_div_iff₀ hden] at h
  have h2le : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  have hbs : ContDiff ℝ ∞ fun p : ℝ × ℝ => b p.2 := hb.comp contDiff_snd
  have hpush : ContDiff ℝ ∞ fun p : ℝ × ℝ => b p.2 + ε • ν (b p.2) :=
    hbs.add ((hν.comp hbs).const_smul ε)
  -- a straight homotopy on the positive side of the image surface
  have hσ : ∀ u : ℝ, Real.smoothTransition u ∈ Set.Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hσs : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hΦb : ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ (b p.2) := hΦ.comp hbs
  have hfam₃ : ContDiff ℝ 2 fun p : ℝ × ℝ => Φ (a p.2) :=
    (hΦ.comp (ha.comp contDiff_snd)).of_le h2le
  have hfam₄ : ContDiff ℝ 2 fun p : ℝ × ℝ => Φ (b p.2) +
      ((1 - Real.smoothTransition p.1) • (Φ (b p.2 + ε • ν (b p.2)) - Φ (b p.2)) +
        Real.smoothTransition p.1 • (ε' • ν' (Φ (b p.2)))) :=
    (hΦb.add (((contDiff_const.sub hσs).smul ((hΦ.comp hpush).sub hΦb)).add
      (hσs.smul ((hν'.comp hΦb).const_smul ε')))).of_le h2le
  have key₂ := linkingIntegral_eq_of_contDiff_family (g₁ := fun _ s => Φ (a s))
    (g₂ := fun u t => Φ (b t) +
      ((1 - Real.smoothTransition u) • (Φ (b t + ε • ν (b t)) - Φ (b t)) +
        Real.smoothTransition u • (ε' • ν' (Φ (b t)))))
    hfam₃ hfam₄
    (fun _ s => congrArg (Φ) (hpa s))
    (fun u t => by
      change Φ (b (t + 2 * Real.pi)) +
        ((1 - Real.smoothTransition u) • (Φ (b (t + 2 * Real.pi) +
          ε • ν (b (t + 2 * Real.pi))) - Φ (b (t + 2 * Real.pi))) +
          Real.smoothTransition u • (ε' • ν' (Φ (b (t + 2 * Real.pi))))) = _
      rw [hpb t])
    (fun u s t he => by
      obtain ⟨hτ0, hτ1⟩ := hσ u
      set τ := Real.smoothTransition u
      obtain ⟨hi, hn⟩ := hu₀ (b t) (hbF t) ε hε.1 hεε₁
      set u₀ := Φ (b t + ε • ν (b t)) - Φ (b t)
      have hq : Φ (b t) ∈ F' := hΦF _ (hbF t)
      have hunit := h1' _ hq
      have hin : inner ℝ (ν' (Φ (b t))) ((1 - τ) • u₀ + τ • (ε' • ν' (Φ (b t)))) =
          (1 - τ) * inner ℝ (ν' (Φ (b t))) u₀ + τ * ε' := by
        rw [inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
          real_inner_self_eq_norm_sq, hunit]
        ring
      have hnorm : ‖(1 - τ) • u₀ + τ • (ε' • ν' (Φ (b t)))‖ ≤ (1 - τ) * ‖u₀‖ + τ * ε' := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, norm_smul, hunit, mul_one, Real.norm_of_nonneg hτ0,
          Real.norm_of_nonneg (sub_nonneg.2 hτ1), Real.norm_of_nonneg hε'.1.le]
      have hκu : κ * ‖u₀‖ ≤ inner ℝ (ν' (Φ (b t))) u₀ := by
        have h5 : κ * ‖u₀‖ ≤ g₀ / 2 / (M + g₀ / 2 + 1) * (ε * (M + g₀ / 2)) :=
          mul_le_mul hκ2 hn (norm_nonneg _) (div_nonneg (half_pos hg₀pos).le hden.le)
        have h6 : g₀ / 2 / (M + g₀ / 2 + 1) * (ε * (M + g₀ / 2)) ≤ ε * (g₀ / 2) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hden]
          nlinarith [hε.1, hg₀pos, hM0]
        linarith
      have hconv : ∀ x y : ℝ, 0 < x → 0 < y → 0 < (1 - τ) * x + τ * y := by
        intro x y hx hy
        rcases eq_or_lt_of_le hτ0 with h | h
        · rw [← h]
          simpa using hx
        · have h10 := mul_pos h hy
          have h11 := mul_nonneg (sub_nonneg.2 hτ1) hx.le
          linarith
      have hipos : 0 < inner ℝ (ν' (Φ (b t))) u₀ :=
        lt_of_lt_of_le (mul_pos hε.1 (half_pos hg₀pos)) hi
      have hmem : Φ (b t) + ((1 - τ) • u₀ + τ • (ε' • ν' (Φ (b t)))) ∉ F' := by
        refine hcone _ hq _ (fun h0 => ?_) ?_ ?_
        · have h7 := hin
          rw [h0, inner_zero_right] at h7
          have h12 := hconv _ _ hipos hε'.1
          linarith
        · refine lt_of_le_of_lt hnorm ?_
          have h8 : ‖u₀‖ < δ := lt_of_le_of_lt hn (by nlinarith [hε.1])
          have h13 := hconv _ _ (sub_pos.2 h8) (sub_pos.2 hε'.2)
          have h14 : (1 - τ) * (δ - ‖u₀‖) + τ * (δ - ε') = δ - ((1 - τ) * ‖u₀‖ + τ * ε') := by
            ring
          linarith
        · rw [hin]
          calc κ * ‖(1 - τ) • u₀ + τ • (ε' • ν' (Φ (b t)))‖
              ≤ κ * ((1 - τ) * ‖u₀‖ + τ * ε') := mul_le_mul_of_nonneg_left hnorm hκpos.le
            _ = (1 - τ) * (κ * ‖u₀‖) + τ * (κ * ε') := by ring
            _ ≤ (1 - τ) * inner ℝ (ν' (Φ (b t))) u₀ + τ * ε' := by
                have h9 : κ * ε' ≤ ε' := by nlinarith [hε'.1]
                exact add_le_add (mul_le_mul_of_nonneg_left hκu (sub_nonneg.2 hτ1))
                  (mul_le_mul_of_nonneg_left h9 hτ0)
      exact hmem (he ▸ hΦF _ (haF s))) 0 1
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, sub_zero, one_smul,
    zero_smul, add_zero, sub_self, zero_add, add_sub_cancel] at key₂
  rw [← key₂]

/-- **Push-off linking numbers under an ambient isotopy.**  Let `ψ u` be a smooth family of
injective maps of `ℝ³` starting at the identity, `F` a compact smooth surface with unit normal
field `ν`, and `F' = ψ 1 '' F` its image, with unit normal field `ν'` on the same side as the
image of `ν`: `⟨ν' (ψ 1 p), d(ψ 1)_p (ν p)⟩ > 0` on `F`.  Then for closed curves `a`, `b` of `F`
the Gauss integral of the images of `a` and of the push-off of `b` along `ν'` by a small `ε'`
is the Gauss integral of `a` and the push-off of `b` along `ν` by a small `ε`. -/
theorem eventually_linkingIntegral_image_eq
    {ψ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hψ : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => ψ p.1 p.2)
    (hψ0 : ∀ x, ψ 0 x = x) (hψinj : ∀ u, Function.Injective (ψ u))
    {F C : Set (EuclideanSpace ℝ (Fin 3))} (hF : IsCompact F)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    {F' C' : Set (EuclideanSpace ℝ (Fin 3))} (hF' : F' = ψ 1 '' F)
    (hint' : ∀ q ∈ F' \ C', IsSurfaceAt F' q) (hedge' : ∀ q ∈ C', IsSurfaceWithEdgeAt F' C' q)
    {ν ν' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hν : ContDiff ℝ ∞ ν) (hν' : ContDiff ℝ ∞ ν')
    (h1 : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0)
    (h1' : ∀ q ∈ F', ‖ν' q‖ = 1)
    (ho' : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F') → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν' (γ 0)) w = 0)
    (hpos : ∀ p ∈ F, 0 < inner ℝ (ν' (ψ 1 p)) (fderiv ℝ (ψ 1) p (ν p)))
    {a b : ℝ → EuclideanSpace ℝ (Fin 3)} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hpa : Function.Periodic a (2 * Real.pi)) (hpb : Function.Periodic b (2 * Real.pi))
    (haF : ∀ t, a t ∈ F) (hbF : ∀ t, b t ∈ F) :
    ∀ᶠ ε' in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      linkingIntegral (fun s => ψ 1 (a s)) (fun t => ψ 1 (b t) + ε' • ν' (ψ 1 (b t))) =
        linkingIntegral a (fun t => b t + ε • ν (b t)) := by
  have hΦ : ContDiff ℝ ∞ (ψ 1) := hψ.comp (contDiff_const.prodMk contDiff_id)
  have hsrc := eventually_forall_add_smul_notMem hF hint hedge hν.continuous.continuousOn h1 ho
  filter_upwards [eventually_linkingIntegral_image_pushOff_eq hΦ hF hF' hint' hedge' hν hν' h1 h1'
    ho' hpos ha hb hpa hpb haF hbF] with ε' hε'
  filter_upwards [hε', hsrc] with ε key hoff
  rw [key]
  have h2le : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  have hbs : ContDiff ℝ ∞ fun p : ℝ × ℝ => b p.2 := hb.comp contDiff_snd
  have hpush : ContDiff ℝ ∞ fun p : ℝ × ℝ => b p.2 + ε • ν (b p.2) :=
    hbs.add ((hν.comp hbs).const_smul ε)
  have hfam₁ : ContDiff ℝ 2 fun p : ℝ × ℝ => ψ p.1 (a p.2) :=
    (hψ.comp (contDiff_fst.prodMk (ha.comp contDiff_snd))).of_le h2le
  have hfam₂ : ContDiff ℝ 2 fun p : ℝ × ℝ => ψ p.1 (b p.2 + ε • ν (b p.2)) :=
    (hψ.comp (contDiff_fst.prodMk hpush)).of_le h2le
  -- first family: the ambient isotopy
  have key₁ := linkingIntegral_eq_of_contDiff_family (g₁ := fun u s => ψ u (a s))
    (g₂ := fun u t => ψ u (b t + ε • ν (b t)))
    hfam₁ hfam₂
    (fun u s => congrArg (ψ u) (hpa s))
    (fun u t => by
      change ψ u (b (t + 2 * Real.pi) + ε • ν (b (t + 2 * Real.pi))) = _
      rw [hpb t])
    (fun u s t he => hoff (b t) (hbF t) (hψinj u he ▸ haF s)) 0 1
  simp only [hψ0] at key₁
  rw [← key₁]

/-- **An isotopy of the boundary carries a surface along.**  Let `L`, `L'` be isotopic links in
`ℝ³`, let `F` be a compact surface with boundary `L` and `ν` its unit normal field for which the
orientation of `F` induces the directions of the components of `L`.  Then a diffeomorphism `Φ` of
`ℝ³` carries `F` to a surface with boundary `L'`, with a unit normal field `ν'` of the same kind,
and the linking numbers of closed curves of `F` with their push-offs are those of the images. -/
theorem exists_image_surface_of_isotopic {n : ℕ}
    {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : L.IsotopicB L')
    {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hcomp : IsCompact F)
    (hint : ∀ p ∈ F \ L.carrier, IsSurfaceAt F p)
    (hedge : ∀ p ∈ L.carrier, IsSurfaceWithEdgeAt F L.carrier p)
    (hν : ContDiff ℝ ∞ ν) (h1 : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 →
        inner ℝ (ν (γ 0)) w = 0 ∧ ∀ i t, γ 0 = L i t →
          0 ≤ (Matrix.of ![w.ofLp, (ν (γ 0)).ofLp, (deriv (L i) t).ofLp]).det) :
    ∃ (Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))
      (ν' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      ((∀ p ∈ Φ '' F \ L'.carrier, IsSurfaceAt (Φ '' F) p) ∧
        (∀ p ∈ L'.carrier, IsSurfaceWithEdgeAt (Φ '' F) L'.carrier p) ∧
        ContDiff ℝ ∞ ν' ∧ (∀ p ∈ Φ '' F, ‖ν' p‖ = 1) ∧
        ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
          (∀ s, 0 ≤ s → γ s ∈ Φ '' F) → HasDerivWithinAt γ w (Set.Ici 0) 0 →
            inner ℝ (ν' (γ 0)) w = 0 ∧ ∀ i t, γ 0 = L' i t →
              0 ≤ (Matrix.of ![w.ofLp, (ν' (γ 0)).ofLp, (deriv (L' i) t).ofLp]).det) ∧
      ∀ {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ} (a : Fin r → ℝ → EuclideanSpace ℝ (Fin 3)),
        (∀ i, ContDiff ℝ ∞ (a i)) → (∀ i, Function.Periodic (a i) (2 * Real.pi)) →
        (∀ i t, a i t ∈ F) →
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j,
          S i j = curveLinkingNumber (a i) fun t => a j t + ε • ν (a j t)) →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j,
          S i j = curveLinkingNumber (fun t => Φ (a i t))
            fun t => Φ (a j t) + ε • ν' (Φ (a j t)) := by
  obtain ⟨ψ, hψM, hψ0, hψ1, -⟩ := h.exists_diffeomorph_family
  have hψ : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => ψ p.1 p.2 :=
    Link.contMDiff_prod_self_iff_contDiff.mp hψM
  have hdet : ∀ x, 0 < (fderiv ℝ (ψ 1) x).det := fun x =>
    SmoothPerturbation.det_fderiv_pos_of_family hψ hψ0 1 x
  have hL' : L.mapDiffeo (ψ 1) = L' := Link.ext fun i t => hψ1 i t
  subst hL'
  have hcar : (L.mapDiffeo (ψ 1)).carrier = ψ 1 '' L.carrier := Link.carrier_mapDiffeo L (ψ 1)
  have hint' : ∀ q ∈ ψ 1 '' F \ (L.mapDiffeo (ψ 1)).carrier, IsSurfaceAt (ψ 1 '' F) q := by
    rintro q ⟨⟨p, hp, rfl⟩, hq⟩
    refine (hint p ⟨hp, fun hpL => hq ?_⟩).image (ψ 1) le_rfl
    rw [hcar]
    exact Set.mem_image_of_mem _ hpL
  have hedge' : ∀ q ∈ (L.mapDiffeo (ψ 1)).carrier,
      IsSurfaceWithEdgeAt (ψ 1 '' F) (L.mapDiffeo (ψ 1)).carrier q := by
    intro q hq
    rw [hcar] at hq ⊢
    obtain ⟨p, hp, rfl⟩ := hq
    exact (hedge p hp).image (ψ 1) le_rfl
  have hunit : ∀ p ∈ F, ‖ν ((ψ 1).symm (ψ 1 p))‖ = 1 := fun p hp => by
    rw [(ψ 1).symm_apply_apply]
    exact h1 p hp
  have h1' : ∀ q ∈ ψ 1 '' F, ‖transportUnitNormal (ψ 1) ν q‖ = 1 := by
    rintro q ⟨p, hp, rfl⟩
    exact norm_transportUnitNormal (ψ 1) (hunit p hp)
  have ho' := transportUnitNormal_velocity (ψ 1) hdet hedge h1 ho
  refine ⟨ψ 1, transportUnitNormal (ψ 1) ν,
    ⟨hint', hedge', contDiff_transportUnitNormal (ψ 1) hν, h1', ho'⟩, fun a ha hpa haF hlk => ?_⟩
  -- the transported normal is on the side of the image of the normal
  have hpos : ∀ p ∈ F, 0 < inner ℝ (transportUnitNormal (ψ 1) ν (ψ 1 p))
      (fderiv ℝ (ψ 1) p (ν p)) := by
    intro p hp
    rw [transportUnitNormal_eq (ψ 1) (hunit p hp), inner_smul_left, inner_transportNormal,
      fderiv_diffeo_symm_comp, (ψ 1).symm_apply_apply, real_inner_self_eq_norm_sq, h1 p hp]
    simpa using norm_pos_iff.2 (transportNormal_ne_zero (ψ 1) (hunit p hp))
  have hall : ∀ᶠ ε' in 𝓝[>] (0 : ℝ), ∀ i j, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      linkingIntegral (fun s => ψ 1 (a i s))
        (fun t => ψ 1 (a j t) + ε' • transportUnitNormal (ψ 1) ν (ψ 1 (a j t))) =
        linkingIntegral (a i) fun t => a j t + ε • ν (a j t) :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
      eventually_linkingIntegral_image_eq (ψ := fun u x => ψ u x) hψ
        (fun x => by rw [hψ0]; rfl) (fun u => (ψ u).injective) hcomp hint hedge rfl hint' hedge'
        hν (contDiff_transportUnitNormal (ψ 1) hν) h1 (fun γ w hγ hd => (ho γ w hγ hd).1) h1'
        (fun γ w hγ hd => (ho' γ w hγ hd).1) hpos (ha i) (ha j) (hpa i) (hpa j) (haF i) (haF j)
  filter_upwards [hall] with ε' hε' i j
  obtain ⟨ε, hε, hSε⟩ := ((hε' i j).and hlk).exists
  rw [hSε i j]
  unfold curveLinkingNumber
  rw [← hε]

/-- **A Seifert matrix is a Seifert matrix of every isotopic link.**  Let `L`, `L'` be isotopic
links in `ℝ³`, let `F` be a compact connected surface with boundary `L` and `ν` its unit normal
field for which the orientation of `F` induces the directions of the components of `L`, and let
`S` be the matrix of the linking numbers `lk (aᵢ, aⱼ⁺)` of closed curves of `F` whose classes
form a basis of the first homology of `F` with their push-offs along `ν`.  Then there are a
surface `F'` with boundary `L'`, with a unit normal field `ν'` of the same kind, and closed
curves of `F'` whose classes form a basis of its first homology, with the same matrix `S`.  The
hypotheses and the conclusion are the clauses of the definition of a Seifert matrix. -/
theorem exists_seifertSurface_of_isotopic {n : ℕ}
    {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : L.IsotopicB L')
    {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : ∃ g, Surface.IsOfType F g n 0)
    (hint : ∀ p ∈ F \ L.carrier, IsSurfaceAt F p)
    (hedge : ∀ p ∈ L.carrier, IsSurfaceWithEdgeAt F L.carrier p)
    (hν : ContDiff ℝ ∞ ν) (h1 : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 →
        inner ℝ (ν (γ 0)) w = 0 ∧ ∀ i t, γ 0 = L i t →
          0 ≤ (Matrix.of ![w.ofLp, (ν (γ 0)).ofLp, (deriv (L i) t).ofLp]).det)
    {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : ∃ (x₀ : F) (a : Fin r → C(Circle, F))
      (b : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup F x₀)))),
      (∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) ∧
      (∀ i, ∃ g : FundamentalGroup F x₀, FundamentalGroup.RepresentsLoop g (a i) ∧
        b i = Additive.ofMul (Abelianization.of g)) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j,
        S i j = curveLinkingNumber (fun t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
          (fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) +
            ε • ν (a j (Circle.exp t)))) :
    ∃ (F' : Set (EuclideanSpace ℝ (Fin 3)))
      (ν' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      ((∃ g, Surface.IsOfType F' g n 0) ∧
        (∀ p ∈ F' \ L'.carrier, IsSurfaceAt F' p) ∧
        (∀ p ∈ L'.carrier, IsSurfaceWithEdgeAt F' L'.carrier p) ∧
        ContDiff ℝ ∞ ν' ∧ (∀ p ∈ F', ‖ν' p‖ = 1) ∧
        ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
          (∀ s, 0 ≤ s → γ s ∈ F') → HasDerivWithinAt γ w (Set.Ici 0) 0 →
            inner ℝ (ν' (γ 0)) w = 0 ∧ ∀ i t, γ 0 = L' i t →
              0 ≤ (Matrix.of ![w.ofLp, (ν' (γ 0)).ofLp, (deriv (L' i) t).ofLp]).det) ∧
      ∃ (x₀ : F') (a : Fin r → C(Circle, F'))
        (b : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup F' x₀)))),
        (∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) ∧
        (∀ i, ∃ g : FundamentalGroup F' x₀, FundamentalGroup.RepresentsLoop g (a i) ∧
          b i = Additive.ofMul (Abelianization.of g)) ∧
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j,
          S i j = curveLinkingNumber (fun t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
            (fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) +
              ε • ν' (a j (Circle.exp t))) := by
  obtain ⟨g, hg⟩ := hF
  obtain ⟨Φ, ν', hν', hlk'⟩ := exists_image_surface_of_isotopic h
    (isCompact_iff_compactSpace.2 hg.compactSpace) hint hedge hν h1 ho
  let e : F ≃ₜ Φ '' F := Φ.toHomeomorph.image F
  obtain ⟨x₀, a, b, ha, hb, hlk⟩ := hS
  obtain ⟨b', hb'⟩ := FundamentalGroup.exists_basis_of_homeomorph e b a hb
  exact ⟨Φ '' F, ν', ⟨⟨g, hg.of_homeomorph e⟩, hν'⟩, e x₀,
    fun i => (e : C(F, Φ '' F)).comp (a i), b', fun i => (contDiff_diffeo Φ).comp (ha i), hb',
    hlk' (fun i t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) ha
      (fun i t => by simp only [Circle.periodic_exp t]) (fun i t => (a i (Circle.exp t)).2) hlk⟩

end Knot
