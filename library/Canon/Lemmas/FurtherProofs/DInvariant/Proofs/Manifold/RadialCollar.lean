import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Schoenflies.SmoothCollar

/-!
# Smoothness near a boundary sphere, read through a radial collar

Let `ι` be an injective map of a manifold with boundary `W` into Euclidean space whose image lies
on one side of a round sphere, and suppose that a smooth map of the half line times the unit
sphere into `W` is carried by `ι` to a radial collar of that sphere.  Then `ι` detects
smoothness at the points which lie over the sphere: a map `f` into `W` is smooth at such a point
as soon as `ι ∘ f` is.

## Main results

* `FurtherProofs.DInvariant.Manifold.contMDiffAt_sphereRetraction`: the radial retraction onto the
  unit sphere is smooth away from the origin.
* `FurtherProofs.DInvariant.Manifold.contMDiffAt_of_radial_collar`: the detection of smoothness
  through a radial collar. -/

open Set Metric Topology Filter Module

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.Manifold

open _root_.Manifold

variable {m : ℕ}

/-- The radial retraction onto the unit sphere is smooth away from the origin, as a map into
the sphere. -/
theorem contMDiffAt_sphereRetraction {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ≠ 0) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) (𝓡 m) ∞
      (Schoenflies.sphereRetraction m) y := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (m + 1))) :=
    ⟨{0}ᶜ, isOpen_compl_singleton⟩
  let f : U → EuclideanSpace ℝ (Fin (m + 1)) := fun z =>
    ‖(z : EuclideanSpace ℝ (Fin (m + 1)))‖⁻¹ • (z : EuclideanSpace ℝ (Fin (m + 1)))
  have hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ f := by
    intro z
    have hz : (z : EuclideanSpace ℝ (Fin (m + 1))) ≠ 0 := z.2
    have h1 : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin (m + 1)) => ‖w‖⁻¹ • w) z :=
      ((contDiffAt_norm ℝ hz).inv (norm_ne_zero_iff.mpr hz)).smul contDiffAt_id
    exact contMDiffAt_subtype_iff.mpr h1.contMDiffAt
  have hf' : ∀ z, f z ∈ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
    intro z
    have hz : (z : EuclideanSpace ℝ (Fin (m + 1))) ≠ 0 := z.2
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hR := ContMDiff.codRestrict_sphere (n := m) hf hf'
  have heq : (fun z : U => Schoenflies.sphereRetraction m z) = Set.codRestrict f _ hf' := by
    funext z
    apply Subtype.ext
    rw [Schoenflies.coe_sphereRetraction z.2]
    rfl
  have := hR.contMDiffAt (x := (⟨y, hy⟩ : U))
  rw [← heq] at this
  exact contMDiffAt_subtype_iff.mp this

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (m + 1)) W]

/-- **Smoothness near a boundary sphere, read through a radial collar.**  Let `ι` be an injective
map of `W` into Euclidean space whose image lies on one side of the sphere of radius `R` about
`a`, and let `c` be a smooth map of the half line times the unit sphere into `W` which `ι`
carries to the radial collar `(u, z) ↦ a + (R + s u) z` of that sphere, for small `u`.  Then a
map `f` into `W` is smooth at a point which it sends onto the sphere as soon as `ι ∘ f` is. -/
theorem contMDiffAt_of_radial_collar
    {c : EuclideanHalfSpace 1 × sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → W}
    (hc : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c)
    {ι : W → EuclideanSpace ℝ (Fin (m + 1))} (hι : Function.Injective ι)
    {a : EuclideanSpace ℝ (Fin (m + 1))} {R s ε : ℝ} (hR : 0 < R) (hs : s ≠ 0) (hε : 0 < ε)
    (hcol : ∀ (u : EuclideanHalfSpace 1) (z : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1),
      halfLineCoord u < ε →
        ι (c (u, z)) = a + (R + s * halfLineCoord u) • (z : EuclideanSpace ℝ (Fin (m + 1))))
    (hside : ∀ w, 0 ≤ (‖ι w - a‖ - R) / s)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    (J : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    (f : X → W) (x : X) (hx : ‖ι (f x) - a‖ = R)
    (hf : ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ (ι ∘ f) x) :
    ContMDiffAt J (𝓡∂ (m + 1)) ∞ f x := by
  set q : X → EuclideanSpace ℝ (Fin (m + 1)) := fun y => ι (f y) - a with hq
  have hqs : ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ q x :=
    hf.sub contMDiffAt_const
  have hqR : ‖q x‖ = R := hx
  have hqx : q x ≠ 0 := by
    intro h
    rw [h, norm_zero] at hqR
    exact hR.ne hqR
  have hnorm : ContMDiffAt J 𝓘(ℝ) ∞ (fun y => ‖q y‖) x :=
    ((contDiffAt_norm ℝ hqx).contMDiffAt (n := ∞)).comp x hqs
  let g : X → EuclideanHalfSpace 1 × sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := fun y =>
    (halfLineMk ((‖q y‖ - R) / s), Schoenflies.sphereRetraction m (q y))
  have hcoord : ∀ y, halfLineCoord (halfLineMk ((‖q y‖ - R) / s)) = (‖q y‖ - R) / s := fun y =>
    halfLineCoord_mk_of_nonneg (hside (f y))
  have hg : ContMDiffAt J ((𝓡∂ 1).prod (𝓡 m)) ∞ g x := by
    refine ContMDiffAt.prodMk ?_ ?_
    · rw [contMDiffAt_iff_halfLineCoord_comp]
      have h1 : (fun y => halfLineCoord (halfLineMk ((‖q y‖ - R) / s))) =
          fun y => (‖q y‖ - R) / s := funext hcoord
      rw [h1]
      have h2 : ContDiff ℝ ∞ (fun t : ℝ => (t - R) / s) := by fun_prop
      exact h2.contMDiff.contMDiffAt.comp x hnorm
    · exact (contMDiffAt_sphereRetraction hqx).comp x hqs
  have hev : ∀ᶠ y in 𝓝 x, c (g y) = f y := by
    have hcont : Continuous fun r : ℝ => (r - R) / s := by fun_prop
    have hopen : IsOpen {r : ℝ | 0 < r ∧ (r - R) / s < ε} :=
      (isOpen_lt continuous_const continuous_id).inter (isOpen_lt hcont continuous_const)
    have hmem : ‖q x‖ ∈ {r : ℝ | 0 < r ∧ (r - R) / s < ε} := by
      rw [hqR]
      exact ⟨hR, by simpa using hε⟩
    filter_upwards [hnorm.continuousAt.eventually (hopen.mem_nhds hmem)] with y hy
    obtain ⟨hpos, hlt⟩ := hy
    have hqy : q y ≠ 0 := norm_pos_iff.mp hpos
    apply hι
    rw [hcol _ _ (by rw [hcoord]; exact hlt), hcoord, Schoenflies.coe_sphereRetraction hqy,
      mul_div_cancel₀ _ hs, add_sub_cancel, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    simp [hq]
  exact (hc.contMDiffAt.comp x hg).congr_of_eventuallyEq (hev.mono fun y hy => hy.symm)

end FurtherProofs.DInvariant.Manifold
