/-
Limits of polar maps over a model family of stable curves.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.CoreRootLimit
import Canon.Lemmas.GromovWitten.VirtualClass.JoinLimit
import Canon.Lemmas.GromovWitten.VirtualClass.RingRay
import Canon.Lemmas.GromovWitten.VirtualClass.SphereRoots
import Canon.Lemmas.GromovWitten.VirtualClass.UnmarkedMaps

/-!
# Limits over a model family

Over a model family of stable curves let functions with polar parts at the marks converge.  Then the
polar maps that they define, on curves joined with spheres, converge with their roots, if the discs
in which the curves differ leave out rings round the poles of the limit and paths to the poles.

## Main results

* `GromovWitten.isLimit_of_frame`: the polar maps converge.
-/

open Function Set OnePoint Metric Manifold Filter Topology StableMappingClass.Moduli
open StableMappingClass.Recon Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

variable {g n : ℕ} {μ : Fin n → ℕ}

/-- The points of the core depend holomorphically on those of the curve. -/
theorem mdifferentiableOn_corePoint {C : StableNodalCurve g n} (F : CoverDiscs C)
    (hN : ∃ f P r, F.Normalises f P r) (a : Fin F.paramDim → ℂ) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun y => (F.corePoint (F.familyParam a) (F.norm_familyParam_lt a)
      y : (F.curveFamily hN a).carrier)) F.core := by
  have h := (F.mdifferentiableOn_patches (F.familyParam a) (F.norm_familyParam_lt a)).2
  rw [F.source_corePatch] at h
  exact h.congr fun y hy => (F.corePoint_eq _ hy).trans (F.corePatch_apply _ _ hy).symm

/-- The points `1 / y` of a sphere are bounded on a compact set of a curve without the point `0` of
the sphere. -/
theorem exists_norm_chartInfty_le {X : Type*} [TopologicalSpace X] [T2Space X] {j : OnePoint ℂ → X}
    (hj : Continuous j) {K : Set X} (hK : IsCompact K) (h0 : j ((0 : ℂ) : OnePoint ℂ) ∉ K) :
    ∃ B, ∀ y, j y ∈ K → ‖chartInfty y‖ ≤ B := by
  have h1 : IsCompact (j ⁻¹' K) := (hK.isClosed.preimage hj).isCompact
  have h2 : ContinuousOn chartInfty (j ⁻¹' K) := chartInfty.continuousOn.mono fun y hy => by
    rw [chartInfty_source]
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 fun h => h0 (by
      rw [← sphereInv_infty, ← h, sphereInv_sphereInv]
      exact hy)
    exact ⟨w, hw⟩
  obtain ⟨B, hB⟩ := (h1.image_of_continuousOn h2).isBounded.exists_norm_le
  exact ⟨B, fun y hy => hB _ ⟨y, hy, rfl⟩⟩

variable {α : Type*} {l : Filter α} {C : StableNodalCurve g n} {F : CoverDiscs C}
  {hN : ∃ f P r, F.Normalises f P r} {N : ℕ}
  {z : ∀ C : StableNodalCurve g n, Fin n → C.carrier → ℂ} {p : α → Fin F.paramDim → ℂ}
  {x : α → ∀ i, ℂ × (Fin (μ i - 1) → ℂ)} {x₀ : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)}
  (hg : 2 < 2 * g + n) (hμ : ∀ i, 0 < μ i) (hμN : ∀ i, μ i ≤ N) (hz : IsMarkCoordinates (N + 1) z)
  (hp : Tendsto p l (𝓝 0)) (hx : Tendsto x l (𝓝 x₀))
  {Φ : ∀ a, (F.curveFamily hN (p a)).carrier → ℂ}
  (hΦ : ∀ a, IsPolarFunction (F.curveFamily hN (p a))
    (polarParts (x a) (frameCoordinate F hN z (p a))) (Φ a))
  {Φ₀ : (F.curveFamily hN 0).carrier → ℂ} (hΦ₀ : IsPolarFunction (F.curveFamily hN 0)
    (polarParts x₀ (frameCoordinate F hN z 0)) Φ₀)
  (hsum : Tendsto (fun a => (polarBranch (F.curveFamily hN (p a)) (x a) (Φ a)).sum) l
    (𝓝 (polarBranch (F.curveFamily hN 0) x₀ Φ₀).sum))
  {P₀ : PolarMap μ} {t₀ : Fin n → ℂ} {i₀ : (F.curveFamily hN 0).carrier → P₀.curve.carrier}
  {j₀ : Fin n → OnePoint ℂ → P₀.curve.carrier}
  (h₀ : IsPolarJoin (F.curveFamily hN 0) (fun i => ((markFrame F hN i 0).symm (x₀ i).1, (x₀ i).2))
    Φ₀ P₀ t₀ i₀ j₀)
  {P : α → PolarMap μ} {t : α → Fin n → ℂ}
  {i : ∀ a, (F.curveFamily hN (p a)).carrier → (P a).curve.carrier}
  {j : ∀ a, Fin n → OnePoint ℂ → (P a).curve.carrier}
  (h : ∀ a, IsPolarJoin (F.curveFamily hN (p a))
    (fun i => ((markFrame F hN i (p a)).symm (x a i).1, (x a i).2)) (Φ a) (P a) (t a) (i a) (j a))
  {R : ℝ} (hR : 0 < R) {D₀ : Fin n → ℂ → P₀.curve.carrier} (hD₀ : P₀.IsRoots R D₀)
  (ht₀ : ∀ k, curveDeriv (D₀ k) 0 1 = t₀ k) {D : ∀ a, Fin n → ℂ → (P a).curve.carrier}
  (hD : ∀ a, (P a).IsRoots R (D a)) (ht : ∀ a k, curveDeriv (D a k) 0 1 = t a k)

include hg hμ hμN hz hp hx hΦ hΦ₀ hsum h₀ h hR hD₀ ht₀ hD ht in
/-- **Limits over a model family.**  At each pole `k` that the limit has on the curve let `v k` be
the root as a map to the curve.  If the ring `r₁ ≤ |u| ^ μ k ≤ r₂` lies off the discs, and with a
ray from `0` on the core, then the polar maps converge. -/
theorem isLimit_of_frame {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hr₂ : r₂ < R) {e : Fin n → ℂ}
    (he : ∀ k, ‖e k‖ = 1) {v : Fin n → ℂ → C.carrier}
    (hv : ∀ k, (x₀ k).1 ≠ 0 → MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (v k) (rootDisc (μ k) R))
    (hvK : ∀ k, (x₀ k).1 ≠ 0 → ∀ u ∈ ringRay (μ k) r₁ r₂ (e k) 0, v k u ∈ F.core ∧
      i₀ (F.corePoint (F.familyParam 0) (F.norm_familyParam_lt 0) (v k u)) = D₀ k u)
    (hvt : ∀ k, (x₀ k).1 ≠ 0 → ∀ u, ‖u‖ ^ μ k ∈ Icc r₁ r₂ → v k u ∈ F.testSet (3 / 2)) :
    P₀.IsLimit l r₁ D₀ P D := by
  obtain ⟨w, hw, hwm, hnear⟩ := F.exists_unmarked_maps hN
  have hx' : ∀ k, Tendsto (fun a => (x a k).1) l (𝓝 (x₀ k).1) := fun k =>
    (continuous_fst.tendsto _).comp (tendsto_pi_nhds.1 hx k)
  refine IsPolarJoin.isLimit_of_maps (τ := fun a k => 4 * (x a k).1) h₀ h ?_ hr₁ hr hr₂ hD₀ hD hw
    (fun k hk => ?_) (fun a k => by simp) fun r hr' ε hε => ?_
  · refine eventually_all.2 fun k => ?_
    by_cases hk : (x₀ k).1 = 0
    · exact Eventually.of_forall fun a _ => by simp [hk]
    · exact ((hx' k).eventually_ne hk).mono fun a ha h0 => absurd (by simpa using h0) ha
  · have : (x₀ k).1 = 0 := by simpa using hk
    simpa [this] using (hx' k).const_mul 4
  -- the holomorphic maps on the rings
  have key : ∀ k, ∃ g : α → ℂ → ℂ, ∀ᶠ a in l,
      DifferentiableOn ℂ (g a) (rootDisc (μ k) r₂ \ rootDisc (μ k) r₁) ∧
      ∀ u ∈ rootDisc (μ k) r₂ \ rootDisc (μ k) r₁, ‖g a u - u‖ ≤ ε ∧
        ∀ h : (F.curveFamily hN 0).carrier → (F.curveFamily hN (p a)).carrier,
          (∀ x ∈ F.testSet (3 / 2),
            h (F.corePoint (F.familyParam 0) (F.norm_familyParam_lt 0) x) =
              F.corePoint (F.familyParam (p a)) (F.norm_familyParam_lt (p a)) x) →
          (∀ i, ∀ ζ : ℂ, ‖ζ‖ ≤ 1 / 4 →
            h (familyPatch F hN i 0 ζ) = familyPatch F hN i (p a) ζ) →
          ((x₀ k).1 ≠ 0 → ∀ y, i₀ y = D₀ k u → i a (h y) = D a k (g a u)) ∧
          ((x₀ k).1 = 0 → ∀ y, j₀ k y = D₀ k u → (if (x a k).1 = 0 then j a k y else
            i a (h ((w (.inr k)).symm (4 * (x a k).1 * chartInfty y)))) = D a k (g a u)) := by
    intro k
    by_cases hk : (x₀ k).1 = 0
    · obtain ⟨g, hglim, hg'⟩ := exists_tendsto_root_sphere hg hμ hμN hz hp hx hΦ hΦ₀ hsum h₀ h hR
        hD₀ ht₀ hD ht hk hr₂
      refine ⟨g, ?_⟩
      -- the ring is a compact set without the node
      let K : Set ℂ := {u | ‖u‖ ^ μ k ∈ Icc r₁ r₂}
      have hKR : K ⊆ rootDisc (μ k) R := fun u hu => lt_of_le_of_lt hu.2 hr₂
      have hK : IsCompact K := isCompact_pow_mem_Icc (hμ k) r₁ r₂
      have hKc : IsCompact (D₀ k '' K) := hK.image_of_continuousOn fun u hu =>
        (hD₀.isLocalDiffeomorphAt k u (hKR hu)).contMDiffAt.continuousAt.continuousWithinAt
      have hb : j₀ k ((0 : ℂ) : OnePoint ℂ) ∉ D₀ k '' K := by
        rintro ⟨u, hu, he⟩
        have hb : j₀ k ((0 : ℂ) : OnePoint ℂ) ∈ P₀.curve.branchSet :=
          P₀.curve.mem_branchSet_iff_exists_pair.2 ⟨_, (h₀.mem_nodePairs _).2
            (Or.inr ⟨k, by simpa using hk, rfl⟩), Sym2.mem_mk_right _ _⟩
        obtain ⟨b, hb⟩ := hb
        have h1 := hD₀.toFun_branch b
        rw [hb, ← he, hD₀.toFun_apply k u (hKR hu), sphereInv_sphereInv] at h1
        exact h1 ⟨_, mem_ball_zero_iff.2 (by rw [norm_pow]; exact hKR hu), rfl⟩
      obtain ⟨B, hB⟩ := exists_norm_chartInfty_le
        (h₀.sphere k (by simpa using hk)).2.continuous hKc hb
      have hsmall : ∀ᶠ a in l, ‖(x a k).1‖ * B < 1 / 4 := by
        have h1 := (hx' k).norm.mul_const B
        rw [hk, norm_zero, zero_mul] at h1
        exact h1.eventually_lt_const (by norm_num)
      filter_upwards [hg', Metric.tendstoUniformlyOn_iff.1 hglim ε hε, hsmall] with a ha hga hsa
      refine ⟨ha.1.mono sdiff_subset, fun u hu => ⟨?_, fun h' _ hmark => ⟨fun h => absurd hk h,
        fun _ y hy => ?_⟩⟩⟩
      · have := hga u hu.1
        rw [dist_comm, dist_eq_norm] at this
        exact this.le
      · rw [← ha.2 u hu.1 y hy]
        have hyB : ‖(x a k).1 * chartInfty y‖ ≤ 1 / 4 := by
          rw [norm_mul]
          refine (mul_le_mul_of_nonneg_left (hB y ⟨u, ⟨not_lt.1 hu.2, hu.1.le⟩, hy.symm⟩)
            (norm_nonneg _)).trans hsa.le
        split_ifs
        · rfl
        · rw [hwm k _ (by
              rw [mul_assoc, norm_mul, Complex.norm_ofNat]
              linarith), mul_assoc,
            mul_div_cancel_left₀ _ (by norm_num : (4 : ℂ) ≠ 0), hmark k _ hyB]
    · obtain ⟨s, hs, H⟩ := exists_tendsto_root_core hg hμ hμN hz hp hx hΦ hΦ₀ hsum h₀ h hR
        hD₀ ht₀ hD ht hk
      -- a ray that begins near the mark
      set s' := min (s / 2) (min 1 r₂) with hs'
      have hs'0 : 0 < s' := lt_min (half_pos hs) (lt_min one_pos (hr₁.trans hr))
      have hs'r : s' ^ μ k ≤ r₂ := (pow_le_of_le_one hs'0.le
        ((min_le_right _ _).trans (min_le_left _ _)) (hμ k).ne').trans
          ((min_le_right _ _).trans (min_le_right _ _))
      have hKR : ringRay (μ k) r₁ r₂ (e k) s' ⊆ rootDisc (μ k) R := fun u hu =>
        lt_of_le_of_lt (norm_pow_le_of_mem_ringRay (he k) hs'0.le hu) hr₂
      have hK0 : ringRay (μ k) r₁ r₂ (e k) s' ⊆ ringRay (μ k) r₁ r₂ (e k) 0 :=
        ringRay_subset hs'0.le
      obtain ⟨g, hglim, hg'⟩ := H (ringRay (μ k) r₁ r₂ (e k) s') (v k)
        (isCompact_ringRay (hμ k) hs'0.le)
        (isPreconnected_ringRay (he k) (hμ k) hs'0.le hr₁ hr.le hs'r) hKR
        (zero_notMem_ringRay (he k) (hμ k) hr₁ hs'0)
        ((hv k hk).continuousOn.mono hKR) (fun u hu => hvK k hk u (hK0 hu))
        ⟨s' * e k, Or.inr ⟨s', ⟨le_rfl, hs'r⟩, rfl⟩, by
          rw [norm_mul, he k, mul_one, Complex.norm_real, Real.norm_of_nonneg hs'0.le]
          exact (min_le_left _ _).trans_lt (half_lt_self hs)⟩
      refine ⟨g, ?_⟩
      filter_upwards [hg', Metric.tendstoUniformlyOn_iff.1 hglim ε hε] with a ha hga
      have hmem : ∀ u ∈ rootDisc (μ k) r₂ \ rootDisc (μ k) r₁,
          u ∈ ringRay (μ k) r₁ r₂ (e k) s' ∧ v k u ∈ F.testSet (3 / 2) := fun u hu =>
        ⟨Or.inl ⟨not_lt.1 hu.2, hu.1.le⟩, hvt k hk u ⟨not_lt.1 hu.2, hu.1.le⟩⟩
      refine ⟨?_, fun u hu => ⟨?_, fun h' hcore _ => ⟨fun _ y hy => ?_, fun h => absurd h hk⟩⟩⟩
      · refine differentiableOn_of_disc (U := rootDisc (μ k) R) (D := D a k)
          (κ := fun u =>
            i a (F.corePoint (F.familyParam (p a)) (F.norm_familyParam_lt (p a)) (v k u)))
          ?_ (fun u hu => ((hD a).isLocalDiffeomorphAt k u hu).contMDiffAt.mdifferentiableAt
            (by simp) |>.mdifferentiableWithinAt) ((hD a).injOn k) ?_ fun u hu => ha u (hmem u hu).1
        · rw [rootDisc_eq_ball (hμ k).ne' hR.le]
          exact isOpen_ball
        · exact ((h a).curve.1.mdifferentiableOn (s := univ)).comp
            ((mdifferentiableOn_corePoint F hN (p a)).comp
              ((hv k hk).mono fun u hu => hKR (hmem u hu).1)
                fun u hu => F.testSet_subset_core (by norm_num) (hmem u hu).2) fun _ _ => trivial
      · have := hga u (hmem u hu).1
        rw [dist_comm, dist_eq_norm] at this
        exact this.le
      · rw [← (ha u (hmem u hu).1).2, ← hcore _ (hmem u hu).2]
        refine congrArg (fun y => i a (h' y)) (h₀.curve.2.injective (hy.trans ?_))
        exact (hvK k hk u (hK0 (hmem u hu).1)).2.symm
  choose g hg using key
  filter_upwards [eventually_all.2 hg, hp.eventually (hnear r hr' ε hε)]
    with a ha ⟨h', hh, hcore, hmark⟩
  refine ⟨h', hh, fun k => ?_, fun k _ u hu => ?_, fun k => ⟨g k a, (ha k).1, fun u hu => ?_⟩⟩
  · have := hmark k 0 (by simp)
    rwa [familyPatch_zero, familyPatch_zero] at this
  · have hu4 : ‖u / 4‖ < 1 / 4 := by
      rw [norm_div]
      norm_num
      linarith [mem_ball_zero_iff.1 hu]
    rw [hwm k u (mem_ball_zero_iff.1 hu).le]
    have hu1 : ‖u / 4‖ < 1 := hu4.trans (by norm_num)
    refine MDifferentiableAt.congr_of_eventuallyEq (f := fun y =>
      familyPatch F hN k (p a) (familyCoord F hN k 0 y)) ?_ ?_
    · refine MDifferentiableAt.comp (g := familyPatch F hN k (p a)) (f := familyCoord F hN k 0) _ ?_
        (mdifferentiableAt_familyCoord hu1)
      rw [familyCoord_familyPatch hu1]
      exact mdifferentiableAt_familyPatch hu1
    · have h1 := (isOpenEmbedding_familyPatch (F := F) (hN := hN) (i := k) (a := 0)
        (s := 1 / 4) (by norm_num)).isOpen_range
      filter_upwards [h1.mem_nhds ⟨⟨u / 4, mem_ball_zero_iff.2 hu4⟩, rfl⟩] with y ⟨ζ, hζ⟩
      have hζ1 := mem_ball_zero_iff.1 ζ.2
      rw [← hζ, domRestrict_apply, hmark k _ hζ1.le,
        familyCoord_familyPatch (hζ1.trans (by norm_num))]
  · obtain ⟨h1, h2⟩ := (ha k).2 u hu
    refine ⟨h1, fun hk => (h2 h' hcore hmark).1 (by simpa using hk), fun hk y hy => ?_⟩
    simpa using (h2 h' hcore hmark).2 (by simpa using hk) y hy

end GromovWitten
