/-
Functionals on three-chains that vanish on the images of cycles of low-dimensional manifolds.
-/
import Canon.Lemmas.Geometry.Manifold.CharacteristicPair
import Canon.Lemmas.Geometry.Manifold.ChainHomotopy
import Canon.Lemmas.Geometry.Manifold.CollapseHomotopy
import Canon.Lemmas.Geometry.Manifold.StandardSmoothSimplex
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Functionals on three-chains that vanish on images of cycles

Let `N` be a manifold in which maps that are smooth near compact subsets of vector spaces of
dimension at most three extend smoothly.  An additive function on smooth three-chains of `N` that
vanishes on the images of cycles of `ℝ³` and of the three-sphere vanishes on every cycle.  Indeed,
up to a function of its faces each simplex is flattened to a map of `ℝ³` that is constant near
infinity, and the latter is a map of the sphere.

## Main results

* `Manifold.eq_zero_of_chainBoundary_eq_zero`: the vanishing on all cycles.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

/-- The dimension of `ℝ⁴`, needed for the sphere as a manifold. -/
local instance factFinrankEuclideanFour :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : Type} [TopologicalSpace N] [ChartedSpace H N]
  {A : Type*} [AddCommGroup A]

/-- A simplex is the image of the standard one by a map that extends it. -/
theorem SmoothSimplex.standard_map_eq {k : ℕ} (σ : SmoothSimplex J N k) {f : (Fin k → ℝ) → N}
    (hf : ContMDiff 𝓘(ℝ, Fin k → ℝ) J ∞ f) (h : ∀ u : stdSimplex ℝ (Fin (k + 1)),
      f (Fin.tail u.1) = σ.1 u) : (standard k).map hf = σ :=
  Subtype.ext (funext h)

/-- A simplex of dimension at most three extends to a smooth map of affine space. -/
theorem SmoothSimplex.exists_contMDiff_extension (hext : HasSmoothExtensions J N) {k : ℕ}
    (hk : k ≤ 3) (σ : SmoothSimplex J N k) :
    ∃ f : (Fin k → ℝ) → N, ContMDiff 𝓘(ℝ, Fin k → ℝ) J ∞ f ∧
      ∀ u : stdSimplex ℝ (Fin (k + 1)), f (Fin.tail u.1) = σ.1 u := by
  obtain ⟨V, g, hV, hsub, hg, hσ⟩ := σ.exists_contMDiffOn_affine
  obtain ⟨f, hf, hfg⟩ := hext (Fin k → ℝ) (by simpa using hk) V (affineSimplex k) hV
    (AffineSimplex.isCompact k) hsub g hg
  refine ⟨f, hf, fun u => ?_⟩
  have hu : Fin.tail u.1 ∈ affineSimplex k :=
    mem_affineSimplex_iff_barycentric.2 (by rw [barycentric_tail u.2.2]; exact u.2)
  rw [hfg _ hu, ← hσ _ hu, σ.affine_of_mem hu]
  exact congrArg σ.1 (Subtype.ext (barycentric_tail u.2.2))

/-- The image of the prism over the standard triangle. -/
def prismImage {F : ℝ × (Fin 2 → ℝ) → N}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 2 → ℝ)) J ∞ F) : SmoothSimplex J N 3 →₀ ℤ :=
  pushChain hF 3 (crossOne 2 (Finsupp.single SmoothSimplex.unitPath 1)
    (Finsupp.single (SmoothSimplex.standard 2) 1))

/-- For a deformation `B` of the standard three-simplex in `ℝ³` and a map `g` to `N`, a functional
that vanishes on images of cycles differs at the two ends by the values on the prisms over the
faces, which depend only on `g ∘ B` on the faces. -/
theorem apply_ends_sub [IsManifold J ∞ N] (Φ : (SmoothSimplex J N 3 →₀ ℤ) →+ A)
    (hΦ : ∀ (g : (Fin 3 → ℝ) → N) (hg : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) J ∞ g)
      (x : SmoothSimplex 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) 3 →₀ ℤ),
      chainBoundary 2 x = 0 → Φ (pushChain hg 3 x) = 0)
    {g : (Fin 3 → ℝ) → N} (hg : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) J ∞ g)
    {B : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hB : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) 𝓘(ℝ, Fin 3 → ℝ) ∞ B)
    {F : Fin 4 → ℝ × (Fin 2 → ℝ) → N}
    (hF : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 2 → ℝ)) J ∞ (F i))
    (heq : ∀ (i : Fin 4) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → ∀ u : stdSimplex ℝ (Fin 3),
      g (B (t, Fin.tail (stdSimplex.map i.succAbove u).1)) = F i (t, Fin.tail u.1)) :
    Φ (Finsupp.single ((SmoothSimplex.standard 3).map
        (f := fun v => g (B (1, v))) (hg.comp (hB.comp (contMDiff_const.prodMk contMDiff_id)))) 1) -
      Φ (Finsupp.single ((SmoothSimplex.standard 3).map
        (f := fun v => g (B (0, v))) (hg.comp (hB.comp (contMDiff_const.prodMk contMDiff_id)))) 1) =
      ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • Φ (prismImage (hF i)) := by
  let ι := Finsupp.single (SmoothSimplex.standard 3) (1 : ℤ)
  have h := chainBoundary_pushChain_crossOne_three hB ι
  have hc := chainBoundary_chainBoundary 2
    (pushChain hB 4 (crossOne 3 (Finsupp.single SmoothSimplex.unitPath 1) ι))
  rw [eq_sub_of_add_eq h] at hc
  have h0 := hΦ g hg _ hc
  rw [map_sub, map_sub, map_sub, map_sub, pushChain_pushChain, pushChain_pushChain,
    pushChain_pushChain] at h0
  have hface : pushChain (hg.comp hB) 3
      (crossOne 2 (Finsupp.single SmoothSimplex.unitPath 1) (chainBoundary 2 ι)) =
      ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • prismImage (hF i) := by
    rw [chainBoundary_single, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, prismImage]
    refine congrArg ((-1 : ℤ) ^ (i : ℕ) • ·) ?_
    simp only [crossOne_single, one_mul, one_smul, map_sum, map_smul, pushChain_single]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine congrArg (fun τ => (-1 : ℤ) ^ (j : ℕ) • Finsupp.single τ (1 : ℤ))
      (Subtype.ext (funext fun x => ?_))
    refine heq i (SmoothSimplex.unitPath.1 (stdSimplex.map (edgeMap j) x)) ?_
      (stdSimplex.map j.predAbove x)
    exact ⟨(stdSimplex.map (edgeMap j) x).2.1 1,
      stdSimplex.le_one (stdSimplex.map (edgeMap j) x) (1 : Fin 2)⟩
  rw [hface, map_sum, sub_eq_zero] at h0
  simp only [map_zsmul] at h0
  refine Eq.trans ?_ h0
  simp only [ι, pushChain_single]

/-- Barycentric coordinates of a scaling about the barycentre. -/
theorem barycentric_scale (t : ℝ) (v : Fin 3 → ℝ) :
    barycentric ((1 + 80 * t) • v - fun _ => 20 * t) =
      fun l => (1 + 80 * t) * barycentric v l - 20 * t := by
  funext l
  induction l using Fin.cases with
  | zero =>
    simp only [barycentric, Fin.cons_zero, Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  | succ j => simp [barycentric]

open Classical in
/-- The map of the three-sphere that a map of `ℝ³` constant near infinity factors through. -/
def sphereFactor (F : (Fin 3 → ℝ) → N) (e₀ : N)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : N :=
  if 0 < p.1 3 then F fun i => p.1 i.castSucc / p.1 3 else e₀

/-- A map of `ℝ³` constant outside a ball gives a smooth map of the sphere. -/
theorem contMDiff_sphereFactor {F : (Fin 3 → ℝ) → N} (hF : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) J ∞ F) {e₀ : N}
    (he : ∀ v, 5 < ‖v‖ → F v = e₀) : ContMDiff (𝓡 3) J ∞ (sphereFactor F e₀) := by
  intro p
  have hco : ∀ i : Fin 4, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞
      fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => p.1 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contMDiff.comp contMDiff_coe_sphere
  by_cases hp : 0 < p.1 3
  · have hd : ContMDiffAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
        (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          fun i : Fin 3 => p.1 i.castSucc / p.1 3) p :=
      (contDiffAt_pi.2 fun i : Fin 3 =>
        ((EuclideanSpace.proj (𝕜 := ℝ) i.castSucc).contDiff.contDiffAt).div
          ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.contDiffAt)
          hp.ne').contMDiffAt.comp p (contMDiff_coe_sphere p)
    refine ((hF _).comp p hd).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const (hco 3).continuous).mem_nhds hp] with q hq
    exact if_pos hq
  · have hy : 5 * p.1 3 < ‖fun i : Fin 3 => p.1 i.castSucc‖ := by
      by_contra h
      have hn : ‖fun i : Fin 3 => p.1 i.castSucc‖ = 0 :=
        le_antisymm (by linarith [not_lt.1 h, not_lt.1 hp]) (norm_nonneg _)
      have h3 : p.1 3 = 0 := by
        rw [hn] at h
        linarith [not_lt.1 h, not_lt.1 hp]
      have hp0 : (p.1 : EuclideanSpace ℝ (Fin 4)) = 0 := PiLp.ext fun l => by
        induction l using Fin.lastCases with
        | last => exact h3
        | cast i => exact congrFun (norm_eq_zero.1 hn) i
      simpa [hp0] using (mem_sphere_zero_iff_norm.1 p.2)
    refine (contMDiffAt_const (c := e₀)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (continuous_const.mul (hco 3).continuous)
      (continuous_pi fun i : Fin 3 => (hco i.castSucc).continuous).norm).mem_nhds hy] with q hq
    show (if _ then _ else _) = e₀
    split_ifs with hq0
    · refine he _ ?_
      rw [show (fun i : Fin 3 => q.1 i.castSucc / q.1 3) =
        (q.1 3)⁻¹ • fun i : Fin 3 => q.1 i.castSucc from funext fun i => by
          rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul], norm_smul, norm_inv,
        Real.norm_of_nonneg hq0.le, ← div_eq_inv_mul, lt_div_iff₀ hq0]
      exact hq
    · rfl

/-- The image of the enlarged standard simplex by a map constant near infinity is the image of a
cycle of the three-sphere. -/
theorem apply_enlarged_eq_zero [IsManifold J ∞ N] (Φ : (SmoothSimplex J N 3 →₀ ℤ) →+ A)
    (hΦS : ∀ (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N)
      (hg : ContMDiff (𝓡 3) J ∞ g)
      (x : SmoothSimplex (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3 →₀ ℤ),
      chainBoundary 2 x = 0 → Φ (pushChain hg 3 x) = 0)
    {F : (Fin 3 → ℝ) → N} (hF : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) J ∞ F) {e₀ : N}
    (he : ∀ v, 5 < ‖v‖ → F v = e₀) {a : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (ha : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) ∞ a)
    (hface : ∀ (i : Fin 4) (u : stdSimplex ℝ (Fin 3)),
      6 ≤ ‖a (Fin.tail (stdSimplex.map i.succAbove u).1)‖) :
    Φ (Finsupp.single ((SmoothSimplex.standard 3).map (hF.comp ha)) 1) = 0 := by
  let β : ContDiffBump (0 : Fin 3 → ℝ) := ⟨5, 6, by norm_num, by norm_num⟩
  have hin : ∀ v : Fin 3 → ℝ, ‖v‖ ≤ 5 → β v = 1 := fun v h =>
    β.one_of_mem_closedBall (by rwa [mem_closedBall_zero_iff])
  let z : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 4) := fun v =>
    (EuclideanSpace.equiv (Fin 4) ℝ).symm (Fin.snoc (β v • v) (2 * β v - 1) : Fin 4 → ℝ)
  have hzc : ∀ v i, z v (Fin.castSucc i) = β v * v i := fun v i => by
    show (Fin.snoc (β v • v) (2 * β v - 1) : Fin 4 → ℝ) i.castSucc = β v * v i
    simp
  have hz3 : ∀ v, z v 3 = 2 * β v - 1 := fun v => by
    show (Fin.snoc (β v • v) (2 * β v - 1) : Fin 4 → ℝ) (Fin.last 3) = 2 * β v - 1
    exact Fin.snoc_last (α := fun _ => ℝ) _ _
  have hz : ∀ v, z v ≠ 0 := fun v h => by
    have h3 : 2 * β v - 1 = 0 := by rw [← hz3, h]; rfl
    have hv : v = 0 := funext fun i => by
      have hi : β v * v i = 0 := by rw [← hzc, h]; rfl
      exact (mul_eq_zero.1 hi).resolve_left fun hb => by linarith
    rw [hin v (by rw [hv, norm_zero]; norm_num)] at h3
    norm_num at h3
  have hzs : ContDiff ℝ ∞ z := (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp
    (contDiff_pi.2 fun l => by
      induction l using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last]
        exact (contDiff_const.mul β.contDiff).sub contDiff_const
      | cast i =>
        simp only [Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul]
        exact β.contDiff.mul (contDiff_apply ℝ ℝ i))
  have hmem : ∀ v, ‖z v‖⁻¹ • z v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun v =>
    mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) (hz v))
  let ρ := Set.codRestrict _ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) hmem
  have hρ : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) ∞ ρ :=
    (contDiff_iff_contDiffAt.2 fun v =>
      (((hzs.contDiffAt.norm ℝ (hz v)).inv (norm_ne_zero_iff.2 (hz v))).smul
        hzs.contDiffAt)).contMDiff.codRestrict_sphere hmem
  have hFρ : ∀ v, sphereFactor F e₀ (ρ v) = F v := fun v => by
    have hn : 0 < ‖z v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (hz v))
    have hq : ∀ i : Fin 3, (ρ v).1 i.castSucc / (ρ v).1 3 = β v * v i / (2 * β v - 1) :=
      fun i => by
        show ‖z v‖⁻¹ * z v i.castSucc / (‖z v‖⁻¹ * z v 3) = _
        rw [hzc, hz3, mul_div_mul_left _ _ hn.ne']
    have hiff : 0 < (ρ v).1 3 ↔ 0 < 2 * β v - 1 := by
      show 0 < ‖z v‖⁻¹ * z v 3 ↔ _
      rw [hz3, mul_pos_iff_of_pos_left hn]
    unfold sphereFactor
    simp only [hiff, hq]
    by_cases hv : ‖v‖ ≤ 5
    · rw [hin v hv, if_pos (by norm_num)]
      exact congrArg F (funext fun i => by norm_num)
    · rw [he v (not_le.1 hv)]
      split_ifs with hb
      · refine he _ ?_
        rw [show (fun i => β v * v i / (2 * β v - 1)) = (β v / (2 * β v - 1)) • v from
          funext fun i => by rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div],
          norm_smul, Real.norm_of_nonneg (div_nonneg β.nonneg hb.le)]
        have : 1 ≤ β v / (2 * β v - 1) := (one_le_div hb).2 (by linarith [β.le_one (x := v)])
        nlinarith [not_le.1 hv]
      · rfl
  have hcycle : chainBoundary 2
      (Finsupp.single ((SmoothSimplex.standard 3).map (hρ.comp ha)) (1 : ℤ)) = 0 := by
    rw [chainBoundary_single]
    let pole := ρ fun _ => 6
    have hconst : ∀ i : Fin 4, ((SmoothSimplex.standard 3).map (hρ.comp ha)).comap i.succAbove =
        SmoothSimplex.const (𝓡 3) _ 2 pole := fun i => Subtype.ext (funext fun u => by
      have hb : ∀ w : Fin 3 → ℝ, 6 ≤ ‖w‖ → β w = 0 := fun w hw =>
        β.zero_of_le_dist (by rwa [dist_zero_right])
      have h6 : (6 : ℝ) ≤ ‖(fun _ => 6 : Fin 3 → ℝ)‖ := by
        rw [pi_norm_const]
        norm_num
      refine Subtype.ext ?_
      show ‖z _‖⁻¹ • z _ = ‖z _‖⁻¹ • z _
      have hzz : ∀ w, 6 ≤ ‖w‖ → z w = (EuclideanSpace.equiv (Fin 4) ℝ).symm
          (Fin.snoc (0 : Fin 3 → ℝ) (-1) : Fin 4 → ℝ) := fun w hw => by
        simp only [z, hb w hw, zero_smul, mul_zero, zero_sub]
      exact (congrArg (fun w => ‖w‖⁻¹ • w) ((hzz _ (hface i u)).trans (hzz _ h6).symm)))
    simp [hconst, Fin.sum_univ_succ]
  have h := hΦS _ (contMDiff_sphereFactor hF he) _ hcycle
  rw [pushChain_single] at h
  refine Eq.trans (congrArg (fun s => Φ (Finsupp.single s 1)) (Subtype.ext (funext fun u => ?_))) h
  exact (hFρ _).symm

/-- **A functional on three-chains that vanishes on images of cycles of low-dimensional manifolds
vanishes on cycles.** -/
theorem eq_zero_of_chainBoundary_eq_zero [IsManifold J ∞ N] (hext : HasSmoothExtensions J N)
    (Φ : (SmoothSimplex J N 3 →₀ ℤ) →+ A)
    (hΦ : ∀ (g : (Fin 3 → ℝ) → N) (hg : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) J ∞ g)
      (x : SmoothSimplex 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) 3 →₀ ℤ),
      chainBoundary 2 x = 0 → Φ (pushChain hg 3 x) = 0)
    (hΦS : ∀ (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N)
      (hg : ContMDiff (𝓡 3) J ∞ g)
      (x : SmoothSimplex (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3 →₀ ℤ),
      chainBoundary 2 x = 0 → Φ (pushChain hg 3 x) = 0)
    (e₀ : N) {c : SmoothSimplex J N 3 →₀ ℤ} (hc : chainBoundary 2 c = 0) : Φ c = 0 := by
  obtain ⟨h₁, h₂, hh, hr⟩ := exists_collapseHomotopies hext e₀
  choose F₁ hF₁ hF₁u using fun τ : SmoothSimplex J N 2 =>
    τ.exists_contMDiff_extension hext (by norm_num)
  let B : ∀ k : ℕ, ℝ × (Fin k → ℝ) → Fin k → ℝ := fun k q =>
    (1 - q.1) • q.2 + q.1 • Fin.tail (faceCollapseIter 3 (barycentric q.2)).1
  have hBs : ∀ k : ℕ, k ≤ 3 → ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, Fin k → ℝ) ∞ (B k) :=
    fun k hk => by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    refine (((contDiff_const.sub contDiff_fst).smul contDiff_snd).add
      (contDiff_fst.smul (contDiff_pi.2 fun j => contDiff_iff_contDiffAt.2 fun q => ?_))).contMDiff
    exact contDiffAt_pi.1 ((contDiffAt_faceCollapseIter hk 3
      (hasLargeCoord_of_sum hk (sum_barycentric q.2))).comp q
      ((contDiff_barycentric k).comp contDiff_snd).contDiffAt) j.succ
  let y : ℝ × (Fin 2 → ℝ) → Fin 3 → ℝ := fun q l =>
    (1 + 80 * q.1) * barycentric q.2 l - 20 * q.1
  let T : ℝ × (Fin 2 → ℝ) → ℝ := fun q => 1 - coordCutoff (-(20 * q.1)) * ∏ l, coordCutoff (y q l)
  have hy : ContDiff ℝ ∞ y := contDiff_pi.2 fun l =>
    ((contDiff_const.add (contDiff_const.mul contDiff_fst)).mul
      ((contDiff_pi.1 (contDiff_barycentric 2) l).comp contDiff_snd)).sub
      (contDiff_const.mul contDiff_fst)
  have hcut : ContDiff ℝ ∞ coordCutoff :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.add contDiff_const))
  have hT : ContDiff ℝ ∞ T := contDiff_const.sub
    ((hcut.comp (contDiff_const.mul contDiff_fst).neg).mul
    (contDiff_prod fun l _ => hcut.comp (contDiff_pi.1 hy l)))
  have hex : ∀ τ : SmoothSimplex J N 2, ∃ f : ℝ × (Fin 2 → ℝ) → N,
      ContMDiff 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) J ∞ f ∧
      ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ affineSimplex 2,
        f q = h₂ τ (homotopyTime (T q)) (faceCollapse (y q)).1 := fun τ => by
    refine hext _ (by simp [Module.finrank_prod]) (⋃ l, {q | 1 / 8 < y q l}) _
      (isOpen_iUnion fun l => isOpen_lt continuous_const (contDiff_pi.1 hy l).continuous)
      (isCompact_Icc.prod (AffineSimplex.isCompact 2)) ?_
      (fun q => h₂ τ (homotopyTime (T q)) (faceCollapse (y q)).1) fun q hq => ?_
    · rintro ⟨t, v⟩ ⟨ht, -⟩
      by_contra h
      simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_lt] at h
      have hs := sum_barycentric v
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      simp only [y] at h0 h1 h2
      rw [Fin.sum_univ_three] at hs
      have ht0 : 0 ≤ t := ht.1
      nlinarith [hs]
    · refine ContMDiffAt.contMDiffWithinAt ?_
      have hl : HasLargeCoord (y q) := by simpa [HasLargeCoord] using hq
      have hp : ContDiffAt ℝ ∞ (fun q => (homotopyTime (T q), Fin.tail (faceCollapse (y q)).1)) q :=
        (contDiff_homotopyTime.comp hT).contDiffAt.prodMk (contDiffAt_pi.2 fun j =>
          contDiffAt_pi.1 ((contDiffAt_faceCollapse hl).comp q hy.contDiffAt) j.succ)
      refine ((hh.smooth τ _).comp q hp.contMDiffAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r => ?_)
      show h₂ _ _ (faceCollapse (y r)).1 = h₂ _ _ (barycentric (Fin.tail (faceCollapse (y r)).1))
      rw [barycentric_tail (faceCollapse (y r)).2.2]
  choose F₂ hF₂ hF₂q using hex
  have hP₁ : ∀ τ, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 2 → ℝ)) J ∞ fun q => F₁ τ (B 2 q) :=
    fun τ => (hF₁ τ).comp (hBs 2 (by norm_num))
  have hP₂ : ∀ τ, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 2 → ℝ)) J ∞ (F₂ τ) := fun τ => by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hF₂ τ
  let L := Finsupp.linearCombination ℤ fun τ : SmoothSimplex J N 2 =>
    -(Φ (prismImage (hP₁ τ)) + Φ (prismImage (hP₂ τ)))
  suffices ∀ σ : SmoothSimplex J N 3,
      Φ (Finsupp.single σ 1) = L (chainBoundary 2 (Finsupp.single σ 1)) by
    have hΦL : ∀ d, Φ d = L (chainBoundary 2 d) := fun d => by
      induction d using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | single σ n =>
        rw [← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single, map_zsmul, map_smul, map_smul, this]
    rw [hΦL c, hc, map_zero]
  intro σ
  obtain ⟨f, hf, hfu⟩ := σ.exists_contMDiff_extension hext le_rfl
  obtain ⟨G, hG, hGu, hGi, hGe⟩ := exists_flattened hh hr σ
  have hS : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun q : ℝ × (Fin 3 → ℝ) => (1 + 80 * q.1) • q.2 - fun _ => 20 * q.1 := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (((contDiff_const.add (contDiff_const.mul contDiff_fst)).smul contDiff_snd).sub
      (contDiff_pi.2 fun _ => contDiff_const.mul contDiff_fst)).contMDiff
  have e₁ := apply_ends_sub Φ hΦ hf (hBs 3 le_rfl) (fun i => hP₁ (σ.comap i.succAbove))
    fun i t ht u => by
      have hd := convex_stdSimplex ℝ (Fin 3) u.2 (faceCollapseIter 3 u.1).2
        (show 0 ≤ 1 - t by linarith [ht.2]) ht.1 (sub_add_cancel 1 t)
      have hm : (stdSimplex.map i.succAbove ⟨_, hd⟩).1 =
          (1 - t) • (stdSimplex.map i.succAbove u).1 +
            t • (stdSimplex.map i.succAbove (faceCollapseIter 3 u.1)).1 := by
        show FunOnFinite.linearMap ℝ ℝ i.succAbove
          ((1 - t) • u.1 + t • (faceCollapseIter 3 u.1).1) = _
        rw [map_add, map_smul, map_smul]
        rfl
      show f ((1 - t) • Fin.tail (stdSimplex.map i.succAbove u).1 + t • Fin.tail
          (faceCollapseIter 3 (barycentric (Fin.tail (stdSimplex.map i.succAbove u).1))).1) =
        F₁ (σ.comap i.succAbove) ((1 - t) • Fin.tail u.1 +
          t • Fin.tail (faceCollapseIter 3 (barycentric (Fin.tail u.1))).1)
      rw [barycentric_tail u.2.2, barycentric_tail (stdSimplex.map i.succAbove u).2.2,
        faceCollapseIter_map_succAbove le_rfl]
      refine Eq.trans ?_ (hF₁u (σ.comap i.succAbove) ⟨_, hd⟩).symm
      refine Eq.trans ?_ (hfu (stdSimplex.map i.succAbove ⟨_, hd⟩))
      rw [hm]
      rfl
  have e₂ := apply_ends_sub Φ hΦ hG hS (fun i => hP₂ (σ.comap i.succAbove))
    fun i t ht u => by
      have hb := barycentric_scale t (Fin.tail (stdSimplex.map i.succAbove u).1)
      rw [barycentric_tail (stdSimplex.map i.succAbove u).2.2] at hb
      have hu : (t, Fin.tail u.1) ∈ Icc (0 : ℝ) 1 ×ˢ affineSimplex 2 :=
        ⟨ht, mem_affineSimplex_iff_barycentric.2 (by rw [barycentric_tail u.2.2]; exact u.2)⟩
      have hyu : y (t, Fin.tail u.1) = fun l => (1 + 80 * t) * u.1 l - 20 * t := by
        simp only [y, barycentric_tail u.2.2]
      rw [hGi _ i (by
        rw [hb]
        simp only [map_succAbove_apply_self]
        linarith [ht.1]), facePiece, hF₂q _ _ hu, hb]
      have hys : (fun l => (1 + 80 * t) * (stdSimplex.map i.succAbove u).1 l - 20 * t) ∘
          i.succAbove = y (t, Fin.tail u.1) := by
        rw [hyu]
        funext l
        simp [map_succAbove_apply]
      rw [hys]
      congr 2
      show 1 - ∏ l, coordCutoff _ = _
      rw [Fin.prod_univ_succAbove _ i]
      simp only [map_succAbove_apply_self, mul_zero, zero_sub, T, hyu, map_succAbove_apply]
  have hzero := apply_enlarged_eq_zero Φ hΦS hG hGe
    (a := fun v => (1 + 80 * (1 : ℝ)) • v - fun _ => 20 * (1 : ℝ))
    (hS.comp (contMDiff_const.prodMk contMDiff_id)) fun i u => by
      have hsum := (stdSimplex.map i.succAbove u).2.2
      have hi := map_succAbove_apply_self i u
      generalize (stdSimplex.map i.succAbove u).1 = w at hsum hi
      have hn := norm_le_pi_norm ((1 + 80 * (1 : ℝ)) • Fin.tail w - fun _ => 20 * (1 : ℝ))
      rw [Fin.sum_univ_four] at hsum
      have h0 := (abs_le.1 ((Real.norm_eq_abs _).symm ▸ hn 0))
      have h1 := (abs_le.1 ((Real.norm_eq_abs _).symm ▸ hn 1))
      have h2 := (abs_le.1 ((Real.norm_eq_abs _).symm ▸ hn 2))
      simp only [Pi.sub_apply, Pi.smul_apply, Fin.tail, smul_eq_mul] at h0 h1 h2
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Fin.reduceSucc, Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at * <;> linarith
  have hσ0 : (SmoothSimplex.standard 3).map (f := fun v => f (B 3 (0, v)))
      (hf.comp ((hBs 3 le_rfl).comp (contMDiff_const.prodMk contMDiff_id))) = σ :=
    SmoothSimplex.standard_map_eq σ _ fun u => by
      show f ((1 - (0 : ℝ)) • Fin.tail u.1 + (0 : ℝ) • _) = σ.1 u
      rw [sub_zero, one_smul, zero_smul, add_zero, hfu]
  have hmid : (SmoothSimplex.standard 3).map (f := fun v => f (B 3 (1, v)))
      (hf.comp ((hBs 3 le_rfl).comp (contMDiff_const.prodMk contMDiff_id))) =
      (SmoothSimplex.standard 3).map
        (f := fun v => G ((1 + 80 * (0 : ℝ)) • v - fun _ => 20 * (0 : ℝ)))
        (hG.comp (hS.comp (contMDiff_const.prodMk contMDiff_id))) :=
    Subtype.ext (funext fun u => by
      show f ((1 - (1 : ℝ)) • Fin.tail u.1 +
          (1 : ℝ) • Fin.tail (faceCollapseIter 3 (barycentric (Fin.tail u.1))).1) =
        G ((1 + 80 * (0 : ℝ)) • Fin.tail u.1 - fun _ => 20 * (0 : ℝ))
      rw [sub_self, zero_smul, zero_add, one_smul, barycentric_tail u.2.2, hfu, mul_zero, add_zero,
        one_smul, mul_zero, show (fun _ : Fin 3 => (0 : ℝ)) = 0 from rfl, sub_zero, hGu])
  rw [hσ0, hmid] at e₁
  have hz : Φ (Finsupp.single ((SmoothSimplex.standard 3).map
      (f := fun v => G ((1 + 80 * (1 : ℝ)) • v - fun _ => 20 * (1 : ℝ)))
      (hG.comp (hS.comp (contMDiff_const.prodMk contMDiff_id)))) 1) = 0 := hzero
  rw [hz, zero_sub] at e₂
  rw [chainBoundary_single, map_sum]
  simp only [map_zsmul, L, Finsupp.linearCombination_single, one_smul, smul_neg, smul_add,
    Finset.sum_neg_distrib, Finset.sum_add_distrib, neg_add]
  rw [← e₁, ← e₂]
  abel

end Manifold
