/-
Contracting the unit cube of space by a family with compact support.
-/
import Canon.Bridge.Proofs.CGP.Exists.Moves
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.PlaneIsotopy.Bijective
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Contracting the unit cube

A move of space that fixes the points outside a compact set consists of diffeomorphisms, so it
gives a family with compact support. Such a move contracts the closed unit cube into a given
ball about a point of its interior, inside a given neighbourhood of the cube: it moves points
along the rays from that point, by an amount that decreases along every ray.

## Main results

* `LatticeConjectures.Removal.isSupportedFamily_of_isMove`: the family of a move.
* `LatticeConjectures.Removal.exists_squeeze`: the contraction of the cube.
-/

open Set Function Filter RibbonGraphB.Exists
open scoped ContDiff Topology

noncomputable section

namespace LatticeConjectures.Removal

/-- The maps of a move that fix the points outside a compact set are bijections. -/
theorem bijective_of_isMove {G : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hG : IsMove G)
    {B : Set (ℝ × ℝ × ℝ)} (hB : IsCompact B)
    {τ s : ℝ} (hfix : ∀ x ∉ B, G τ s x = x) : Bijective (G τ s) := by
  have hcont : Continuous (G τ s) := (hG.contDiff_apply τ s).continuous
  refine ⟨hG.injective τ s, range_eq_univ.1 ?_⟩
  have hopen : IsOpen (range (G τ s)) := by
    rw [← image_univ]
    exact (Manifold.contDiffOn_invFunOn_of_bijective_fderiv isOpen_univ
      (hG.contDiff_apply τ s).contDiffOn (hG.injective τ s).injOn fun x _ =>
        ⟨hG.immersion τ s x, LinearMap.injective_iff_surjective.1 (hG.immersion τ s x)⟩).1
  have hrange : range (G τ s) = G τ s '' B ∪ closure Bᶜ := by
    have hfix' : ∀ x ∈ closure Bᶜ, G τ s x = x := fun x hx =>
      closure_minimal hfix (isClosed_eq hcont continuous_id) hx
    refine Subset.antisymm ?_ (union_subset (image_subset_range _ _) fun x hx => ⟨x, hfix' x hx⟩)
    rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ B
    · exact .inl (mem_image_of_mem _ hx)
    · exact .inr (subset_closure (by rwa [hfix x hx]))
  exact IsClopen.eq_univ ⟨hrange ▸ ((hB.image hcont).isClosed.union isClosed_closure), hopen⟩
    (range_nonempty _)

/-- A move that fixes the points outside a compact subset of a set gives a family supported in
that set. -/
theorem isSupportedFamily_of_isMove {G : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hG : IsMove G)
    {B O : Set (ℝ × ℝ × ℝ)}
    (hB : IsCompact B) (hBO : B ⊆ O) (s : ℝ) (hfix : ∀ τ, ∀ x ∉ B, G τ s x = x) :
    Manifold.IsSupportedFamily O fun τ => G τ s := by
  have hh : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℝ => G q.1 s q.2 := hG.contDiff_stage s
  have hder : ∀ τ x, ∃ f' : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ),
      HasFDerivAt (G τ s) (f' : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ)) x := fun τ x =>
    ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℝ (G τ s) x : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ))
      (hG.immersion τ s x)).toContinuousLinearEquiv, by
        convert (hG.differentiableAt τ s x).hasFDerivAt
        ext <;> rfl⟩
  have hbij : Bijective fun q : ℝ × ℝ × ℝ × ℝ => (q.1, G q.1 s q.2) := by
    have hb := fun τ => bijective_of_isMove hG hB (hfix τ)
    refine ⟨fun q q' e => ?_, fun q => ?_⟩
    · obtain ⟨e₁, e₂⟩ := Prod.mk.injEq .. ▸ e
      exact Prod.ext e₁ ((hb q.1).1 (by rw [e₂, ← e₁]))
    · obtain ⟨x, hx⟩ := (hb q.1).2 q.2
      exact ⟨(q.1, x), Prod.ext rfl hx⟩
  have hinv := PlaneIsotopy.contDiff_symm_of_bijective
    (show ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℝ => (q.1, G q.1 s q.2) from contDiff_fst.prodMk hh) hbij
    (PlaneIsotopy.exists_equiv_hasFDerivAt_prodMk_fst (h := fun τ => G τ s) hh hder)
  set e := Equiv.ofBijective _ hbij
  refine ⟨hh, hG.eq_id 0 le_rfl s, ⟨fun τ y => (e.symm (τ, y)).2, contDiff_snd.comp hinv,
    fun τ x => ⟨?_, ?_⟩⟩, B, hB, hBO, hfix⟩
  · change (e.symm (e (τ, x))).2 = x
    rw [e.symm_apply_apply]
  · have h := e.apply_symm_apply (τ, x)
    have h1 : (e.symm (τ, x)).1 = τ := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [e, Equiv.ofBijective_apply] at h2
    rwa [h1] at h2

/-- A smooth bump equal to one on `[0, 1]` and to zero outside `(-δ, 1 + δ)`. -/
def edgeBump (δ t : ℝ) : ℝ :=
  Real.smoothTransition ((t + δ) / δ) * Real.smoothTransition ((1 + δ - t) / δ)

/-- The bump decreases away from every point of `(0, 1)`. -/
theorem edgeBump_ray_le {δ : ℝ} (hδ : 0 < δ) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (d : ℝ)
    {r r' : ℝ} (hr : 0 ≤ r) (hrr : r ≤ r') :
    edgeBump δ (a + r' * d) ≤ edgeBump δ (a + r * d) := by
  rcases le_total 0 d with hd | hd
  · have one : ∀ u, 0 ≤ u → Real.smoothTransition ((a + u * d + δ) / δ) = 1 := fun u hu =>
      Real.smoothTransition.one_of_one_le
        ((one_le_div hδ).2 (by nlinarith [ha.1, mul_nonneg hu hd]))
    rw [edgeBump, edgeBump, one r hr, one r' (hr.trans hrr), one_mul, one_mul]
    exact Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by nlinarith) hδ.le)
  · have one : ∀ u, 0 ≤ u → Real.smoothTransition ((1 + δ - (a + u * d)) / δ) = 1 := fun u hu =>
      Real.smoothTransition.one_of_one_le
        ((one_le_div hδ).2 (by nlinarith [ha.2, mul_nonpos_of_nonneg_of_nonpos hu hd]))
    rw [edgeBump, edgeBump, one r hr, one r' (hr.trans hrr), mul_one, mul_one]
    exact Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by nlinarith) hδ.le)

/-- The product of the bumps of the three coordinates. -/
def boxBump (δ : ℝ) (x : ℝ × ℝ × ℝ) : ℝ :=
  edgeBump δ x.1 * edgeBump δ x.2.1 * edgeBump δ x.2.2

/-- The bump is smooth. -/
theorem contDiff_boxBump (δ : ℝ) : ContDiff ℝ ∞ (boxBump δ) := by
  have h : ContDiff ℝ ∞ (edgeBump δ) :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const δ)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const δ))
  exact ((h.comp contDiff_fst).mul (h.comp contDiff_snd.fst)).mul (h.comp contDiff_snd.snd)

/-- The bump takes values in `[0, 1]`. -/
theorem boxBump_mem_Icc (δ : ℝ) (x : ℝ × ℝ × ℝ) : boxBump δ x ∈ Icc (0 : ℝ) 1 := by
  have h : ∀ t, edgeBump δ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  exact ⟨mul_nonneg (mul_nonneg (h _).1 (h _).1) (h _).1,
    mul_le_one₀ (mul_le_one₀ (h _).2 (h _).1 (h _).2) (h _).1 (h _).2⟩

/-- The bump is one on the cube. -/
theorem boxBump_eq_one {δ : ℝ} (hδ : 0 < δ) {x : ℝ × ℝ × ℝ} (hx : x ∈ Icc (0 : ℝ × ℝ × ℝ) 1) :
    boxBump δ x = 1 := by
  have h : ∀ t ∈ Icc (0 : ℝ) 1, edgeBump δ t = 1 := fun t ht => by
    rw [edgeBump, Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 (by linarith [ht.1])),
      Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 (by linarith [ht.2])), mul_one]
  rw [boxBump, h _ ⟨hx.1.1, hx.2.1⟩, h _ ⟨hx.1.2.1, hx.2.2.1⟩, h _ ⟨hx.1.2.2, hx.2.2.2⟩]
  norm_num

/-- The bump vanishes outside the enlarged box. -/
theorem boxBump_eq_zero {δ : ℝ} (hδ : 0 < δ) {x : ℝ × ℝ × ℝ}
    (hx : x ∉ Icc ((-δ, -δ, -δ) : ℝ × ℝ × ℝ) (1 + δ, 1 + δ, 1 + δ)) : boxBump δ x = 0 := by
  have h : ∀ t ∉ Icc (-δ) (1 + δ), edgeBump δ t = 0 := fun t ht => by
    rcases not_and_or.1 ht with h | h
    · rw [edgeBump, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith [not_le.1 h]) hδ.le), zero_mul]
    · rw [edgeBump, Real.smoothTransition.zero_of_nonpos
        (x := (1 + δ - t) / δ) (div_nonpos_of_nonpos_of_nonneg (by linarith [not_le.1 h]) hδ.le),
        mul_zero]
  simp only [Icc_prod_eq, mem_prod, not_and_or] at hx
  rcases hx with h1 | h1 | h1 <;> simp [boxBump, h _ h1]

/-- The bump decreases along every ray from a point of the open cube. -/
theorem boxBump_ray_le {δ : ℝ} (hδ : 0 < δ) {p : ℝ × ℝ × ℝ} (h1 : p.1 ∈ Ioo (0 : ℝ) 1)
    (h2 : p.2.1 ∈ Ioo (0 : ℝ) 1) (h3 : p.2.2 ∈ Ioo (0 : ℝ) 1) (v : ℝ × ℝ × ℝ)
    {r r' : ℝ} (hr : 0 ≤ r)
    (hrr : r ≤ r') : boxBump δ (p + r' • v) ≤ boxBump δ (p + r • v) := by
  have hn : ∀ t, 0 ≤ edgeBump δ t := fun t =>
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  simp only [boxBump, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  exact mul_le_mul (mul_le_mul (edgeBump_ray_le hδ h1 _ hr hrr) (edgeBump_ray_le hδ h2 _ hr hrr)
    (hn _) (hn _)) (edgeBump_ray_le hδ h3 _ hr hrr) (hn _) (mul_nonneg (hn _) (hn _))

/-- Along the ray from a point of the open cube the bump does not increase. -/
theorem fderiv_boxBump_ray_nonpos {δ : ℝ} (hδ : 0 < δ) {p : ℝ × ℝ × ℝ}
    (h1 : p.1 ∈ Ioo (0 : ℝ) 1) (h2 : p.2.1 ∈ Ioo (0 : ℝ) 1) (h3 : p.2.2 ∈ Ioo (0 : ℝ) 1)
    (x : ℝ × ℝ × ℝ) : fderiv ℝ (boxBump δ) x (x - p) ≤ 0 := by
  set D := fderiv ℝ (boxBump δ) x
  have hg : HasDerivAt (fun r : ℝ => boxBump δ (p + r • (x - p))) (D (x - p)) 1 := by
    have hl : HasDerivAt (fun r : ℝ => p + r • (x - p)) (x - p) 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).smul_const (x - p)).const_add p
    have hf : HasFDerivAt (boxBump δ) D (p + (1 : ℝ) • (x - p)) := by
      rw [one_smul, add_sub_cancel]
      exact ((contDiff_boxBump δ).differentiable (by simp) x).hasFDerivAt
    exact hf.comp_hasDerivAt (1 : ℝ) hl
  have hanti : AntitoneOn (fun r : ℝ => boxBump δ (p + r • (x - p))) (Ioi 0) :=
    fun r hr r' _ hrr => boxBump_ray_le hδ h1 h2 h3 _ (le_of_lt hr) hrr
  have := hanti.derivWithin_nonpos (x := 1)
  rwa [derivWithin_of_isOpen isOpen_Ioi (show (1 : ℝ) ∈ Ioi 0 by simp), hg.deriv] at this

/-- **Contracting the cube.** A family with compact support in a neighbourhood of the closed unit
cube carries the cube, at the time `1`, into a given ball about a point of the open cube. -/
theorem exists_squeeze {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O) (hcube : Icc (0 : ℝ × ℝ × ℝ) 1 ⊆ O)
    {p : ℝ × ℝ × ℝ}
    (h1 : p.1 ∈ Ioo (0 : ℝ) 1) (h2 : p.2.1 ∈ Ioo (0 : ℝ) 1) (h3 : p.2.2 ∈ Ioo (0 : ℝ) 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, Manifold.IsSupportedFamily O Θ ∧
      ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, Θ 1 x ∈ Metric.ball p ε := by
  obtain ⟨δ, hδ, hδO⟩ := isCompact_Icc.exists_cthickening_subset_open hO hcube
  set μ : ℝ := 1 - min (ε / 2) (1 / 2) with hμdef
  have hμ : 0 < μ ∧ μ < 1 :=
    ⟨by linarith [min_le_right (ε / 2) (1 / 2)],
      by linarith [lt_min (half_pos hε) (one_half_pos : (0 : ℝ) < 1 / 2)]⟩
  let c : ℝ → ℝ × ℝ × ℝ → ℝ := fun τ x => μ * Real.smoothTransition τ * boxBump δ x
  let G : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun τ _ x => p + (1 - c τ x) • (x - p)
  have hc : ∀ τ x, c τ x < 1 := fun τ x => by
    have hb := boxBump_mem_Icc δ x
    have : μ * Real.smoothTransition τ * boxBump δ x ≤ μ := by
      calc μ * Real.smoothTransition τ * boxBump δ x ≤ μ * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one τ) hμ.1.le) hb.2
              hb.1 (by simp [hμ.1.le])
        _ = μ := by ring
    exact this.trans_lt hμ.2
  have hray : ∀ τ v r r', (0 : ℝ) ≤ r → r ≤ r' → c τ (p + r' • v) ≤ c τ (p + r • v) :=
    fun τ v r r' hr hrr => mul_le_mul_of_nonneg_left (boxBump_ray_le hδ h1 h2 h3 v hr hrr)
      (mul_nonneg hμ.1.le (Real.smoothTransition.nonneg τ))
  have key : ∀ τ v r, (1 : ℝ) ≤ r → (1 - c τ (p + r • v)) • r • v = (1 - c τ (p + v)) • v →
      r • v = v := by
    intro τ v r hr e
    by_contra hne
    have hv : v ≠ 0 := fun h => hne (by simp [h])
    rw [smul_smul] at e
    have e' := smul_left_injective ℝ hv e
    have hr1 : r ≠ 1 := fun h => hne (by rw [h, one_smul])
    have := hray τ v 1 r zero_le_one hr
    rw [one_smul] at this
    nlinarith [hc τ (p + r • v), lt_of_le_of_ne hr hr1.symm]
  have hG : IsMove G := by
    refine ⟨?_, fun τ hτ s x => ?_, fun τ s x y e => ?_, fun τ s x => ?_⟩
    · refine contDiff_const.add (ContDiff.smul (contDiff_const.sub
        ((contDiff_const.mul (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
          ((contDiff_boxBump δ).comp contDiff_snd.snd))) (contDiff_snd.snd.sub contDiff_const))
    · simp [G, c, Real.smoothTransition.zero_of_nonpos hτ]
    · have e' : (1 - c τ x) • (x - p) = (1 - c τ y) • (y - p) := add_left_cancel e
      have hpx : 0 < 1 - c τ x := by linarith [hc τ x]
      have hpy : 0 < 1 - c τ y := by linarith [hc τ y]
      set r := (1 - c τ x) / (1 - c τ y) with hrdef
      have hy : y - p = r • (x - p) := by
        rw [hrdef, div_eq_inv_mul, ← smul_smul, e', inv_smul_smul₀ hpy.ne']
      rcases le_total 1 r with hr | hr
      · have := key τ (x - p) r hr (by rw [← hy, add_sub_cancel, add_sub_cancel]; exact e'.symm)
        exact sub_left_injective (hy.trans this).symm
      · have hr0 : 0 < r := div_pos hpx hpy
        have hx : x - p = r⁻¹ • (y - p) := by rw [hy, inv_smul_smul₀ hr0.ne']
        have := key τ (y - p) r⁻¹ (one_le_inv₀ hr0 |>.2 hr)
          (by rw [← hx, add_sub_cancel, add_sub_cancel]; exact e')
        exact sub_left_injective (hx.trans this)
    · set k : ℝ := μ * Real.smoothTransition τ
      have hd : HasFDerivAt (fun y : ℝ × ℝ × ℝ => p + (1 - k * boxBump δ y) • (y - p))
          ((1 - k * boxBump δ x) • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) +
            (-(k • fderiv ℝ (boxBump δ) x)).smulRight (x - p)) x :=
        (((((contDiff_boxBump δ).differentiable (by simp) x).hasFDerivAt.const_mul k).const_sub
          1).smul ((hasFDerivAt_id x).sub_const p)).const_add p
      change Injective (fderiv ℝ (fun y : ℝ × ℝ × ℝ => p + (1 - k * boxBump δ y) • (y - p)) x)
      rw [hd.fderiv]
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, neg_apply, smul_eq_mul] at hv
      have hpx : 0 < 1 - k * boxBump δ x := by linarith [hc τ x]
      set D := fderiv ℝ (boxBump δ) x
      set a := k * D v / (1 - k * boxBump δ x) with hadef
      have hva : v = a • (x - p) := by
        rw [hadef, div_eq_inv_mul, ← smul_smul, eq_inv_smul_iff₀ hpx.ne', ← sub_eq_zero, ← hv]
        module
      have hD : D (x - p) ≤ 0 := fderiv_boxBump_ray_nonpos hδ h1 h2 h3 x
      have hkey : a * (1 - k * boxBump δ x - k * D (x - p)) = 0 := by
        have e1 : D v = a * D (x - p) := by rw [hva, map_smul, smul_eq_mul]
        have e2 : a * (1 - k * boxBump δ x) = k * D v := div_mul_cancel₀ _ hpx.ne'
        rw [e1] at e2
        linarith
      have hk : 0 ≤ k := mul_nonneg hμ.1.le (Real.smoothTransition.nonneg τ)
      have : a = 0 := (mul_eq_zero.1 hkey).resolve_right (by nlinarith)
      rw [hva, this, zero_smul]
  have hfix : ∀ τ, ∀ x ∉ Icc ((-δ, -δ, -δ) : ℝ × ℝ × ℝ) (1 + δ, 1 + δ, 1 + δ), G τ 0 x = x :=
    fun τ x hx => by simp [G, c, boxBump_eq_zero hδ hx]
  have hbox : Icc ((-δ, -δ, -δ) : ℝ × ℝ × ℝ) (1 + δ, 1 + δ, 1 + δ) ⊆ O := fun x hx => by
    refine hδO (Metric.mem_cthickening_of_dist_le x
      (max 0 (min 1 x.1), max 0 (min 1 x.2.1), max 0 (min 1 x.2.2)) δ _ ?_ ?_)
    · exact ⟨⟨le_max_left _ _, le_max_left _ _, le_max_left _ _⟩,
        ⟨max_le zero_le_one (min_le_left _ _), max_le zero_le_one (min_le_left _ _),
          max_le zero_le_one (min_le_left _ _)⟩⟩
    · have hcl : ∀ t : ℝ, t ∈ Icc (-δ) (1 + δ) → dist t (max 0 (min 1 t)) ≤ δ := fun t ht => by
        rw [Real.dist_eq, abs_le]
        constructor <;> rcases max_cases 0 (min 1 t) with h | h <;>
          rcases min_cases 1 t with h' | h' <;> linarith [ht.1, ht.2]
      simp only [Icc_prod_eq, mem_prod] at hx
      simp only [Prod.dist_eq, max_le_iff]
      exact ⟨hcl _ hx.1, hcl _ hx.2.1, hcl _ hx.2.2⟩
  refine ⟨_, isSupportedFamily_of_isMove hG isCompact_Icc hbox 0 hfix, fun x hx => ?_⟩
  have hxp : ‖x - p‖ ≤ 1 := by
    obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := hx
    simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, max_le_iff, abs_le]
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at a1 a2 a3 b1 b2 b3
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  rw [Metric.mem_ball, dist_eq_norm]
  simp only [G, c, boxBump_eq_one hδ hx, Real.smoothTransition.one, mul_one, add_sub_cancel_left,
    norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.2 hμ.2)]
  have : (1 - μ) ≤ ε / 2 := by linarith [min_le_left (ε / 2) (1 / 2)]
  nlinarith [norm_nonneg (x - p)]

end LatticeConjectures.Removal
