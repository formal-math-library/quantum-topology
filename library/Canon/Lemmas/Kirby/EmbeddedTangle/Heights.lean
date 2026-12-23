/-
Changes of the heights of Kirby tangles.
-/
import Canon.Lemmas.Analysis.PiecewiseIncreasing
import Canon.Lemmas.Kirby.EmbeddedTangle.DrawnLevels
import Canon.Lemmas.Kirby.EmbeddedTangle.HalfPlanes
import Canon.Lemmas.Kirby.EmbeddedTangle.Pieces
import Canon.Lemmas.Kirby.EmbeddedTangle.VerticalStrands
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Tangle.TensorIsotopy

/-!
# Kirby tangles at other heights

Changes of the heights, and more generally motions of the cube that are constant near its bottom and
its top, carry Kirby tangles to isotopic ones.

## Main definitions

* `Kirby.CubeTangle.IsSeam K b`: near the height `b` the Kirby tangle `K` does not depend on the
  height.

## Main results

* `Kirby.CubeTangle.isIsotopic_of_motion`, `Kirby.CubeTangle.isIsotopic_of_family`: motions of the
  cube.
* `Kirby.CubeTangle.isIsotopic_of_heights`: changes of the heights which are only piecewise smooth.
-/

open Function Metric Set TangleB Manifold Topology Filter
open scoped ContDiff

noncomputable section

namespace Kirby.CubeTangle

variable {X Y : Finset ℝ} {K K' : CubeTangle X Y}

theorem isCompact_undotted (K : CubeTangle X Y) : IsCompact K.undotted :=
  K.toKirbyTangle.isCompact_carrier

theorem isCompact_of_mem_disks {Δ : Set (ℝ × ℝ × ℝ)} (h : Δ ∈ K.disks) : IsCompact Δ := by
  obtain ⟨i, rfl⟩ := h
  exact (isCompact_closedBall _ _).image (K.toKirbyTangle.areSpanningDisks.1 i).continuous

theorem subset_openBox_of_mem_disks {Δ : Set (ℝ × ℝ × ℝ)} (h : Δ ∈ K.disks) : Δ ⊆ openBox 1 1 := by
  obtain ⟨i, rfl⟩ := h
  rintro _ ⟨w, hw, rfl⟩
  have h := (K.toKirbyTangle.areSpanningDisks.2.2.1 i w hw).2
  rwa [K.width_eq, K.height_eq] at h

theorem isCompact_sUnion_disks (K : CubeTangle X Y) : IsCompact (⋃₀ K.disks) :=
  (finite_range _).isCompact_sUnion fun _ h => isCompact_of_mem_disks h

/-- The points of the undotted tangle and of the disks. -/
def support (K : CubeTangle X Y) : Set (ℝ × ℝ × ℝ) :=
  K.undotted ∪ ⋃₀ K.disks

theorem isCompact_support (K : CubeTangle X Y) : IsCompact K.support :=
  K.isCompact_undotted.union K.isCompact_sUnion_disks

/-- **Motions near a Kirby tangle** that are constant near the bottom and the top of the cube carry
it to an isotopic one. -/
theorem isIsotopic_of_motion {f : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hf : ContDiff ℝ ∞ (uncurry f))
    (h0 : ∀ p, f 0 p = p) {δ : ℝ} (hδ : 0 < δ) (hfix : ∀ s p, p.2.2 ∉ Icc δ (1 - δ) → f s p = p)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (f s) K.support)
    (hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ K.support, Bijective (fderiv ℝ (f s) p))
    (hmaps : ∀ s ∈ Icc (0 : ℝ) 1, MapsTo (f s) (K.support ∩ openBox 1 1) (openBox 1 1))
    (hu : K'.undotted = f 1 '' K.undotted) (hd : K'.disks = (f 1 '' ·) '' K.disks)
    (hb : ∀ p ∈ K.undotted, ∃ r : ℝ, 0 < r ∧
      fderiv ℝ (f 1) p (0, -1, 0) = r • ((0 : ℝ), (-1 : ℝ), (0 : ℝ))) : K.IsIsotopic K' := by
  have hC := K.isCompact_support
  have hV : IsOpen {p : ℝ × ℝ × ℝ | p.2.2 ∉ Icc δ (1 - δ)} :=
    isClosed_Icc.isOpen_compl.preimage continuous_snd.snd
  have hCbox : ∀ p ∈ K.support, p ∈ openBox 1 1 ∨ p.2.2 ∉ Icc δ (1 - δ) := by
    rintro p (hp | ⟨Δ, hΔ, hp⟩)
    · rcases K.toKirbyTangle.mem_openBox_or_mem_endLines hp with h | ⟨-, -, -, h⟩
      · rw [K.width_eq, K.height_eq] at h
        exact Or.inl h
      · rw [K.height_eq] at h
        refine Or.inr fun h' => ?_
        rcases h with h | h <;> linarith [h'.1, h'.2]
    · exact Or.inl (subset_openBox_of_mem_disks hΔ hp)
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ, -, h⟩ := exists_supportedFamily_extending hC isOpen_univ
    (subset_univ _) hf.contDiffOn (fun p _ => h0 p) (isOpen_openBox 1 1) hV
    (fun s p hp => hfix s p hp.1) hinj hder fun s hs p hp =>
      (hCbox p hp).imp (fun h => hmaps s hs ⟨hp, h⟩) id
  have h1 : ∀ p ∈ K.support, Θ 1 =ᶠ[𝓝 p] f 1 := fun p hp => by
    filter_upwards [h.filter_mono (nhds_le_nhdsSet hp)] with q hq
    rw [hq 1, hτ]
  refine isIsotopic_of_image_eq hΘ ?_ ?_ fun p hp => ?_
  · rw [hu]
    exact image_congr fun p hp => (h1 p (Or.inl hp)).self_of_nhds.symm
  · rw [hd]
    exact image_congr fun Δ hΔ => image_congr fun p hp =>
      (h1 p (Or.inr ⟨Δ, hΔ, hp⟩)).self_of_nhds.symm
  · obtain ⟨r, hr, e⟩ := hb p hp
    obtain ⟨ν, v, hν, hv, s, k, hs, e'⟩ :=
      mem_halfPlanes_of_isBlackboard K.toKirbyTangle.isBlackboard hp
    refine ⟨(p, r⁻¹ • (0, -1, 0)), ⟨ν, v, hν, hv, r⁻¹ * s, r⁻¹ * k, by positivity, ?_⟩, ?_⟩
    · simp only at e' ⊢
      rw [e', smul_add, smul_smul, smul_smul]
    · rw [pushPair]
      simp only
      rw [(h1 p (Or.inl hp)).fderiv_eq, map_smul, e, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

/-- **Motions of the cube** that are constant near its bottom and its top carry a Kirby tangle to an
isotopic one. -/
theorem isIsotopic_of_family {f : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hf : ContDiff ℝ ∞ (uncurry f))
    (h0 : ∀ p, f 0 p = p) {δ : ℝ} (hδ : 0 < δ) (hfix : ∀ s p, p.2.2 ∉ Icc δ (1 - δ) → f s p = p)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (f s) (closedBox 1 1))
    (hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ closedBox 1 1, Bijective (fderiv ℝ (f s) p))
    (hmaps : ∀ s ∈ Icc (0 : ℝ) 1, MapsTo (f s) (openBox 1 1) (openBox 1 1))
    (hu : K'.undotted = f 1 '' K.undotted) (hd : K'.disks = (f 1 '' ·) '' K.disks)
    (hb : ∀ p ∈ K.undotted, ∃ r : ℝ, 0 < r ∧
      fderiv ℝ (f 1) p (0, -1, 0) = r • ((0 : ℝ), (-1 : ℝ), (0 : ℝ))) : K.IsIsotopic K' := by
  have hCB : K.support ⊆ closedBox 1 1 := by
    rintro p (hp | ⟨Δ, hΔ, hp⟩)
    · have h := K.toKirbyTangle.mem_openBox_or_mem_endLines hp
      rw [K.width_eq, K.height_eq] at h
      rcases h with h | ⟨h1, h2, h3, h4⟩
      · exact openBox_subset_closedBox 1 1 h
      · refine mem_closedBox.2 ⟨h1.le, h2.le, by rw [h3]; simp, by rw [h3]; simp, ?_⟩
        rcases h4 with h4 | h4 <;> simp [h4]
    · exact openBox_subset_closedBox 1 1 (subset_openBox_of_mem_disks hΔ hp)
  exact isIsotopic_of_motion hf h0 hδ hfix (fun s hs => (hinj s hs).mono hCB)
    (fun s hs p hp => hder s hs p (hCB hp)) (fun s hs => (hmaps s hs).mono_left inter_subset_right)
    hu hd hb

/-- Near a height at which it is vertical a Kirby tangle does not depend on the height. -/
theorem exists_forall_mem_undotted_iff (K : CubeTangle X Y) {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1)
    (hv : K.toKirbyTangle.toTangleB.IsVerticalAt ζ) :
    ∃ δ > 0, ∀ z ∈ Icc (0 : ℝ) 1, |z - ζ| < δ →
      ∀ x y, (x, y, z) ∈ K.undotted ↔ (x, y, ζ) ∈ K.undotted := by
  obtain ⟨δ, hδ, h1, h2, -⟩ :=
    exists_forall_isVerticalAt hv (K.toKirbyTangle.isBlackboard.isFlatAt ζ)
  have hz₀ : max 0 (ζ - δ / 2) ∈ Icc 0 ζ := ⟨le_max_left _ _, max_le hζ.1 (by linarith)⟩
  have hz₁ : min 1 (ζ + δ / 2) ∈ Icc ζ 1 := ⟨le_min hζ.2 (by linarith), min_le_left _ _⟩
  have hz : max 0 (ζ - δ / 2) < min 1 (ζ + δ / 2) :=
    lt_min (max_lt one_pos (by linarith [hζ.2])) (max_lt (by linarith [hζ.1]) (by linarith))
  have hd : ∀ z ∈ Icc (max 0 (ζ - δ / 2)) (min 1 (ζ + δ / 2)), |z - ζ| < δ := fun z h => by
    rw [abs_sub_lt_iff]
    constructor <;> linarith [(le_max_right 0 (ζ - δ / 2)).trans h.1, h.2.trans (min_le_right 1 _)]
  set z₀ := max 0 (ζ - δ / 2)
  set z₁ := min 1 (ζ + δ / 2)
  obtain ⟨hv₀, hf₀⟩ := h1 z₀ (hd z₀ (left_mem_Icc.2 hz.le))
  obtain ⟨hv₁, hf₁⟩ := h1 z₁ (hd z₁ (right_mem_Icc.2 hz.le))
  obtain ⟨a, c, S, hS⟩ := FramedTangleB.exists_isSlabOf hz₀.1 hz (by rw [K.height_eq]; exact hz₁.2)
    hv₀ hv₁ hf₀ hf₁
  have hrow : ∀ j ∈ S.jets, j.1.2.1 = 0 ∧ j.2.1 = 0 ∧ j.2.2.1 = 0 := fun j hj =>
    hS.forall_mem_orientedCarrier (fun q hq hz => h2 q hq (hd _ hz)) j
      (S.jets_subset_orientedCarrier hj)
  obtain rfl := eq_zero_of_forall_jets hrow
  obtain ⟨L, -, -, hL⟩ := exists_orientedCarrier_eq_strandRays hrow
  have key : ∀ z ∈ Icc z₀ z₁, ∀ x y, (x, y, z) ∈ K.undotted ↔ (∃ p ∈ L, x = p.1) ∧ y = 0 := by
    intro z hz x y
    have h3 : (x, y, z) ∈ K.undotted ↔ (x, y, z - z₀) ∈ Prod.fst '' strandRays L S.height := by
      rw [← hL, undotted, ← image_fst_orientedCarrier]
      simp [hS.2.2.1, hz.1, hz.2]
    rw [h3, mem_image_fst_strandRays, hS.2.1]
    simp [hz.1, hz.2]
  refine ⟨δ / 2, by positivity, fun z hz hzζ x y => ?_⟩
  obtain ⟨h3, h4⟩ := abs_sub_lt_iff.1 hzζ
  rw [key z ⟨max_le hz.1 (by linarith), le_min hz.2 (by linarith)⟩ x y, key ζ ⟨hz₀.2, hz₁.1⟩ x y]

/-- The height `b` is a **seam** of the Kirby tangle `K`: near it the points of the undotted tangle
do not depend on the height, and no disk meets this level. -/
def IsSeam (K : CubeTangle X Y) (b : ℝ) : Prop :=
  (∃ δ > 0, ∀ z ∈ Icc (0 : ℝ) 1, |z - b| < δ →
    ∀ x y, (x, y, z) ∈ K.undotted ↔ (x, y, b) ∈ K.undotted) ∧
      ∀ Δ ∈ K.disks, ∀ p ∈ Δ, p.2.2 ≠ b

theorem isSeam_zero (K : CubeTangle X Y) : K.IsSeam 0 :=
  ⟨K.exists_forall_mem_undotted_iff ⟨le_rfl, zero_le_one⟩
    (K.hasVerticalEnds.isVerticalAt (Or.inl rfl)), fun _ hΔ _ hp =>
      (subset_openBox_of_mem_disks hΔ hp).2.2.2.2.1.ne'⟩

theorem isSeam_one (K : CubeTangle X Y) : K.IsSeam 1 :=
  ⟨K.exists_forall_mem_undotted_iff ⟨zero_le_one, le_rfl⟩
    (K.hasVerticalEnds.isVerticalAt (Or.inr K.height_eq.symm)), fun _ hΔ _ hp =>
      (subset_openBox_of_mem_disks hΔ hp).2.2.2.2.2.ne⟩

/-- All levels close to a seam are seams. -/
theorem IsSeam.exists_forall {b : ℝ} (h : K.IsSeam b) :
    ∃ δ > 0, (∀ z ∈ Icc (0 : ℝ) 1, |z - b| < δ → K.IsSeam z ∧
      ∀ x y, (x, y, z) ∈ K.undotted ↔ (x, y, b) ∈ K.undotted) ∧
        ∀ Δ ∈ K.disks, ∀ p ∈ Δ, δ ≤ |p.2.2 - b| := by
  obtain ⟨⟨δ, hδ, h₁⟩, h₂⟩ := h
  obtain ⟨δ', hδ', h₃⟩ := exists_pos_forall_le_abs_sub (f := fun p : ℝ × ℝ × ℝ => p.2.2)
    ((finite_range _).isCompact_sUnion fun Δ (h : Δ ∈ K.disks) => isCompact_of_mem_disks h)
    continuous_snd.snd.continuousOn (ζ := b) fun p hp => by
      obtain ⟨Δ, hΔ, hp⟩ := hp
      exact h₂ Δ hΔ p hp
  refine ⟨min δ δ', lt_min hδ hδ', fun z hz hzb => ?_, fun Δ hΔ p hp =>
    (min_le_right _ _).trans (h₃ p ⟨Δ, hΔ, hp⟩)⟩
  obtain ⟨h4, h5⟩ := lt_min_iff.1 hzb
  refine ⟨⟨⟨δ - |z - b|, sub_pos.2 h4, fun z' hz' h6 x y => ?_⟩, fun Δ hΔ p hp e => ?_⟩, h₁ z hz h4⟩
  · rw [h₁ z hz h4, h₁ z' hz' (by linarith [abs_sub_le z' z b])]
  · exact absurd (h₃ p ⟨Δ, hΔ, hp⟩) (not_le.2 (by simpa only [e] using h5))

/-- A Kirby tangle whose points are those of `K` at other heights. -/
theorem undotted_eq_image_of_forall {φ : ℝ → ℝ} (hφ : StrictMono φ) (hs : Surjective φ)
    (h0 : φ 0 = 0) (h1 : φ 1 = 1) (h : ∀ z ∈ Icc (0 : ℝ) 1, ∀ x y,
      (x, y, φ z) ∈ K'.undotted ↔ (x, y, z) ∈ K.undotted) :
    K'.undotted = (fun p => (p.1, p.2.1, φ p.2.2)) '' K.undotted := by
  refine Subset.antisymm ?_ ?_
  · rintro ⟨x, y, w⟩ hp
    obtain ⟨z, rfl⟩ := hs w
    have hz := mem_Icc_of_mem_undotted hp
    refine ⟨(x, y, z), (h z ⟨hφ.le_iff_le.1 ?_, hφ.le_iff_le.1 ?_⟩ x y).1 hp, rfl⟩
    exacts [h0.trans_le hz.1, hz.2.trans_eq h1.symm]
  · rintro _ ⟨⟨x, y, z⟩, hp, rfl⟩
    exact (h z (mem_Icc_of_mem_undotted hp) x y).2 hp

/-- **Smooth changes of the heights** that are constant near the bottom and the top carry a Kirby
tangle to an isotopic one. -/
theorem isIsotopic_of_isIncrDiffeo {ψ : ℝ → ℝ} (hψ : IsIncrDiffeo ψ) {δ : ℝ} (hδ : 0 < δ)
    (hψ' : ∀ z ∉ Icc δ (1 - δ), ψ z = z)
    (hu : K'.undotted = (fun p => (p.1, p.2.1, ψ p.2.2)) '' K.undotted)
    (hd : K'.disks = ((fun p => (p.1, p.2.1, ψ p.2.2)) '' ·) '' K.disks) : K.IsIsotopic K' := by
  let f : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun s p => (p.1, p.2.1, p.2.2 + s * (ψ p.2.2 - p.2.2))
  have hf : ContDiff ℝ ∞ (uncurry f) := contDiff_snd.fst.prodMk (contDiff_snd.snd.fst.prodMk
    (contDiff_snd.snd.snd.add (contDiff_fst.mul
      ((hψ.contDiff.comp contDiff_snd.snd.snd).sub contDiff_snd.snd.snd))))
  have hf1 : f 1 = fun p => (p.1, p.2.1, ψ p.2.2) := by
    ext1 p
    simp [f]
  have hg := fun s (hs : s ∈ Icc (0 : ℝ) 1) => hψ.lerp_id hs.1 hs.2
  have hψ0 : ψ 0 = 0 := hψ' 0 fun h => hδ.not_ge h.1
  have hψ1 : ψ 1 = 1 := hψ' 1 fun h => by linarith [h.2]
  have hfd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p v, fderiv ℝ (f s) p v =
      (v.1, v.2.1, deriv (fun z => z + s * (ψ z - z)) p.2.2 * v.2.2) := fun s hs p v => by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2) (.snd ℝ ℝ (ℝ × ℝ)) p := hasFDerivAt_snd
    exact DFunLike.congr_fun (hasFDerivAt_fst.prodMk (h1.fst.prodMk
      (((hg s hs).hasDerivAt p.2.2).comp_hasFDerivAt p h1.snd))).fderiv v
  refine isIsotopic_of_family hf (fun p => by simp [f]) hδ (fun s p hp => by simp [f, hψ' _ hp])
    (fun s hs p _ q _ e => ?_) (fun s hs p _ => ?_) (fun s hs p hp => ?_) (hf1 ▸ hu) (hf1 ▸ hd)
    fun p hp => ⟨1, one_pos, by rw [hfd 1 (right_mem_Icc.2 zero_le_one)]; simp⟩
  · simp only [f, Prod.mk.injEq] at e
    exact Prod.ext e.1 (Prod.ext e.2.1 ((hg s hs).strictMono.injective e.2.2))
  · have hpos := (hg s hs).deriv_pos p.2.2
    refine ⟨fun v w e => ?_, fun w =>
      ⟨(w.1, w.2.1, w.2.2 / deriv (fun z => z + s * (ψ z - z)) p.2.2), ?_⟩⟩
    · rw [hfd s hs, hfd s hs] at e
      simp only [Prod.mk.injEq] at e
      exact Prod.ext e.1 (Prod.ext e.2.1 (mul_left_cancel₀ hpos.ne' e.2.2))
    · rw [hfd s hs]
      exact Prod.ext rfl (Prod.ext rfl (mul_div_cancel₀ _ hpos.ne'))
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
    have h7 := (hg s hs).strictMono h5
    have h8 := (hg s hs).strictMono h6
    simp only [hψ0, hψ1, sub_self, mul_zero, add_zero] at h7 h8
    exact ⟨h1, h2, h3, h4, h7, h8⟩

/-- **Changes of the heights.**  An increasing bijection of the heights which is smooth except at
some seams of the Kirby tangle `K` carries `K` to an isotopic one. -/
theorem isIsotopic_of_heights {φ : ℝ → ℝ} {B : Finset ℝ} (hB : IsPiecewiseDiffeo B φ)
    (h0 : φ 0 = 0) (h1 : φ 1 = 1) (hBK : ∀ b ∈ B, b ∈ Ioo (0 : ℝ) 1 ∧ K.IsSeam b)
    (hu : K'.undotted = (fun p => (p.1, p.2.1, φ p.2.2)) '' K.undotted)
    (hd : K'.disks = ((fun p => (p.1, p.2.1, φ p.2.2)) '' ·) '' K.disks) : K.IsIsotopic K' := by
  have hφ := hB.strictMono
  let B' : Finset ℝ := insert 0 (insert 1 B)
  have hBB' : ∀ {b}, b ∈ B → b ∈ B' := fun hb =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hb)
  have hB'0 : 0 ∈ B' := Finset.mem_insert_self 0 _
  have hB'1 : 1 ∈ B' := Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _)
  have hC := K.isCompact_sUnion_disks
  have hIoo : ∀ Δ ∈ K.disks, ∀ p ∈ Δ, p.2.2 ∈ Ioo (0 : ℝ) 1 := fun Δ hΔ p hp =>
    (subset_openBox_of_mem_disks hΔ hp).2.2.2.2
  -- the heights at which the function is changed
  have hseam : ∀ b ∈ B', K.IsSeam b := fun b hb => by
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact K.isSeam_zero
    rcases Finset.mem_insert.1 hb with rfl | hb
    exacts [K.isSeam_one, (hBK b hb).2]
  obtain ⟨ε, hεB, hε⟩ : ∃ ε : ℝ, (∀ b ∈ B', (∀ z ∈ Icc (0 : ℝ) 1, |z - b| ≤ ε →
      ∀ x y, (x, y, z) ∈ K.undotted ↔ (x, y, b) ∈ K.undotted) ∧
        (∀ p ∈ ⋃₀ K.disks, ε ≤ |p.2.2 - b|) ∧ ∀ b' ∈ B', b' ≠ b → 2 * ε ≤ |b' - b|) ∧
          ε ∈ Ioi (0 : ℝ) := by
    have hsm : ∀ {y : ℝ}, 0 < y → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < y := fun hy =>
      (eventually_lt_nhds hy).filter_mono nhdsWithin_le_nhds
    refine Eventually.exists (f := 𝓝[>] (0 : ℝ)) (Eventually.and
      ((eventually_all_finset B').2 fun b hb => ?_) self_mem_nhdsWithin)
    obtain ⟨⟨δ, hδ, h2⟩, h3⟩ := hseam b hb
    obtain ⟨δ', hδ', h4⟩ := exists_pos_forall_le_abs_sub hC (f := fun p => p.2.2)
      continuous_snd.snd.continuousOn (ζ := b) fun p hp => by
        obtain ⟨Δ, hΔ, hp⟩ := hp
        exact h3 Δ hΔ p hp
    refine ((hsm hδ).mono fun ε hε z hz h => h2 z hz (h.trans_lt hε)).and
      (((hsm hδ').mono fun ε hε p hp => hε.le.trans (h4 p hp)).and
        ((eventually_all_finset B').2 fun b' hb' => ?_))
    by_cases h : b' = b
    · exact Eventually.of_forall fun _ h' => absurd h h'
    · exact (hsm (half_pos (abs_pos.2 (sub_ne_zero.2 h)))).mono fun ε hε _ => by linarith
  have hε : 0 < ε := hε
  -- the smooth function
  obtain ⟨ψ₀, hψ₀, he₀⟩ := hB.exists_isIncrDiffeo hε
  have hsep : ∀ b ∈ B', ∀ z, |z - b| = ε → ∀ b' ∈ B', ε ≤ |z - b'| := fun b hb z hz b' hb' => by
    by_cases h : b' = b
    · rw [h, hz]
    · have h2 := (hεB b hb).2.2 b' hb' h
      have h3 := abs_sub_le b' z b
      rw [abs_sub_comm b' z] at h3
      linarith
  have he : ∀ z, (∀ b ∈ B', ε ≤ |z - b|) → ψ₀ z = φ z := fun z hz =>
    he₀ z fun b hb => hz b (hBB' hb)
  have hε2 : 2 * ε ≤ 1 := by simpa using (hεB 0 hB'0).2.2 1 hB'1 one_ne_zero
  have hφε : ψ₀ ε = φ ε := he ε (hsep 0 hB'0 ε (by simp [abs_of_pos hε]))
  have hφε' : ψ₀ (1 - ε) = φ (1 - ε) := he _ (hsep 1 hB'1 _ (by simp [abs_of_pos hε]))
  have hpos : 0 < φ ε := h0 ▸ hφ hε
  have hpos' : φ (1 - ε) < 1 := h1 ▸ hφ (by linarith)
  obtain ⟨p, hp, hp'⟩ := exists_between (lt_min hε hpos)
  obtain ⟨hpε, hpφ⟩ := lt_min_iff.1 hp'
  obtain ⟨q, hq', hq⟩ := exists_between (max_lt (by linarith : 1 - ε < 1) hpos')
  obtain ⟨hqε, hqφ⟩ := max_lt_iff.1 hq'
  obtain ⟨ψ₁, hψ₁, hl₁, hr₁⟩ := isIncrDiffeo_id.exists_glue hψ₀ hpε (hφε.symm ▸ hpφ)
  obtain ⟨ψ, hψ, hl, hr⟩ := hψ₁.exists_glue isIncrDiffeo_id hqε (by
    rw [hr₁ _ (by linarith), hφε']
    exact hqφ)
  have hψl : ∀ z ≤ p, ψ z = z := fun z hz => (hl z (by linarith)).trans (hl₁ z hz)
  have hψm : ∀ z ∈ Icc ε (1 - ε), ψ z = ψ₀ z := fun z hz => (hl z hz.2).trans (hr₁ z hz.1)
  have hψ0 : ψ 0 = 0 := hψl 0 hp.le
  have hψ1 : ψ 1 = 1 := hr 1 hq.le
  -- it moves the tangle in the same way
  have key : ∀ z ∈ Icc (0 : ℝ) 1, ∀ z' ∈ Icc (0 : ℝ) 1, ψ z = φ z' →
      ∀ x y, (x, y, z) ∈ K.undotted ↔ (x, y, z') ∈ K.undotted := by
    intro z hz z' hz' e
    have hband : ∀ b ∈ B', |z - b| ≤ ε → |z' - b| ≤ ε →
        ∀ x y, (x, y, z) ∈ K.undotted ↔ (x, y, z') ∈ K.undotted := fun b hb h2 h3 x y =>
      ((hεB b hb).1 z hz h2 x y).trans ((hεB b hb).1 z' hz' h3 x y).symm
    by_cases hz0 : z < ε
    · have h2 : φ z' ≤ φ ε := by
        rw [← e, ← hφε, ← hψm ε ⟨le_rfl, by linarith⟩]
        exact hψ.strictMono.monotone hz0.le
      refine hband 0 hB'0 ?_ ?_ <;> rw [sub_zero, abs_of_nonneg]
      exacts [hz0.le, hz.1, hφ.le_iff_le.1 h2, hz'.1]
    by_cases hz1 : 1 - ε < z
    · have h2 : φ (1 - ε) ≤ φ z' := by
        rw [← e, ← hφε', ← hψm (1 - ε) ⟨by linarith, le_rfl⟩]
        exact hψ.strictMono.monotone hz1.le
      have h3 := hφ.le_iff_le.1 h2
      refine hband 1 hB'1 ?_ ?_ <;> rw [abs_sub_comm, abs_of_nonneg] <;> linarith [hz.2, hz'.2]
    have hzε : z ∈ Icc ε (1 - ε) := ⟨not_lt.1 hz0, not_lt.1 hz1⟩
    by_cases h2 : ∃ b ∈ B, |z - b| < ε
    · obtain ⟨b, hb, h2⟩ := h2
      have h3 : 2 * ε ≤ b := by
        simpa [abs_of_pos (hBK b hb).1.1] using (hεB b (hBB' hb)).2.2 0 hB'0 (hBK b hb).1.1.ne
      have h4 : 2 * ε ≤ 1 - b := by
        simpa [abs_of_pos (sub_pos.2 (hBK b hb).1.2)] using
          (hεB b (hBB' hb)).2.2 1 hB'1 (hBK b hb).1.2.ne'
      have h5 : φ (b - ε) ≤ φ z' := by
        rw [← e, ← he (b - ε) (hsep b (hBB' hb) _ (by simp [abs_of_pos hε])),
          ← hψm (b - ε) ⟨by linarith, by linarith⟩]
        exact hψ.strictMono.monotone (by linarith [(abs_sub_lt_iff.1 h2).2])
      have h6 : φ z' ≤ φ (b + ε) := by
        rw [← e, ← he (b + ε) (hsep b (hBB' hb) _ (by simp [abs_of_pos hε])),
          ← hψm (b + ε) ⟨by linarith, by linarith⟩]
        exact hψ.strictMono.monotone (by linarith [(abs_sub_lt_iff.1 h2).1])
      exact hband b (hBB' hb) h2.le (abs_sub_le_iff.2
        ⟨by linarith [hφ.le_iff_le.1 h6], by linarith [hφ.le_iff_le.1 h5]⟩)
    · push Not at h2
      rw [hψm z hzε, he₀ z h2] at e
      rw [hφ.injective e]
      exact fun _ _ => Iff.rfl
  have hI : ∀ {f : ℝ → ℝ}, StrictMono f → f 0 = 0 → f 1 = 1 → ∀ {z},
      z ∈ Icc (0 : ℝ) 1 ↔ f z ∈ Icc (0 : ℝ) 1 := fun hf h2 h3 z => by
    rw [mem_Icc, mem_Icc, ← hf.le_iff_le, ← hf.le_iff_le (a := z), h2, h3]
  refine isIsotopic_of_isIncrDiffeo hψ (δ := min p (1 - q)) (lt_min hp (sub_pos.2 hq))
    (fun z hz => ?_) ?_ ?_
  · by_cases h2 : z ≤ p
    · exact hψl z h2
    · refine hr z (not_lt.1 fun h3 => hz ⟨(min_le_left _ _).trans (not_le.1 h2).le, ?_⟩)
      linarith [min_le_right p (1 - q)]
  · rw [hu]
    refine Subset.antisymm ?_ ?_ <;> rintro _ ⟨⟨x, y, z⟩, hp, rfl⟩
    · have hz := mem_Icc_of_mem_undotted hp
      obtain ⟨z', h2⟩ := hψ.surjective (φ z)
      have hz' : z' ∈ Icc (0 : ℝ) 1 := by
        rw [hI hψ.strictMono hψ0 hψ1, h2, ← hI hφ h0 h1]
        exact hz
      exact ⟨(x, y, z'), (key z' hz' z hz h2 x y).2 hp, by simp [h2]⟩
    · have hz := mem_Icc_of_mem_undotted hp
      obtain ⟨z', h2⟩ := hB.surjective (ψ z)
      have hz' : z' ∈ Icc (0 : ℝ) 1 := by
        rw [hI hφ h0 h1, h2, ← hI hψ.strictMono hψ0 hψ1]
        exact hz
      exact ⟨(x, y, z'), (key z hz z' hz' h2.symm x y).1 hp, by simp [h2]⟩
  · rw [hd]
    refine image_congr fun Δ hΔ => image_congr fun p hp => ?_
    have h2 : ∀ b ∈ B', ε ≤ |p.2.2 - b| := fun b hb => (hεB b hb).2.1 p ⟨Δ, hΔ, hp⟩
    obtain ⟨h3, h4⟩ := hIoo Δ hΔ p hp
    have h5 : ε ≤ p.2.2 := by simpa [abs_of_pos h3] using h2 0 hB'0
    have h6 : ε ≤ 1 - p.2.2 := by
      rw [← abs_of_pos (sub_pos.2 h4), abs_sub_comm]
      exact h2 1 hB'1
    rw [hψm _ ⟨h5, by linarith⟩, he _ h2]

end Kirby.CubeTangle

end
