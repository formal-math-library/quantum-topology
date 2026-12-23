/-
A ring round the strips of a flat link in a tube.
-/
import Canon.Lemmas.FurtherNotions.FlatCrossing.OpenPart
import Canon.Lemmas.FurtherNotions.FlatCrossing.Proofs.StripReduction
import Canon.Lemmas.FurtherNotions.FlatCrossing.Windows

/-!
# A ring round the strips of a tube

A vertical band round all the strips of a flat link in one tube multiplies the class of the link by
the eigenvalue of a loop round so many strands, up to flat links with two strips less in this tube.

## Main definitions and results

* `FurtherNotions.FlatCrossing.IsStripRing e m r ζ i s`: a ring round the strips of a tube.
* `FurtherNotions.FlatCrossing.mk_ring_sub_smul_mem`: for a loop round a row in coordinates of space.
* `FurtherNotions.FlatCrossing.exists_ring_sub_smul_mem`: for flat links.
* `FurtherNotions.FlatCrossing.map_mk_mem_span_isFlat`: exact numbers of strips.
-/

noncomputable section

open Set Function Module Skein Metric
open Canon.Skein (IsPositiveEmbedding modelBox)
open Canon.Skein.BoxAlgebra (IsPlanarOver offBox)
open Canon.Skein.Encircling
open Canon.Skein.LineKink (Space framed)
open FurtherNotions.PointAction (IsFramedBands isFramedBands_ring)
open scoped Manifold ContDiff Topology

namespace FurtherNotions.FlatCrossing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A loop round a row of any number of strands multiplies the class by its eigenvalue, up to links
that are narrow at some level. -/
theorem mk_ring_sub_smul_mem {o : Canon.ManifoldOrientation I M} {R : Type*} [CommRing R] {A : Rˣ}
    {φ : Space → M} {C : Set (TangentBundle I M)} {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x)
    (hxs : ∀ i, |x i| < 1 / 16) (hφ : IsPositiveEmbedding o φ) {X L : Canon.FramedLink I M}
    (hX : HoldsInBox φ C (loopedRow x {0}) X)
    (hL : HoldsInBox φ C (planarLift (rowLines x)) L) :
    Canon.SkeinModule.mk o R A X - loopEigen A n • Canon.SkeinModule.mk o R A L ∈ Submodule.span R
      (Canon.SkeinModule.mk o R A '' {L' | ∃ k, k + 2 = n ∧ IsNarrow φ C k L'}) := by
  have hL' : HoldsInBox φ C (loopedRow x ∅) L := hL.congr (by simp [loopedRow_eq])
  obtain h | ⟨k, rfl⟩ : n ≤ 1 ∨ ∃ k, n = k + 2 := by
    obtain h | h := le_or_gt n 1
    exacts [Or.inl h, Or.inr ⟨n - 2, by omega⟩]
  · obtain ⟨ι, _, _, T, D, _, hT, hex⟩ := exists_loop_expansion o A x hx hxs
    have : IsEmpty ι := ⟨fun i => (hT i).2.2 (by
      by_contra hD
      obtain ⟨j, j', hj, -⟩ := Canon.PlanarMatching.exists_adjacent_of_ne_id (D i) hD
      omega)⟩
    obtain ⟨_, -, hex⟩ := hex φ hφ _ X L hX hL'
    rw [hex, Finset.sum_of_isEmpty]
    exact Submodule.zero_mem _
  · have h : {L' | IsNarrow φ C k L'} ⊆ {L' | ∃ j, j + 2 = k + 2 ∧ IsNarrow φ C j L'} :=
      fun L' h => ⟨k, rfl, h⟩
    refine Submodule.span_mono (image_mono h)
      (mk_loop_sub_smul_mem hx hxs hφ (Finset.notMem_empty 0) (by simp) ?_ hL')
    rwa [insert_empty_eq]

variable [I.Boundaryless] {ι : Type*} {e : ι → ℂ × ℝ → M} {B a m r : ℝ}

/-- **Coordinates with a ring round all the strips.**  Round the strips of a flat link in a tube
there are oriented coordinates of space in which the link is isotopic to a narrow row of lines, and
the ring round the row is a vertical band, of a given height, round the strips. -/
theorem exists_ringChart (o : Manifold.Orientation I M) (hE : finrank ℝ E = 3) (ha : 0 < a)
    (haB : a < B) (he : IsTubes I (annulus ×ˢ Ioo (-B) B) e) (hr : 0 < r) (hm : 0 < m - r)
    (hm1 : m + r < 1) {N : ι → ℕ} {J : FramedLink I M} (hJ : IsFlat annulus e a m r N J) (i : ι)
    {ζ : ℝ} (hζ : 0 < ζ) (hζa : 3 * ζ ≤ a) :
    ∃ (f g h : ℝ → ℝ) (x : Fin (N i) → ℝ) (L : Canon.FramedLink I M) (d : ℂ → ℂ),
      (∀ p, boxPoint f g h p ∈ annulus ×ˢ Ioo (-a) a) ∧ IsOpenMap g ∧ h 0 = 0 ∧
      IsPositiveEmbedding o.toOther (e i ∘ boxPoint f g h) ∧ StrictMono x ∧ (∀ j, |x j| < 1 / 16) ∧
      IsPlanarOver (e i ∘ boxPoint f g h) L (rowLines x) ∧ IsFramedBands I (J : Set M) L.support ∧
      (∀ j, ∀ v ∈ annulus, ∀ z ∈ Icc (-a) a,
        e j (v, z) ∈ L.image ↔ v ∈ range fun k => ((m + r * cableCentre (N j) k : ℝ) : ℂ)) ∧
      Continuous d ∧ Injective d ∧ (∀ v, d v ∈ annulus) ∧
      (∀ t ∈ Icc (m - r) (m + r), (t : ℂ) ∈ d '' ball 0 1) ∧
      IsFramedBands I (e i '' ((d '' sphere 0 1) ×ˢ Icc (-ζ) ζ))
        (framed I (e i ∘ boxPoint f g h) '' meridianAt 0) := by
  -- the coordinates along the real axis and the height
  set ε := min (m - r) (1 - (m + r)) / (4 * r)
  have hε : 0 < ε := div_pos (lt_min hm (by linarith)) (by positivity)
  have hε' : 2 * r * ε = min (m - r) (1 - (m + r)) / 2 := by
    simp only [ε]
    field_simp
    ring
  obtain ⟨f₀, hf₀, hf₀', hf₀r, hf₀e⟩ := FieldTheoryResults.RTDefect.exists_squeeze
    (show -(1 / 32) < (1 / 32 : ℝ) by norm_num) hε
  set f : ℝ → ℝ := fun y => m - r + 2 * r * f₀ y
  have hf : ContDiff ℝ ∞ f := contDiff_const.add (contDiff_const.mul hf₀)
  have hf' : ∀ t, 0 < deriv f t := fun t => by
    rw [((((hf₀.differentiable (by simp) t).hasDerivAt.const_mul (2 * r)).const_add _).deriv)]
    exact mul_pos (by positivity) (hf₀' t)
  have hfm : StrictMono f := strictMono_of_deriv_pos hf'
  have hfe : ∀ y ∈ Icc (-(1 / 32) : ℝ) (1 / 32), f y = m + 32 * r * y := fun y hy => by
    simp only [f, hf₀e y hy]
    ring
  obtain ⟨G, hG, hG', hGb, hGe⟩ := exists_bounded_embedding (show (0 : ℝ) < 3 / 2 by norm_num)
  have hg : ContDiff ℝ ∞ fun y => -(a / 2) * G y := contDiff_const.mul hG
  have hg' : ∀ t, deriv (fun y => -(a / 2) * G y) t < 0 := fun t => by
    rw [((hG.differentiable (by simp) t).hasDerivAt.const_mul _).deriv]
    exact mul_neg_of_neg_of_pos (by linarith) (hG' t)
  have hcen : ∀ k, cableCentre (N i) k / 32 ∈ Icc (-(1 / 32) : ℝ) (1 / 32) := fun k => by
    have := cableCentre_mem_Ioo k
    constructor <;> linarith [this.1, this.2]
  have hfx : ∀ k, f (cableCentre (N i) k / 32) = m + r * cableCentre (N i) k := fun k => by
    rw [hfe _ (hcen k)]
    ring
  obtain ⟨h, L, hhc, hhi, h0, hO, hφ, hplan, hQ, hL⟩ := exists_planarChart o hE haB he hr hJ i hf
    hf' (u := m - r - 2 * r * ε) (v := m + r + 2 * r * ε)
    (by rw [hε']; linarith [min_le_left (m - r) (1 - (m + r))])
    (by rw [hε']; linarith [min_le_right (m - r) (1 - (m + r))])
    (fun t => by
      have := hf₀r t
      constructor <;> simp only [f] <;> nlinarith [this.1, this.2])
    hg hg' (fun t => by
      rw [abs_mul, abs_neg, abs_of_pos (half_pos ha)]
      nlinarith [hGb t])
    hG hG' (fun t => (hGb t).trans_lt (by norm_num)) (x := fun k => cableCentre (N i) k / 32)
    (fun j => (abs_le.2 (hcen j)).trans_lt (by norm_num)) fun t =>
      ⟨fun ⟨k, hk⟩ => ⟨k, hfm.injective (hk.trans (hfx k).symm)⟩, fun ⟨k, hk⟩ => ⟨k, hk ▸ hfx k⟩⟩
  refine ⟨f, _, h, _, L,
    fun z => Complex.equivRealProdCLM.symm (f (3 / 4 * z.re), h (3 / 4 * z.im)), hO, ?_, h0, hφ,
    fun j k hjk => ?_, fun j => (abs_le.2 (hcen j)).trans_lt (by norm_num), hplan, hQ, hL, ?_, ?_,
    ?_, ?_, ?_⟩
  · exact (isOpenMap_of_hasStrictDerivAt (fun t => hg.contDiffAt.hasStrictDerivAt (by simp))
      fun t => (hg' t).ne).comp (isOpenMap_of_hasStrictDerivAt
        (fun t => hG.contDiffAt.hasStrictDerivAt (by simp)) fun t => (hG' t).ne')
  · exact div_lt_div_of_pos_right (strictMono_cableCentre _ hjk) (by norm_num)
  · fun_prop
  · intro z w hzw
    have h1 := Complex.equivRealProdCLM.symm.injective hzw
    have h2 := hfm.injective (congrArg Prod.fst h1)
    have h3 := hhi (congrArg Prod.snd h1)
    exact Complex.ext (by linarith) (by linarith)
  · exact fun z => (hO !₂[3 / 4 * z.re, 0, 3 / 4 * z.im]).1
  · intro t ht
    obtain ⟨y, hy, rfl⟩ : ∃ y ∈ Icc (-(1 / 32) : ℝ) (1 / 32), f y = t := by
      have hy : (t - m) / (32 * r) ∈ Icc (-(1 / 32) : ℝ) (1 / 32) := by
        rw [mem_Icc, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
        constructor <;> linarith [ht.1, ht.2]
      refine ⟨_, hy, ?_⟩
      rw [hfe _ hy]
      field_simp
      ring
    have hy1 := abs_le.2 hy
    refine ⟨(4 / 3 * y : ℝ), ?_, Complex.ext ?_ ?_⟩
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num)]
      linarith
    · simp only [Complex.ofReal_re, ← mul_assoc]
      norm_num
    · simp only [Complex.ofReal_im, mul_zero]
      simpa using h0
  · have hη : 0 < 2 * ζ / a := by positivity
    have hring := isFramedBands_ring (I := I) hφ.2.1 hφ.1.injective
      (fun p => (hφ.bijective_mfderiv p).injective)
      (fun p => BoundarylessManifold.isInteriorPoint) (t := 0) hη
    convert hring using 1
    have hη1 : 2 * ζ / a ≤ 3 / 4 := by
      rw [div_le_iff₀ ha]
      linarith
    have hG1 : ∀ t, |t| ≤ 3 / 4 → G t = t := fun t ht => hGe t (ht.trans (by norm_num))
    ext y
    constructor
    · rintro ⟨⟨_, w⟩, ⟨⟨z, hz, rfl⟩, hw⟩, rfl⟩
      have hw1 : |2 * w / a| ≤ 2 * ζ / a := by
        rw [abs_div, abs_mul, abs_two, abs_of_pos ha]
        exact div_le_div_of_nonneg_right (by linarith [abs_le.2 hw]) ha.le
      refine ⟨!₂[3 / 4 * z.re, -(2 * w / a), 3 / 4 * z.im], ⟨?_, by simpa using hw1⟩, ?_⟩
      · have h1 := Complex.sq_norm z
        rw [mem_sphere_zero_iff_norm.1 hz, Complex.normSq_apply] at h1
        simp
        linarith
      · have h1 := hG1 (-(2 * w / a)) (by rw [abs_neg]; exact hw1.trans hη1)
        refine congrArg (e i) (Prod.ext rfl ?_)
        simp [boxPoint, h1]
        field_simp
    · rintro ⟨q, ⟨hq, hq1⟩, rfl⟩
      rw [sub_zero] at hq1
      refine ⟨(boxPoint f _ h q), ⟨⟨⟨4 / 3 * q 0, 4 / 3 * q 2⟩, ?_, ?_⟩, ?_⟩, rfl⟩
      · rw [mem_sphere_zero_iff_norm, Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one]
        linear_combination 16 / 9 * hq
      · simp [boxPoint, ← mul_assoc]
      · have h1 := hG1 (q 1) (hq1.trans hη1)
        have h2 : |a / 2 * q 1| ≤ ζ := by
          rw [abs_mul, abs_of_pos (half_pos ha)]
          calc a / 2 * |q 1| ≤ a / 2 * (2 * ζ / a) := by gcongr
            _ = ζ := by field_simp
        rw [show (boxPoint f _ h q).2 = -(a / 2 * q 1) by simp [boxPoint, h1]]
        exact abs_le.1 (by rwa [abs_neg])

variable [Finite ι] [SecondCountableTopology M] {V : Set M}

variable (e m r) in
/-- The set `s` is the vertical band of half height `ζ` over the boundary of a disc in the tube `i`
that holds the segment from `m - r` to `m + r`. -/
def IsStripRing (ζ : ℝ) (i : ι) (s : Set M) : Prop :=
  ∃ d : ℂ → ℂ, Continuous d ∧ Injective d ∧ (∀ v, d v ∈ annulus) ∧
    (∀ t ∈ Icc (m - r) (m + r), (t : ℂ) ∈ d '' ball 0 1) ∧
    s = e i '' ((d '' sphere 0 1) ×ˢ Icc (-ζ) ζ)

variable (o : Manifold.Orientation I M) (hE : finrank ℝ E = 3) (ha : 0 < a) (haB : a < B)
  (he : IsTubes I (annulus ×ˢ Ioo (-B) B) e) (hr : 0 < r) (hm : 0 < m - r) (hm1 : m + r < 1)
  (hV : IsOpen V) (heV : ∀ i, ∀ q ∈ annulus ×ˢ Ioo (-B) B, e i q ∈ V)
  (hVQ : ∀ K ⊆ V, IsCompact K → ∃ Q ⊆ annulus, IsCompact Q ∧
    ∀ i, ∀ v ∈ annulus, ∀ z ∈ Ioo (-B) B, e i (v, z) ∈ K → v ∈ Q)
  {N : ι → ℕ} {J : FramedLink I M} (hJ : IsFlat annulus e a m r N J) (hJV : (J : Set M) ⊆ V)
  {ζ : ℝ} (hζ : 0 < ζ) (hζa : 3 * ζ ≤ a)
include hE ha haB he hr hm hm1 hV heV hVQ hJ hJV hζ hζa

/-- **A ring round the strips of a tube.**  Round the strips of a flat link in a tube there is a
ring which multiplies the class of the link by the eigenvalue of a loop round so many strands, up to
flat links with two strips less there. -/
theorem exists_ring_sub_smul_mem {R : Type*} [CommRing R] (A : Rˣ) (i : ι) :
    ∃ s : FramedLink I M, IsStripRing e m r ζ i (s : Set M) ∧ Disjoint (J : Set M) s ∧
      SkeinModule.mk o R A (J.union s) - loopEigen A (N i) • SkeinModule.mk o R A J ∈
        Submodule.span R (SkeinModule.mk o R A '' {J' | (J' : Set M) ⊆ V ∧
          ∃ N', IsFlat annulus e a m r N' J' ∧ N' i + 2 = N i ∧ ∀ j ≠ i, N' j = N j}) := by
  obtain ⟨f, g, h, x, L, d, hO, hg, h0, hφ, hx, hxs, hplan, hQ, hL, hdc, hdi, hdA, hdm, hR⟩ :=
    exists_ringChart o hE ha haB he hr hm hm1 hJ i hζ hζa
  obtain ⟨s, hs⟩ : ∃ s : FramedLink I M,
      (s : Set M) = e i '' ((d '' sphere 0 1) ×ˢ Icc (-ζ) ζ) := by
    obtain ⟨n, b, -, hb, hset, -⟩ := hR
    exact ⟨⟨Skein.bandSet b, _, _, hb, rfl⟩, hset⟩
  rw [← hs] at hR
  have hd : Disjoint (J : Set M) s := by
    rw [hs, disjoint_left]
    rintro _ hJy ⟨⟨_, z⟩, ⟨⟨w, hw, rfl⟩, hz⟩, rfl⟩
    obtain ⟨k, t, ht, hk⟩ := (hJ.mem_iff i _ (hdA w) z
      (Icc_subset_Icc (by linarith) (by linarith) hz)).1 hJy
    obtain ⟨w', hw', h2⟩ := cableStrand_mem hr hdm k ht
    obtain rfl := hdi (h2.trans hk.symm)
    exact (mem_ball_zero_iff.1 hw').ne (mem_sphere_zero_iff_norm.1 hw)
  refine ⟨s, ⟨d, hdc, hdi, hdA, hdm, hs⟩, hd, ?_⟩
  have hX := hQ.union hR hd
  rw [← FramedLink.coe_union hd] at hX
  obtain ⟨X, hXs, hXc⟩ := exists_link_of_isFramedBands hX
  set φ := e i ∘ boxPoint f g h
  have hbox : HoldsInBox φ (offBox φ L) (loopedRow x {0}) X := by
    have h := (hplan.holdsInBox hφ.1.injective).add (D := ∅)
      (P := ⋃ τ ∈ ({0} : Finset ℝ), meridianAt τ) (by simp) (fun q hq => ?_)
      (by rw [hXs, union_empty, Finset.set_biUnion_singleton])
    · rwa [union_empty, ← loopedRow_eq] at h
    · rw [Finset.set_biUnion_singleton] at hq
      exact mem_modelBox_of_mem_meridianAt (by simp) hq
  have hmem := mk_ring_sub_smul_mem (R := R) (A := A) hx hxs hφ hbox
    (hplan.holdsInBox hφ.1.injective)
  have hnar : Submodule.span R (Canon.SkeinModule.mk o.toOther R A ''
      {L' | ∃ k, k + 2 = N i ∧ IsNarrow φ (offBox φ L) k L'}) ≤
        (Submodule.span R (SkeinModule.mk o R A '' {J' | (J' : Set M) ⊆ V ∧
          ∃ N', IsFlat annulus e a m r N' J' ∧ N' i + 2 = N i ∧ ∀ j ≠ i, N' j = N j})).comap
            (OtherBridge.skeinModuleEquiv o hE R A).toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨L', ⟨k, hk, hL'⟩, rfl⟩
    obtain ⟨J', N', hJ', hJV', hflat, hi', hj'⟩ := exists_isFlat_of_isNarrow ha haB he hr hm hm1 hV
      heV hVQ hO hφ.1.injective hg h0 hx.injective (fun j => (hxs j).trans (by norm_num))
      (fun y ⟨z, hz, hzy⟩ => hJV (hzy ▸ hQ.proj_mem hz)) hL hplan hL'
    exact Submodule.subset_span ⟨J', ⟨hJV', N', hflat, by omega, hj'⟩,
      (OtherBridge.skeinModuleEquiv_mk o hE R A L' J' hJ').symm⟩
  have h1 := hnar hmem
  rwa [Submodule.mem_comap, map_sub, map_smul, LinearEquiv.coe_coe,
    OtherBridge.skeinModuleEquiv_mk o hE R A X _ hXc,
    OtherBridge.skeinModuleEquiv_mk o hE R A L J (linkClass_eq_of_isFramedBands hQ)] at h1

/-- **Exact numbers of strips.**  Let a linear map on skeins multiply the flat links by the
eigenvalue of a loop round `n i` strands when a ring is put round the strips in the tube `i`.  Then
its values on the flat links whose numbers of strips are colours are combinations of those on the
flat links with exactly `n i` strips in each tube `i`. -/
theorem map_mk_mem_span_isFlat {K : Type*} [Field K] {A : Kˣ} {F : Type*} [AddCommGroup F]
    [Module K F] (ψ : SkeinModule o K A →ₗ[K] F) {n : ι → ℕ} {S : Set ℕ} (hn : ∀ i, n i ∈ S)
    (hS : ∀ k, k + 2 ∈ S → k ∈ S) (hSA : InjOn (loopEigen A) S)
    (hψ : ∀ (N : ι → ℕ) (J s : FramedLink I M) (i : ι), IsFlat annulus e a m r N J →
      (J : Set M) ⊆ V → IsStripRing e m r ζ i (s : Set M) → Disjoint (J : Set M) s →
        ψ (SkeinModule.mk o K A (J.union s)) = loopEigen A (n i) • ψ (SkeinModule.mk o K A J))
    (hN : ∀ i, N i ∈ S) :
    ψ (SkeinModule.mk o K A J) ∈ Submodule.span K ((fun J' => ψ (SkeinModule.mk o K A J')) ''
      {J' | (J' : Set M) ⊆ V ∧ IsFlat annulus e a m r n J'}) := by
  cases nonempty_fintype ι
  induction hs : ∑ j, N j using Nat.strong_induction_on generalizing N J with
  | _ t ih =>
    by_cases h : N = n
    · exact Submodule.subset_span ⟨J, ⟨hJV, h ▸ hJ⟩, rfl⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    obtain ⟨s, hs', hd, hmem⟩ := exists_ring_sub_smul_mem o hE ha haB he hr hm hm1 hV heV hVQ hJ hJV
      hζ hζa A i
    set T := Submodule.span K ((fun J' => ψ (SkeinModule.mk o K A J')) ''
      {J' | (J' : Set M) ⊆ V ∧ IsFlat annulus e a m r n J'})
    have h1 : Submodule.span K (SkeinModule.mk o K A '' {J' | (J' : Set M) ⊆ V ∧ ∃ N',
        IsFlat annulus e a m r N' J' ∧ N' i + 2 = N i ∧ ∀ j ≠ i, N' j = N j}) ≤ T.comap ψ := by
      rw [Submodule.span_le]
      rintro _ ⟨J', ⟨hJ'V, N', hJ', hi', hj'⟩, rfl⟩
      have hle : ∀ j, N' j ≤ N j ∧ N' j ∈ S := fun j => by
        rcases eq_or_ne j i with rfl | hj
        · exact ⟨by omega, hS _ (hi' ▸ hN j)⟩
        · exact ⟨(hj' j hj).le, (hj' j hj).symm ▸ hN j⟩
      exact ih _ (hs ▸ Finset.sum_lt_sum (fun j _ => (hle j).1) ⟨i, Finset.mem_univ i, by omega⟩)
        hJ' hJ'V (fun j => (hle j).2) rfl
    have h2 := h1 hmem
    rw [Submodule.mem_comap, map_sub, map_smul, hψ N J s i hJ hJV hs' hd, ← sub_smul] at h2
    exact (T.smul_mem_iff (sub_ne_zero.2 fun h => hi (hSA (hN i) (hn i) h.symm))).1 h2

end FurtherNotions.FlatCrossing
