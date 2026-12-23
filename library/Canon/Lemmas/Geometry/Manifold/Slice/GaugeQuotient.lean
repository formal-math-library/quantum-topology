/-
Quotients of proper equivariant maps by a gauge group with local sections.
-/
import Canon.Lemmas.Geometry.Manifold.Slice.RetractionQuotient
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Quotients by a gauge group

Let a Banach Lie group `L` act on a normed space `V` and let `Ω` be a subgroup acting freely,
whose orbits are the fibres of a smooth map `hol : V → G` with smooth local sections `σ i` and
smooth gauges `g i` carrying `σ i (hol a)` to `a`. If `L` acts on a Banach manifold `N` with a
proper map `Ψ : N → V` equivariant for `Ω`, then the orbit space `M` of `Ω` in `N` is a compact
Hausdorff space covered by retractions `n ↦ (g i (Ψ n))⁻¹ • n` of finite rank, so the pieces of
constant rank are manifolds. The kernel of the differential of the projection consists of the
generating directions of `Ω`.

## Main statements

* `Manifold.IsGaugeCover`: the hypotheses on `hol`, `σ` and `g`.
* `Manifold.IsGaugeQuotient`: the hypotheses on `Ψ` and on the projection `q : N → M`.
* `Manifold.isGaugeQuotient_orbitRel`: the orbit space.
* `Manifold.IsGaugeQuotient.isRetractionCover`, `Manifold.IsGaugeQuotient.exists_rank`: the cover
  and its finite rank.
* `Manifold.IsGaugeQuotient.t2Space`, `Manifold.IsGaugeQuotient.compactSpace`: the topology.
* `Manifold.IsGaugeQuotient.mfderiv_smul_curve_eq_zero`,
  `Manifold.IsGaugeQuotient.exists_generator`, `Manifold.IsGaugeQuotient.surjective_mfderiv`:
  the differential of the projection.
-/

open Set Filter Function Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {EL : Type*} [NormedAddCommGroup EL] [NormedSpace ℝ EL] {HL : Type*} [TopologicalSpace HL]
  {L : Type*} [TopologicalSpace L] [ChartedSpace HL L] [Group L]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MulAction L V]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] {HG : Type*} [TopologicalSpace HG]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G]
  {ι : Type*}

/-- The subgroup `Ω` acts freely on `V` with the fibres of `hol` as orbits, smooth sections `σ i`
of `hol` over the open cover `U`, and smooth gauges `g i` to the sections. -/
structure IsGaugeCover (IL : ModelWithCorners ℝ EL HL) (IG : ModelWithCorners ℝ EG HG)
    (Ω : Subgroup L) (hol : V → G) (U : ι → Set G) (σ : ι → G → V) (g : ι → V → L) : Prop where
  /-- The sets are open. -/
  isOpen : ∀ i, IsOpen (U i)
  /-- The sets cover. -/
  exists_mem : ∀ k, ∃ i, k ∈ U i
  /-- The invariant is smooth. -/
  contMDiff_hol : ContMDiff 𝓘(ℝ, V) IG ∞ hol
  /-- The invariant is constant on the orbits. -/
  hol_smul : ∀ u ∈ Ω, ∀ a : V, hol (u • a) = hol a
  /-- The action is free. -/
  eq_one_of_smul : ∀ u ∈ Ω, ∀ a : V, u • a = a → u = 1
  /-- The sections are smooth. -/
  contMDiffOn_section : ∀ i, ContMDiffOn IG 𝓘(ℝ, V) ∞ (σ i) (U i)
  /-- They are sections of the invariant. -/
  hol_section : ∀ i, ∀ k ∈ U i, hol (σ i k) = k
  /-- The gauges are smooth. -/
  contMDiffOn_gauge : ∀ i, ContMDiffOn 𝓘(ℝ, V) IL ∞ (g i) (hol ⁻¹' U i)
  /-- The gauges lie in the subgroup. -/
  gauge_mem : ∀ i a, hol a ∈ U i → g i a ∈ Ω
  /-- The gauges carry the sections to the points. -/
  gauge_smul : ∀ i a, hol a ∈ U i → g i a • σ i (hol a) = a

variable {IL : ModelWithCorners ℝ EL HL} {IG : ModelWithCorners ℝ EG HG} {Ω : Subgroup L}
  {hol : V → G} {U : ι → Set G} {σ : ι → G → V} {g : ι → V → L}

namespace IsGaugeCover

variable (h : IsGaugeCover IL IG Ω hol U σ g)
include h

/-- Two elements of the subgroup with the same effect on one point are equal. -/
theorem eq_of_smul_eq {u v : L} (hu : u ∈ Ω) (hv : v ∈ Ω) {a : V} (huv : u • a = v • a) :
    u = v := by
  have h1 := h.eq_one_of_smul (v⁻¹ * u) (mul_mem (inv_mem hv) hu) a
    (by rw [mul_smul, huv, inv_smul_smul])
  exact (inv_mul_eq_one.1 h1).symm

/-- The gauge of a translate. -/
theorem gauge_translate {i : ι} {u : L} (hu : u ∈ Ω) {a : V} (ha : hol a ∈ U i) :
    g i (u • a) = u * g i a := by
  have hua : hol (u • a) = hol a := h.hol_smul u hu a
  refine h.eq_of_smul_eq (h.gauge_mem i _ (hua.symm ▸ ha)) (mul_mem hu (h.gauge_mem i a ha))
    (a := σ i (hol a)) ?_
  conv_lhs => rw [← hua]
  rw [h.gauge_smul i _ (hua.symm ▸ ha), mul_smul, h.gauge_smul i a ha]

/-- The gauge of a point of a section is trivial. -/
theorem gauge_section {i : ι} {k : G} (hk : k ∈ U i) : g i (σ i k) = 1 := by
  have hk' : hol (σ i k) ∈ U i := (h.hol_section i k hk).symm ▸ hk
  refine h.eq_one_of_smul _ (h.gauge_mem i _ hk') (σ i k) ?_
  have := h.gauge_smul i _ hk'
  rwa [h.hol_section i k hk] at this

/-- The inverse gauge brings a point to the section. -/
theorem inv_gauge_smul {i : ι} {a : V} (ha : hol a ∈ U i) : (g i a)⁻¹ • a = σ i (hol a) :=
  inv_smul_eq_iff.2 (h.gauge_smul i a ha).symm

/-- Points with the same invariant are in one orbit. -/
theorem exists_smul_eq {a b : V} (hab : hol a = hol b) : ∃ u ∈ Ω, u • a = b := by
  obtain ⟨i, hi⟩ := h.exists_mem (hol a)
  refine ⟨g i b * (g i a)⁻¹,
    mul_mem (h.gauge_mem i b (hab ▸ hi)) (inv_mem (h.gauge_mem i a hi)), ?_⟩
  rw [mul_smul, h.inv_gauge_smul hi, hab, h.gauge_smul i b (hab ▸ hi)]

end IsGaugeCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [MulAction L N]
  {M : Type*} [TopologicalSpace M]

/-- The map `Ψ` is proper, smooth and equivariant for the subgroup `Ω`, the action on `N` is
smooth, and `q` presents `M` as the space of orbits of `Ω`, with `Φ` induced by `hol ∘ Ψ`. -/
structure IsGaugeQuotient (IL : ModelWithCorners ℝ EL HL) (I : ModelWithCorners ℝ E H)
    (Ω : Subgroup L) (hol : V → G) (Ψ : N → V) (q : N → M) (Φ : M → G) : Prop where
  /-- The action is smooth. -/
  contMDiff_smul : ContMDiff (IL.prod I) I ∞ fun x : L × N => x.1 • x.2
  /-- The map is smooth. -/
  contMDiff : ContMDiff I 𝓘(ℝ, V) ∞ Ψ
  /-- The map is proper. -/
  isProperMap : IsProperMap Ψ
  /-- The map is equivariant. -/
  map_smul : ∀ u ∈ Ω, ∀ z : N, Ψ (u • z) = u • Ψ z
  /-- The projection is an open quotient map. -/
  isOpenQuotientMap : IsOpenQuotientMap q
  /-- Its fibres are the orbits. -/
  apply_eq_iff : ∀ z z', q z = q z' ↔ ∃ u ∈ Ω, u • z = z'
  /-- The induced map. -/
  map_apply : ∀ z, Φ (q z) = hol (Ψ z)

/-- The orbit space of `Ω` is a gauge quotient. -/
theorem isGaugeQuotient_orbitRel {I : ModelWithCorners ℝ E H} (h : IsGaugeCover IL IG Ω hol U σ g)
    (hN : ContMDiff (IL.prod I) I ∞ fun x : L × N => x.1 • x.2) {Ψ : N → V}
    (hΨ : ContMDiff I 𝓘(ℝ, V) ∞ Ψ) (hproper : IsProperMap Ψ)
    (heq : ∀ u ∈ Ω, ∀ z : N, Ψ (u • z) = u • Ψ z) :
    ∃ Φ : MulAction.orbitRel.Quotient Ω N → G,
      IsGaugeQuotient IL I Ω hol Ψ (Quotient.mk _) Φ := by
  have : ContinuousConstSMul Ω N :=
    ⟨fun u => hN.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hinv : ∀ z z', (MulAction.orbitRel Ω N).r z z' → hol (Ψ z) = hol (Ψ z') := by
    rintro _ z' ⟨u, rfl⟩
    show hol (Ψ ((u : L) • z')) = hol (Ψ z')
    rw [heq u u.2, h.hol_smul u u.2]
  refine ⟨Quotient.lift (hol ∘ Ψ) hinv, hN, hΨ, hproper, heq,
    MulAction.isOpenQuotientMap_quotientMk, fun z z' => ?_, fun z => rfl⟩
  rw [Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨(u : L)⁻¹, inv_mem u.2, inv_smul_eq_iff.2 hu.symm⟩
  · rintro ⟨u, hu, hz⟩
    exact ⟨⟨u⁻¹, inv_mem hu⟩, inv_smul_eq_iff.2 hz.symm⟩

namespace IsGaugeQuotient

variable {I : ModelWithCorners ℝ E H} {Ψ : N → V} {q : N → M} {Φ : M → G}
  (hQ : IsGaugeQuotient IL I Ω hol Ψ q Φ) (h : IsGaugeCover IL IG Ω hol U σ g)
include hQ h

omit h [TopologicalSpace G] in
/-- Translation by the subgroup preserves the fibres. -/
theorem apply_smul {u : L} (hu : u ∈ Ω) (z : N) : q (u • z) = q z :=
  ((hQ.apply_eq_iff z (u • z)).2 ⟨u, hu, rfl⟩).symm

/-- The induced map is continuous. -/
theorem continuous_map : Continuous Φ :=
  hQ.isOpenQuotientMap.continuous_comp_iff.1
    ((h.contMDiff_hol.continuous.comp hQ.contMDiff.continuous).congr fun z => (hQ.map_apply z).symm)

/-- The representative over a section lies on it. -/
theorem map_retraction {i : ι} {z : N} (hz : hol (Ψ z) ∈ U i) :
    Ψ ((g i (Ψ z))⁻¹ • z) = σ i (hol (Ψ z)) := by
  rw [hQ.map_smul _ (inv_mem (h.gauge_mem i _ hz)), h.inv_gauge_smul hz]

/-- The fixed points of a retraction are the points over the section. -/
theorem retraction_eq_self_iff {i : ι} {z : N} (hz : hol (Ψ z) ∈ U i) :
    (g i (Ψ z))⁻¹ • z = z ↔ Ψ z = σ i (hol (Ψ z)) := by
  constructor
  · intro hfix
    have h1 := hQ.map_retraction h hz
    rwa [hfix] at h1
  · intro hz'
    rw [hz', h.gauge_section hz, inv_one, one_smul]

variable [LieGroup IL ∞ L]

omit [LieGroup IL ∞ L] in
/-- The gauge to a section is smooth along `N`. -/
theorem contMDiffOn_gauge (i : ι) :
    ContMDiffOn I IL ∞ (fun z => g i (Ψ z)) (q ⁻¹' (Φ ⁻¹' U i)) :=
  (h.contMDiffOn_gauge i).comp hQ.contMDiff.contMDiffOn fun z hz => by
    rwa [mem_preimage, mem_preimage, hQ.map_apply] at hz

/-- **The retraction cover.** -/
theorem isRetractionCover :
    IsRetractionCover I q (fun i => Φ ⁻¹' U i) fun i z => (g i (Ψ z))⁻¹ • z where
  isOpenQuotientMap := hQ.isOpenQuotientMap
  isOpen i := (h.isOpen i).preimage (hQ.continuous_map h)
  exists_mem m := h.exists_mem (Φ m)
  contMDiffOn i := hQ.contMDiff_smul.comp_contMDiffOn
    ((hQ.contMDiffOn_gauge h i).inv.prodMk contMDiffOn_id)
  apply_retraction i z hz :=
    hQ.apply_smul (inv_mem (h.gauge_mem i _ (by rwa [mem_preimage, hQ.map_apply] at hz))) z
  retraction_eq i z z' hzz' hz := by
    rw [mem_preimage, hQ.map_apply] at hz
    obtain ⟨u, hu, rfl⟩ := (hQ.apply_eq_iff z z').1 hzz'
    rw [hQ.map_smul u hu, h.gauge_translate hu hz, mul_inv_rev, mul_smul, inv_smul_smul]

variable [T2Space N]

/-- The orbit space is Hausdorff. -/
theorem t2Space [T2Space G] : T2Space M := by
  have hc := hQ.isRetractionCover h
  refine ⟨fun m m' hne => ?_⟩
  by_cases hΦ : Φ m = Φ m'
  · obtain ⟨i, hi⟩ := h.exists_mem (Φ m)
    have hi' : Φ m' ∈ U i := hΦ ▸ hi
    set s : M → N := fun x => (g i (Ψ (surjInv hc.isOpenQuotientMap.surjective x)))⁻¹ •
      surjInv hc.isOpenQuotientMap.surjective x
    have hqs : ∀ x, Φ x ∈ U i → q (s x) = x := fun x hx =>
      (hc.apply_retraction i _ (by rwa [surjInv_eq hc.isOpenQuotientMap.surjective x])).trans
        (surjInv_eq _ x)
    have hsne : s m ≠ s m' := fun e => hne <| by rw [← hqs m hi, e, hqs m' hi']
    obtain ⟨A, B, hA, hB, hmA, hmB, hAB⟩ := t2_separation hsne
    refine ⟨Φ ⁻¹' U i ∩ s ⁻¹' A, Φ ⁻¹' U i ∩ s ⁻¹' B,
      (hc.continuousOn_section i).isOpen_inter_preimage (hc.isOpen i) hA,
      (hc.continuousOn_section i).isOpen_inter_preimage (hc.isOpen i) hB, ⟨hi, hmA⟩, ⟨hi', hmB⟩, ?_⟩
    exact disjoint_left.2 fun x hxA hxB => disjoint_left.1 hAB hxA.2 hxB.2
  · exact separated_by_continuous (hQ.continuous_map h) hΦ

omit [LieGroup IL ∞ L] [T2Space N] in
/-- The points of `N` over a compact part of a section form a compact set. -/
theorem isCompact_preimage_section {i : ι} {K : Set G} (hK : IsCompact K) (hKU : K ⊆ U i) :
    IsCompact (Ψ ⁻¹' (σ i '' K)) :=
  hQ.isProperMap.isCompact_preimage
    (hK.image_of_continuousOn ((h.contMDiffOn_section i).continuousOn.mono hKU))

omit [LieGroup IL ∞ L] [T2Space N] in
/-- The orbit space is compact. -/
theorem compactSpace [CompactSpace G] [T2Space G] : CompactSpace M := by
  have hnhds : ∀ k : G, ∃ (i : ι) (K : Set G), K ∈ 𝓝 k ∧ IsCompact K ∧ K ⊆ U i := fun k => by
    obtain ⟨i, hi⟩ := h.exists_mem k
    obtain ⟨K, hK, hKU, hKc⟩ := local_compact_nhds ((h.isOpen i).mem_nhds hi)
    exact ⟨i, K, hK, hKc, hKU⟩
  choose idx K hK hKc hKU using hnhds
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover K hK
  refine ⟨?_⟩
  have huniv : (univ : Set M) ⊆ ⋃ k ∈ t, q '' (Ψ ⁻¹' (σ (idx k) '' K k)) := by
    intro m _
    obtain ⟨z, rfl⟩ := hQ.isOpenQuotientMap.surjective m
    obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.1 (show hol (Ψ z) ∈ ⋃ k ∈ t, K k by rw [ht]; trivial)
    have hz : hol (Ψ z) ∈ U (idx k) := hKU k hzk
    exact mem_iUnion₂.2 ⟨k, hk, (g (idx k) (Ψ z))⁻¹ • z,
      ⟨_, hzk, (hQ.map_retraction h hz).symm⟩, hQ.apply_smul (inv_mem (h.gauge_mem _ _ hz)) z⟩
  rw [eq_univ_of_univ_subset huniv |>.symm]
  exact t.isCompact_biUnion fun k _ =>
    (hQ.isCompact_preimage_section h (hKc k) (hKU k)).image hQ.isOpenQuotientMap.continuous

omit [LieGroup IL ∞ L] in
/-- The fixed points of each retraction form a locally compact space. -/
theorem locallyCompactSpace_fixedPoints [CompactSpace G] [T2Space G] (i : ι) :
    LocallyCompactSpace {z | z ∈ q ⁻¹' (Φ ⁻¹' U i) ∧ (g i (Ψ z))⁻¹ • z = z} := by
  set S : Set N := {z | z ∈ q ⁻¹' (Φ ⁻¹' U i) ∧ (g i (Ψ z))⁻¹ • z = z}
  have : WeaklyLocallyCompactSpace S := ⟨fun z => by
    have hzU : hol (Ψ z) ∈ U i := hQ.map_apply z ▸ z.2.1
    obtain ⟨K, hK, hKU, hKc⟩ := local_compact_nhds ((h.isOpen i).mem_nhds hzU)
    have hCS : Ψ ⁻¹' (σ i '' K) ⊆ S := by
      rintro w ⟨k, hk, hkw⟩
      have hw : hol (Ψ w) = k := by rw [← hkw, h.hol_section i k (hKU hk)]
      have hwU : hol (Ψ w) ∈ U i := hw.symm ▸ hKU hk
      exact ⟨by rwa [mem_preimage, mem_preimage, hQ.map_apply],
        (hQ.retraction_eq_self_iff h hwU).2 (by rw [hw, hkw])⟩
    refine ⟨Subtype.val ⁻¹' (Ψ ⁻¹' (σ i '' K)),
      Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
        (hQ.isCompact_preimage_section h hKc hKU) (by rwa [Subtype.range_coe]), ?_⟩
    have hcont : Continuous fun w : S => hol (Ψ w) :=
      (h.contMDiff_hol.continuous.comp hQ.contMDiff.continuous).comp continuous_subtype_val
    filter_upwards [hcont.continuousAt.preimage_mem_nhds hK] with w hw
    have hwU : hol (Ψ w) ∈ U i := hKU hw
    exact ⟨_, hw, ((hQ.retraction_eq_self_iff h hwU).1 w.2.2).symm⟩⟩
  infer_instance

variable [I.Boundaryless] [IsManifold I ∞ N] [CompleteSpace E] [CompactSpace G] [T2Space G]

/-- The differentials of the retractions at their fixed points have finite rank. -/
theorem finiteDimensional_range (i : ι) {p : N} (hp : q p ∈ Φ ⁻¹' U i)
    (hfix : (g i (Ψ p))⁻¹ • p = p) :
    FiniteDimensional ℝ (LinearMap.range
      (mfderiv I I (fun z => (g i (Ψ z))⁻¹ • z) p : E →L[ℝ] E).toLinearMap) := by
  have hc := hQ.isRetractionCover h
  have := hQ.locallyCompactSpace_fixedPoints h i
  exact finiteDimensional_range_mfderiv_of_locallyCompact (hc.isOpen_preimage i) (hc.contMDiffOn i)
    (hc.mapsTo i) (fun z hz => hc.retraction_retraction i hz) hp hfix

/-- **The dimension of the orbit space.** It is finite and locally constant. -/
theorem exists_rank :
    ∃ d : M → ℕ, IsLocallyConstant d ∧ ∀ i p, q p ∈ Φ ⁻¹' U i → (g i (Ψ p))⁻¹ • p = p →
      FiniteDimensional ℝ (LinearMap.range
        (mfderiv I I (fun z => (g i (Ψ z))⁻¹ • z) p : E →L[ℝ] E).toLinearMap) ∧
      finrank ℝ (LinearMap.range
        (mfderiv I I (fun z => (g i (Ψ z))⁻¹ • z) p : E →L[ℝ] E).toLinearMap) = d (q p) := by
  obtain ⟨d, hd, hrank⟩ := (hQ.isRetractionCover h).exists_rank fun i p hp hfix =>
    hQ.finiteDimensional_range h i hp hfix
  exact ⟨d, hd, fun i p hp hfix => ⟨hQ.finiteDimensional_range h i hp hfix, hrank i p hp hfix⟩⟩

end IsGaugeQuotient

/-! ### The differential of the projection -/

namespace IsGaugeQuotient

variable {I : ModelWithCorners ℝ E H} {Ψ : N → V} {q : N → M} {Φ : M → G}
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {J : ModelWithCorners ℝ EM HM} [ChartedSpace HM M]
  (hQ : IsGaugeQuotient IL I Ω hol Ψ q Φ) (hq : ContMDiff I J ∞ q)
include hQ hq

omit [TopologicalSpace G] in
/-- The velocities of curves in the subgroup through `1` give directions in the kernel. -/
theorem mfderiv_smul_curve_eq_zero {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] {c : P → L} {x₀ : P}
    (hc : MDifferentiableAt IP IL c x₀) (hc₁ : c x₀ = 1) (hcΩ : ∀ᶠ x in 𝓝 x₀, c x ∈ Ω)
    (z : N) (w : TangentSpace IP x₀) :
    mfderiv I J q z (mfderiv IL I (fun u : L => u • z) 1 (mfderiv IP IL c x₀ w)) = 0 := by
  have hact : MDifferentiableAt IL I (fun u : L => u • z) 1 :=
    ((hQ.contMDiff_smul.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp)) 1
  have hqd : MDifferentiableAt I J q z := (hq.mdifferentiable (by simp)) z
  have h1 := mfderiv_comp_apply_of_eq (g := fun u : L => u • z) (f := c) x₀ hact hc hc₁ w
  have hactc : MDifferentiableAt IP I ((fun u : L => u • z) ∘ c) x₀ :=
    MDifferentiableAt.comp x₀ (hc₁.symm ▸ hact) hc
  have h2 := mfderiv_comp_apply_of_eq (g := q) (f := (fun u : L => u • z) ∘ c) x₀ hqd hactc
    (by show c x₀ • z = z; rw [hc₁, one_smul]) w
  have hev : q ∘ ((fun u : L => u • z) ∘ c) =ᶠ[𝓝 x₀] fun _ => q z := by
    filter_upwards [hcΩ] with x hx
    exact hQ.apply_smul hx z
  rw [hev.mfderiv_eq, mfderiv_const] at h2
  exact ((congrArg (mfderiv I J q z) h1).symm.trans h2.symm).trans rfl

variable (h : IsGaugeCover IL IG Ω hol U σ g) [LieGroup IL ∞ L]
  (hsec : ∀ i, ∃ s : M → N, ContMDiffOn J I ∞ s (Φ ⁻¹' U i) ∧
    ∀ z, q z ∈ Φ ⁻¹' U i → s (q z) = (g i (Ψ z))⁻¹ • z)
include h hsec

/-- **The kernel consists of generating directions.** -/
theorem exists_generator {z : N} {v : E} (hv : mfderiv I J q z v = 0) :
    ∃ c : N → L, MDifferentiableAt I IL c z ∧ c z = 1 ∧ (∀ᶠ w in 𝓝 z, c w ∈ Ω) ∧
      (mfderiv IL I (fun u : L => u • z) 1 (mfderiv I IL c z v) : E) = v := by
  obtain ⟨i, hi⟩ := h.exists_mem (hol (Ψ z))
  have hc := hQ.isRetractionCover h
  have hzU : q z ∈ Φ ⁻¹' U i := by rwa [mem_preimage, hQ.map_apply]
  have hUn : q ⁻¹' (Φ ⁻¹' U i) ∈ 𝓝 z := (hc.isOpen_preimage i).mem_nhds hzU
  obtain ⟨s, hs, hsq⟩ := hsec i
  set r : N → N := fun w => (g i (Ψ w))⁻¹ • w
  set γ : N → L := fun w => g i (Ψ w)
  have hγd : MDifferentiableAt I IL γ z :=
    ((hQ.contMDiffOn_gauge h i).contMDiffAt hUn).mdifferentiableAt (by simp)
  have hrd : MDifferentiableAt I I r z :=
    ((hc.contMDiffOn i).contMDiffAt hUn).mdifferentiableAt (by simp)
  have hrv : mfderiv I I r z v = 0 := by
    have hev : s ∘ q =ᶠ[𝓝 z] r := eventually_of_mem hUn hsq
    have h1 := mfderiv_comp_apply z
      ((hs.contMDiffAt ((hc.isOpen i).mem_nhds hzU)).mdifferentiableAt (by simp))
      ((hq.mdifferentiable (by simp)) z) v
    rw [hev.mfderiv_eq] at h1
    exact h1.trans ((congrArg (mfderiv J I s (q z)) hv).trans (map_zero _))
  set a : L × N → N := fun x => x.1 • x.2
  have had : ∀ x, MDifferentiableAt (IL.prod I) I a x := fun x =>
    (hQ.contMDiff_smul.mdifferentiable (by simp)) x
  set c : N → L := fun w => γ w * (γ z)⁻¹
  have hcd : MDifferentiableAt I IL c z :=
    ((((hQ.contMDiffOn_gauge h i).mul contMDiffOn_const).contMDiffAt hUn)).mdifferentiableAt
      (by simp)
  have hc₁ : c z = 1 := mul_inv_cancel _
  refine ⟨c, hcd, hc₁, ?_, ?_⟩
  · filter_upwards [hUn] with w hw
    rw [mem_preimage, mem_preimage, hQ.map_apply] at hw
    exact mul_mem (h.gauge_mem i _ hw) (inv_mem (h.gauge_mem i _ hi))
  · have hid : a ∘ (fun w => (γ w, r w)) = id := funext fun w => smul_inv_smul (γ w) w
    have hcst : a ∘ (fun w => (γ w, r z)) = (fun u : L => u • z) ∘ c := funext fun w => by
      show γ w • (γ z)⁻¹ • z = (γ w * (γ z)⁻¹) • z
      rw [mul_smul]
    have hact : MDifferentiableAt IL I (fun u : L => u • z) 1 :=
      ((hQ.contMDiff_smul.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp)) 1
    have h1 := mfderiv_comp_apply z (had _) (hγd.prodMk hrd) v
    have h2 := mfderiv_comp_apply z (had _)
      (hγd.prodMk (mdifferentiableAt_const (c := r z))) v
    have h3 := mfderiv_comp_apply_of_eq (g := fun u : L => u • z) (f := c) z hact hcd hc₁ v
    rw [hid, mfderiv_id, hγd.mfderiv_prod hrd] at h1
    rw [hcst, hγd.mfderiv_prod mdifferentiableAt_const, mfderiv_const] at h2
    refine h3.symm.trans (h2.trans (Eq.trans ?_ h1.symm))
    exact congrArg (mfderiv (IL.prod I) I a (γ z, r z)) (Prod.ext rfl hrv.symm)

omit hsec in
/-- The projection is a submersion when it is one at the fixed points of the retractions. -/
theorem surjective_mfderiv
    (hsurj : ∀ i w, q w ∈ Φ ⁻¹' U i → (g i (Ψ w))⁻¹ • w = w → Surjective (mfderiv I J q w))
    (z : N) : Surjective (mfderiv I J q z) := by
  obtain ⟨i, hi⟩ := h.exists_mem (hol (Ψ z))
  have hc := hQ.isRetractionCover h
  have hzU : q z ∈ Φ ⁻¹' U i := by rwa [mem_preimage, hQ.map_apply]
  set u : L := g i (Ψ z)
  set p : N := u⁻¹ • z
  have hp : q p ∈ Φ ⁻¹' U i := by
    rw [show q p = q z from hc.apply_retraction i z hzU]; exact hzU
  intro w
  obtain ⟨v, hv⟩ := hsurj i p hp (hc.retraction_retraction i hzU) w
  have hud : MDifferentiableAt I I (fun y : N => u • y) p :=
    ((hQ.contMDiff_smul.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)) p
  have hup : u • p = z := smul_inv_smul u z
  have h1 := mfderiv_comp_apply_of_eq (g := q) (f := fun y : N => u • y) p
    ((hq.mdifferentiable (by simp)) z) hud hup v
  have hev : q ∘ (fun y : N => u • y) = q :=
    funext fun y => hQ.apply_smul (h.gauge_mem i _ hi) y
  rw [hev] at h1
  exact ⟨_, h1.symm.trans hv⟩

end IsGaugeQuotient

end Manifold
