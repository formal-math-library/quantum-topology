/-
Functions of links that satisfy the laws of the Kauffman bracket over discs of a surface.
-/
import Canon.Lemmas.Links2.Proofs.FramedLink.Basic
import Canon.Lemmas.Links2.Proofs.Skein.WithBoundary
import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.SimpleValue
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.CollarRadius

/-!
# Evaluations over discs and linear maps on the skein module

In an interval bundle over a surface the proofs fix a disc of the surface and a link, and look at
the functions of the links which differ from that link only over the disc and which satisfy there
the laws of the Kauffman bracket: the skein relation, invariance under changes of the framing, and
a factor for each circle and for each turn of the framing of a part without crossing.

An isotopy invariant function of framed links satisfies these laws over every disc, for every link
that runs monotonely through the annulus at the rim, exactly when it comes from a linear map on the
official Kauffman bracket skein module of the interval bundle.

## Main results

* `Published2.Links.LinkProjection.exists_linearMap_iff_isDiscEvaluation`
-/

open Set Function Bundle Module
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.LinkProjection

open Canon Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M] [T2Space M]
  {p : M → F} {s : F → M} {R : Type*} [CommRing R] {A : Rˣ}
  {N : Type*} [AddCommGroup N] [Module R N]

section Other

variable {o : ManifoldOrientation J M} {w : TurnForms o} {W : FibreWindow I o p} {r : ℝ}
  {L₀ : Canon.FramedLink J M} {g : Canon.FramedLink J M → N}

/-- Every linear map on the skein module evaluates the states over every disc. -/
private theorem isDiscEvaluation_of_linearMap [SecondCountableTopology M] (hE : finrank ℝ E = 2)
    (hps : IsIntervalBundleWithZeroSection I J p s) (hr : r ^ 2 < 1) (hc : W.IsCollared r L₀)
    (w : TurnForms o) (φ : Canon.SkeinModule o R A →ₗ[R] N)
    (hg : ∀ L, g L = φ (Canon.SkeinModule.mk o R A L)) : W.IsDiscEvaluation r L₀ w A g := by
  refine ⟨fun W' K T TA TB _ _ _ _ hX hXA hXB _ => ?_, fun T Ψ hΨ _ _ h0 _ _ => ?_,
    fun S S₀ hS hS₀ hs hs₀ hpair h0 => ?_⟩
  · rw [hg, hg, hg, SkeinModule.mk_kauffmanTriple
      ⟨W'.space, K, W'.isPositiveEmbedding, hX, hXA, hXB⟩, map_add, map_smul, map_smul]
  · have hiso : T.IsIsotopic (hΨ.member 1) := .trans _ _ _
      (FramedLink.isIsotopic_of_band_eq (L' := hΨ.member 0) (Equiv.refl _)
        fun i => funext fun t => h0 i t) hΨ.isIsotopic
    rw [hg, hg, SkeinModule.mk_eq_mk_of_isIsotopic hiso]
  · have hb := FramedLink.isBracketBase_baseValue hps hE A w
    obtain ⟨f, hinj, hf⟩ := hb.exists_injective_linearMap hE hps
    have h := (FramedLink.IsBracketBaseOn.isDiscEvaluation hb isOpen_univ hE hps hr hc
      (subset_univ _) (subset_univ _)).simple S S₀ hS hS₀ hs hs₀ hpair h0
    rw [hg, hg, ← map_smul]
    refine congrArg φ (hinj ?_)
    rw [map_smul, hf _ hS.isRegularShadow, hf _ hS₀.isRegularShadow]
    exact h

/-- A function which evaluates the states over every disc satisfies the skein relation in a window
over which the rest of the link consists of straight arms. -/
private theorem eq_of_kauffmanTriple (hE : finrank ℝ E = 2)
    (hps : IsIntervalBundleWithZeroSection I J p s)
    (hg : ∀ (W : FibreWindow I o p) (r : ℝ) (L₀ : Canon.FramedLink J M), r ^ 2 < 1 →
      W.IsCollared r L₀ → W.IsDiscEvaluation r L₀ w A g)
    {K : Set (TangentBundle J M)} {L LA LB : Canon.FramedLink J M}
    (hK : ∀ q, W.space q ∈ TotalSpace.proj '' K ↔ q ∈ axesModel ∧ q ∉ modelBox)
    (hX : AgreesWith W.space K crossingModel L) (hA : AgreesWith W.space K smoothingModelA LA)
    (hB : AgreesWith W.space K smoothingModelB LB) (hL : L.IsRegularShadow I p) :
    g L = (A : R) • g LA + (↑A⁻¹ : R) • g LB := by
  have hp := hps.isLineFibred.contMDiff
  -- a smaller window with the same box
  set D : Fin 3 → ℝ → ℝ := ![(1 * Torus.squash ·), (1 * Torus.squash ·), id]
  have hD := FibreWindow.isCoordChange_squash (one_pos (α := ℝ))
  set W' := W.reparam hD
  have hbox : ∀ q, coordMap D q ∈ modelBox ↔ q ∈ modelBox := fun q => by
    refine forall_congr' fun i => ?_
    fin_cases i <;> simp [D, abs_squash_lt_one_iff]
  have hsame : ∀ S, localPiece (I := J) W'.space S = localPiece W.space S := fun S => by
    refine image_congr fun q hq => ?_
    rw [W.tangentMap_reparam hD rfl q]
    refine congrArg (fun u => tangentMap (𝓡 3) J W.space ⟨u, vertical⟩) ?_
    ext i
    fin_cases i <;> simp [Torus.squash_eq_self (hq.2 0).le, Torus.squash_eq_self (hq.2 1).le]
  have hK' : ∀ q, W'.space q ∈ TotalSpace.proj '' K ↔ q ∈ axesModel ∧ q ∉ modelBox := fun q => by
    refine (hK (coordMap D q)).trans (and_congr ?_ (not_congr (hbox q)))
    rw [show coordMap D q = !₂[Torus.squash (q 0), Torus.squash (q 1), q 2] from
      PiLp.ext fun i => by fin_cases i <;> simp [D]]
    exact FibreWindow.mem_axesModel_congr _ Torus.squash_injective
      (by simp [Torus.squash_eq_self]) q
  have hag : ∀ {S T}, AgreesWith W.space K S T → AgreesWith W'.space K S T := fun {S T} h => by
    refine ⟨disjoint_left.2 ?_, by rw [hsame]; exact h.2⟩
    rintro _ hy ⟨q, hq, rfl⟩
    exact ((hK' q).1 hy).2 hq
  have hover : ∀ y ∈ L.image, p y ∈ range W'.base → y ∈ W'.space '' crossingModel :=
    fun y hy hy' => by
      obtain ⟨q, hq, e⟩ := W'.exists_space_eq_mem isArmedModel_crossingModel (hag hX) hK' hy hy'
      exact ⟨q, hq, e⟩
  -- a disc around the smaller window
  have hWc : range W'.base ⊆ W.base '' Metric.closedBall 0 3 := by
    rintro _ ⟨z, rfl⟩
    refine ⟨(1 * Torus.squash z.1, 1 * Torus.squash z.2), ?_, rfl⟩
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, one_mul, one_mul, Real.norm_eq_abs,
      Real.norm_eq_abs]
    exact ⟨(Torus.squash_abs_lt _).le, (Torus.squash_abs_lt _).le⟩
  obtain ⟨V, r, -, -, hr1, hV, hcol, hcr⟩ := W.exists_collared_window hp.continuous
    ((isCompact_closedBall (0 : ℝ × ℝ) 3).image W.isSurfaceWindow.1.continuous)
    (image_subset_range _ _) (W.isSurfaceWindow.isOpenEmbedding hE)
    (FramedLink.finite_shadowCrossings hp hE hL)
  have hLs : V.IsState r L L := ⟨hL, rfl, fun x hx hx' => hcr x hx (by
    simpa [FibreWindow.closedDisc] using hx')⟩
  have hout : ∀ {S T}, AgreesWith W'.space K S T →
      T.support \ TotalSpace.proj ⁻¹' V.tube r = K \ TotalSpace.proj ⁻¹' V.tube r :=
    fun {S T} h => by
      rw [h.2, union_sdiff_distrib, union_eq_left]
      rintro _ ⟨⟨q, -, rfl⟩, hq⟩
      exact absurd (V.openTube_subset_tube r (FibreWindow.mem_openTube_of_mem_openDisc
        (hV (hWc ⟨planeProj q, (W'.proj_space q).symm⟩)))) hq
  have hstate : ∀ {S T}, AgreesWith W'.space K S T →
      (T.IsRegularShadow I p ∧ T.shadowCrossings p ⊆ L.shadowCrossings p \ {W'.base 0}) →
      V.IsState r L T := fun h ht =>
    ⟨ht.1, (hout (hag hX)).trans (hout h).symm, fun x hx hx' => hLs.crossing_mem x (ht.2 hx).1 hx'⟩
  exact (hg V r L hr1 hcol).crossing W' K L LA LB hLs
    (hstate (hag hA) (FramedLink.isRegularShadow_of_agreesWith hp (fun q hq => hq.2)
      (fun q hq hc => ((crossingModel_diff_core.symm.subset ⟨hq, hc⟩).1).1) hL (hag hX) hover
      (hag hA)))
    (hstate (hag hB) (FramedLink.isRegularShadow_of_agreesWith hp (fun q hq => hq.2)
      smoothingModelB_subset_crossingModel hL (hag hX) hover (hag hB)))
    (hWc.trans hV) (hag hX) (hag hA) (hag hB) hover

omit [T2Space F] in
/-- A function which evaluates the states over every disc satisfies the relation for a circle in a
window over which there is nothing of the link. -/
private theorem eq_of_trivialCircle (hps : IsIntervalBundleWithZeroSection I J p s)
    {L L' : Canon.FramedLink J M}
    (hg : W.IsCollared (3 / 4) L → W.IsDiscEvaluation (3 / 4) L w A g)
    (hd : Disjoint L.image (range W.space)) (h : AgreesWith W.space L.support unknotModel L')
    (hL : L.IsRegularShadow I p) (hL' : L'.IsRegularShadow I p) :
    g L' = -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • g L := by
  set C := unitCircleLink.map W.isPositiveEmbedding.2.1 W.isPositiveEmbedding.1.injective
    (fun q => (W.isPositiveEmbedding.bijective_mfderiv q).injective) with hC
  have hCimg : C.image = W.space '' (unknotModel ∩ modelBox) := by
    rw [hC, FramedLink.image_map, image_unitCircleLink]
  have hdC : Disjoint L.image C.image := hd.mono_right (hCimg ▸ image_subset_range _ _)
  have hsupp : L'.support = (L.union C hdC).support := by
    rw [h.2, FramedLink.support_union, hC, FramedLink.support_map,
      Closure.IsVertical.support (show Closure.IsVertical unitCircleLink from
        Closure.isVertical_roundCircles), image_unitCircleLink, image_image]
    rfl
  have himg : L'.image = L.image ∪ C.image := by
    rw [FramedLink.image, hsupp, ← FramedLink.image, FramedLink.image_union]
  have hnot : ∀ y ∈ L.image, p y ∉ range W.base := fun y hy hy' =>
    disjoint_left.1 hd hy (W.range_space.symm.subset hy')
  have hover : ∀ y ∈ L'.image, p y ∈ range W.base →
      ∃ q, W.space q = y ∧ axisDistSq q = 1 / 4 ∧ q 2 = 0 := fun y hy hy' => by
    rw [himg, hCimg] at hy
    obtain ⟨q, ⟨⟨h1, h2⟩, -⟩, rfl⟩ := hy.resolve_left fun h => hnot y h hy'
    exact ⟨q, rfl, h1, h2⟩
  have hinj : ∀ y ∈ L'.image, ∀ z ∈ L'.image, p y ∈ range W.base → p y = p z → y = z :=
    fun y hy z hz hy' e => by
      obtain ⟨a, rfl, -, ha⟩ := hover y hy hy'
      obtain ⟨b, rfl, -, hb⟩ := hover z hz (e ▸ hy')
      obtain ⟨e0, e1⟩ := Prod.ext_iff.1 (W.planeProj_eq (e.trans (W.proj_space b)))
      exact congrArg W.space (PiLp.ext fun k => by fin_cases k; exacts [e0, e1, ha.trans hb.symm])
  have hmem : ∀ {a : ℝ} {y}, y ∈ W.tube a → p y ∈ range W.base := fun h =>
    W.proj_mem_range_of_mem_tube h
  have hsub : L.image ⊆ L'.image := himg ▸ subset_union_left
  have hrim : W.rim L' = ∅ := by
    rw [W.rim_eq, eq_empty_iff_forall_notMem]
    rintro y ⟨⟨hy, hy1⟩, hy2⟩
    obtain ⟨q, rfl, hq, -⟩ := hover y hy (hmem hy1)
    exact hy2 ⟨q, show axisDistSq q < 1 ^ 2 by rw [hq]; norm_num, rfl⟩
  have hcount : W.discCircles L' = 1 := by
    have htube : L'.image ∩ W.tube 1 = C.image ∩ W.tube 1 := by
      rw [himg, union_inter_distrib_right, union_eq_right]
      exact fun y hy => absurd (hmem hy.2) (hnot y hy.1)
    rw [FibreWindow.discCircles_congr htube, FibreWindow.discCircles,
      eq_univ_of_forall (s := {j | range (C.curve j) ⊆ W.openTube 1}) fun j => ?_, ncard_univ,
      Nat.card_fin]
    · rfl
    · rintro _ ⟨t, rfl⟩
      have hy : C.curve j t ∈ C.image := FramedLink.mem_image_iff.2 ⟨j, t, rfl⟩
      rw [hCimg] at hy
      obtain ⟨q, ⟨⟨h1, -⟩, -⟩, e⟩ := hy
      exact ⟨q, show q 0 ^ 2 + q 1 ^ 2 < 1 ^ 2 by rw [h1]; norm_num, e⟩
  have hcount₀ : W.discCircles L = 0 := by
    rw [FibreWindow.discCircles, ncard_eq_zero]
    exact eq_empty_of_forall_notMem fun j hj => hnot _ (FramedLink.mem_image_iff.2 ⟨j, 0, rfl⟩)
      (hmem (W.openTube_subset_tube 1 (hj ⟨0, rfl⟩)))
  have hcross : ∀ x ∈ L'.shadowCrossings p, x ∉ range W.base := by
    rintro x ⟨y, hy, z, hz, hne, rfl, e⟩ hx
    exact hne (hinj y hy z hz hx e.symm)
  have key := (hg fun i t ht => absurd (hmem ht) (hnot _ (FramedLink.mem_image_iff.2
      ⟨i, t, rfl⟩))).simple L' L
    ⟨hL', ?_, fun x hx hx' => absurd (image_subset_range _ _ hx') (hcross x hx)⟩
    ⟨hL, rfl, fun x ⟨y, hy, _, _, _, e, _⟩ hx' =>
      absurd (image_subset_range _ _ (e ▸ hx')) (hnot y hy)⟩
    (fun y hy z hz e => hinj y hy.1 z hz.1 (hmem hy.2) e)
    (fun y hy => absurd (hmem hy.2) (hnot y hy.1))
    (fun y hy => absurd hy (hrim ▸ notMem_empty y)) hcount₀
  · rw [key, hcount, halfTurns_eq_of_support_eq hps.isLineFibred hsupp.symm hL'.immersed |>.symm,
      halfTurns_union, FramedLink.halfTurns_map_unitCircleLink hps]
    simp only [sub_self, add_zero, Int.zero_ediv, zpow_zero, Units.val_one, mul_one, pow_one]
    congr 1
    ring
  · rw [FibreWindow.AgreesOutside, h.2, union_sdiff_distrib, eq_comm, union_eq_left]
    rintro _ ⟨⟨q, ⟨⟨hq, -⟩, -⟩, rfl⟩, hn⟩
    exact absurd ⟨q, show q 0 ^ 2 + q 1 ^ 2 ≤ (3 / 4) ^ 2 by rw [hq]; norm_num, rfl⟩ hn

end Other

variable [SecondCountableTopology M] {o : Manifold.Orientation J M}
  {f : _root_.Skein.FramedLink J M → N} {g : Canon.FramedLink J M → N}

/-- **Evaluations over discs and linear maps on the skein module.**  Let the oriented three-manifold
`M` be an interval bundle over a surface.  Let `g` be a function of framed links given by curves
with a vector field which is invariant under isotopy, and let `f` be the same function for framed
links given by annuli: its value at annuli that thicken a link is the value of `g` at this link.
Then `f` comes from a linear map on the official Kauffman bracket skein module exactly when `g`
satisfies the laws of an evaluation over every disc of the surface, for every link which runs
monotonely through the annulus at the rim of the disc. -/
theorem exists_linearMap_iff_isDiscEvaluation (hM : finrank ℝ E' = 3) (hF : finrank ℝ E = 2)
    (hps : IsIntervalBundleWithZeroSection I J p s) (w : TurnForms o.toOther)
    (hg : ∀ L L' : Canon.FramedLink J M, L.IsIsotopic L' → g L = g L')
    (hfg : ∀ K L, Published2.Links.FramedLink.Thickens K L → f K = g L) :
    (∃ φ : _root_.Skein.SkeinModule o R A →ₗ[R] N,
      ∀ K, f K = φ (_root_.Skein.SkeinModule.mk o R A K)) ↔
      ∀ (W : FibreWindow I o.toOther p) (r : ℝ) (L₀ : Canon.FramedLink J M), r ^ 2 < 1 →
        W.IsCollared r L₀ → W.IsDiscEvaluation r L₀ w A g := by
  set Φ := SkeinBoundary.moduleEquiv o hM R A
  have hΦ : ∀ K L, Published2.Links.FramedLink.Thickens K L →
      Φ (Canon.SkeinModule.mk o.toOther R A L) = _root_.Skein.SkeinModule.mk o R A K :=
    fun K L h => SkeinBoundary.moduleEquiv_mk o hM R A
      (Published2.Links.FramedLink.exists_thickens_iff.1 ⟨K, h⟩) h.linkClass_eq
  constructor
  · rintro ⟨φ, h⟩ W r L₀ hr hc
    refine isDiscEvaluation_of_linearMap hF hps hr hc w (φ ∘ₗ Φ.toLinearMap) fun L => ?_
    obtain ⟨L', hL, hL'⟩ := LinkClass.exists_isIsotopic_isInterior L
    obtain ⟨K, hK⟩ := Published2.Links.FramedLink.exists_thickens_iff.2 hL'
    rw [hg L L' hL, SkeinModule.mk_eq_mk_of_isIsotopic hL, LinearMap.comp_apply,
      LinearEquiv.coe_coe, hΦ K L' hK, ← hfg K L' hK, h]
  · intro hev
    let φ : Canon.SkeinModule o.toOther R A →ₗ[R] N := Canon.SkeinModule.lift g
      (fun L L' hL => hg L L' (.rel _ _ hL))
      (fun L LA LB hL => by
        obtain ⟨W, K, N, NA, NB, hK, i1, i2, i3, a1, a2, a3, r1, -, -⟩ :=
          FibreWindow.exists_regular_kauffmanTriple hF hps hL
        rw [hg _ _ i1, hg _ _ i2, hg _ _ i3]
        exact eq_of_kauffmanTriple hF hps hev hK a1 a2 a3 r1)
      (fun L L' hL => by
        obtain ⟨W, N, N', hd, i1, i2, a, r1, r2⟩ :=
          FibreWindow.exists_regular_trivialCircle hF hps hL
        rw [hg _ _ i1, hg _ _ i2]
        exact eq_of_trivialCircle hps (hev W _ N (by norm_num)) hd a r1 r2)
    refine ⟨φ ∘ₗ Φ.symm.toLinearMap, fun K => ?_⟩
    obtain ⟨L, hL⟩ := Published2.Links.FramedLink.exists_thickened K
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, ← hΦ K L hL, LinearEquiv.symm_apply_apply,
      hfg K L hL]
    exact (Canon.SkeinModule.lift_mk ..).symm

end Published2.Links.LinkProjection
