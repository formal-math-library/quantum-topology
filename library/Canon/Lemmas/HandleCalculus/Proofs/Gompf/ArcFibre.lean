/-
Connected fibres over arcs.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.ConePush
import Canon.Lemmas.Manifold.OneManifold.Line
import Canon.Lemmas.Manifold.Orientation.NormalCoordinates
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# Connected fibres over arcs

Let a map `f` of closed four-manifolds be standard over the outer part of an arc, and let the normal
coordinate of a tube about the arc be regular on the part of the source over the arc.  If this part
is connected, it is an arc which is placed in the standard way at its ends, so `f` is made standard
over the arc by `Canon.Lemmas.HandleCalculus.Proofs.Gompf.Cell`.

## Main definitions

* `Manifold.HasRegularEnds`: a function with regular ends on a zero set of dimension one.

## Main results

* `Manifold.IsRegularZeroSet.exists_arc`: a component that reaches an end is an arc.
* `HandleCalculus.Gompf.IsCellTube.hasRegularEnds`: the coordinates of the tube on the source.
* `HandleCalculus.Gompf.exists_isDiscFibre_arc`: the part over an arc.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ V G}
  {P : Type*} [TopologicalSpace P] [ChartedSpace G P] [IsManifold J ∞ P] [T2Space P]
  {j : ℕ} {f : Fin j → P → ℝ} {s : P → ℝ} {R : ℝ}

variable (J f s R) in
/-- The function `s` is proper on the common zero set of the functions `f` and, where its absolute
value is at least `R`, one to one and regular on it. -/
structure HasRegularEnds : Prop where
  contMDiffAt : ∀ x ∈ zeroSet f, ContMDiffAt J 𝓘(ℝ, ℝ) ∞ s x
  isCompact : ∀ r, IsCompact {x | x ∈ zeroSet f ∧ |s x| ≤ r}
  eq_of_apply_eq : ∀ x ∈ zeroSet f, ∀ y ∈ zeroSet f, R ≤ |s x| → s x = s y → x = y
  eq_zero_of_mvfderiv : ∀ x ∈ zeroSet f, R ≤ |s x| → ∀ v : TangentSpace J x,
    (∀ l, mvfderiv J (f l) x v = 0) → mvfderiv J s x v = 0 → v = 0

/-- **A component of a regular zero set of dimension one that reaches an end is an arc.** -/
theorem IsRegularZeroSet.exists_arc (h : IsRegularZeroSet J 1 f) (o : Orientation J P)
    (hs : HasRegularEnds J f s R) (hR : 0 < R) {b : P} (hb : b ∈ zeroSet f) (hbR : R ≤ |s b|) :
    ∃ σ : ℝ → P, ContMDiff 𝓘(ℝ, ℝ) J ∞ σ ∧ Injective σ ∧
      (∀ t, Injective (mfderiv 𝓘(ℝ, ℝ) J σ t)) ∧ range σ = connectedComponentIn (zeroSet f) b ∧
        ∃ R', ∀ t, R' ≤ |t| → s (σ t) = t := by
  let _ := h.chartedSpace
  have := h.isManifold
  have : IsManifold J 1 P := IsManifold.of_le (n := ∞) (by simp)
  have : LocallyConnectedSpace (zeroSet f) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) _
  let C : TopologicalSpace.Opens (zeroSet f) :=
    ⟨connectedComponent ⟨b, hb⟩, isOpen_connectedComponent⟩
  have : ConnectedSpace C := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  obtain ⟨oY⟩ := h.nonempty_orientation o
  let ι : C → P := fun x => x
  have hι0 : ∀ x, ι x ∈ zeroSet f := fun x => x.1.2
  have hι : ContMDiff (𝓡 1) J ∞ ι := h.contMDiff_val.comp contMDiff_subtype_val
  have hιd : ∀ x, Injective (mfderiv (𝓡 1) J ι x) := fun x => by
    have h1 := mfderiv_comp x (h.contMDiff_val.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (I := 𝓡 1) (U := C) (n := ∞)).mdifferentiableAt (by simp))
    rw [Manifold.mfderiv_opens_subtype_val] at h1
    exact h1 ▸ h.injective_mfderiv_val x
  have hιi : Topology.IsClosedEmbedding ι := h.isClosed.isClosedEmbedding_subtypeVal.comp
    (isClosed_connectedComponent.isClosedEmbedding_subtypeVal)
  have hK : ∀ r, IsCompact {x : C | |s (ι x)| ≤ r} := fun r => by
    convert hιi.isCompact_preimage (hs.isCompact r) using 1
    ext x
    exact (and_iff_right (hι0 x)).symm
  have hreg : ∀ x : C, R ≤ |s (ι x)| → mvfderiv (𝓡 1) (fun x => s (ι x)) x ≠ 0 := fun x hx h0 => by
    obtain ⟨u, hu⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 1))
    have hvx : MDifferentiableAt (𝓡 1) J ι x := hι.mdifferentiableAt (by simp)
    refine hu (hιd x ((hs.eq_zero_of_mvfderiv _ (hι0 x) hx _ (fun l => ?_) ?_).trans
      (map_zero (mfderiv (𝓡 1) J ι x)).symm))
    · have h1 := mvfderiv_comp x ((h.contMDiff l).mdifferentiableAt (by simp)) hvx
      rw [show f l ∘ ι = fun _ => 0 from funext fun y => hι0 y l] at h1
      refine (DFunLike.congr_fun h1 u).symm.trans ?_
      rw [mvfderiv, mfderiv_const]
      rfl
    · exact (DFunLike.congr_fun (mvfderiv_comp x
        ((hs.contMDiffAt _ (hι0 x)).mdifferentiableAt (by simp)) hvx) u).symm.trans
          (DFunLike.congr_fun h0 u)
  obtain ⟨σ, hσ, hσb, hσi, R', hR'⟩ := exists_line_of_regular_end (s := fun x => s (ι x))
    (b := (⟨⟨b, hb⟩, mem_connectedComponent⟩ : C)) (by simp) (oY.restrictOpens C)
    (fun x => (hs.contMDiffAt _ (hι0 x)).comp x (hι x)) hK hR hbR
    (fun x y hx hxy => hιi.injective (hs.eq_of_apply_eq _ (hι0 x) _ (hι0 y) hx hxy)) hreg
  refine ⟨ι ∘ σ, hι.comp hσ, hιi.injective.comp hσb.1, fun t => ?_, ?_, R', hR'⟩
  · rw [mfderiv_comp t (hι.mdifferentiableAt (by simp)) (hσ.mdifferentiableAt (by simp))]
    exact (hιd (σ t)).comp (hσi t)
  · rw [hσb.2.range_comp, connectedComponentIn_eq_image hb]
    show range (Subtype.val ∘ Subtype.val) = _
    rw [range_comp, Subtype.range_coe]
    rfl

end Manifold

namespace HandleCalculus.Gompf

open HandleCalculus.Wall (ClosedFour)
open Manifold (HasRegularEnds IsRegularZeroSet zeroSet)

variable {M N : ClosedFour} {f : C(M.carrier, N.carrier)} {r : ℝ}
  {U : TopologicalSpace.Opens M.carrier}

/-- The components of a smooth map to a Euclidean space on an open set. -/
theorem contMDiffAt_opens_apply {m : ℕ} {g : M.carrier → EuclideanSpace ℝ (Fin m)} {y : U}
    (hg : ContMDiffAt (𝓡∂ 4) (𝓡 m) ∞ g y) (l : Fin m) :
    ContMDiffAt (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ (fun y : U => g y l) y ∧ ∀ v : EuclideanSpace ℝ (Fin 4),
      mvfderiv (𝓡∂ 4) (fun y : U => g y l) y v =
        EuclideanSpace.proj (𝕜 := ℝ) l (mfderiv (𝓡∂ 4) (𝓡 m) g y v) := by
  have h1 : MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) (Subtype.val : U → M.carrier) y :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) l).hasMFDerivAt.comp y
    ((hg.mdifferentiableAt (by simp)).hasMFDerivAt.comp y h1.hasMFDerivAt)).mfderiv
  refine ⟨(EuclideanSpace.proj (𝕜 := ℝ) l).contMDiff.contMDiffAt.comp y
    (hg.comp y contMDiff_subtype_val.contMDiffAt), fun v => ?_⟩
  refine (DFunLike.congr_fun h2 v).trans ?_
  rw [Manifold.mfderiv_opens_subtype_val]
  rfl

/-- The norm of a vector of the line. -/
theorem norm_eq_abs_apply (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]

namespace IsCellTube

section Cell

variable {k l : ℕ} {φ : CellModel k l → N.carrier}

/-- The common zeros of the normal coordinates lie over the cell. -/
theorem mem_zeroSet_iff (hφ : IsCellTube N φ) (hU : ∀ y ∈ U, f y ∈ range φ) (y : U) :
    y ∈ zeroSet (fun i (y : U) => (invFun φ (f y)).2 i) ↔ f y ∈ φ '' {p | p.2 = 0} := by
  constructor
  · exact fun h => ⟨invFun φ (f y), PiLp.ext h, invFun_eq (hU y y.2)⟩
  · rintro ⟨p, hp, he⟩ i
    show (invFun φ (f y)).2 i = 0
    rw [← he, leftInverse_invFun hφ.injective p, show p.2 = 0 from hp]
    rfl

/-- The normal coordinates on an open set that is mapped to the tube cut out the part over the
cell. -/
theorem isRegularZeroSet (hφ : IsCellTube N φ) (hU : ∀ y ∈ U, f y ∈ range φ)
    (hf : ∀ y ∈ U, ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ f y)
    (hr : ∀ y, f y ∈ φ '' {p | p.2 = 0} →
      Surjective (mfderiv (𝓡∂ 4) (𝓡 l) (fun y => (invFun φ (f y)).2) y)) :
    IsRegularZeroSet (𝓡∂ 4) k (fun i (y : U) => (invFun φ (f y)).2 i) := by
  have h2 : ∀ y : U, ContMDiffAt (𝓡∂ 4) (𝓡 l) ∞ (fun y => (invFun φ (f y)).2) y := fun y =>
    contMDiffAt_snd.comp y.1 (hφ.contMDiffAt_invFun_comp (hf y y.2) (hU y y.2))
  refine ⟨fun i y => (contMDiffAt_opens_apply (h2 y) i).1,
    fun y _ => BoundarylessManifold.isInteriorPoint, by simpa using hφ.add_eq.symm,
    fun y hy w => ?_⟩
  obtain ⟨v, hv⟩ := hr y ((hφ.mem_zeroSet_iff hU y).1 hy) (WithLp.toLp 2 w)
  exact ⟨v, fun i => ((contMDiffAt_opens_apply (h2 y) i).2 v).trans
    (congrArg (EuclideanSpace.proj i) hv)⟩

end Cell

variable {φ : CellModel 1 3 → N.carrier}

/-- Where the map is standard the coordinate along the arc is so. -/
theorem hasRegularEnds (hφ : IsCellTube N φ) (hU : ∀ y ∈ U, f y ∈ range φ)
    (hf : ∀ y ∈ U, ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ f y) (hfU : f ⁻¹' (φ '' {p | p.2 = 0}) ⊆ U)
    (hs : IsStandardOver f (φ '' {p | r ≤ ‖p.1‖ ∧ p.2 = 0})) :
    HasRegularEnds (𝓡∂ 4) (fun l (y : U) => (invFun φ (f y)).2 l)
      (fun y => (invFun φ (f y)).1 0) r := by
  have hQ : ∀ y : U, ContMDiffAt (𝓡∂ 4) ((𝓡 1).prod (𝓡 3)) ∞ (fun y => invFun φ (f y)) y :=
    fun y => hφ.contMDiffAt_invFun_comp (hf y y.2) (hU y y.2)
  have h1 : ∀ y : U, ContMDiffAt (𝓡∂ 4) (𝓡 1) ∞ (fun y => (invFun φ (f y)).1) y := fun y =>
    contMDiffAt_fst.comp y.1 (hQ y)
  have h2 : ∀ y : U, ContMDiffAt (𝓡∂ 4) (𝓡 3) ∞ (fun y => (invFun φ (f y)).2) y := fun y =>
    contMDiffAt_snd.comp y.1 (hQ y)
  have hφQ : ∀ y : U, φ (invFun φ (f y)) = f y := fun y => invFun_eq (hU y y.2)
  have hend : ∀ y ∈ zeroSet (fun l (y : U) => (invFun φ (f y)).2 l),
      r ≤ |(invFun φ (f y)).1 0| → f y ∈ φ '' {p | r ≤ ‖p.1‖ ∧ p.2 = 0} := fun y hy hr =>
    ⟨_, ⟨(norm_eq_abs_apply _).symm ▸ hr, PiLp.ext hy⟩, hφQ y⟩
  refine ⟨fun y _ => (contMDiffAt_opens_apply (h1 y) 0).1, fun R => ?_, fun x hx y hy hr he => ?_,
    fun y hy hr v hv hv' => ?_⟩
  · have h3 : IsCompact (f ⁻¹' (φ '' (Metric.closedBall 0 R ×ˢ {0}))) :=
      ((((isCompact_closedBall _ _).prod isCompact_singleton).image
        hφ.isLocalDiffeomorph.contMDiff.continuous).isClosed.preimage f.continuous).isCompact
    rw [Subtype.isCompact_iff]
    convert h3 using 1
    ext y
    constructor
    · rintro ⟨y, ⟨hy, hr⟩, rfl⟩
      exact ⟨_, ⟨by rwa [mem_closedBall_zero_iff, norm_eq_abs_apply], PiLp.ext hy⟩, hφQ y⟩
    · rintro ⟨p, ⟨h3, h4⟩, h5⟩
      have hy : f y ∈ φ '' {p : CellModel 1 3 | p.2 = 0} := ⟨p, h4, h5⟩
      refine ⟨⟨y, hfU hy⟩, ⟨(hφ.mem_zeroSet_iff hU _).2 hy, ?_⟩, rfl⟩
      show |(invFun φ (f y)).1 0| ≤ R
      rwa [← h5, leftInverse_invFun hφ.injective p, ← norm_eq_abs_apply, ← mem_closedBall_zero_iff]
  · refine Subtype.ext (hs.injOn (hend x hx hr) (hend y hy (he ▸ hr)) ?_)
    rw [← hφQ x, ← hφQ y]
    refine congrArg φ (Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun l => (hx l).trans (hy l).symm))
    rw [Subsingleton.elim i 0]
    exact he
  · have hQy : IsLocalDiffeomorphAt (𝓡∂ 4) ((𝓡 1).prod (𝓡 3)) ∞ (fun y => invFun φ (f y)) y :=
      (hs.isLocalDiffeomorphAt (hend y hy hr)).comp _ _
        (hφQ y ▸ hφ.isLocalDiffeomorphAt_invFun (invFun φ (f y)))
    refine (hQy.mfderivToContinuousLinearEquiv (by simp)).map_eq_zero_iff.1 ?_
    show mfderiv (𝓡∂ 4) ((𝓡 1).prod (𝓡 3))
      (fun y => ((invFun φ (f y)).1, (invFun φ (f y)).2)) y v = 0
    rw [mfderiv_prodMk ((h1 y).mdifferentiableAt (by simp)) ((h2 y).mdifferentiableAt (by simp))]
    refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun l => ?_)
    · rw [Subsingleton.elim i 0]
      exact ((contMDiffAt_opens_apply (h1 y) 0).2 v).symm.trans hv'
    · exact ((contMDiffAt_opens_apply (h2 y) l).2 v).symm.trans (hv l)

end IsCellTube

/-- **A connected part over an arc is an arc.** -/
theorem exists_isDiscFibre_arc {φ : CellModel 1 3 → N.carrier} (hφ : IsCellTube N φ)
    (hs : IsStandardOver f (φ '' {p | r ≤ ‖p.1‖ ∧ p.2 = 0}))
    (hf : ∀ y, f y ∈ φ '' {p | p.2 = 0} → (∀ᶠ z in 𝓝 y, ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ f z) ∧
      Surjective (mfderiv (𝓡∂ 4) (𝓡 3) (fun y => (invFun φ (f y)).2) y))
    (hc : IsPreconnected (f ⁻¹' (φ '' {p | p.2 = 0}))) : ∃ σ, IsDiscFibre f φ σ := by
  let U : TopologicalSpace.Opens M.carrier :=
    ⟨f ⁻¹' range φ ∩ {y | ∀ᶠ z in 𝓝 y, ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ f z},
      (hφ.isOpen_range.preimage f.continuous).inter isOpen_setOfPred_eventually_nhds⟩
  have hU : ∀ y ∈ U, f y ∈ range φ := fun y hy => hy.1
  have hfU : f ⁻¹' (φ '' {p | p.2 = 0}) ⊆ U := fun y hy => ⟨image_subset_range _ _ hy, (hf y hy).1⟩
  have hfs : ∀ y ∈ U, ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ f y := fun y hy => hy.2.self_of_nhds
  have hZ := hφ.mem_zeroSet_iff hU
  -- a point over an end
  set R := max r 1
  have hR : 0 < R := by positivity
  obtain ⟨b, hb⟩ := hs.subset_range ⟨(EuclideanSpace.single 0 R, 0), ⟨by
    rw [PiLp.norm_single]
    exact (le_max_left _ _).trans (le_abs_self R), rfl⟩, rfl⟩
  have hbφ : f b ∈ φ '' {p | p.2 = 0} := ⟨_, rfl, hb.symm⟩
  have hbR : R ≤ |(invFun φ (f b)).1 0| := by
    rw [hb, leftInverse_invFun hφ.injective, PiLp.single_eq_same]
    exact le_abs_self R
  obtain ⟨σ, hσ, hσi, hσd, hσr, R', hR'⟩ := (hφ.isRegularZeroSet hU hfs fun y hy =>
    (hf y hy).2).exists_arc (M.orientation.restrictOpens U) (hφ.hasRegularEnds hU hfs hfU
      (hs.mono (image_mono fun p hp => ⟨(le_max_left _ _).trans hp.1, hp.2⟩))) hR
        ((hZ ⟨b, hfU hbφ⟩).2 hbφ) hbR
  have hσ0 : ∀ t, f (σ t) ∈ φ '' {p | p.2 = 0} := fun t =>
    (hZ _).1 (connectedComponentIn_subset _ _ (hσr ▸ mem_range_self t))
  let π : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hπ : ∀ x, EuclideanSpace.single 0 (π x) = x := fun x => PiLp.ext fun i => by
    rw [Subsingleton.elim i 0, PiLp.single_eq_same]
    rfl
  have hπi : Injective π := LeftInverse.injective hπ
  refine ⟨fun x => σ (π x), contMDiff_subtype_val.comp (hσ.comp π.contMDiff),
    Subtype.val_injective.comp (hσi.comp hπi), fun x => ?_, ?_, fun x => (hf _ (hσ0 _)).1,
    fun x => (hf _ (hσ0 _)).2, R', fun x hx => ?_⟩
  · have h3 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 4) σ (π x) := hσ.mdifferentiableAt (by simp)
    have h4 : MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) (Subtype.val : U → M.carrier) (σ (π x)) :=
      (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
    have h5 := (h4.hasMFDerivAt.comp x (h3.hasMFDerivAt.comp x π.hasMFDerivAt)).mfderiv
    have h6 : Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (Subtype.val : U → M.carrier) (σ (π x))) := by
      rw [Manifold.mfderiv_opens_subtype_val]
      exact injective_id
    exact h5 ▸ h6.comp ((hσd (π x)).comp hπi)
  · refine Subset.antisymm (range_subset_iff.2 fun x => hσ0 _) fun y hy => ?_
    have hc' : IsPreconnected (zeroSet (fun l (y : U) => (invFun φ (f y)).2 l)) := by
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
      convert hc using 1
      exact Subset.antisymm (by rintro _ ⟨y, hy, rfl⟩; exact (hZ y).1 hy) fun y hy =>
        ⟨⟨y, hfU hy⟩, (hZ _).2 hy, rfl⟩
    obtain ⟨t, ht⟩ := hσr.superset (hc'.subset_connectedComponentIn ((hZ ⟨b, hfU hbφ⟩).2 hbφ)
      subset_rfl ((hZ ⟨y, hfU hy⟩).2 hy))
    refine ⟨EuclideanSpace.single 0 t, ?_⟩
    show (σ (π (EuclideanSpace.single 0 t)) : M.carrier) = y
    rw [show π (EuclideanSpace.single 0 t) = t by simp [π], ht]
  · obtain ⟨p, hp, he⟩ := hσ0 (π x)
    have h1 := hR' (π x) (by rwa [← show ‖x‖ = |π x| from norm_eq_abs_apply x])
    rw [← he, leftInverse_invFun hφ.injective p] at h1
    rw [← he]
    refine congrArg φ (Prod.ext ?_ hp)
    rw [← hπ x, ← h1]
    exact (hπ p.1).symm

end HandleCalculus.Gompf
