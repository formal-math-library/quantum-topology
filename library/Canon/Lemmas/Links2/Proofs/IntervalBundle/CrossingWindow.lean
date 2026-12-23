import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.DiscChange
import Canon.Published2.LinkProjection.CrossingChart

/-!
# Crossings in windows of an interval bundle

Let `p : M → F` be an interval bundle over a surface.  The proofs look at a crossing of a link in a
window of the bundle, with `Canon.FibreWindow.IsCrossingWindow`: in the coordinates of the window
the link is two strands over the axes of the plane, the one over the first axis being higher at the
centre.  The official version is `Published2.LinkProjection.IsCrossingChart`, for vertical
coordinates over a chart of the surface.  The official strands are smooth and those of the proofs
continuous, which is the same for links with immersed shadow.

## Main results

* `isVerticalChart_windowChart`, `exists_window`: windows and vertical coordinates over charts are
  the same.
* `isCrossingWindow_iff`: in a window both notions of a crossing agree, for every link with immersed
  shadow.
* `exists_isCrossingWindow`: every official crossing is one in a window.
-/

noncomputable section

open Set Filter Function Module Topology
open Canon Canon.Skein
open scoped Manifold ContDiff

namespace Published2.Links.IntervalBundle

/-- A function is smooth if a smooth curve of nonzero speed runs along its graph. -/
theorem contDiffAt_of_graph {u z h : ℝ → ℝ} {t : ℝ} (hu : ContDiffAt ℝ ∞ u t)
    (hz : ContDiffAt ℝ ∞ z t) (hd : deriv u t ≠ 0) (he : ∀ᶠ s in 𝓝 t, z s = h (u s)) :
    ContDiffAt ℝ ∞ h (u t) := by
  have hL := (hu.differentiableAt (by simp)).hasDerivAt.hasFDerivAt_equiv hd
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hs := hu.hasStrictFDerivAt' hL hn
  have hi : hs.localInverse _ _ _ (u t) = t := hs.localInverse_apply_image
  refine ((show ContDiffAt ℝ ∞ z (hs.localInverse _ _ _ (u t)) by rwa [hi]).comp (u t)
    (hu.to_localInverse hL hn)).congr_of_eventuallyEq ?_
  have ht : Tendsto (hs.localInverse _ _ _) (𝓝 (u t)) (𝓝 t) := by
    have := (hu.to_localInverse hL hn).continuousAt.tendsto
    rwa [show hu.localInverse hL hn (u t) = t from hi] at this
  filter_upwards [hs.eventually_right_inverse, ht.eventually he] with y hy hy'
  exact (hy'.trans (congrArg h hy)).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]

section Heights

variable {o : ManifoldOrientation J M} {p : M → F} {W : FibreWindow I o p}

/-- The inverse of the coordinates of a window is smooth. -/
theorem contMDiffAt_invFun_space (q : EuclideanSpace ℝ (Fin 3)) :
    ContMDiffAt J (𝓡 3) ∞ (invFun W.space) (W.space q) := by
  have h : IsLocalDiffeomorphAt (𝓡 3) J ∞ W.space q :=
    _root_.Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (.of_forall fun _ => W.isPositiveEmbedding.2.1.contMDiffAt)
      (W.isPositiveEmbedding.bijective_mfderiv q)
  refine h.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [h.localInverse_open_source.mem_nhds h.localInverse_mem_source] with y hy
  conv_lhs => rw [← h.localInverse_right_inv hy]
  exact leftInverse_invFun W.isPositiveEmbedding.1.injective _

/-- A height over an axis of a window is smooth if a link with immersed shadow runs along its
graph. -/
theorem contDiff_height {L : Canon.FramedLink J M} (hL : ∀ i t, L.shadowVelocity I p i t ≠ 0)
    {k l : Fin 3} (hkl : k = 0 ∧ l = 1 ∨ k = 1 ∧ l = 0) {h : ℝ → ℝ}
    {A : Set (EuclideanSpace ℝ (Fin 3))} (hA : IsClosed A)
    (hAh : ∀ q ∈ A, q l = 0 → q 2 ≠ h (q k))
    (hset : L.image ∩ p ⁻¹' range W.base = W.space '' ({q | q l = 0 ∧ q 2 = h (q k)} ∪ A)) :
    ContDiff ℝ ∞ h := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  obtain ⟨q, rfl, hl, h2⟩ : ∃ q : EuclideanSpace ℝ (Fin 3), q k = x ∧ q l = 0 ∧ q 2 = h x := by
    rcases hkl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨!₂[x, 0, h x], rfl, rfl, rfl⟩, ⟨!₂[0, x, h x], rfl, rfl, rfl⟩]
  have hinj := W.isPositiveEmbedding.1.injective
  obtain ⟨i, t, ht⟩ := FramedLink.mem_image_iff.1 (hset.symm.subset ⟨q, .inl ⟨hl, h2⟩, rfl⟩).1
  set γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => invFun W.space (L.curve i s) with hγ
  have hγt : γ t = q := by rw [hγ]; simp only [ht]; exact leftInverse_invFun hinj q
  have hs : ContDiffAt ℝ ∞ γ t := by
    have h1 : ContMDiffAt J (𝓡 3) ∞ (invFun W.space) (L.curve i t) := by
      rw [ht]; exact contMDiffAt_invFun_space q
    exact (h1.comp t (L.contMDiff_curve i t)).contDiffAt
  have hc : ∀ᶠ s in 𝓝 t, W.space (γ s) = L.curve i s := by
    have hr : range W.space ∈ 𝓝 (L.curve i t) :=
      ht ▸ W.isPositiveEmbedding.1.isOpen_range.mem_nhds ⟨q, rfl⟩
    filter_upwards [(L.contMDiff_curve i).continuous.continuousAt.eventually_mem hr] with s hs
    exact invFun_eq hs
  have hAq : q ∉ A := fun hq => hAh q hq hl h2
  have hg : ∀ᶠ s in 𝓝 t, γ s l = 0 ∧ γ s 2 = h (γ s k) := by
    filter_upwards [hc, hs.continuousAt.eventually_mem (hA.isOpen_compl.mem_nhds
      (show γ t ∈ Aᶜ by rwa [hγt]))] with s hs hsA
    obtain ⟨q', hq', he⟩ := hset.subset
      ⟨FramedLink.mem_image_iff.2 ⟨i, s, rfl⟩, hs ▸ ⟨_, (W.proj_space (γ s)).symm⟩⟩
    obtain rfl := hinj (he.trans hs.symm)
    exact hq'.resolve_right hsA
  have hd : ∀ j, HasDerivAt (fun s => γ s j) (deriv γ t j) t := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t
      (hs.differentiableAt (by simp)).hasDerivAt
  have hsj : ∀ j, ContDiffAt ℝ ∞ (fun s => γ s j) t := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp t hs
  have hdl : deriv γ t l = 0 :=
    (hd l).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (hg.mono fun s hs => hs.1))
  rw [← hγt]
  refine contDiffAt_of_graph (hsj k) (hsj 2) (fun hk => hL i t ?_) (hg.mono fun s hs => hs.2)
  rw [(hd k).deriv] at hk
  have hpl : HasDerivAt (fun s => planeProj (γ s)) 0 t := by
    have h01 : deriv γ t 0 = 0 ∧ deriv γ t 1 = 0 := by
      rcases hkl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨hk, hdl⟩, ⟨hdl, hk⟩]
    have := (hd 0).prodMk (hd 1)
    rwa [h01.1, h01.2] at this
  have he : (fun s => p (L.curve i s)) =ᶠ[𝓝 t] fun s => W.base (planeProj (γ s)) :=
    hc.mono fun s hs => by simp only [← W.proj_space, hs]
  have hb := ((W.isSurfaceWindow.1.mdifferentiable (by simp) (planeProj (γ t))).hasMFDerivAt.comp t
    hpl.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq he
  exact (congrArg (fun A : ℝ →L[ℝ] E => A 1) hb.mfderiv).trans
    ((congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) I W.base _) (smul_zero (1 : ℝ))).trans (map_zero _))

end Heights

variable {o : Manifold.Orientation J M} {p : M → F} [FiniteDimensional ℝ E]

/-- The plane with its two coordinates. -/
def planeHomeomorph : ℝ × ℝ ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun z := !₂[z.1, z.2]
  invFun v := (v 0, v 1)
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The chart of the surface under a window. -/
def windowChart (W : FibreWindow I o.toOther p) (hE : finrank ℝ E = 2) :
    OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)) :=
  ((W.isSurfaceWindow.isOpenEmbedding hE).toOpenPartialHomeomorph W.base).symm.trans
    planeHomeomorph.toOpenPartialHomeomorph

/-- The window and the chart under it cover the same part of the surface. -/
theorem windowChart_source (W : FibreWindow I o.toOther p) (hE : finrank ℝ E = 2) :
    (windowChart W hE).source = range W.base := by
  simp [windowChart]

/-- The coordinates of a window are official vertical coordinates over the chart under it. -/
theorem isVerticalChart_windowChart (W : FibreWindow I o.toOther p) (hE : finrank ℝ E = 2) :
    Export.IsVerticalChart o p (windowChart W hE) W.space := by
  have hpos := W.isPositiveEmbedding
  refine ⟨by ext x; simp [windowChart], hpos.2.1, ?_, hpos.1.injective, fun q => ?_, fun q => ?_,
    fun x _ hx => ?_⟩
  · rw [← Manifold.Orientation.preserves_toOther_iff, Manifold.Orientation.toOther_euclidean]
    exact hpos.isOrientationPreserving
  · exact (hpos.2.1.mdifferentiable (by simp) q).isInteriorPoint_of_surjective_mfderiv
      (hpos.bijective_mfderiv q).2 BoundarylessManifold.isInteriorPoint
  · rw [W.proj_space]
    rfl
  · rwa [W.range_space, ← windowChart_source W hE]

omit [FiniteDimensional ℝ E] in
/-- The two strands of a crossing in a window, as curves. -/
theorem image_strands (W : FibreWindow I o.toOther p) (f g : ℝ → ℝ) :
    W.space '' ({q | q 1 = 0 ∧ q 2 = f (q 0)} ∪ {q | q 0 = 0 ∧ q 2 = g (q 1)}) =
      (range fun x => W.space !₂[x, 0, f x]) ∪ range fun y => W.space !₂[0, y, g y] := by
  rw [image_union]
  congr 1 <;> ext y <;> constructor
  · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
    exact ⟨q 0, congrArg W.space (by ext i; fin_cases i <;> simp [h1, h2])⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, ⟨rfl, rfl⟩, rfl⟩
  · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
    exact ⟨q 1, congrArg W.space (by ext i; fin_cases i <;> simp [h1, h2])⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, ⟨rfl, rfl⟩, rfl⟩

/-- **Crossings in a window agree**: a link with immersed shadow is a crossing in a window exactly
when the coordinates of the window show the official standard picture of a crossing. -/
theorem isCrossingWindow_iff (W : FibreWindow I o.toOther p) (hE : finrank ℝ E = 2)
    {L : Canon.FramedLink J M} (hL : ∀ i t, L.shadowVelocity I p i t ≠ 0) :
    W.IsCrossingWindow L ↔
      LinkProjection.IsCrossingChart o p L.image (windowChart W hE) W.space := by
  rw [LinkProjection.IsCrossingChart, windowChart_source]
  refine ⟨fun ⟨f, g, hf, hg, hfg, h⟩ => ⟨isVerticalChart_windowChart W hE, f, g, ?_, ?_, hfg,
    h.trans (image_strands W f g)⟩, fun ⟨_, f, g, hf, hg, hfg, h⟩ => ⟨f, g, hf.continuous,
      hg.continuous, hfg, h.trans (image_strands W f g).symm⟩⟩
  · refine contDiff_height (A := {q | q 0 = 0 ∧ q 2 = g (q 1)}) hL (.inl ⟨rfl, rfl⟩) ?_
      (fun q ⟨h0, h2⟩ h1 h2' => ?_) h
    · exact (isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_eq (by fun_prop) (hg.comp (by fun_prop)))
    · rw [h2, h0, h1] at h2'
      exact hfg.ne h2'
  · refine contDiff_height (A := {q | q 1 = 0 ∧ q 2 = f (q 0)}) hL (.inr ⟨rfl, rfl⟩) ?_
      (fun q ⟨h1, h2⟩ h0 h2' => ?_) (h.trans (congrArg _ (union_comm _ _)))
    · exact (isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_eq (by fun_prop) (hf.comp (by fun_prop)))
    · rw [h2, h0, h1] at h2'
      exact hfg.ne' h2'

/-- Official vertical coordinates of a submersion are those of a window, if the three-manifold has
no boundary. -/
theorem exists_window [BoundarylessManifold J M] (hp : IsLineFibred I J p) (hE : finrank ℝ E = 2)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (h : Export.IsVerticalChart o p e ψ) : ∃ W : FibreWindow I o.toOther p,
      W.space = ψ ∧ (∀ z, W.base z = e.symm !₂[z.1, z.2]) ∧ range W.base = e.source := by
  obtain ⟨het, hs, ho, hi, hint, hpr, hran⟩ := h
  have hpos : IsPositiveEmbedding o.toOther ψ := by
    refine isPositiveEmbedding_of_isOrientationPreserving hs hi ?_
    rw [← Manifold.Orientation.toOther_euclidean, Manifold.Orientation.preserves_toOther_iff]
    exact ho
  have hbase : ∀ q, p (ψ q) = e.symm !₂[(planeProj q).1, (planeProj q).2] := hpr
  have het' : ∀ v, v ∈ e.target := fun v => het ▸ mem_univ v
  have hrange : (range fun z : ℝ × ℝ => e.symm !₂[z.1, z.2]) = e.source := by
    refine Subset.antisymm (range_subset_iff.2 fun z => e.map_target (het' _))
      fun x hx => ⟨(e x 0, e x 1), ?_⟩
    exact (congrArg e.symm (planeHomeomorph.right_inv (e x))).trans (e.left_inv hx)
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun z : ℝ × ℝ => e.symm !₂[z.1, z.2] := by
    have h0 : ContDiff ℝ ∞ fun z : ℝ × ℝ => (!₂[z.1, z.2, 0] : EuclideanSpace ℝ (Fin 3)) := by
      refine contDiff_piLp' 2 fun i => ?_
      fin_cases i
      exacts [contDiff_fst, contDiff_snd, contDiff_const]
    exact (hp.contMDiff.comp (hs.comp h0.contMDiff)).congr fun z => (hbase !₂[z.1, z.2, 0]).symm
  refine ⟨⟨fun z => e.symm !₂[z.1, z.2], ψ, ⟨hsm, ?_, fun z => ?_⟩, hpos, hbase, ?_⟩, rfl,
    fun _ => rfl, hrange⟩
  · exact fun z w hzw => planeHomeomorph.injective (e.symm.injOn (het' _) (het' _) hzw)
  · obtain ⟨q, rfl⟩ : ∃ q, planeProj q = z := ⟨!₂[z.1, z.2, 0], rfl⟩
    have hpd := hp.contMDiff.mdifferentiable (by simp) (ψ q)
    have hin := hpd.isInteriorPoint_of_surjective_mfderiv (hp.surjective _) (hint q)
    rw [hbase] at hin
    refine ⟨hin, ?_⟩
    have h1 := hpd.hasMFDerivAt.comp q (hs.mdifferentiable (by simp) q).hasMFDerivAt
    have h2 := (hsm.mdifferentiable (by simp) (planeProj q)).hasMFDerivAt.comp q
      (contDiff_planeProj.contMDiff.mdifferentiable (by simp) q).hasMFDerivAt
    have h3 := hasMFDerivAt_unique
      (h1.congr_of_eventuallyEq (.of_forall fun q => (hbase q).symm)) h2
    have hsurj := (hp.surjective (ψ q)).comp (hpos.bijective_mfderiv q).2
    let B : ℝ × ℝ →ₗ[ℝ] E := (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ => e.symm !₂[z.1, z.2])
      (planeProj q)).toLinearMap
    have hB : Surjective B := Surjective.of_comp (g := mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) planeProj q)
      fun v => (hsurj v).imp fun u hu => (DFunLike.congr_fun h3 u).symm.trans hu
    have hfin : finrank ℝ (ℝ × ℝ) = finrank ℝ E := by rw [hE, finrank_prod, finrank_self]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin (f := B)).2 hB
  · rw [hrange]
    refine Subset.antisymm (range_subset_iff.2 fun q => ?_)
      fun x hx => hran x BoundarylessManifold.isInteriorPoint hx
    rw [mem_preimage, hbase]
    exact e.map_target (het' _)

/-- Every official crossing of a link is a crossing in a window. -/
theorem exists_isCrossingWindow [BoundarylessManifold J M] (hp : IsLineFibred I J p)
    (hE : finrank ℝ E = 2) {L : Canon.FramedLink J M}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (h : LinkProjection.IsCrossingChart o p L.image e ψ) : ∃ W : FibreWindow I o.toOther p,
      W.space = ψ ∧ (∀ z, W.base z = e.symm !₂[z.1, z.2]) ∧ W.IsCrossingWindow L := by
  obtain ⟨W, rfl, hW, hr⟩ := exists_window hp hE h.1
  obtain ⟨-, f, g, hf, hg, hfg, h⟩ := h
  exact ⟨W, rfl, hW, f, g, hf.continuous, hg.continuous, hfg,
    (hr ▸ h).trans (image_strands W f g).symm⟩

end Published2.Links.IntervalBundle
