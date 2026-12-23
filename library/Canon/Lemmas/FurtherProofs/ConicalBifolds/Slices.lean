/-
The slices of a bifold in normal coordinates.
-/
import Canon.Lemmas.GaugeAnalysis.ExcisionSingularPlane
import Canon.Lemmas.GaugeAnalysis.TwistedLinkAtlas.Conical
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Atlas
import Canon.Lemmas.FurtherProofs.ConicalBifolds.ConicalIso
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Equations
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FreePoints

/-!
# Slices of bifolds in normal coordinates

If the product of the line and a bifold is in normal coordinates along the singular set, then so is
the bifold.

## Main results

* `FurtherProofs.ConicalBifolds.isConicalAt_of_isRootAt`: equations with square roots.
* `FurtherProofs.ConicalBifolds.isConicalAt_of_isIsoAt_atlas`
-/

open scoped Manifold ContDiff Topology
open Filter Function InstantonWeb Module
open GaugeAnalysis.WebProductCylinder (atlas)

namespace FurtherProofs.ConicalBifolds

open Orbifold GaugeAnalysis.Excision GaugeAnalysis.WebAtlas

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H H' : Type*}
  [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {M W : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace W] [ChartedSpace H' W] [IsManifold J ∞ W]
  {K : Set M} {R : Set W}

private theorem lineSquare_eq (v : Coord 3) : lineSquare v = GaugeAnalysis.WebAtlas.sq v :=
  FlatModel.coord_ext fun k => by
    fin_cases k <;> simp [lineSquare, GaugeAnalysis.TwistedLinkAtlas.sq_eq_pt, spacePart_zero,
      spacePart_one, spacePart_two, FarTopology.Excision.PlaneModel.square, timeCons_one,
      timeCons_two, timeCons_three, mul_assoc]

private theorem lineSquare_zero : lineSquare 0 = 0 := by
  simp [lineSquare_eq, GaugeAnalysis.WebAtlas.sq]

/-- Space with a singular line is in normal coordinates. -/
private theorem isConicalAt_singularLineAtlas : singularLineAtlas.IsConicalAt 0 := by
  have h : ({k ∈ singularLineAtlas.axes () | (0 : Coord 3) k = 0} : Finset (Fin 3)) = {1, 2} :=
    Finset.filter_true_of_mem fun k _ => rfl
  exact ⟨(), id, id, GaugeAnalysis.WebAtlas.sq, trivial, lineSquare_zero,
    (Diffeomorph.refl _ _ _).isLocalDiffeomorph _, (Diffeomorph.refl _ _ _).isLocalDiffeomorph _,
    h ▸ GaugeAnalysis.TwistedLinkAtlas.isSquareAcross_sq, .of_forall lineSquare_eq⟩

/-- A bifold is in normal coordinates where an equation of the singular set has a square root. -/
theorem isConicalAt_of_isRootAt {A : BifoldAtlas 3 I M K} {i : A.Index} {x : Coord 3}
    (hx : x ∈ A.domain i) {f : M → ℂ} {r : Coord 3 → ℂ} (hE : finrank ℝ E = 3)
    (h : IsRootAt 𝓘(ℝ, Coord 3) I (A.chart i) f r x)
    (hf : ∀ᶠ y in 𝓝 (A.chart i x), ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f y) (hf0 : f (A.chart i x) = 0)
    (hf' : Surjective (mfderiv I 𝓘(ℝ, ℂ) f (A.chart i x))) : A.IsConicalAt (A.chart i x) := by
  have hn : finrank ℝ E = finrank ℝ ℝ + 2 := by rw [hE, finrank_self]
  obtain ⟨t, ht, ht'⟩ := exists_coordinates (T := ℝ) hn hf'
  have hΦ := isLocalDiffeomorphAt_prodMk hn hf ht ht'
  have hΨ := h.isLocalDiffeomorphAt (by simp) (hf.self_of_nhds.mdifferentiableAt (by simp)) ht ht'
  have hr0 : r x = 0 := by
    have h1 := h.eventually_sq.self_of_nhds
    rwa [hf0, sq_eq_zero_iff] at h1
  -- the coordinates of space, read in those of the bifold and of the manifold
  let L : Coord 3 → ℂ × ℝ := fun v => ((split v).2, t (A.chart i x) + (split v).1)
  have hL : IsLocalDiffeomorphAt 𝓘(ℝ, Coord 3) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) ∞ L 0 := by
    have h1 := split.hasFDerivAt (x := (0 : Coord 3))
    refine isLocalDiffeomorphAt_prodMk (by simp)
      (.of_forall fun v => (contDiff_snd.comp split.contDiff).contMDiff v)
      (.of_forall fun v => (contDiff_const.add (contDiff_fst.comp split.contDiff)).contMDiff v)
      fun v h2 h3 => ?_
    rw [mfderiv_eq_fderiv] at h2 h3
    exact split.injective (Prod.ext
      ((DFunLike.congr_fun (h1.fst.const_add (t (A.chart i x))).fderiv v).symm.trans h3)
      ((DFunLike.congr_fun h1.snd.fderiv v).symm.trans h2))
  have hL0 : L 0 = (f (A.chart i x), t (A.chart i x)) := by simp [L, hf0]
  have hL0' : L 0 = (r x, (t ∘ A.chart i) x) := by simp [L, hr0]
  have hΨ0 : hΨ.localInverse (L 0) = x := by
    rw [hL0']
    exact hΨ.localInverse_eventuallyEq_left.self_of_nhds
  have hΦ0 : hΦ.localInverse (L 0) = A.chart i x := by
    rw [hL0]
    exact hΦ.localInverse_eventuallyEq_left.self_of_nhds
  have hψ : IsLocalDiffeomorphAt 𝓘(ℝ, Coord 3) 𝓘(ℝ, Coord 3) ∞ (hΨ.localInverse ∘ L) 0 :=
    hL.comp (hg := by rw [hL0']; exact hΨ.localInverse_isLocalDiffeomorphAt)
  have hφ : IsLocalDiffeomorphAt 𝓘(ℝ, Coord 3) I ∞ (hΦ.localInverse ∘ L) 0 :=
    hL.comp (hg := by rw [hL0]; exact hΦ.localInverse_isLocalDiffeomorphAt)
  have key : singularLineAtlas.IsIsoAt A (hΦ.localInverse ∘ L) 0 := by
    refine ⟨(), i, hΨ.localInverse ∘ L, 0, trivial, lineSquare_zero, ?_, hψ, ?_⟩
    · rwa [comp_apply, hΨ0]
    · have h1 := hψ.contMDiffAt.continuousAt.tendsto
      have h2 := h.eventually_contMDiffAt_proj.self_of_nhds.continuousAt.tendsto
      have h3 := hL.contMDiffAt.continuousAt.tendsto
      rw [comp_apply, hΨ0] at h1
      rw [hL0'] at h3
      filter_upwards [h1.eventually h.eventually_sq,
        h3.eventually hΨ.localInverse_eventuallyEq_right,
        h1.eventually (h2.eventually hΦ.localInverse_eventuallyEq_left)] with y h4 h5 h6
      have h7 : split (lineSquare y) = ((split y).1, (split y).2 ^ 2) := by
        rw [lineSquare_eq, GaugeAnalysis.WebAtlas.sq, split.apply_symm_apply]
      refine h6.symm.trans (congrArg hΦ.localInverse (Prod.ext ?_ ?_))
      · exact h4.symm.trans ((congrArg (fun q => q.1 ^ 2) h5).trans (congrArg Prod.snd h7).symm)
      · exact (congrArg Prod.snd h5).trans (congrArg (fun q => _ + q.1) h7).symm
  have h1 := key.isConicalAt hφ ⟨rfl, rfl⟩ isConicalAt_singularLineAtlas
  rwa [comp_apply, hΦ0] at h1

/-- **The slices of a bifold in normal coordinates** are in normal coordinates. -/
theorem isConicalAt_of_isIsoAt_atlas {A : BifoldAtlas 3 I M K} {B : BifoldAtlas 4 J W R}
    {c : ℝ × M → W} {t : ℝ} {p : M} (hp : p ∈ K) (hK : ∃ v : M → ℂ,
      (∀ᶠ x in 𝓝 p, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ v x ∧ (v x = 0 ↔ x ∈ K)) ∧
        Function.Surjective (mfderiv I 𝓘(ℝ, ℂ) v p))
    (hc : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod I) J ∞ c (t, p)) (h : (atlas A).IsIsoAt B c (t, p))
    (hB : B.IsConicalAt (c (t, p))) : A.IsConicalAt p := by
  have h1 : (atlas A).IsConicalAt (t, p) := by
    have h2 := (h.symm hc.localInverse_eventuallyEq_left).isConicalAt
      hc.localInverse_isLocalDiffeomorphAt (h.mem ⟨trivial, hp⟩) hB
    have h3 : hc.localInverse (c (t, p)) = (t, p) := hc.localInverse_eventuallyEq_left.self_of_nhds
    rwa [h3] at h2
  obtain ⟨v, hv, hv'⟩ := hK
  obtain ⟨U, f, hU, hpU, hf0, hf, hr⟩ := exists_equation (A := atlas A) (p := (t, p))
    ⟨trivial, hp⟩ h1 (w := v ∘ Prod.snd) (by
      filter_upwards [continuousAt_snd.eventually hv] with y hy
      exact ⟨hy.1.comp y contMDiffAt_snd, hy.2.trans (and_iff_right trivial).symm⟩) (by
      rw [mfderiv_comp (t, p) (hv.self_of_nhds.1.mdifferentiableAt (by simp)) mdifferentiableAt_snd,
        mfderiv_snd]
      exact hv'.comp Prod.snd_surjective)
  -- the chart of the bifold and of its product with the line
  obtain ⟨i, x, hx, rfl⟩ := A.exists_chart p
  let σ : ℝ × Coord 3 → Coord 4 := fun q => CylinderModel.joinTime q.1 q.2
  have hσ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) 𝓘(ℝ, Coord 4) ∞ σ := by
    have h2 := CylinderModel.contDiff_joinTime.contMDiff
    rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h2
  have hσA (q : ℝ × Coord 3) : (atlas A).chart (none, i) (σ q) = (q.1, A.chart i q.2) :=
    Prod.ext rfl (congrArg (A.chart i) (GaugeAnalysis.WebProductCylinder.spaceProj_joinTime q.1 q.2))
  obtain ⟨r, hr⟩ := hr (none, i) (σ (t, x))
    ⟨trivial, by rwa [GaugeAnalysis.WebProductCylinder.spaceProj_joinTime]⟩ (by rwa [hσA])
  let S : Coord 3 → Coord 4 := fun y => σ (t, y)
  have hS : ContMDiff 𝓘(ℝ, Coord 3) 𝓘(ℝ, Coord 4) ∞ S :=
    hσ.comp (contMDiff_const.prodMk contMDiff_id)
  have hSA : (atlas A).chart (none, i) ∘ S = (fun y => (t, y)) ∘ A.chart i :=
    funext fun y => hσA (t, y)
  have hSx := hS.continuous.continuousAt (x := x)
  have hA : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, Coord 3) I ∞ (A.chart i) y := by
    filter_upwards [hSx.eventually hr.eventually_contMDiffAt_proj] with y hy
    have h2 := hy.comp y hS.contMDiffAt
    rw [hSA] at h2
    exact h2.snd
  refine isConicalAt_of_isRootAt (f := fun y => f (t, y)) (r := r ∘ S) hx ?_
    ⟨hA, ?_, ?_, fun v hv hv' => ?_⟩ ?_ hf0 fun c => ?_
  · have h2 := h1.finrank_eq
    rw [finrank_euclideanSpace_fin, finrank_prod, finrank_self] at h2
    lia
  · filter_upwards [hSx.eventually hr.eventually_contMDiffAt] with y hy
    exact hy.comp y hS.contMDiffAt
  · filter_upwards [hSx.eventually hr.eventually_sq] with y hy
    rw [comp_apply, hy, hσA]
  · have h2 := hS.mdifferentiableAt (x := x) (by simp)
    have h3 := mfderiv_comp x (g := (atlas A).chart (none, i))
      (hr.eventually_contMDiffAt_proj.self_of_nhds.mdifferentiableAt (by simp)) h2
    have h4 := mfderiv_comp x (g := r)
      (hr.eventually_contMDiffAt.self_of_nhds.mdifferentiableAt (by simp)) h2
    have h5 := mfderiv_comp x (g := fun y : M => (t, y)) (I' := I) (I'' := 𝓘(ℝ, ℝ).prod I)
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
      (hA.self_of_nhds.mdifferentiableAt (by simp))
    have h6 : mfderiv 𝓘(ℝ, Coord 3) 𝓘(ℝ, Coord 4) S x v = 0 := by
      refine hr.eq_zero _ ?_ ((DFunLike.congr_fun h4 v).symm.trans hv')
      rw [hSA] at h3
      exact (DFunLike.congr_fun (h3.symm.trans h5) v).trans ((congrArg (mfderiv I
        (𝓘(ℝ, ℝ).prod I) (fun y : M => (t, y)) (A.chart i x)) hv).trans (map_zero _))
    have h7 := (CylinderModel.spaceProj.hasFDerivAt (x := S x)).comp x
      (mdifferentiableAt_iff_differentiableAt.1 h2).hasFDerivAt
    have h8 : CylinderModel.spaceProj ∘ S = id :=
      funext (GaugeAnalysis.WebProductCylinder.spaceProj_joinTime t)
    rw [h8] at h7
    rw [mfderiv_eq_fderiv] at h6
    exact (DFunLike.congr_fun ((hasFDerivAt_id x).unique h7) v).trans
      ((congrArg CylinderModel.spaceProj h6).trans (map_zero _))
  · filter_upwards [(Continuous.prodMk_right t).continuousAt.eventually (hU.mem_nhds hpU)] with y hy
    exact (hf _ hy).1.comp y (contMDiffAt_const.prodMk contMDiffAt_id)
  · have h2 := (hf _ hpU).1.mdifferentiableAt (by simp)
    have h3 := mfderiv_comp (A.chart i x) (g := f) (f := fun y : M => (t, y)) h2
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    have h4 := mfderiv_comp t (g := f) (f := fun s : ℝ => (s, A.chart i x)) h2
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
    rw [mfderiv_prod_right] at h3
    rw [mfderiv_prod_left] at h4
    -- the derivative in the time is zero
    have h5 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (f ∘ fun s : ℝ => (s, A.chart i x)) t = 0 := by
      have h6 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord 4) ∞ fun s : ℝ => σ (s, x) :=
        hσ.comp (contMDiff_id.prodMk contMDiff_const)
      have h7 : HasDerivAt (fun s : ℝ => r (σ (s, x))) _ t :=
        (mdifferentiableAt_iff_differentiableAt.1 ((hr.eventually_contMDiffAt.self_of_nhds.comp t
          h6.contMDiffAt).mdifferentiableAt (by simp))).hasDerivAt
      have h8 : r (σ (t, x)) = 0 := by
        have h9 := hr.eventually_sq.self_of_nhds
        rwa [hσA, hf0, sq_eq_zero_iff] at h9
      have h9 := (h7.pow 2).hasFDerivAt.congr_of_eventuallyEq
        (f₁ := f ∘ fun s : ℝ => (s, A.chart i x)) (by
          filter_upwards [h6.continuous.continuousAt.eventually hr.eventually_sq] with s hs
          rw [comp_apply, ← hσA (s, x), ← hs]
          rfl)
      rw [mfderiv_eq_fderiv, h9.fderiv, h8]
      simp
      rfl
    obtain ⟨w, hw⟩ := (hf _ hpU).2 c
    refine ⟨w.2, (DFunLike.congr_fun h3 w.2).trans ?_⟩
    let D : ℝ × E →L[ℝ] ℂ := mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) f (t, A.chart i x)
    have h6 : D (w.1, 0) = 0 := DFunLike.congr_fun (h4.symm.trans h5) w.1
    have h7 : D w = D (w.1, 0) + D (0, w.2) :=
      (congrArg D (Prod.fst_add_snd (M := ℝ) (N := E) w).symm).trans (map_add D _ _)
    rw [h6, zero_add] at h7
    exact h7.symm.trans hw

end FurtherProofs.ConicalBifolds
