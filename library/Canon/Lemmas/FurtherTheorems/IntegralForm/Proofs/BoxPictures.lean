/-
Flat pictures in the coordinates of a box in the cylinder over a surface.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.ThroughLinks
import Canon.Lemmas.FurtherTheorems.IntegralForm.Proofs.BoxChart

/-!
# Flat pictures in a box

A 3-manifold with a tangle is continued by the cylinder over its surface with flat pictures of the
strands of the banded points.  In the coordinates of the half space `y ≤ 2` at one of the points the
new tangle lies in the plane, and tangles whose pictures at that point agree beyond the plane of the
coordinates agree outside them.

## Main results

* `FurtherTheorems.IntegralForm.inter_boxMap`, `FurtherTheorems.IntegralForm.diff_boxMap_subset`.
* `FurtherTheorems.IntegralForm.isPositiveFrame_strip`: the side of the third axis.
-/

noncomputable section

open BordismB Function Set Module Filter
open Canon.Skein (vertical)
open Canon.Skein.BoxAlgebra (flatPt pieceVel pieceWidth)
open Canon.Skein.LineKink (Space)
open GilmerMasbaum
open WRT (BandedPoints PointFilling)
open _root_.Skein.KRel (coreDom)
open scoped Manifold ContDiff Topology

namespace FurtherTheorems.IntegralForm

/-- In positive coordinates a strip which runs down the second axis is positive with the third
axis. -/
theorem isPositiveFrame_strip {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    {o : Manifold.Orientation (𝓡∂ 3) M} {ψ : Space → M} {x y β : ℝ}
    (hψ : MDifferentiableAt (𝓡 3) (𝓡∂ 3) ψ !₂[x, y, 0])
    (h : (Manifold.Orientation.euclidean 3).PreservesAt o ψ !₂[x, y, 0]) (hβ : 0 < β)
    {r : ℝ × ℝ → M} {σ : ℝ}
    (hr : r =ᶠ[𝓝 (σ, 0)] fun p => ψ !₂[x + β * p.2, y - (p.1 - σ), 0]) :
    Canon.IsPositiveFrame (o.toOther.orient (r (σ, 0)))
      (Canon.frameTriple finrank_euclideanSpace_fin (pieceVel (𝓡∂ 3) r σ) (pieceWidth (𝓡∂ 3) r σ)
        (mfderiv (𝓡 3) (𝓡∂ 3) ψ !₂[x, y, 0] vertical)) := by
  have h2 : Canon.IsPositiveFrame (o.toOther.orient (ψ !₂[x, y, 0]))
      (Canon.frameTriple finrank_euclideanSpace_fin
        (mfderiv (𝓡 3) (𝓡∂ 3) ψ !₂[x, y, 0] (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
        (mfderiv (𝓡 3) (𝓡∂ 3) ψ !₂[x, y, 0] (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))
        (mfderiv (𝓡 3) (𝓡∂ 3) ψ !₂[x, y, 0] vertical)) := by
    refine (iff_of_eq (congrArg _ (funext fun k => ?_))).2
      ((isPositiveFrame_single_iff finrank_euclideanSpace_fin (mfderiv (𝓡 3) (𝓡∂ 3) ψ _)).2 h)
    obtain ⟨j, rfl⟩ : ∃ j, Fin.cast finrank_euclideanSpace_fin.symm j = k :=
      ⟨Fin.cast finrank_euclideanSpace_fin k, by simp⟩
    fin_cases j <;> rfl
  set L : ℝ × ℝ →L[ℝ] Space :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (β • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) -
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
  have e0 : ∀ p : ℝ × ℝ, (!₂[x + β * p.2, y - (p.1 - σ), 0] : Space) =
      !₂[x, y + σ, 0] + L p := fun p => by
    ext m
    fin_cases m <;> simp [L] <;> ring
  have e1 : (!₂[x, y + σ, 0] : Space) + L (σ, 0) = !₂[x, y, 0] := by
    rw [← e0]
    simp
  have hd : ∀ v : ℝ × ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) r (σ, 0) v =
      mfderiv (𝓡 3) (𝓡∂ 3) ψ !₂[x, y, 0] (L v) := fun v => by
    have h3 : HasFDerivAt (fun p => (!₂[x, y + σ, 0] : Space) + L p) L (σ, 0) :=
      L.hasFDerivAt.const_add _
    rw [(hr.trans (.of_forall fun p => congrArg ψ (e0 p))).mfderiv_eq]
    have h4 := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓡 3) (I'' := 𝓡∂ 3) (σ, 0)
      (g := ψ) (f := fun p : ℝ × ℝ => (!₂[x, y + σ, 0] : Space) + L p)
      (e1.symm ▸ hψ) h3.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, h3.fderiv, e1] at h4
    exact DFunLike.congr_fun h4 v
  have e4 : r (σ, 0) = ψ !₂[x, y, 0] := hr.self_of_nhds.trans (by simp)
  rw [e4]
  have h5 := isPositiveFrame_frameTriple_pair finrank_euclideanSpace_fin h2 (p := 0) (q := -1)
    (r := β) (s := 0) (by linarith)
  have e2 : pieceVel (𝓡∂ 3) r σ = _ := hd (1, 0)
  have e3 : pieceWidth (𝓡∂ 3) r σ = _ := hd (0, 1)
  have hA : ∀ (A : Space →L[ℝ] Space) (a b : ℝ) (v w : Space),
      A (a • v + b • w) = a • A v + b • A w := fun A a b v w => by simp
  rw [e2, e3, show L (1, 0) = (0 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      (-1 : ℝ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) by simp [L],
    show L (0, 1) = β • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      (0 : ℝ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) by simp [L]]
  refine (iff_of_eq (congrArg₂ (fun a b => Canon.IsPositiveFrame _ (Canon.frameTriple _ a b _))
    ?_ ?_)).1 h5
  · exact (hA (mfderiv (𝓡 3) (𝓡∂ 3) ψ !₂[x, y, 0]) _ _ _ _).symm
  · exact (hA (mfderiv (𝓡 3) (𝓡∂ 3) ψ !₂[x, y, 0]) _ _ _ _).symm

/-- The middle lines of a flat picture lie over the interval. -/
theorem over_interval_of_mem {m n : ℕ} {A : Set (ℝ × ℝ)} {N M : ℕ} {b : Fin N → ℝ × ℝ → ℝ × ℝ}
    {a : Fin M → ℝ × ℝ → ℝ × ℝ} (h : IsFlatPicture m n A b a) {z : ℝ × ℝ} (hz : z ∈ A) :
    |z.1 - 3| < 3 / 2 := by
  refine h.over_interval z ?_
  rcases h.core_eq.ge hz with ⟨j, s, rfl⟩ | ⟨j, s, hs, rfl⟩
  · exact .inl ⟨j, s, 0, by norm_num, rfl⟩
  · exact .inr ⟨j, s, 0, hs.1, hs.2, by norm_num, rfl⟩

/-- The bands of a flat picture are immersed along their middle lines. -/
theorem flatPicture_piece {m n : ℕ} {A : Set (ℝ × ℝ)} {N M : ℕ} {b : Fin N → ℝ × ℝ → ℝ × ℝ}
    {a : Fin M → ℝ × ℝ → ℝ × ℝ} (h : IsFlatPicture m n A b a) (y : Fin N ⊕ Fin M) {σ : ℝ}
    (hσ : σ ∈ interior (coreDom y)) :
    ContDiffAt ℝ ∞ (Sum.elim b a y) (σ, 0) ∧ Injective (fderiv ℝ (Sum.elim b a y) (σ, 0)) ∧
      Sum.elim b a y (σ, 0) ∈ A ∧ (Sum.elim b a y (σ, 0)).2 ∈ Ioo (-24 : ℝ) 24 := by
  have hz0 : |(0 : ℝ)| ≤ 1 := by norm_num
  rcases y with j | j
  · refine ⟨(h.param.1.1 j).contMDiffAt.contDiffAt, ?_, h.core_eq.le (.inl ⟨j, σ, rfl⟩),
      snd_mem_of_interior (h.param.2.1 j σ 0 hz0)⟩
    rw [← mfderiv_eq_fderiv]
    exact h.param.1.2.2.1 j σ 0 hz0
  · have hσ' : σ ∈ Ioo (0 : ℝ) 1 := by simpa [coreDom] using hσ
    have hrect : Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ∈ 𝓝 ((σ, 0) : ℝ × ℝ) :=
      prod_mem_nhds (Icc_mem_nhds hσ'.1 hσ'.2) (Icc_mem_nhds (by norm_num) (by norm_num))
    have hσI : ((σ, 0) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := mem_of_mem_nhds hrect
    obtain ⟨hreg, hbd⟩ := h.param.2.2.2.2.2.2.1 j _ hσI
    refine ⟨((h.param.2.2.1 j).contMDiffAt hrect).contDiffAt, ?_,
      h.core_eq.le (.inr ⟨j, σ, ⟨hσ'.1.le, hσ'.2.le⟩, rfl⟩),
      lt_of_le_of_ne hreg.1 fun e => ?_, lt_of_le_of_ne hreg.2 fun e => ?_⟩
    · rw [← mfderiv_eq_fderiv, ← mfderivWithin_of_mem_nhds hrect]
      exact h.param.2.2.2.1 j _ hσI
    · rcases hbd.1 ((mem_regionBoundary_pictureRegion_iff _).2 (Or.inl e.symm)) with e' | e'
      · exact hσ'.1.ne' e'
      · exact hσ'.2.ne e'
    · rcases hbd.1 ((mem_regionBoundary_pictureRegion_iff _).2 (Or.inr e)) with e' | e'
      · exact hσ'.1.ne' e'
      · exact hσ'.2.ne e'

/-- The derivative of coordinates along the third axis. -/
theorem mfderiv_vertical {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    {ψ : Space → M} {w : ℝ × ℝ} (hψ : MDifferentiableAt (𝓡 3) (𝓡∂ 3) ψ (flatPt w)) {f : ℝ → M}
    (hf : ∀ t, f t = ψ (flatPt w + t • vertical)) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) f 0 (1 : ℝ) = mfderiv (𝓡 3) (𝓡∂ 3) ψ (flatPt w) vertical := by
  have h : HasFDerivAt (fun t : ℝ => flatPt w + t • vertical)
      ((1 : ℝ →L[ℝ] ℝ).smulRight vertical) 0 :=
    ((hasDerivAt_id (0 : ℝ)).smul_const vertical).hasFDerivAt.const_add _ |>.congr_fderiv (by
      ext; simp)
  have e0 : flatPt w + (0 : ℝ) • vertical = flatPt w := by simp
  rw [funext hf]
  have h4 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) (I'' := 𝓡∂ 3) (0 : ℝ) (g := ψ)
    (f := fun t : ℝ => flatPt w + t • vertical) (e0.symm ▸ hψ) h.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, h.fderiv, e0] at h4
  refine (DFunLike.congr_fun h4 (1 : ℝ)).trans ?_
  show mfderiv (𝓡 3) (𝓡∂ 3) ψ (flatPt w) ((1 : ℝ) • vertical : Space) = _
  rw [one_smul]

variable {S : ExtendedSurface} {P : BandedPoints S} {θ : ℝ → ℝ} {lev : ℝ × ℝ → ℝ}
  {E : Fin P.count → EuclideanSpace ℝ (Fin 2) → S.surface.carrier}

/-- The plane of the coordinates in the pictures of a point. -/
theorem boxMap_flatPt {i : Fin P.count} (hE : ∀ t ∈ Icc (-1 : ℝ) 1, E i !₂[t, 0] = P.interval i t)
    {w : ℝ × ℝ} (hw : 16 * w.1 ∈ Icc (-1 : ℝ) 1) :
    boxMap (E i) θ lev (flatPt w) = pictureChart P θ i (3 + 24 * w.1, lev w) := by
  have h0 : (flatPt w : Space) 0 = w.1 ∧ (flatPt w : Space) 1 = w.2 ∧ (flatPt w : Space) 2 = 0 :=
    ⟨rfl, rfl, rfl⟩
  rw [boxMap, pictureChart, h0.1, h0.2.1, h0.2.2, hE _ hw]
  congr 3
  dsimp only
  ring_nf

/-- A point of the coordinates in a picture lies in their plane. -/
theorem eq_of_boxMap_eq (hθ : IsPictureLevels θ 1) (hEi : ∀ i, Injective (E i))
    (hEd : Pairwise fun i j => Disjoint (range (E i)) (range (E j)))
    (hE : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, E i !₂[t, 0] = P.interval i t) {i l : Fin P.count} {q : Space}
    (hq : lev (q 0, q 1) ∈ Icc (-24 : ℝ) 24) {z : ℝ × ℝ} (hz : z ∈ pictureWindow)
    (h : boxMap (E i) θ lev q = pictureChart P θ l z) :
    l = i ∧ q = flatPt (q 0, q 1) ∧ z = (3 + 24 * q 0, lev (q 0, q 1)) := by
  obtain ⟨h1, h2⟩ := pictureChart_coords (P := P) hθ l hz.2
  rw [← h, boxMap, Diffeomorph.apply_symm_apply] at h1 h2
  rw [projIcc_of_mem _ (hθ.bounds.2.2.2 _ hq)] at h1
  have e1 : lev (q 0, q 1) = z.2 := hθ.bounds.2.2.1.injOn hq hz.2 h1
  rw [← hE l _ (window_arg_mem hz.1)] at h2
  obtain rfl : l = i := by
    by_contra hne
    exact disjoint_left.1 (hEd hne) ⟨_, h2.symm⟩ ⟨_, rfl⟩
  have e2 := hEi l h2
  have e3 : 16 * q 0 = (z.1 - 3) / (3 / 2) := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e2
  have e4 : q 2 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) e2
  refine ⟨rfl, ?_, Prod.ext ?_ e1.symm⟩
  · ext m
    fin_cases m
    exacts [rfl, rfl, e4]
  · show z.1 = 3 + 24 * q 0
    linarith

section Gluing

variable {G : PointFilling P} {X : ExtendedBordismB G.1.1 S}
  {j₁ : G.2.1.toBordismB.carrier → X.toBordismB.carrier}
  {j₂ : (cylinder S.surface).carrier → X.toBordismB.carrier} {i : Fin P.count}

/-- A tangle continued by pictures meets the box in its plane. -/
theorem inter_boxMap (hθ : IsPictureLevels θ 1) (hEi : ∀ i, Injective (E i))
    (hEd : Pairwise fun i j => Disjoint (range (E i)) (range (E j)))
    (hE : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, E i !₂[t, 0] = P.interval i t)
    (hj : G.2.1.IsGluing (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian)
      X j₁ j₂) (hlev : ∀ w : ℝ × ℝ, w.2 < 2 → lev w ∈ Ioo (-24 : ℝ) 24)
    (K : Set G.2.1.toBordismB.carrier) {A : Fin P.count → Set (ℝ × ℝ)}
    (hA : ∀ l, A l ⊆ pictureWindow) :
    (j₁ '' K ∪ j₂ '' ⋃ l, pictureChart P θ l '' A l) ∩
        (fun q => j₂ (boxMap (E i) θ lev q)) '' {q : Space | q 1 < 2} =
      (fun w => j₂ (boxMap (E i) θ lev (flatPt w))) ''
        {w | (3 + 24 * w.1, lev w) ∈ A i ∧ w.2 < 2} := by
  ext x
  constructor
  · rintro ⟨h | h, q, hq, rfl⟩
    · obtain ⟨y, -, hy⟩ := h
      obtain ⟨y', -, e⟩ := (hj.1.2.2.1.2 _ _).1 hy
      have h1 := congrArg (fun z => ((cylinderDiffeomorph S.surface z).1 : ℝ)) e
      have hl := hlev (q 0, q 1) hq
      have hlI := Ioo_subset_Icc_self hl
      have h2 := cylinderInCollar_fst (X := S.surface.carrier) (Manifold.halfLineMk 0, y')
      rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl, collarProfile_zero] at h2
      have h3 : θ (lev (q 0, q 1)) = 0 := by
        refine Eq.trans ?_ (h1.trans h2)
        simp only [boxMap, Diffeomorph.apply_symm_apply]
        rw [projIcc_of_mem _ (hθ.bounds.2.2.2 _ hlI)]
      have h4 := hθ.bounds.2.2.1 hlI (right_mem_Icc.2 (by norm_num)) hl.2
      rw [h3, hθ.bounds.2.1] at h4
      exact absurd h4 (lt_irrefl _)
    · obtain ⟨y, hy, e⟩ := h
      obtain ⟨l, z, hz, rfl⟩ := mem_iUnion.1 hy
      obtain ⟨rfl, hq', rfl⟩ := eq_of_boxMap_eq hθ hEi hEd hE
        (Ioo_subset_Icc_self (hlev (q 0, q 1) hq)) (hA l hz) (hj.1.2.1.2 e).symm
      exact ⟨(q 0, q 1), ⟨hz, hq⟩, congrArg (fun q => j₂ (boxMap _ θ lev q)) hq'.symm⟩
  · rintro ⟨w, ⟨hw, hw2⟩, rfl⟩
    refine ⟨.inr ⟨_, mem_iUnion.2 ⟨i, _, hw, rfl⟩, congrArg j₂ (boxMap_flatPt (hE i) ?_).symm⟩,
      flatPt w, hw2, rfl⟩
    have h := (hA i hw).1
    constructor <;> linarith [h.1, h.2]

/-- Outside the box two tangles continued by pictures which agree beyond the plane of the box
agree. -/
theorem diff_boxMap_subset
    (hE : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, E i !₂[t, 0] = P.interval i t)
    (K : Set G.2.1.toBordismB.carrier) {A A' : Fin P.count → Set (ℝ × ℝ)}
    (hA : ∀ l, A l ⊆ pictureWindow) (h : ∀ l ≠ i, A l = A' l)
    (h' : ∀ z ∈ A i, (∀ w : ℝ × ℝ, w.2 < 2 → (3 + 24 * w.1, lev w) ≠ z) → z ∈ A' i) :
    (j₁ '' K ∪ j₂ '' ⋃ l, pictureChart P θ l '' A l) \
        (fun q => j₂ (boxMap (E i) θ lev q)) '' {q : Space | q 1 < 2} ⊆
      j₁ '' K ∪ j₂ '' ⋃ l, pictureChart P θ l '' A' l := by
  rintro x ⟨hx | ⟨y, hy, rfl⟩, hn⟩
  · exact .inl hx
  · obtain ⟨l, z, hz, rfl⟩ := mem_iUnion.1 hy
    refine .inr ⟨_, mem_iUnion.2 ⟨l, z, ?_, rfl⟩, rfl⟩
    rcases eq_or_ne l i with rfl | hl
    · refine h' z hz fun w hw e => hn ⟨flatPt w, hw, congrArg j₂ ?_⟩
      subst e
      have h := (hA l hz).1
      exact boxMap_flatPt (hE l) (by constructor <;> linarith [h.1, h.2])
    · exact h l hl ▸ hz

end Gluing


end FurtherTheorems.IntegralForm

end
