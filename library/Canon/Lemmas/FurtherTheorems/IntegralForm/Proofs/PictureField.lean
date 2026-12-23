/-
A smooth field along the bands of a filling, the seam and the pictures of the strands.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.ThroughLinks
import Canon.Lemmas.FurtherTheorems.IntegralForm.Proofs.PositiveEmbedding
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.RingChart

/-!
# A field along the pictures of the strands

A 3-manifold with a tangle and the cylinder over its boundary, a surface with banded points, are
glued.  One field of the result is a field along the bands of the tangle, across the seam and along
all flat pictures in the strips of the points.  Away from the seam it goes straight across these
strips.

## Main results

* `FurtherTheorems.IntegralForm.exists_pictureField`
-/

noncomputable section

open BordismB Function Set Filter Module
open Canon.Skein (IsPositiveEmbedding vertical)
open Canon.Skein.BoxAlgebra (IsFieldAlong flatPt pieceVel pieceWidth isFieldAlong_of_flat
  isFieldAlong_vertical)
open Canon.Skein.LineKink (Space)
open GilmerMasbaum
open FurtherNotions.PointAction (spotMap)
open WRT (BandedPoints PointFilling)
open _root_.Skein (IsRelLinkParam endGerm productEnd seamStrip)
open _root_.Skein.KRel (coreDom)
open scoped Manifold ContDiff Topology

namespace FurtherTheorems.IntegralForm

section Pullback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
  {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']

/-- A field along the image of a piece pulls back to a field along the piece. -/
theorem isFieldAlong_mpullback {f : M → M'} (hf : ContMDiff I I' ∞ f)
    (hfi : ∀ x, (mfderiv I I' f x).IsInvertible) {W : M' → E'}
    (hW : ContMDiff I' I'.tangent ∞ fun x => (⟨x, W x⟩ : TangentBundle I' M'))
    {r : ℝ × ℝ → M} {σ : ℝ} (hr : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ r (σ, 0))
    (h : IsFieldAlong I' (fun q => f (r q)) σ W) :
    IsFieldAlong I r σ (VectorField.mpullback I I' f W) := by
  refine ⟨hr, (hW.mpullback_vectorField hf hfi (by simp) _).comp σ (hr.comp σ
    (f := fun s : ℝ => ((s, 0) : ℝ × ℝ)) (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt),
    ?_⟩
  have key : ∀ v : ℝ × ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ) I' (fun q => f (r q)) (σ, 0) v : E') =
      mfderiv I I' f (r (σ, 0)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I r (σ, 0) v) := fun v => by
    show (mfderiv 𝓘(ℝ, ℝ × ℝ) I' (f ∘ r) (σ, 0) v : E') = _
    rw [mfderiv_comp _ ((hf _).mdifferentiableAt (by simp)) (hr.mdifferentiableAt (by simp))]
    rfl
  obtain ⟨L, hL⟩ : ∃ L : E →L[ℝ] E', L = mfderiv I I' f (r (σ, 0)) := ⟨_, rfl⟩
  have hLi : L.IsInvertible := hL ▸ hfi _
  have h1 : pieceVel I' (fun q => f (r q)) σ = L (pieceVel I r σ) := hL ▸ key (1, 0)
  have h2 : pieceWidth I' (fun q => f (r q)) σ = L (pieceWidth I r σ) := hL ▸ key (0, 1)
  have h3 : VectorField.mpullback I I' f W (r (σ, 0)) = L.inverse (W (f (r (σ, 0)))) := hL ▸ rfl
  have h4 := h.independent
  rw [h1, h2, ← hLi.self_apply_inverse (W (f (r (σ, 0))))] at h4
  rw [h3]
  refine LinearIndependent.of_comp L.toLinearMap ?_
  rwa [show (L.toLinearMap ∘ ![pieceVel I r σ, pieceWidth I r σ, L.inverse (W (f (r (σ, 0))))] :
    Fin 3 → E') = ![L (pieceVel I r σ), L (pieceWidth I r σ), L (L.inverse (W (f (r (σ, 0)))))] from
      funext fun i => by fin_cases i <;> rfl]

end Pullback

/-- An injective endomorphism of space is invertible. -/
theorem isInvertible_of_injective {L : Space →L[ℝ] Space} (hL : Injective L) : L.IsInvertible :=
  ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap hL).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ => rfl⟩

section Coordinates

variable {S : ClosedOrientedManifold 2} {e : EuclideanSpace ℝ (Fin 2) → S.carrier}

/-- The coordinates of the cylinder over a surface given by coordinates `e` of the surface: the
first and the third coordinate of space are those of the surface, the second one goes down along
the thickened surface. -/
def stripMap (e : EuclideanSpace ℝ (Fin 2) → S.carrier) (p : Space) : (cylinder S).carrier :=
  spotMap e (!₂[0, 0, 1 / 2] + p)

/-- The point with given coordinates. -/
theorem stripMap_apply (p : Space) : stripMap e p = (cylinderDiffeomorph S).symm
    (projIcc 0 1 zero_le_one (Real.sigmoid (7 / 2 - p 1)), e !₂[(p 0 - 3) / (3 / 2), p 2]) := by
  simp [stripMap, spotMap, FurtherNotions.QuantumAction.squeeze]

/-- The coordinates are positive. -/
theorem isPositiveEmbedding_stripMap (he : ContMDiff (𝓡 2) (𝓡 2) ∞ e) (hi : Injective e)
    (ho : (Manifold.Orientation.euclidean 2).Preserves S.orientation e) :
    IsPositiveEmbedding (cylinder S).toOther.orientation
      ((cylinder S).toOtherDiffeomorph ∘ stripMap e) :=
  isPositiveEmbedding_change (FurtherNotions.PointAction.isPositiveEmbedding_spotMap he hi ho)
    (isPositiveEmbedding_add_left !₂[0, 0, 1 / 2])

end Coordinates

/-- Coordinates inside the second part of a gluing are coordinates of the whole. -/
theorem isPositiveEmbedding_right {M N R : ClosedOrientedManifold 2} {W₁ : BordismB M N}
    {W₂ : BordismB N R} {X : BordismB M R} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) {φ : Space → W₂.carrier}
    (hφ : IsPositiveEmbedding (I := Canon.collarModel 2) W₂.toOther.orientation
      (W₂.toOtherDiffeomorph ∘ φ))
    (hint : ∀ p, (𝓡∂ (2 + 1)).IsInteriorPoint (φ p)) :
    IsPositiveEmbedding (I := 𝓡∂ (2 + 1)) X.orientation.toOther (j₂ ∘ φ) := by
  have h₂ : ∀ p, φ p ∉ W₂.inCollar '' {p | p.1.1 0 = 0} := fun p hm =>
    ((𝓡∂ (2 + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hint p)
      (show φ p ∈ (𝓡∂ (2 + 1)).boundary W₂.carrier by rw [W₂.boundary_eq]; exact Or.inl hm)
  set D := W₂.toOtherDiffeomorph
  have e : ∀ x, (j₂ ∘ D.symm) (D x) = j₂ x := fun x => congrArg j₂ (D.symm_apply_apply x)
  have hs : ∀ p, ContMDiffAt (Canon.collarModel 2) (𝓡∂ (2 + 1)) ∞ (j₂ ∘ D.symm) (D (φ p)) :=
    fun p => (h.contMDiff_right _).comp _ (D.symm.contMDiff _)
  refine (funext fun p => e (φ p) : (j₂ ∘ D.symm) ∘ (D ∘ φ) = j₂ ∘ φ) ▸
    isPositiveEmbedding_comp hφ (h.injective_right.comp D.symm.injective) hs fun p => ?_
  exact Manifold.Orientation.PreservesAt.of_comp_right (j := D) (w := φ p)
    ((Manifold.Orientation.preserves_ofOther_iff _ _ _).2
      W₂.isOrientationPreserving_toOtherDiffeomorph (φ p))
    ((funext e : (j₂ ∘ D.symm) ∘ D = j₂) ▸ (h.2.2.2.2.1 _ (h₂ p)).2)
    ((hs p).mdifferentiableAt (by simp)) (D.mdifferentiable (by simp) _)

variable {S : ExtendedSurface} {P : BandedPoints S}

/-- A field along the bands of a tangle, the seam and the pictures of the strands near it. -/
theorem exists_seamField {θ : ℝ → ℝ} (hθ : IsPictureLevels θ 1)
    {φ : Fin P.count → Space → (cylinder S.surface).carrier}
    (hφ : ∀ i, IsPositiveEmbedding (cylinder S.surface).toOther.orientation
      ((cylinder S.surface).toOtherDiffeomorph ∘ φ i))
    (hφd : Pairwise fun i j => Disjoint (range (φ i)) (range (φ j)))
    (hφI : ∀ i p, (𝓡∂ (2 + 1)).IsInteriorPoint (φ i p))
    (hflat : ∀ i, ∀ z ∈ Icc (3 / 2 : ℝ) (9 / 2) ×ˢ Icc (-22 : ℝ) 22,
      φ i (flatPt z) = pictureChart P θ i z)
    (G : PointFilling P) {X : ExtendedBordismB G.1.1 S}
    {j₁ : G.2.1.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : (cylinder S.surface).carrier → X.toBordismB.carrier}
    (hj : G.2.1.IsGluing (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian)
      X j₁ j₂)
    {n m : ℕ} {b : Fin n → ℝ × ℝ → G.2.1.toBordismB.carrier}
    {a : Fin m → ℝ × ℝ → G.2.1.toBordismB.carrier}
    (hp : IsRelLinkParam (𝓡∂ (2 + 1)) univ
      (fun l t => G.2.1.toBordismB.outCollar (Manifold.halfLineMk 0, P.cable l t)) b a)
    {δ : ℝ} (hδ : 0 < δ)
    (hprod : ∀ j e l, (∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) =
        G.2.1.toBordismB.outCollar (Manifold.halfLineMk 0, P.cable l t)) →
      ∀ s ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1,
        endGerm (a j) e (s, t) = productEnd G.2.1.toBordismB.outCollar (P.cable l) 1 (s, t)) :
    ∃ Z : X.toBordismB.carrier → Space,
      (∀ i, ∀ z ∈ Icc (3 / 2 : ℝ) (9 / 2) ×ˢ Icc (-(43 / 2) : ℝ) (43 / 2),
        Z (j₂ (φ i (flatPt z))) =
          mfderiv (𝓡 3) (𝓡∂ (2 + 1)) (j₂ ∘ φ i) (flatPt z) vertical) ∧
      (∀ y, ∀ σ ∈ interior (coreDom y),
        IsFieldAlong (𝓡∂ (2 + 1)) (fun q => j₁ (Sum.elim b a y q)) σ Z) ∧
      (∀ l, IsFieldAlong (𝓡∂ (2 + 1)) (seamStrip
        (bicollar G.2.1.toBordismB (cylinder S.surface) j₁ j₂) (P.cable l) 1) 0 Z) ∧
      ∀ i (f : ℝ × ℝ → ℝ × ℝ) (σ : ℝ), ContDiffAt ℝ ∞ f (σ, 0) →
        Injective (fderiv ℝ f (σ, 0)) → (f (σ, 0)).1 ∈ Ioo (3 / 2 : ℝ) (9 / 2) →
        ((f (σ, 0)).2 ∈ Icc (-(43 / 2) : ℝ) (43 / 2) ∨
          (f (σ, 0)).2 ∈ Ioo (21 : ℝ) 24 ∧ ∃ r, (f (σ, 0)).1 = strandPlace (P.colour i) r 0) →
        IsFieldAlong (𝓡∂ (2 + 1)) (fun q => j₂ (pictureChart P θ i (f q))) σ Z := by
  -- the manifold closed up by the same one with the opposite orientation
  let t : PointFilling.Test P := ⟨G.1, G.2.1.reverse, G.2.2.1, G.2.2.2⟩
  obtain ⟨Y, g₁, g₂, hg⟩ := ExtendedBordismB.exists_extendedGluing X t.2.1
  have hηi : ∀ l l', ∀ u ∈ Icc (-1 : ℝ) 1, ∀ u' ∈ Icc (-1 : ℝ) 1,
      P.cable l u = P.cable l' u' → l = l' ∧ u = u' :=
    fun _ _ _ hu _ hu' => BandedPoints.cable_eq_cable hu hu'
  have hneg : ∀ u ∈ Icc (-1 : ℝ) 1, -u ∈ Icc (-1 : ℝ) 1 := fun u hu =>
    ⟨neg_le_neg hu.2, neg_le.1 hu.1⟩
  obtain ⟨⟨-, n₃, m₃, b₃, a₃₀, hp₃₀, hL₃⟩, ε₃, hε₃, hprT⟩ := t.2.2.2
  obtain ⟨hη₃, hη₃'⟩ := cable_neg P
  obtain ⟨a₃, δ₃, hδ₃, -, hp₃, -, hend₃, hpr₃⟩ := hp₃₀.comp_neg.exists_productEnds
    (isCollarMap_inCollar (W := t.2.1.toBordismB)) hη₃ hη₃'
    (fun l l' u hu u' hu' e => (hηi l l' _ (hneg u hu) _ (hneg u' hu') e).imp id fun e =>
      neg_injective e)
    hε₃ (by
      rw [_root_.Skein.arcSet_reverse, ← hL₃]
      exact fun q hq => (hprT q hq).trans ⟨fun ⟨l, u, hu, e⟩ => ⟨l, -u, hneg u hu, by simpa using
        e⟩,
        fun ⟨l, u, hu, e⟩ => ⟨l, -u, hneg u hu, e⟩⟩) one_pos
  obtain ⟨W, hW, hWwin, hF, -, hS, -, hWli⟩ := exists_throughField P hj.1 hg.1 (fun _ => hθ)
    one_pos (lt_min hδ hδ₃) P.colour P.colour hp
    (fun j e l hl s hs => hprod j e l hl s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩) hp₃
    (fun j e l hl s hs => hpr₃ j e l (fun u hu => (hend₃ j e u hu).symm.trans (hl u hu)) s
      ⟨hs.1, hs.2.trans (min_le_right _ _)⟩) hφ hφd hφI hflat
  -- the field on the first part
  have hgi : ∀ x, (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) g₁ x).IsInvertible := fun x =>
    isInvertible_of_injective (hg.1.injective_mfderiv_left x)
  refine ⟨VectorField.mpullback (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) g₁ W, fun i z hz => ?_,
    fun y σ hσ => isFieldAlong_mpullback hg.1.contMDiff_left hgi hW ?_ (hF y σ hσ),
    fun l => isFieldAlong_mpullback hg.1.contMDiff_left hgi hW (seamStrip_immersed hj.1
      (P.contMDiffOn_cable l) (P.mfderivWithin_cable_ne_zero l) one_pos).1 (hS l),
    fun i f σ hf hfi h1 h2 => ?_⟩
  · have hd : MDifferentiableAt (𝓡 3) (𝓡∂ (2 + 1)) (j₂ ∘ φ i) (flatPt z) :=
      ((isPositiveEmbedding_right hj.1 (hφ i) (hφI i)).2.1 _).mdifferentiableAt (by simp)
    show (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) g₁ (j₂ (φ i (flatPt z)))).inverse
      (W (g₁ (j₂ (φ i (flatPt z))))) = _
    rw [hWwin i z hz, mfderiv_comp (g := g₁) (f := j₂ ∘ φ i) _
      ((hg.1.contMDiff_left _).mdifferentiableAt (by simp)) hd]
    exact (hgi (j₂ (φ i (flatPt z)))).inverse_apply_self _
  · refine (hj.1.contMDiff_left _).comp _ ?_
    rcases y with k | k
    · exact (hp.1.1 k).contMDiffAt
    · have hσ' : σ ∈ Ioo (0 : ℝ) 1 := by simpa [coreDom] using hσ
      exact (hp.2.2.1 k).contMDiffAt (prod_mem_nhds (Icc_mem_nhds hσ'.1 hσ'.2)
        (Icc_mem_nhds (by norm_num) (by norm_num)))
  · have h2' : (f (σ, 0)).2 ∈ Ioo (-24 : ℝ) 24 := by
      rcases h2 with h | ⟨h, -⟩ <;> constructor <;> linarith [h.1, h.2]
    have hs := (pictureChart_immersed (P := P) hθ i h1 h2').1
    refine isFieldAlong_mpullback hg.1.contMDiff_left hgi hW
      ((hj.1.contMDiff_right _).comp _ (hs.comp _ hf.contMDiffAt)) ?_
    exact isFieldAlong_of_flat (Γ := fun q => g₁ (j₂ (pictureChart P θ i q)))
      (Eventually.of_forall fun q => rfl) hf (linearIndependent_fderiv_pair hfi)
      (((hg.1.contMDiff_left.comp hj.1.contMDiff_right) _).comp _ hs) hW
      (hWli i _ h1 (h2.imp id Or.inl))

/-- In the coordinates round a banded point the strip of pictures is flat. -/
theorem stripMap_flatPt {θ : ℝ → ℝ} {i : Fin P.count}
    {e : EuclideanSpace ℝ (Fin 2) → S.surface.carrier}
    (he : ∀ t ∈ Icc (-1 : ℝ) 1, e !₂[t, 0] = P.interval i t) {u v y : ℝ}
    (hu : u ∈ Icc (3 / 2 : ℝ) (9 / 2)) (hy : Real.sigmoid (7 / 2 - y) = θ v) :
    stripMap e (flatPt (u, y)) = pictureChart P θ i (u, v) := by
  rw [stripMap_apply, pictureChart, ← he _ (window_arg_mem hu), ← hy]
  simp [flatPt, Canon.Skein.Encircling.graphPt]

/-- The derivative of a function of space in a direction is that along a line. -/
theorem mfderiv_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {F : Space → M} {p : Space} (hF : MDifferentiableAt (𝓡 3) I F p)
    (v : Space) : (mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => F (p + t • v)) 0 (1 : ℝ) : E) =
      mfderiv (𝓡 3) I F p v := by
  have h : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have h0 : HasMFDerivAt (𝓡 3) I F (p + (0 : ℝ) • v) (mfderiv (𝓡 3) I F p) := by
    rw [zero_smul, add_zero]
    exact hF.hasMFDerivAt
  have h1 := (h0.comp (0 : ℝ) (hasMFDerivAt_iff_hasFDerivAt.2 h.hasFDerivAt)).mfderiv
  exact (congrArg (fun A : ℝ →L[ℝ] E => A 1) h1).trans
    (congrArg (fun w : Space => (mfderiv (𝓡 3) I F p w : E)) (one_smul ℝ v))

/-- **A field along the bands of a tangle, the seam and the pictures of the strands** which goes
straight across the strips of the points away from the seam. -/
theorem exists_pictureField {θ : ℝ → ℝ} (hθ : IsPictureLevels θ 1)
    (hθτ : ∀ v ∈ Icc (-22 : ℝ) 22, θ v = Real.sigmoid (7 / 2 - v))
    {E : Fin P.count → EuclideanSpace ℝ (Fin 2) → S.surface.carrier}
    (hEs : ∀ i, ContMDiff (𝓡 2) (𝓡 2) ∞ (E i)) (hEi : ∀ i, Injective (E i))
    (hEo : ∀ i, (Manifold.Orientation.euclidean 2).Preserves S.surface.orientation (E i))
    (hEd : Pairwise fun i j => Disjoint (range (E i)) (range (E j)))
    (hE : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, E i !₂[t, 0] = P.interval i t)
    (G : PointFilling P) {X : ExtendedBordismB G.1.1 S}
    {j₁ : G.2.1.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : (cylinder S.surface).carrier → X.toBordismB.carrier}
    (hj : G.2.1.IsGluing (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian)
      X j₁ j₂)
    {n m : ℕ} {b : Fin n → ℝ × ℝ → G.2.1.toBordismB.carrier}
    {a : Fin m → ℝ × ℝ → G.2.1.toBordismB.carrier}
    (hp : IsRelLinkParam (𝓡∂ (2 + 1)) univ
      (fun l t => G.2.1.toBordismB.outCollar (Manifold.halfLineMk 0, P.cable l t)) b a)
    {δ : ℝ} (hδ : 0 < δ)
    (hprod : ∀ j e l, (∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) =
        G.2.1.toBordismB.outCollar (Manifold.halfLineMk 0, P.cable l t)) →
      ∀ s ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1,
        endGerm (a j) e (s, t) = productEnd G.2.1.toBordismB.outCollar (P.cable l) 1 (s, t)) :
    ∃ Z : X.toBordismB.carrier → Space,
      (∀ y, ∀ σ ∈ interior (coreDom y),
        IsFieldAlong (𝓡∂ (2 + 1)) (fun q => j₁ (Sum.elim b a y q)) σ Z) ∧
      (∀ l, IsFieldAlong (𝓡∂ (2 + 1)) (seamStrip
        (bicollar G.2.1.toBordismB (cylinder S.surface) j₁ j₂) (P.cable l) 1) 0 Z) ∧
      (∀ i (f : ℝ × ℝ → ℝ × ℝ) (σ : ℝ), ContDiffAt ℝ ∞ f (σ, 0) →
        Injective (fderiv ℝ f (σ, 0)) → (f (σ, 0)).1 ∈ Ioo (3 / 2 : ℝ) (9 / 2) →
        ((f (σ, 0)).2 ∈ Ioo (-24 : ℝ) (43 / 2) ∨
          (f (σ, 0)).2 ∈ Ioo (21 : ℝ) 24 ∧ ∃ r, (f (σ, 0)).1 = strandPlace (P.colour i) r 0) →
        IsFieldAlong (𝓡∂ (2 + 1)) (fun q => j₂ (pictureChart P θ i (f q))) σ Z) ∧
      ∀ i, ∀ z : ℝ × ℝ, z.1 ∈ Icc (3 / 2 : ℝ) (9 / 2) → z.2 ∈ Ioo (-24 : ℝ) 12 →
        Z (j₂ (pictureChart P θ i z)) = mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t : ℝ =>
          j₂ ((cylinderDiffeomorph S.surface).symm (projIcc 0 1 zero_le_one (θ z.2),
            E i !₂[(z.1 - 3) / (3 / 2), t]))) 0 (1 : ℝ) := by
  classical
  have hΦ := fun i => isPositiveEmbedding_stripMap (hEs i) (hEi i) (hEo i)
  have hΦI : ∀ i p, (𝓡∂ (2 + 1)).IsInteriorPoint (stripMap (E i) p) := fun i p =>
    FurtherNotions.PointAction.isInteriorPoint_spotMap _
  have hΦd : Pairwise fun i j => Disjoint (range (stripMap (E i))) (range (stripMap (E j))) :=
    fun i j h => (FurtherNotions.PointAction.disjoint_range_spotMap (hEd h)).mono
      (range_comp_subset_range _ (spotMap (E i))) (range_comp_subset_range _ (spotMap (E j)))
  obtain ⟨Z₀, hZ₀, hb₀, hs₀, hf₀⟩ := exists_seamField hθ hΦ hΦd hΦI
    (fun i z hz => stripMap_flatPt (hE i) hz.1 (hθτ _ hz.2).symm) G hj hp hδ hprod
  have hpos := fun i => isPositiveEmbedding_right hj.1 (hΦ i) (hΦI i)
  obtain ⟨Z₁, -, hZ₁⟩ := exists_verticalField hpos fun i j h => by
    show Disjoint (range (j₂ ∘ stripMap (E i))) (range (j₂ ∘ stripMap (E j)))
    rw [range_comp, range_comp]
    exact disjoint_image_of_injective hj.1.injective_right (hΦd h)
  -- the place of the strips away from the seam
  obtain ⟨e1, e2, hanti, -⟩ := hθ.bounds
  have hlev : ∀ v ∈ Ioo (-24 : ℝ) 24, ∃ y, Real.sigmoid (7 / 2 - y) = θ v := fun v hv => by
    obtain ⟨x, hx⟩ : θ v ∈ range Real.sigmoid := by
      rw [Real.range_sigmoid]
      exact ⟨e2 ▸ hanti (Ioo_subset_Icc_self hv) (right_mem_Icc.2 (by norm_num)) hv.2,
        e1 ▸ hanti (left_mem_Icc.2 (by norm_num)) (Ioo_subset_Icc_self hv) hv.1⟩
    exact ⟨7 / 2 - x, by rw [← hx, sub_sub_cancel]⟩
  let T : Set X.toBordismB.carrier := {x | ∃ i, ∃ z ∈ Icc (3 / 2 : ℝ) (9 / 2) ×ˢ Ioo (-24 : ℝ) 12,
    j₂ (pictureChart P θ i z) = x}
  let C : Set X.toBordismB.carrier :=
    j₂ '' {w | θ 12 ≤ ((cylinderDiffeomorph S.surface w).1 : ℝ)}
  have h12 : θ 12 ∈ Ioo (0 : ℝ) 1 :=
    ⟨e2 ▸ hanti (by norm_num) (by norm_num) (by norm_num), e1 ▸ hanti (by norm_num) (by norm_num)
      (by norm_num)⟩
  have hTC : T ⊆ C := by
    rintro _ ⟨i, z, hz, rfl⟩
    refine ⟨_, ?_, rfl⟩
    have hz2 : z.2 ∈ Icc (-24 : ℝ) 24 := ⟨hz.2.1.le, by linarith [hz.2.2]⟩
    show θ 12 ≤ _
    rw [(pictureChart_coords (P := P) hθ i hz2).1]
    exact hanti.antitoneOn hz2 (by norm_num) hz.2.2.le
  have hCc : IsClosed C := by
    refine (IsClosed.isCompact ?_).image hj.1.continuous_right |>.isClosed
    exact isClosed_le continuous_const (continuous_subtype_val.comp
      (continuous_fst.comp (cylinderDiffeomorph S.surface).continuous))
  have hjC : ∀ u, j₁ u ∉ C := by
    rintro u ⟨w, hw, e⟩
    obtain ⟨y, -, hy⟩ := (hj.1.eq_iff _ _).1 e.symm
    have h0 : ((cylinderDiffeomorph S.surface w).1 : ℝ) = 0 := by
      rw [hy]
      exact (cylinderInCollar_fst _).trans (by simp [collarProfile_zero])
    exact h12.1.not_ge (hw.trans_eq h0)
  let Z : X.toBordismB.carrier → Space := fun x => if x ∈ T then Z₁ x else Z₀ x
  have hZC : ∀ x ∉ C, Z x = Z₀ x := fun x hx => if_neg fun h => hx (hTC h)
  -- the strips in the coordinates
  have hflat : ∀ i, ∀ z ∈ Icc (3 / 2 : ℝ) (9 / 2) ×ˢ Ioo (-24 : ℝ) 24, ∃ y,
      Real.sigmoid (7 / 2 - y) = θ z.2 ∧
        stripMap (E i) (flatPt (z.1, y)) = pictureChart P θ i z := fun i z hz => by
    obtain ⟨y, hy⟩ := hlev _ hz.2
    exact ⟨y, hy, stripMap_flatPt (hE i) hz.1 hy⟩
  -- where the two fields agree
  have hagree : ∀ i, ∀ z ∈ Icc (3 / 2 : ℝ) (9 / 2) ×ˢ Icc (-(43 / 2) : ℝ) (43 / 2),
      Z₁ (j₂ (pictureChart P θ i z)) = Z₀ (j₂ (pictureChart P θ i z)) := fun i z hz => by
    have hz2 : z.2 ∈ Icc (-22 : ℝ) 22 := ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
    rw [← show stripMap (E i) (flatPt z) = pictureChart P θ i z from
      stripMap_flatPt (hE i) hz.1 (hθτ _ hz2).symm]
    exact (hZ₁ i _).trans (hZ₀ i z hz).symm
  refine ⟨Z, fun y σ hσ => (hb₀ y σ hσ).congr (Eventually.of_forall fun s => hZC _ (hjC _)),
    fun l => (hs₀ l).congr ?_, fun i f σ hf hfi h1 h2 => ?_, fun i z h1 h2 => ?_⟩
  · have hc : ContinuousAt (fun s : ℝ => seamStrip
        (bicollar G.2.1.toBordismB (cylinder S.surface) j₁ j₂) (P.cable l) 1 (s, 0)) 0 :=
      (hs₀ l).piece_smooth.continuousAt.comp (f := fun s : ℝ => ((s, 0) : ℝ × ℝ))
        (continuous_id.prodMk continuous_const).continuousAt
    refine (hc.eventually (hCc.isOpen_compl.mem_nhds ?_)).mono fun s hs => hZC _ hs
    simp only [seamStrip, mul_zero]
    rw [IsGluing.bicollar_of_nonpos le_rfl]
    exact hjC _
  · have hline : ContinuousAt (fun s : ℝ => f (s, 0)) σ :=
      ContinuousAt.comp (f := fun s : ℝ => ((s, 0) : ℝ × ℝ)) hf.continuousAt
        (continuous_id.prodMk continuous_const).continuousAt
    have hv : (f (σ, 0)).2 ∈ Ioo (-24 : ℝ) 24 := by
      rcases h2 with h | ⟨h, -⟩ <;> constructor <;> linarith [h.1, h.2]
    rcases lt_or_ge (f (σ, 0)).2 12 with hlt | hge
    · have hO : Ioo (3 / 2 : ℝ) (9 / 2) ×ˢ Ioo (-24 : ℝ) 12 ∈ 𝓝 (f (σ, 0)) :=
        prod_mem_nhds (isOpen_Ioo.mem_nhds h1) (isOpen_Ioo.mem_nhds ⟨hv.1, hlt⟩)
      obtain ⟨hs, hsi, -⟩ := pictureChart_immersed (P := P) hθ i h1 hv
      have hψ : IsLocalDiffeomorph (𝓡 3) (𝓡∂ (2 + 1)) ∞ (j₂ ∘ stripMap (E i)) :=
        isLocalDiffeomorph_of_preserves (hpos i).2.1 (isPositiveEmbedding_iff.1 (hpos i)).2.2
      have hsm : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (j₂ ∘ pictureChart P θ i) (f (σ, 0)) :=
        (hj.1.contMDiff_right _).comp _ hs
      have hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1))
          (fun q => j₂ (pictureChart P θ i (f q))) (σ, 0)) :=
        injective_mfderiv_comp (g := j₂ ∘ pictureChart P θ i) (f := f)
          (hsm.mdifferentiableAt (by simp)) (hf.contMDiffAt.mdifferentiableAt (by simp))
          (injective_mfderiv_comp (I' := 𝓡∂ (2 + 1)) (g := j₂) (f := pictureChart P θ i)
            ((hj.1.contMDiff_right _).mdifferentiableAt (by simp))
            (hs.mdifferentiableAt (by simp)) (hj.1.injective_mfderiv_right _) hsi)
          (by rwa [mfderiv_eq_fderiv])
      refine (isFieldAlong_vertical hψ (hpos i).1.injective (hsm.comp _ hf.contMDiffAt)
        ((_root_.Skein.OtherBridge.injective_mfderiv_iff_linearIndependent (I := 𝓡∂ (2 + 1))
          (M := X.toBordismB.carrier) (fun _ : Fin 1 => fun q => j₂ (pictureChart P θ i (f q)))
            0 σ).1 hinj) ?_ (hZ₁ i)).congr ?_
      · filter_upwards [hf.continuousAt hO] with q hq
        obtain ⟨y, -, hy⟩ := hflat i (f q)
          ⟨Ioo_subset_Icc_self hq.1, hq.2.1, hq.2.2.trans (by norm_num)⟩
        exact ⟨flatPt ((f q).1, y), by simp [flatPt, Canon.Skein.Encircling.graphPt],
          congrArg j₂ hy⟩
      · filter_upwards [hline hO] with s hs
        exact if_pos ⟨i, f (s, 0), ⟨Ioo_subset_Icc_self hs.1, hs.2⟩, rfl⟩
    · refine (hf₀ i f σ hf hfi h1 (h2.imp (fun h => ⟨by linarith, h.2.le⟩) id)).congr ?_
      filter_upwards [hline (prod_mem_nhds (isOpen_Ioo.mem_nhds h1) (isOpen_Ioo.mem_nhds
        (show (f (σ, 0)).2 ∈ Ioo (11 : ℝ) 24 from ⟨by linarith, hv.2⟩)))] with s hs
      by_cases hT : j₂ (pictureChart P θ i (f (s, 0))) ∈ T
      · refine (if_pos hT).trans ?_
        obtain ⟨i', z, hz, e⟩ := hT
        obtain ⟨rfl, rfl⟩ := pictureChart_injective (P := P) (θ := fun _ => θ) (fun _ => hθ)
          ⟨hz.1, hz.2.1.le, by linarith [hz.2.2]⟩
          ⟨Ioo_subset_Icc_self hs.1, by linarith [hs.2.1], hs.2.2.le⟩ (hj.1.injective_right e)
        exact hagree i' _ ⟨hz.1, by linarith [hs.2.1], by linarith [hz.2.2]⟩
      · exact if_neg hT
  · have hT : j₂ (pictureChart P θ i z) ∈ T := ⟨i, z, ⟨h1, h2⟩, rfl⟩
    obtain ⟨y, hy, hyz⟩ := hflat i z ⟨h1, h2.1, h2.2.trans (by norm_num)⟩
    have hd := mfderiv_line (F := j₂ ∘ stripMap (E i)) (p := flatPt (z.1, y))
      (((hpos i).2.1 _).mdifferentiableAt (by simp)) vertical
    have e : (fun t : ℝ => (j₂ ∘ stripMap (E i)) (flatPt (z.1, y) + t • vertical)) = fun t : ℝ =>
        j₂ ((cylinderDiffeomorph S.surface).symm (projIcc 0 1 zero_le_one (θ z.2),
          E i !₂[(z.1 - 3) / (3 / 2), t])) := funext fun t => by
      rw [comp_apply, stripMap_apply, ← hy]
      simp [flatPt, Canon.Skein.Encircling.graphPt, vertical]
    rw [e] at hd
    refine (if_pos hT).trans ?_
    rw [← hyz]
    exact (hZ₁ i (flatPt (z.1, y))).trans hd.symm

end FurtherTheorems.IntegralForm
