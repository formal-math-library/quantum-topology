/-
Cylinders in coverings by square roots.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphCodRestrict
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.CoverSheet
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CylinderMap
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.OpenCover

/-!
# Cylinders in coverings

Let an open part of a framed four-manifold be the product of the line and a three-manifold `V`, and
let two functions on it agree with functions on `V` up to squares.  Then the covering on which the
two functions have square roots is the product of the line and the covering of `V`.

## Main results

* `FurtherProofs.PropertyP.IsLabelling.exists_isCylinderMap`: the coordinates on the covering.
* `FurtherProofs.PropertyP.Piece.IsPart.isCylinderMap_comp`: coordinates on a part.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Module TopologicalSpace Function
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}

section Cover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {W : Type} [TopologicalSpace W] [T2Space W] [SigmaCompactSpace W]
  [ChartedSpace H W] [IsManifold I ∞ W] {e : Fin 4 → (w : W) → TangentSpace I w}
  {A : Fin 2 → W → ℂ} {U : Opens W} {hA : IsLabelling I A U} {hE : finrank ℝ E = 4}
  {he : IsLocalFrameOn I E ∞ e univ} {V : Type*} [TopologicalSpace V]
  [ChartedSpace H' V] [IsManifold J ∞ V] {b : RootData (Fin 2) V} {g : ℝ × V → W}
  {r : Fin 2 → ℝ × V → ℂ}

/-- **Coordinates on coverings**: if an open set is the product of the line and a three-manifold,
then so is its covering. -/
theorem IsLabelling.exists_isCylinderMap (hg : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod J) I ∞ g)
    (hgi : Injective g) (hgU : range g = U) (hrc : ∀ i, Continuous (r i))
    (hr : ∀ i p, A i (g p) = r i p ^ 2 * b.toFun i p.2) :
    ∃ Φ : ℝ × b.Cover → hA.piece hE he, IsCylinderMap (𝓡 4) J (Fin 2 → ℤˣ) univ Φ ∧
      Surjective Φ ∧ (∀ p : ℝ × b.Cover, hA.base hE he (Φ p) = g (p.1, b.proj p.2)) ∧
      ∀ {f : Fin 3 → (v : V) → TangentSpace J v} {p : ℝ × b.Cover} {B : Matrix (Fin 4) (Fin 4) ℝ},
        (∀ i, mfderiv (𝓘(ℝ, ℝ).prod J) I g (p.1, b.proj p.2)
          (cylinderFrame f i (p.1, b.proj p.2)) = ∑ j, B i j • e j (g (p.1, b.proj p.2))) →
        ∀ i, mfderiv (𝓘(ℝ, ℝ).prod J) (𝓡 4) Φ p (cylinderFrame (b.liftFrame f) i p) =
          ∑ j, B i j • (hA.piece hE he).frame j (Φ p) := by
  have := sigmaCompactSpace_opens I U
  let a := hA.rootData
  have heU := isLocalFrameOn_restrict he U
  have hU : ∀ p, g p ∈ U := fun p => hgU.subset (mem_range_self p)
  have hr0 : ∀ i p, r i p ≠ 0 := fun i p h => hA.ne_zero i _ (hU p) (by
    rw [hr, h, zero_pow two_ne_zero, zero_mul])
  let F : ℝ × b.Cover → a.Cover := fun p =>
    ⟨(⟨g (p.1, b.proj p.2), hU _⟩, fun i => r i (p.1, b.proj p.2) * b.root i p.2), fun i => by
      rw [mul_pow, RootData.root_sq]
      exact (hr i (p.1, b.proj p.2)).symm⟩
  have hp : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) ∞
      (Prod.map id b.proj : ℝ × b.Cover → ℝ × V) := fun p =>
    IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph p.1)
      (RootData.isLocalDiffeomorph_proj J ∞ p.2)
  have hgU' := isLocalDiffeomorph_codRestrict_opens hg U hU
  have hF : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod J) I ∞ F := fun p =>
    RootData.isLocalDiffeomorphAt_of_proj (Continuous.continuousAt
      (RootData.isClosedEmbedding_val.isInducing.continuous_iff.2 (Continuous.prodMk
        (hgU'.contMDiff.continuous.comp hp.contMDiff.continuous) (continuous_pi fun i =>
          ((hrc i).comp hp.contMDiff.continuous).mul
            ((RootData.continuous_root i).comp continuous_snd)))))
      ((hp p).comp _ _ (hgU' _))
  let d := a.toPiece hE heU
  let Φ : ℝ × b.Cover → hA.piece hE he := fun p => d (F p)
  have hΦ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod J) (𝓡 4) ∞ Φ := fun p =>
    (hF p).comp _ _ (d.isLocalDiffeomorph _)
  have hbase : ∀ p : ℝ × b.Cover, hA.base hE he (Φ p) = g (p.1, b.proj p.2) := fun p =>
    congrArg Subtype.val (RootData.base_toPiece (F p))
  refine ⟨Φ, ⟨hΦ.contMDiff.contMDiffOn, fun p _ =>
      ((hΦ p).mfderivToContinuousLinearEquiv (by simp)).bijective,
    fun p _ p' _ hpp => ?_, fun h t y _ => ?_⟩, fun x => ?_, hbase, fun {f p B} hB i => ?_⟩
  · have h1 : F p = F p' := d.injective hpp
    have h2 : (p.1, b.proj p.2) = (p'.1, b.proj p'.2) :=
      hgi (congrArg Subtype.val (congrArg a.proj h1))
    refine Prod.ext (Prod.ext_iff.1 h2).1 (RootData.Cover.ext (Prod.ext_iff.1 h2).2 fun i => ?_)
    have h3 : r i (p.1, b.proj p.2) * b.root i p.2 = r i (p'.1, b.proj p'.2) * b.root i p'.2 :=
      congrArg (a.root i) h1
    rw [h2] at h3
    exact mul_left_cancel₀ (hr0 i _) h3
  · refine (congrArg d (?_ : F (t, h • y) = h • F (t, y))).trans (a.toPiece_smul hE heU h _)
    exact RootData.Cover.ext rfl fun i => mul_left_comm _ _ _
  · obtain ⟨y, rfl⟩ := d.surjective x
    obtain ⟨p, hp⟩ := hgU.superset (a.proj y).2
    refine ⟨(p.1, ⟨(p.2, fun i => a.root i y / r i p), fun i => ?_⟩), congrArg d
      (RootData.Cover.ext (Subtype.ext hp) fun i => mul_div_cancel₀ _ (hr0 i _))⟩
    rw [div_pow, RootData.root_sq, div_eq_iff (pow_ne_zero 2 (hr0 i p)), mul_comm, ← hr, hp]
    rfl
  · have hb := isLocalDiffeomorph_base (hA := hA) (hE := hE) (he := he) (Φ p)
    have h1 := (hb.mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      ((hΦ p).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := ((hg (p.1, b.proj p.2)).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      (f := Prod.map id b.proj) ((hp p).mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 := hasMFDerivAt_unique (h1.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p => (hbase p).symm)) h2
    have h4 := mfderiv_prodMap_cylinderFrame (f := b.liftFrame f) (f' := f) (p := p)
      (hasDerivAt_id p.1) ((RootData.isLocalDiffeomorph_proj J ∞ p.2).mdifferentiableAt (by simp))
      (fun i => RootData.mfderiv_proj_liftFrame i p.2) i
    have h5 : mfderiv (𝓡 4) I (hA.base hE he) (Φ p) (∑ j, B i j • (hA.piece hE he).frame j (Φ p)) =
        ∑ j, B i j • e j (hA.base hE he (Φ p)) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [_root_.map_smul, mfderiv_base_frame]
    refine (hb.mfderivToContinuousLinearEquiv (by simp)).injective
      ((congrArg (fun L : ℝ × E' →L[ℝ] E => L (cylinderFrame (b.liftFrame f) i p)) h3).trans
        ((congrArg (mfderiv (𝓘(ℝ, ℝ).prod J) I g (p.1, b.proj p.2)) h4).trans
          ((hB i).trans (Eq.trans ?_ h5.symm))))
    rw [hbase]

end Cover

section Part

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {G : Type} [Group G] {q : G → ℍ[ℝ]}
  [MulAction G N] {X Y : Piece G q} {k : X → Y} {Φ : ℝ × N → X} {S : Set ℝ}

/-- **Coordinates on a part** of a piece. -/
theorem Piece.IsPart.isCylinderMap_comp (hk : Piece.IsPart k)
    (h : IsCylinderMap (𝓡 4) J G S Φ) (hS : IsOpen S) : IsCylinderMap (𝓡 4) J G S (k ∘ Φ) where
  contMDiffOn := hk.contMDiff.comp_contMDiffOn h.contMDiffOn
  bijective_mfderiv p hp := by
    rw [mfderiv_comp p ((hk.contMDiff _).mdifferentiableAt (by simp))
      ((h.contMDiffAt hS hp).mdifferentiableAt (by simp))]
    exact (hk.bijective_mfderiv _).comp (h.bijective_mfderiv p hp)
  injOn := hk.injective.comp_injOn h.injOn
  smul g t y ht := (congrArg k (h.smul g t y ht)).trans (hk.map_smul g _)

omit [MulAction G N] in
/-- The orientation of the coordinates on a part. -/
theorem Piece.IsPart.det_coeff_pos (hk : Piece.IsPart k) {p : ℝ × N}
    (hΦ : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) (𝓡 4) Φ p) {f : Fin 3 → (y : N) → TangentSpace J y}
    {B : Matrix (Fin 4) (Fin 4) ℝ} (hB : 0 < B.det)
    (h : ∀ i, mfderiv (𝓘(ℝ, ℝ).prod J) (𝓡 4) Φ p (cylinderFrame f i p) =
      ∑ j, B i j • X.frame j (Φ p)) :
    0 < (Matrix.of fun i j => Y.isLocalFrameOn.coeff j (k (Φ p))
      (mfderiv (𝓘(ℝ, ℝ).prod J) (𝓡 4) (k ∘ Φ) p (cylinderFrame f i p))).det := by
  obtain ⟨A, hA, hA'⟩ := hk.exists_matrix (Φ p)
  have h1 : 0 < (B * A).det := by
    rw [Matrix.det_mul]
    exact mul_pos hB hA
  refine h1.trans_eq (congrArg Matrix.det (Matrix.ext fun i j => ?_))
  have h2 : mfderiv (𝓘(ℝ, ℝ).prod J) (𝓡 4) (k ∘ Φ) p (cylinderFrame f i p) =
      ∑ j, (B * A) i j • Y.frame j (k (Φ p)) := by
    refine (mfderiv_comp_apply p ((hk.contMDiff _).mdifferentiableAt (by simp)) hΦ _).trans
      ((congrArg (mfderiv (𝓡 4) (𝓡 4) k (Φ p)) (h i)).trans ?_)
    rw [map_sum]
    simp only [_root_.map_smul, hA', Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
    exact Finset.sum_comm
  rw [Matrix.of_apply, h2]
  exact (Y.isLocalFrameOn.coeff_sum_smul (mem_univ (k (Φ p))) ((B * A) i) j).symm

end Part

end FurtherProofs.PropertyP
