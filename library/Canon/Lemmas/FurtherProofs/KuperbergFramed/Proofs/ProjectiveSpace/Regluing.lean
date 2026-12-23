/-
The framed manifold which is glued from the two solid tori by a twist.
-/
import Canon.Bridge.Proofs.Skein.Transfer
import Canon.Lemmas.Manifold.FramingHomotopyDiffeomorph
import Canon.Lemmas.Manifold3.HeegaardDiagram
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.ProjectiveSpace.SlabTwist
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.GluedDiagram
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.GluedFrame

/-!
# The two solid tori glued by a twist

The product of the 2-sphere and the circle is cut along its torus and glued again by a
twist. Two slanted framings of the two solid tori give a framing of the new manifold, and the two
meridians are a Heegaard diagram of it.

## Main definitions

* `FurtherProofs.KuperbergFramed.ProjectiveSpace.IsRegluing G f N j₁ j₂ k F`: the manifold `N`
  with the framing `F` is glued in this way.

## Main results

* `FurtherProofs.KuperbergFramed.ProjectiveSpace.exists_isRegluing`: such manifolds exist.
-/

open scoped Manifold ContDiff Topology
open Set Filter Kuperberg Kuperberg.SphereCircle Module
open FurtherProofs.KuperbergHennings (IsSlabMap IsLevelGluing)

noncomputable section

namespace FurtherProofs.KuperbergFramed.ProjectiveSpace

/-- The closed manifold `N` with the function `k` and the framing `F` is glued from the two solid
tori of the product of the 2-sphere and the circle by the twist with the function `G`. The maps `j₁`
and `j₂` are the inclusions of neighbourhoods of the lower and of the upper solid torus, whose
framings slant by the functions `f + G'` and `f`. -/
structure IsRegluing (G f : ℝ → ℝ) (N : BordismB.ClosedOrientedManifold 3)
    (j₁ j₂ : Space → N.carrier) (k : N.carrier → ℝ)
    (F : (q : N.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) q) : Prop where
  /-- The function on the glued manifold is smooth. -/
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k
  /-- The inclusion of the lower piece is a local diffeomorphism. -/
  isLocalDiffeomorphAt_fst : ∀ p, height p < 1 / 6 → IsLocalDiffeomorphAt model (𝓡 3) ∞ j₁ p
  /-- The inclusion of the upper piece is a local diffeomorphism. -/
  isLocalDiffeomorphAt_snd : ∀ p, -(1 / 6) < height p → IsLocalDiffeomorphAt model (𝓡 3) ∞ j₂ p
  /-- The inclusion of the lower piece preserves the orientation. -/
  preservesAt_fst : ∀ p, height p < 1 / 6 → orientation.PreservesAt N.orientation j₁ p
  /-- The inclusion of the upper piece preserves the orientation. -/
  preservesAt_snd : ∀ p, -(1 / 6) < height p → orientation.PreservesAt N.orientation j₂ p
  /-- The inclusion of the lower piece is injective. -/
  injOn_fst : InjOn j₁ {p | height p < 1 / 6}
  /-- The inclusion of the upper piece is injective. -/
  injOn_snd : InjOn j₂ {p | -(1 / 6) < height p}
  /-- The function on the glued manifold is the height on the lower piece. -/
  apply_fst : ∀ p, height p < 1 / 6 → k (j₁ p) = height p
  /-- The function on the glued manifold is the height on the upper piece. -/
  apply_snd : ∀ p, -(1 / 6) < height p → k (j₂ p) = height p
  /-- The points of the upper piece are glued to the points of the lower piece by the twist. -/
  snd_eq : ∀ p, |height p| < 1 / 6 → j₂ p = j₁ (twist G p)
  /-- The points of the lower piece. -/
  exists_fst : ∀ q, k q < 1 / 6 → ∃ p, height p < 1 / 6 ∧ j₁ p = q
  /-- The points of the upper piece. -/
  exists_snd : ∀ q, -(1 / 6) < k q → ∃ p, -(1 / 6) < height p ∧ j₂ p = q
  /-- The frames are a framing. -/
  isFraming : Manifold.IsFraming N.orientation F
  /-- The framing of the lower piece. -/
  frame_fst : ∀ p, height p < 1 / 6 → ∀ v,
    F (j₁ p) v = mfderiv model (𝓡 3) j₁ p (frameOf (direct fun t => f t + deriv G t) p v)
  /-- The framing of the upper piece. -/
  frame_snd : ∀ p, -(1 / 6) < height p → ∀ v,
    F (j₂ p) v = mfderiv model (𝓡 3) j₂ p (frameOf (direct f) p v)
  /-- The two meridians are a Heegaard diagram. -/
  isHeegaardDiagram : Manifold3.IsHeegaardDiagram 1 {q | k q ≤ 0} {q | 0 ≤ k q}
    (fun i => j₁ ∘ lowerCircle i) fun i => j₂ ∘ upperCircle i

variable {G f : ℝ → ℝ}

/-- **The two solid tori can be glued by the twist.** -/
theorem exists_isRegluing (h : IsTwist G) (hf : Continuous f) :
    ∃ N j₁ j₂ k F, IsRegluing G f N j₁ j₂ k F := by
  have := boundarylessManifold
  obtain ⟨Y, _, _, _, _, _, o, Φ, hΦ⟩ := Skein.OtherBridge.exists_euclidean_model
    (I := model) (M := Space) (by simp) orientation
  let Y₀ : BordismB.ClosedOrientedManifold 3 := { carrier := Y, orientation := o }
  have hd : (0 : ℝ) < 1 / 6 := by norm_num
  have hper : ∀ t, 1 / 7 ≤ |t| → Circle.exp (G t / logRate) = 1 := h.exp_eq_one
  have hper' : ∀ t, 1 / 7 ≤ |t| → Circle.exp ((-G) t / logRate) = 1 := fun t ht => by
    rw [Pi.neg_apply, neg_div, Circle.exp_neg, hper t ht, inv_one]
  have hsymm : ∀ p, Φ.symm (Φ p) = p := Φ.symm_apply_apply
  have hslab : IsSlabMap Y₀ (height ∘ Φ.symm) (1 / 6) (Φ ∘ twist G ∘ Φ.symm)
      (Φ ∘ twist (-G) ∘ Φ.symm) := by
    refine ⟨fun y _ => ?_, fun y _ => ?_, fun y _ => ?_, fun y _ => ?_, fun y hy => ?_,
      fun y hy => ?_, fun y hy => ?_⟩
    · simp [hsymm]
    · simp [hsymm]
    · simp [hsymm, twist_neg_twist]
    · have := twist_neg_twist (-G) (Φ.symm y)
      rw [neg_neg] at this
      simp [hsymm, this]
    · exact Φ.contMDiff.contMDiffAt.comp y
        ((contMDiffAt_twist h.contDiff hper hy).comp y Φ.symm.contMDiff.contMDiffAt)
    · exact Φ.contMDiff.contMDiffAt.comp y
        ((contMDiffAt_twist h.contDiff.neg hper' hy).comp y Φ.symm.contMDiff.contMDiffAt)
    · have h1 : MDifferentiableAt model model (twist G) (Φ.symm y) :=
        (contMDiffAt_twist h.contDiff hper hy).mdifferentiableAt (by simp)
      have h2 : MDifferentiableAt (𝓡 3) model Φ.symm y :=
        Φ.symm.contMDiff.mdifferentiableAt (by simp)
      exact Manifold.Orientation.PreservesAt.comp (hΦ _) ((preservesAt_twist h hy).comp
        (hΦ.diffeomorph_symm y) h1 h2) (Φ.contMDiff.mdifferentiableAt (by simp)) (h1.comp y h2)
  have hheight : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (height ∘ Φ.symm) :=
    contMDiff_height.comp Φ.symm.contMDiff
  have hzero : (height ∘ Φ.symm) (Φ (lowerCircle 0 1)) = 0 := by
    have := (isHeegaardDiagram.lower_subset 0 (mem_range_self 1))
    simpa [hsymm] using le_antisymm this.1 this.2
  obtain ⟨N, j₁, j₂, k, H⟩ := hslab.exists_isLevelGluing hheight hd hzero
  obtain ⟨F₁, hF₁⟩ := Manifold.exists_frame_map_diffeomorph Φ
    (frameOf (direct fun t => f t + deriv G t))
  obtain ⟨F₂, hF₂⟩ := Manifold.exists_frame_map_diffeomorph Φ (frameOf (direct f))
  have hG' : Continuous fun t => f t + deriv G t :=
    hf.add (h.contDiff.continuous_deriv (by simp))
  have hF : ∀ y, |(height ∘ Φ.symm) y| < 1 / 6 → ∀ v,
      mfderiv (𝓡 3) (𝓡 3) (Φ ∘ twist G ∘ Φ.symm) y (F₂ y v) =
        F₁ ((Φ ∘ twist G ∘ Φ.symm) y) v := fun y hy v => by
    obtain ⟨p, rfl⟩ : ∃ p, Φ p = y := ⟨Φ.symm y, Φ.apply_symm_apply y⟩
    have hp : |height p| < 1 / 6 := by simpa [hsymm] using hy
    have h1 : ∀ q q' : Y, q = q' → (F₁ q v : EuclideanSpace ℝ (Fin 3)) = F₁ q' v := by
      rintro _ _ rfl
      rfl
    have h2 : (Φ ∘ twist G ∘ Φ.symm) (Φ p) = Φ (twist G p) := by simp [hsymm]
    have h3 : (Φ ∘ twist G ∘ Φ.symm) ∘ Φ = Φ ∘ twist G := by
      funext q
      simp [hsymm]
    have h4 := mfderiv_comp p ((hslab.contMDiffAt (Φ p) hy).mdifferentiableAt (by simp))
      (Φ.contMDiff.mdifferentiableAt (x := p) (by simp))
    have h5 := mfderiv_comp p (Φ.contMDiff.mdifferentiableAt (x := twist G p) (by simp))
      ((contMDiffAt_twist h.contDiff hper hp).mdifferentiableAt (by simp))
    rw [h3, h5] at h4
    refine Eq.trans ?_ ((h1 _ _ h2).trans ((hF₁ _ v).trans (congrArg
      (mfderiv model (𝓡 3) Φ (twist G p)) (mfderiv_twist h hp v).symm))).symm
    exact (congrArg (mfderiv (𝓡 3) (𝓡 3) (Φ ∘ twist G ∘ Φ.symm) (Φ p)) (hF₂ p v)).trans
      (DFunLike.congr_fun h4 _).symm
  obtain ⟨F, hF0, hF₁', hF₂'⟩ := H.exists_isFraming hslab hheight.continuous hd
    ((isFraming_direct hG').map_diffeomorph Φ hΦ hF₁)
    ((isFraming_direct hf).map_diffeomorph Φ hΦ hF₂) hF
  have himage : ∀ P : ℝ → Prop, Φ.toHomeomorph '' {p | P (height p)} =
      {y | P ((height ∘ Φ.symm) y)} := fun P => by
    ext y
    obtain ⟨p, rfl⟩ : ∃ p, Φ p = y := ⟨Φ.symm y, Φ.apply_symm_apply y⟩
    constructor
    · rintro ⟨q, hq, hqp⟩
      obtain rfl := Φ.injective hqp
      simpa [hsymm] using hq
    · exact fun hp => ⟨p, by simpa [hsymm] using hp, rfl⟩
  have hD := isHeegaardDiagram.image Φ.toHomeomorph
  rw [show Φ.toHomeomorph '' lowerBody = _ from himage (· ≤ 0),
    show Φ.toHomeomorph '' upperBody = _ from himage (0 ≤ ·)] at hD
  have hcomp : ∀ {j : Y → N.carrier} {p : Space}, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ j (Φ p) →
      ∀ w : TangentSpace model p, mfderiv model (𝓡 3) (j ∘ Φ) p w =
        mfderiv (𝓡 3) (𝓡 3) j (Φ p) (mfderiv model (𝓡 3) Φ p w) := fun {j p} hj w => by
    rw [mfderiv_comp p (hj.mdifferentiableAt (by simp)) (Φ.contMDiff.mdifferentiableAt (by simp))]
    rfl
  have hlt : ∀ p, height p < 1 / 6 → (height ∘ Φ.symm) (Φ p) < 1 / 6 := fun p hp => by
    simpa [hsymm] using hp
  have hgt : ∀ p, -(1 / 6) < height p → -(1 / 6) < (height ∘ Φ.symm) (Φ p) := fun p hp => by
    simpa [hsymm] using hp
  refine ⟨N, j₁ ∘ Φ, j₂ ∘ Φ, k, F, H.contMDiff, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_,
    fun p hp => ?_, fun p hp q hq hpq => ?_, fun p hp q hq hpq => ?_, fun p hp => ?_,
    fun p hp => ?_, fun p hp => ?_, fun q hq => ?_, fun q hq => ?_, hF0, fun p hp v => ?_,
    fun p hp v => ?_, ?_⟩
  · exact (Φ.isLocalDiffeomorph p).comp _ _ (H.isLocalDiffeomorphAt_fst _ (hlt p hp))
  · exact (Φ.isLocalDiffeomorph p).comp _ _ (H.isLocalDiffeomorphAt_snd _ (hgt p hp))
  · exact (H.preservesAt_fst _ (hlt p hp)).comp (hΦ p)
      ((H.isLocalDiffeomorphAt_fst _ (hlt p hp)).mdifferentiableAt (by simp))
      (Φ.contMDiff.mdifferentiableAt (by simp))
  · exact (H.preservesAt_snd _ (hgt p hp)).comp (hΦ p)
      ((H.isLocalDiffeomorphAt_snd _ (hgt p hp)).mdifferentiableAt (by simp))
      (Φ.contMDiff.mdifferentiableAt (by simp))
  · exact Φ.injective (H.injOn_fst (hlt p hp) (hlt q hq) hpq)
  · exact Φ.injective (H.injOn_snd (hgt p hp) (hgt q hq) hpq)
  · exact (H.apply_fst _ (hlt p hp)).trans (congrArg height (hsymm p))
  · exact (H.apply_snd _ (hgt p hp)).trans (congrArg height (hsymm p))
  · refine (H.snd_eq (Φ p) (by simpa [hsymm] using hp)).trans (congrArg j₁ ?_)
    simp [hsymm]
  · obtain ⟨y, hy, rfl⟩ := H.exists_fst q hq
    exact ⟨Φ.symm y, hy, congrArg j₁ (Φ.apply_symm_apply y)⟩
  · obtain ⟨y, hy, rfl⟩ := H.exists_snd q hq
    exact ⟨Φ.symm y, hy, congrArg j₂ (Φ.apply_symm_apply y)⟩
  · rw [hcomp (H.isLocalDiffeomorphAt_fst _ (hlt p hp)), ← hF₁]
    exact hF₁' _ (hlt p hp) v
  · rw [hcomp (H.isLocalDiffeomorphAt_snd _ (hgt p hp)), ← hF₂]
    exact hF₂' _ (hgt p hp) v
  · exact H.isHeegaardDiagram hheight.continuous hd hD

end FurtherProofs.KuperbergFramed.ProjectiveSpace

end
