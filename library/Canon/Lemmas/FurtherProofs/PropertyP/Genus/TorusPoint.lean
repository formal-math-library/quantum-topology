/-
Points of coverings of products of a torus and a surface.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.SurfaceEnd
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Descend
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.LiftMap

/-!
# Products of a torus and a surface in a covering

The points of `torusPiece n hv` are given by a point of the surface and a point of the plane over
the torus.  A map of these to a framed space, on which square roots of two functions change their
sign along the torus, is a part of the covering of that space.

## Main definitions

* `FurtherProofs.PropertyP.torusPiece.mk`: the points.

## Main results

* `FurtherProofs.PropertyP.exists_isPart_torusPiece`
-/

open scoped Manifold ContDiff
open Set Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

variable {P : Type} [TopologicalSpace P] [ChartedSpace ℂ P] [IsManifold 𝓘(ℝ, ℂ) ∞ P] [T2Space P]
  [SigmaCompactSpace P] {v : Fin 2 → (p : P) → TangentSpace 𝓘(ℝ, ℂ) p}

/-- The point of the covering of the product over a point of the surface and a point of the plane
over the torus. -/
def torusPiece.mk (n : Fin 2 → ℤ) (hv : IsLocalFrameOn 𝓘(ℝ, ℂ) ℂ ∞ v univ)
    (p : P × EuclideanSpace ℝ (Fin 2)) : torusPiece n hv :=
  (torusRoots P).toPiece finrank_complex_prod
    (isLocalFrameOn_stableFrame hv (isStableFrame_torusTangent n)) (torusLift p.1 p.2)

section Point

variable (n : Fin 2 → ℤ) (hv : IsLocalFrameOn 𝓘(ℝ, ℂ) ℂ ∞ v univ)

theorem torusPiece.base_mk (p : P × EuclideanSpace ℝ (Fin 2)) :
    torusBase n hv (torusPiece.mk n hv p) = (p.1, FlatTorus.proj p.2) := RootData.base_toPiece _

theorem torusPiece.mk_eq_iff (p p' : P × EuclideanSpace ℝ (Fin 2)) :
    torusPiece.mk n hv p = torusPiece.mk n hv p' ↔
      p.1 = p'.1 ∧ ∀ i, ∃ m : ℤ, p.2 i = p'.2 i + 2 * m :=
  (RootData.toPiece _ _ _).injective.eq_iff.trans torusLift_eq_iff

/-- The group acts by translations of the torus. -/
theorem torusPiece.smul_mk (g : Fin 2 → ℤˣ) (p : P) {s s' : EuclideanSpace ℝ (Fin 2)}
    (h : ∀ i, s' i = s i + if g i = 1 then 0 else 1) :
    g • torusPiece.mk n hv (p, s) = torusPiece.mk n hv (p, s') :=
  ((torusRoots P).toPiece_smul _ _ g _).symm.trans
    (congrArg ((torusRoots P).toPiece _ _) (smul_torusLift g p h))

theorem torusPiece.exists_mk_eq (x : torusPiece n hv) : ∃ p, torusPiece.mk n hv p = x := by
  obtain ⟨s, hs⟩ := Manifold.FlatTorus.proj_surjective (torusBase n hv x).2
  obtain ⟨g, hg⟩ : ∃ g : Fin 2 → ℤˣ, g • torusPiece.mk n hv ((torusBase n hv x).1, s) = x :=
    RootData.base_eq_iff.1 ((torusPiece.base_mk n hv _).trans (Prod.ext rfl hs))
  exact ⟨(_, WithLp.toLp 2 fun i => s i + if g i = 1 then 0 else 1),
    (torusPiece.smul_mk n hv g _ fun i => rfl).symm.trans hg⟩

theorem torusPiece.isLocalDiffeomorph_mk :
    IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓡 4) ∞ (torusPiece.mk n hv) := fun p => by
  have h1 : Continuous (torusPiece.mk n hv) := by
    refine (RootData.toPiece _ _ _).contMDiff.continuous.comp
      (RootData.isClosedEmbedding_val.isInducing.continuous_iff.2 ?_)
    refine (continuous_fst.prodMk ((Manifold.FlatTorus.contMDiff_proj ∞).continuous.comp
      continuous_snd)).prodMk (continuous_pi fun i => ?_)
    fun_prop
  refine IsLocalDiffeomorphAt.of_comp_left (q := torusBase n hv) h1.continuousAt
    (RootData.isLocalDiffeomorph_base _) ?_
  have h3 := ((Diffeomorph.refl 𝓘(ℝ, ℂ) P ∞).isLocalDiffeomorph p.1).prodMap
    (Manifold.FlatTorus.isLocalDiffeomorph_proj (d := 2) ∞ p.2)
  rwa [show torusBase n hv ∘ torusPiece.mk n hv = _ from funext (torusPiece.base_mk n hv)]

/-- The frame in the coordinates of the torus. -/
theorem torusPiece.mfderiv_mk (p : P × EuclideanSpace ℝ (Fin 2)) (i : Fin 4) :
    mfderiv (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓡 4) (torusPiece.mk n hv) p
      (stableFrame v torusNormal (torusTangent n) i (p.1, FlatTorus.proj p.2) :
        ℂ × EuclideanSpace ℝ (Fin 2)) = (torusPiece n hv).frame i (torusPiece.mk n hv p) := by
  refine ((RootData.isLocalDiffeomorph_base _).mfderivToContinuousLinearEquiv (by simp)).injective
    (Eq.trans ?_ (RootData.mfderiv_base_frame i _).symm)
  refine (mfderiv_comp_apply p ((RootData.contMDiff_base _).mdifferentiableAt (by simp))
    ((torusPiece.isLocalDiffeomorph_mk n hv p).contMDiffAt.mdifferentiableAt
      (by simp)) _).symm.trans ?_
  have h1 : HasMFDerivAt (𝓡 2) (𝓡 2) FlatTorus.proj p.2
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := by
    rw [← Manifold.FlatTorus.mfderiv_proj]
    exact ((Manifold.FlatTorus.contMDiff_proj ∞ _).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := HasMFDerivAt.prodMap (p := p) (hasMFDerivAt_id (I := 𝓘(ℝ, ℂ)) p.1) h1
  rw [mfderiv_id, h1.mfderiv] at h2
  have h3 := torusPiece.base_mk n hv p
  refine (DFunLike.congr_fun ((h2.congr_of_eventuallyEq (.of_forall
    (torusPiece.base_mk n hv))).mfderiv) _).trans ?_
  exact (congrArg (fun w => (stableFrame v torusNormal (torusTangent n) i w :
    ℂ × EuclideanSpace ℝ (Fin 2))) h3).symm

end Point

section Map

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {W : Type} [TopologicalSpace W] [T2Space W] [SigmaCompactSpace W]
  [ChartedSpace H W] [IsManifold I ∞ W] {e : Fin 4 → (w : W) → TangentSpace I w}
  {A : Fin 2 → W → ℂ} {U : Opens W} {hA : IsLabelling I A U} {hE : finrank ℝ E = 4}
  {he : IsLocalFrameOn I E ∞ e univ}

/-- **Neighbourhoods of tori in coverings.** -/
theorem exists_isPart_torusPiece [Nonempty (hA.piece hE he)] (n : Fin 2 → ℤ)
    (hv : IsLocalFrameOn 𝓘(ℝ, ℂ) ℂ ∞ v univ) {g : P × EuclideanSpace ℝ (Fin 2) → W}
    (hg : ContMDiff (𝓘(ℝ, ℂ).prod (𝓡 2)) I ∞ g) (hgU : ∀ p, g p ∈ U)
    {ρ : Fin 2 → P × EuclideanSpace ℝ (Fin 2) → ℂ} (hρ : ∀ i, Continuous (ρ i))
    (h : ∀ i p, ρ i p ^ 2 = A i (g p))
    (hper : ∀ p s s' (m : Fin 2 → ℤ), (∀ i, (s' i : ℝ) = s i + m i) →
      g (p, s') = g (p, s) ∧ ∀ i, ρ i (p, s') = (-1) ^ m i * ρ i (p, s))
    (hgi : ∀ p p', g p = g p' → p.1 = p'.1 ∧ ∀ i, ∃ m : ℤ, p.2 i = p'.2 i + m)
    (hM : ∀ p, ∃ M : Matrix (Fin 4) (Fin 4) ℝ, 0 < M.det ∧ ∀ i,
      (mfderiv (𝓘(ℝ, ℂ).prod (𝓡 2)) I g p (stableFrame v torusNormal (torusTangent n) i
        (p.1, FlatTorus.proj p.2) : ℂ × EuclideanSpace ℝ (Fin 2)) : E) =
          ∑ j, M i j • e j (g p)) :
    ∃ τ : torusPiece n hv → hA.piece hE he, Piece.IsPart τ ∧
      ∀ p, hA.base hE he (τ (torusPiece.mk n hv p)) = g p ∧
        ∀ i, hA.root hE he i (τ (torusPiece.mk n hv p)) = ρ i p := by
  obtain ⟨Θ, hΘ, hΘ'⟩ := IsLabelling.exists_lift (hA := hA) (hE := hE) (he := he) isOpen_univ
    hg.contMDiffOn (fun p _ => hgU p) (fun i => (hρ i).continuousOn) fun i p _ => h i p
  have hΘ : ContMDiff (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓡 4) ∞ Θ := contMDiffOn_univ.1 hΘ
  have hΘ1 (p) : hA.base hE he (Θ p) = g p := (hΘ' p trivial).1
  have hΘ2 (p i) : hA.root hE he i (Θ p) = ρ i p := (hΘ' p trivial).2 i
  have hl := torusPiece.isLocalDiffeomorph_mk n hv
  -- the points of the covering
  have hρ0 (i p) : ρ i p ≠ 0 := hΘ2 p i ▸ IsLabelling.root_ne_zero i (Θ p)
  have key : ∀ p p', Θ p = Θ p' ↔ torusPiece.mk n hv p = torusPiece.mk n hv p' := fun p p' => by
    rw [torusPiece.mk_eq_iff]
    refine ⟨fun hp => ?_, fun ⟨hp, hm⟩ => ?_⟩
    · obtain ⟨h1, h2⟩ := hgi p p' (by rw [← hΘ1, hp, hΘ1])
      choose m hm using h2
      refine ⟨h1, fun i => ?_⟩
      have h3 := (hper p'.1 p'.2 p.2 m hm).2 i
      rw [← h1, ← hΘ2 p, hp, hΘ2, h1, right_eq_mul₀ (hρ0 i _)] at h3
      rcases Int.even_or_odd' (m i) with ⟨l, hl | hl⟩
      · exact ⟨l, by simpa [hl] using hm i⟩
      · rw [Odd.neg_one_zpow ⟨l, hl⟩] at h3
        norm_num at h3
    · choose m hm using hm
      obtain ⟨h1, h2⟩ := hper p'.1 p'.2 p.2 (fun i => 2 * m i) fun i => by simpa using hm i
      have h3 : (p'.1, p.2) = p := Prod.ext hp.symm rfl
      rw [h3] at h1 h2
      refine IsLabelling.ext ((hΘ1 p).trans (h1.trans (hΘ1 p').symm)) fun i => ?_
      rw [hΘ2, hΘ2, h2, zpow_mul, zpow_ofNat, neg_one_sq, one_zpow, one_mul]
  obtain ⟨τ, hτ, -, hτs⟩ := exists_descend (Q := hA.piece hE he) isOpen_univ (fun p _ => hl p)
    hΘ.contMDiffOn (fun p _ p' _ hp => (key p p').2 hp) fun _ => Classical.arbitrary _
  have hτ1 (p) : τ (torusPiece.mk n hv p) = Θ p := hτ p trivial
  refine ⟨τ, ⟨fun x y hxy => ?_, fun x => ?_, fun a x => ?_, fun x => ?_⟩, fun p => ?_⟩
  · obtain ⟨p, rfl⟩ := torusPiece.exists_mk_eq n hv x
    obtain ⟨p', rfl⟩ := torusPiece.exists_mk_eq n hv y
    rw [hτ1, hτ1] at hxy
    exact (key p p').1 hxy
  · obtain ⟨p, rfl⟩ := torusPiece.exists_mk_eq n hv x
    exact hτs p trivial
  · obtain ⟨⟨p, s⟩, rfl⟩ := torusPiece.exists_mk_eq n hv x
    let s' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => s i + if a i = 1 then 0 else 1
    obtain ⟨h1, h2⟩ := hper p s s' (fun i => if a i = 1 then 0 else 1) fun i => by simp [s']
    rw [torusPiece.smul_mk n hv a p (s' := s') fun i => rfl, hτ1, hτ1]
    refine IsLabelling.ext ((hΘ1 _).trans (h1.trans ((hΘ1 _).symm.trans
      (IsLabelling.base_smul a _).symm))) fun i => ?_
    rw [hΘ2, h2, IsLabelling.root_smul, hΘ2]
    rcases Int.units_eq_one_or (a i) with h3 | h3 <;> simp [h3]
  · obtain ⟨p, rfl⟩ := torusPiece.exists_mk_eq n hv x
    obtain ⟨M, hM0, hM⟩ := hM p
    refine ⟨M, hM0, fun i => ?_⟩
    have h1 : MDifferentiableAt (𝓡 4) (𝓡 4) τ (torusPiece.mk n hv p) :=
      (hτs p trivial).mdifferentiableAt (by simp)
    rw [← torusPiece.mfderiv_mk, hτ1]
    refine (mfderiv_comp_apply p h1 ((hl p).contMDiffAt.mdifferentiableAt
      (by simp)) _).symm.trans ?_
    rw [show τ ∘ torusPiece.mk n hv = Θ from funext hτ1]
    refine mfderiv_eq_sum_of_comp (IsLabelling.isLocalDiffeomorph_base _) (fun k =>
      IsLabelling.mfderiv_base_frame k _) ((hΘ p).mdifferentiableAt (by simp))
      (.of_forall hΘ1) ((hM i).trans ?_)
    rw [hΘ1]
  · rw [hτ1]
    exact hΘ' p trivial

end Map

end FurtherProofs.PropertyP
