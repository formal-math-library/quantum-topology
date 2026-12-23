/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.BoundaryInverse
import Canon.Lemmas.FurtherTheorems.SLnInjective.StarMaps
import Canon.Lemmas.FurtherTheorems.SLnInjective.WebGluing

/-!
# Being a web near a point, on walls too, does not depend on coordinates

## Main results

* `FurtherTheorems.SLnInjective.IsWebAt.image`: images under charts of thickened surfaces.
* `FurtherTheorems.SLnInjective.isOpenChart_wallChart`: a chart at a wall is one.
-/

open Set Filter Skein
open scoped Topology Manifold ContDiff

noncomputable section

namespace FurtherTheorems.SLnInjective

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n : ℕ} {A : Set (TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))} {V : Set (S × ℝ)}
  {T : Fin n → Set (S × ℝ)} {p : S × ℝ} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {S' : Type*}
  [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S'] {Φ : S → S'} {f : ℝ → ℝ}
  {U : Set (S × ℝ)}
  {A' : Set (TangentPair (I'.prod 𝓘(ℝ, ℝ)) (S' × ℝ))} {W : Set (S' × ℝ)}
  {X : Fin n → Set (S' × ℝ)}

/-- **Being a web near a point does not depend on coordinates.** -/
theorem IsWebAt.image [T2Space S] (hA : IsWebAt A V T p)
    (h : IsOpenChart (I.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) (Prod.map Φ f) U) (hp : p ∈ U)
    (hΦ : MDifferentiableAt I I' Φ p.1) (hf : DifferentiableAt ℝ f p.2) (hf' : 0 < deriv f p.2)
    (hbd : Φ p.1 ∈ I'.boundary S' ↔ p.1 ∈ I.boundary S)
    (hA' : AgreeNear A' (tangentPairMap (Prod.map Φ f) '' (A ∩ pairsOver U)) (Prod.map Φ f p))
    (hV : p ∈ V ↔ Prod.map Φ f p ∈ W) (hT : ∀ k, p ∈ T k ↔ Prod.map Φ f p ∈ X k) :
    IsWebAt A' W X (Prod.map Φ f p) := by
  rcases hA with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, s, h4⟩
  · refine Or.inl ⟨?_, fun k hk => h2 k ((hT k).2 hk), h3.image h hp hA' hV⟩
    rw [← ModelWithCorners.compl_boundary] at h1 ⊢
    exact fun h5 => h1 (hbd.1 h5)
  · obtain ⟨δ, h0, h1', hU⟩ := s.exists_shrink (h.isOpen.mem_nhds hp)
    refine Or.inr ⟨hbd.2 h1, fun h5 => h2 (hV.2 h5), by simpa only [← hT] using h3,
      ((s.shrink h0 h1').image h hp hU).congr hA'.symm, h4.num_eq, fun k => ?_⟩
    obtain ⟨r, hr, h5⟩ := h4.vertical k
    refine ⟨deriv f p.2 * r, mul_pos hf' hr, ?_⟩
    set L : S × ℝ → E × ℝ →L[ℝ] E' × ℝ := fun q =>
      mfderiv (I.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) (Prod.map Φ f) q with hL
    have h6 : L p (0, r) = (0, deriv f p.2 * r) := by
      have h7 := mfderiv_prodMap hΦ hf.mdifferentiableAt
      rw [mfderiv_eq_fderiv] at h7
      refine (congrArg (fun M : E × ℝ →L[ℝ] E' × ℝ => M (0, r)) h7).trans (Prod.ext ?_ ?_)
      · exact map_zero (mfderiv I I' Φ p.1)
      · show fderiv ℝ f p.2 r = _
        rw [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]
    have h8 : (s.shrink h0 h1').framing k = s.framing k := s.framing_shrink h0 h1' k
    exact (congrArg (fun q => L q ((s.shrink h0 h1').framing k))
      ((s.shrink h0 h1').proj_end k)).trans
      ((congrArg (L p) (h8.trans h5)).trans h6)

end General

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {ψ : EuclideanHalfSpace 2 → S}
  {f : ℝ → ℝ}

/-- The standard half-ball without its sides off the wall. -/
def openHalfBall : Set (EuclideanHalfSpace 2 × ℝ) :=
  {p | (∀ l, |p.1.1 l| < 3) ∧ |p.2| < 3}

theorem isOpen_openHalfBall : IsOpen openHalfBall := by
  have h1 : ∀ l, Continuous fun p : EuclideanHalfSpace 2 × ℝ => |p.1.1 l| := fun l =>
    continuous_abs.comp ((EuclideanSpace.proj (𝕜 := ℝ) l).continuous.comp
      (continuous_subtype_val.comp continuous_fst))
  have h2 : openHalfBall = (⋂ l, {p : EuclideanHalfSpace 2 × ℝ | |p.1.1 l| < 3}) ∩
      {p | |p.2| < 3} := by
    ext p
    simp [openHalfBall]
  rw [h2]
  exact (isOpen_iInter_of_finite fun l => isOpen_lt (h1 l) continuous_const).inter
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)

theorem openHalfBall_subset : openHalfBall ⊆ standardHalfBall := fun _ hp =>
  ⟨fun l => (hp.1 l).le, abs_le.1 hp.2.le⟩

/-- A chart at a boundary point is open. -/
theorem isOpenMap_halfDisc (hψ : IsOrientedHalfDisc o ψ) : IsOpenMap ψ := by
  have h : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ ψ := fun x =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary hψ.1 (by
      obtain ⟨A, hA, -⟩ := hψ.2.1 x
      have : ⇑A = ⇑(mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x) := funext hA
      rw [← this]
      exact A.bijective)
      (Eventually.of_forall fun y hy => (hψ.2.2.2 y).2
        ((Manifold.mem_boundary_euclideanHalfSpace_iff y).1 hy))
  exact h.isOpenMap

/-- A chart at a wall is a diffeomorphism of the open half-ball onto an open set. -/
theorem isOpenChart_wallChart (hψ : IsOrientedHalfDisc o ψ) (hf : IsHeightChange f) :
    IsOpenChart ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map ψ f) openHalfBall where
  isOpen := isOpen_openHalfBall
  contMDiffOn := (contMDiff_wallChart hψ hf).contMDiffOn
  injOn := fun x hx y hy h => Prod.ext
    (hψ.2.2.1 (openHalfBall_subset hx).1 (openHalfBall_subset hy).1 (congrArg Prod.fst h))
    ((strictMono_of_deriv_pos hf.2).injective (congrArg Prod.snd h))
  injective_mfderiv q _ := injective_mfderiv_wallChart hψ hf q
  isOpen_image O _ hO := by
    have hfo : IsOpenMap f := fun O hO => isOpen_iff_mem_nhds.2 fun y ⟨x, hx, hxy⟩ => by
      have h1 := (hf.1.contDiffAt.hasStrictDerivAt (x := x) (by simp)).map_nhds_eq (hf.2 x).ne'
      rw [← hxy, ← h1]
      exact image_mem_map (hO.mem_nhds hx)
    exact (isOpenMap_halfDisc hψ).prodMap hfo O hO

end FurtherTheorems.SLnInjective
