/-
Gradings of resolutions that are exact for a potential.
-/
import Canon.Lemmas.Bordism.Higher.LocallyPathConnected
import Canon.Lemmas.FurtherProofs.SeidelSmith.FibreManifold
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.PotentialTaming
import Canon.Lemmas.FurtherProofs.SeidelSmith.TransverseIsotopy
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.TracePhases

/-!
# Gradings of resolutions

A simply connected submanifold of half the dimension that is exact for a strictly plurisubharmonic
potential is totally real, so that it has a grading.  A grading of a resolution gives gradings of
the parts over the origin and at the corners.

## Main results

* `SeidelSmith.IsRegularFibre.exists_isGrading`
* `SymplecticKhovanov.IsTrace.exists_isGrading`
* `SymplecticKhovanov.IsTrace.isGrading_zero`, `SymplecticKhovanov.IsTrace.isGrading_corner`
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Function Module
open FurtherProofs.SeidelSmith SeidelSmith Set
open scoped ContDiff

noncomputable section

namespace SeidelSmith

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {G : E → W} {Y L : Set E} {d : ℕ}
  {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {Ψ : E → ℝ}

/-- **Exact submanifolds have gradings**, if they are simply connected. -/
theorem IsRegularFibre.exists_isGrading (h : IsRegularFibre G Y)
    (hd : finrank ℂ E = d + finrank ℂ W) (hη : IsVolumeFormOn Y η) (hΨ : ContDiff ℝ ∞ Ψ)
    (hpos : ∀ y ∈ Y, ∀ v, fderiv ℂ G y v = 0 → v ≠ 0 → 0 < levi Ψ y v)
    (hL : HigherBord.IsSubmanifold d L) (hLY : L ⊆ Y) [SimplyConnectedSpace L]
    (he : IsExactFor Ψ L) : ∃ θ, IsGrading η L θ := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have := hL.locallyPathConnectedSpace
  have hT {y v : E} (hv : v ∈ tangent L y) : v ∈ tangent Y y :=
    Submodule.span_mono (tangentConeAt_mono hLY) hv
  refine FurtherTheory.SymplecticKhovanov.exists_isGrading hL
    (hη.1.mono fun p hp => ⟨hLY hp.1, fun i => hT (hp.2 i)⟩) fun y hy v hv hvL h0 => ?_
  have hs : Submodule.span ℝ (range v) ≤ tangent L y := Submodule.span_le.2 (range_subset_iff.2 hvL)
  have hc := linearIndependent_of_totallyReal hv fun x hx hx' => by
    by_contra h1
    refine (hpos y (hLY hy) x ((h.mem_tangent_iff (hLY hy)).1 (hT (hs hx))) h1).ne' ?_
    rw [← kahlerFormOf_I_smul]
    exact he.kahlerFormOf_eq_zero hL hΨ hy (hs hx) (hs hx')
  let T := LinearMap.ker (fderiv ℂ G y).toLinearMap
  let v' : Fin d → T := fun i => ⟨v i, (h.mem_tangent_iff (hLY hy)).1 (hT (hvL i))⟩
  have hc' : LinearIndependent ℂ v' := .of_comp T.subtype hc
  let b := basisOfLinearIndependentOfCardEqFinrank' _ hc' (by
    rw [Fintype.card_fin]
    exact (h.finrank_ker hd (hLY hy)).symm)
  obtain ⟨w, hw, hw0⟩ := hη.2 y (hLY hy)
  have h1 : (η y).compLinearMap T.subtype = 0 := (AlternatingMap.map_basis_eq_zero_iff b _).1 (by
    rw [coe_basisOfLinearIndependentOfCardEqFinrank']
    exact h0)
  exact hw0 (DFunLike.congr_fun h1 fun i => (⟨w i, (h.mem_tangent_iff (hLY hy)).1 (hw i)⟩ : T))

end SeidelSmith

namespace SymplecticKhovanov

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {G : E → W} {Y : Set E} {d N : ℕ}

/-- The derivative of a function of the first component. -/
theorem fderiv_fst (h : Differentiable ℂ G) (p v : PlaneSpace E N) :
    fderiv ℂ (fun p : PlaneSpace E N => G p.fst) p v = fderiv ℂ G p.fst v.fst := by
  have h1 : HasFDerivAt (fun p : PlaneSpace E N => G p.fst) _ p :=
    (h p.fst).hasFDerivAt.comp p (WithLp.fstL 2 ℂ E (EuclideanSpace ℂ (Fin N))).hasFDerivAt
  rw [h1.fderiv]
  rfl

/-- The product of a regular fibre with planes is a regular fibre. -/
theorem _root_.SeidelSmith.IsRegularFibre.overPlanes (h : IsRegularFibre G Y) (N : ℕ) :
    IsRegularFibre (fun p : PlaneSpace E N => G p.fst) (overPlanes Y N) where
  contDiff := h.contDiff.comp contDiff_withLp_fst
  differentiable := h.differentiable.comp
    (WithLp.fstL 2 ℂ E (EuclideanSpace ℂ (Fin N))).differentiable
  surjective p hp w := by
    obtain ⟨v, hv⟩ := h.surjective p.fst hp w
    exact ⟨planePoint v 0, (fderiv_fst h.differentiable p _).trans hv⟩
  mem_iff p := h.mem_iff p.fst

/-- The potential of the product with planes is smooth. -/
theorem contDiff_planes {Φ : E → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (c : ℝ) :
    ContDiff ℝ ∞ fun q : PlaneSpace E N => Φ q.fst + c * (‖q.snd‖ ^ 2 / 4) := by
  have h1 : ContDiff ℝ ∞ fun z : EuclideanSpace ℂ (Fin N) => ‖z‖ ^ 2 := contDiff_norm_sq ℂ
  have h2 : ContDiff ℝ ∞ fun q : PlaneSpace E N => ‖q.snd‖ ^ 2 := h1.comp contDiff_withLp_snd
  exact (hΦ.comp contDiff_withLp_fst).add (contDiff_const.mul (h2.div_const 4))

/-- The potential of the product with planes is strictly plurisubharmonic. -/
theorem levi_planes_pos {Φ : E → ℝ} (hΦ : ContDiff ℝ ∞ Φ) {c : ℝ} (hc : 0 < c)
    {p v : PlaneSpace E N} (h : v.fst ≠ 0 → 0 < levi Φ p.fst v.fst) (hv : v ≠ 0) :
    0 < levi (fun q : PlaneSpace E N => Φ q.fst + c * (‖q.snd‖ ^ 2 / 4)) p v := by
  let f := WithLp.fstL 2 ℂ E (EuclideanSpace ℂ (Fin N))
  let g := WithLp.sndL 2 ℂ E (EuclideanSpace ℂ (Fin N))
  have h2 : ContDiff ℝ 2 Φ := contDiff_infty.1 hΦ 2
  have h3 : ContDiff ℝ 2 fun z : EuclideanSpace ℂ (Fin N) => ‖z‖ ^ 2 := contDiff_norm_sq ℂ
  have hf : ContDiff ℝ 2 f := (WithLp.fstL 2 ℝ E (EuclideanSpace ℂ (Fin N))).contDiff
  have hg : ContDiff ℝ 2 g := (WithLp.sndL 2 ℝ E (EuclideanSpace ℂ (Fin N))).contDiff
  have h4 : (fun q : PlaneSpace E N => Φ q.fst + c * (‖q.snd‖ ^ 2 / 4)) =
      fun q => Φ (f q) + c / 4 * ‖g q‖ ^ 2 := by
    funext q
    show _ = Φ q.fst + c / 4 * ‖q.snd‖ ^ 2
    ring
  have h5 : ContDiff ℝ 2 fun q => Φ (f q) := h2.comp hf
  have h6 : ContDiff ℝ 2 fun q => ‖g q‖ ^ 2 := h3.comp hg
  rw [h4, levi_add h5 (contDiff_const.mul h6), levi_const_mul h6, levi_comp h2 hf f.differentiable,
    levi_comp h3 hg g.differentiable, levi_norm_sq, f.fderiv, g.fderiv]
  by_cases h7 : v.fst = 0
  · have h8 : v.snd ≠ 0 := fun h8 => hv (WithLp.ofLp_injective 2 (Prod.ext h7 h8))
    have h9 : levi Φ (f p) (f v) = 0 := by
      rw [show f v = 0 from h7, levi]
      simp
    rw [h9, zero_add]
    have := norm_pos_iff.2 h8
    show 0 < c / 4 * (4 * ‖v.snd‖ ^ 2)
    positivity
  · exact add_pos_of_pos_of_nonneg (h h7) (by positivity)

/-- **Exact resolutions have gradings.** -/
theorem IsTrace.exists_isGrading {m : ℕ} (hm : 1 ≤ m) {c : Fin (2 * m) → ℂ} (hc : Injective c)
    {K : Set (Slice m)} {L : (Fin N → Bool) → Set (Slice m)} {V : Set (PlaneSpace (Slice m) N)}
    {r : ℝ} (h : IsTrace (2 * m) K L V r) (hV : V ⊆ overPlanes (fibre m c) N) {Φ : Slice m → ℝ}
    (hΦ : IsPotentialFamily (fibreEquation m) (fun _ : ℝ => c) (Icc 0 1) 1 fun _ => Φ) {N₁ : ℝ}
    (hN : 0 < N₁) (he : IsExactFor (fun q => Φ q.fst + N₁ * (‖q.snd‖ ^ 2 / 4)) V) :
    ∃ θ, IsGrading (planeVolume N (fibreVolume m)) V θ := by
  have := h.simplyConnected
  have hY := isRegularFibre_fibre hm hc
  have h1 : ContDiff ℝ ∞ Φ := hΦ.contDiff.comp (contDiff_prodMk_right (0 : ℝ))
  refine (hY.overPlanes N).exists_isGrading (Ψ := fun q => Φ q.fst + N₁ * (‖q.snd‖ ^ 2 / 4)) ?_
    (isVolumeFormOn_planeVolume (isVolumeFormOn_fibre hm hc)) ?_ (fun p hp v hv => ?_)
    h.isSubmanifold hV he
  · rw [(WithLp.linearEquiv 2 ℂ _).finrank_eq, finrank_prod, finrank_euclideanSpace_fin,
      finrank_slice_eq_add, add_right_comm]
  · exact contDiff_planes h1 N₁
  · rw [fderiv_fst hY.differentiable] at hv
    exact levi_planes_pos h1 hN (hΦ.levi_pos 0 (by simp) _ ((hY.mem_iff _).1 hp) _ hv)

section Trace

variable {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {K : Set E} {L : (Fin N → Bool) → Set E}
  {V : Set (PlaneSpace E N)} {r : ℝ} {θ : PlaneSpace E N → ℝ} [FiniteDimensional ℂ E]
  (h : IsTrace d K L V r) (hθ : IsGrading (planeVolume N η) V θ)
include h hθ

/-- The grading over the origin. -/
theorem IsTrace.isGrading_zero (hK : HigherBord.IsSubmanifold d K) :
    IsGrading η K fun y => θ (planePoint y 0) - N / 4 := by
  refine ⟨(hθ.1.comp (f := fun y => planePoint y 0) (by unfold planePoint; fun_prop)
    fun y hy => (h.mem_zero_iff y).2 hy).sub continuousOn_const, fun y hy => ?_⟩
  exact h.hasSquaredPhase_zero hK hy (hθ.2 _ ((h.mem_zero_iff y).2 hy))

/-- The gradings at the corners. -/
theorem IsTrace.isGrading_corner {S : Fin N → Bool} (hL : HigherBord.IsSubmanifold d (L S)) :
    IsGrading η (L S) fun y =>
      θ (planePoint y (corner r S)) - ∑ k, if S k then 0 else 1 / 2 := by
  refine ⟨(hθ.1.comp (f := fun y => planePoint y (corner r S)) (by unfold planePoint; fun_prop)
    fun y hy => (h.mem_corner_iff S y).2 hy).sub continuousOn_const, fun y hy => ?_⟩
  exact h.hasSquaredPhase_corner hL hy (hθ.2 _ ((h.mem_corner_iff S y).2 hy))

end Trace

end SymplecticKhovanov
