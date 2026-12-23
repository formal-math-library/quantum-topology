/-
Descent of a disorientation along a surjective local diffeomorphism.
-/
import Canon.Lemmas.LinearAlgebra.Orientation.Congr
import Canon.Manifold.Orientation
import Canon.Topology.Knot.Khovanov.Disoriented.Manifold
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Descent of disorientations

A disorientation of `P` descends along a surjective local diffeomorphism `π : P → M` when it looks
alike at points with the same image: the seam is saturated, and the differential of `π` carries the
orientations, or the fringes, at two such points to the same orientation, or fringe, of `M`.

## Main definitions

* `FurtherTheory.Disorientation.diffEquiv`: the differential of a local diffeomorphism, as an
  isomorphism.
* `FurtherTheory.Disorientation.descend`: the disorientation of `M`.

## Main results

* `FurtherTheory.Disorientation.mem_seam_descend_iff`, `orient_descend`, `fringe_descend`: `π`
  carries the seam, the orientation and the fringe of `P` to those of `M`.
* `FurtherTheory.Disorientation.congr_diffEquiv_eq`: a criterion for the orientations, through a
  map that `π` does not distinguish from the identity.
-/

open Set Topology Module Manifold Filter
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.Disorientation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {P : Type*} [TopologicalSpace P] [ChartedSpace H P]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

/-- The differential of a local diffeomorphism at a point, as an isomorphism of the model spaces. -/
def diffEquiv {π : P → M} (hπ : IsLocalDiffeomorph I J ∞ π) (p : P) : E ≃L[ℝ] E' :=
  (hπ p).mfderivToContinuousLinearEquiv (by simp)

theorem diffEquiv_apply {π : P → M} (hπ : IsLocalDiffeomorph I J ∞ π) (p : P) (v : E) :
    diffEquiv hπ p v = mfderiv I J π p v := rfl

/-- A local diffeomorphism has local inverses. -/
theorem exists_section {π : P → M} (hπ : IsLocalDiffeomorph I J ∞ π) (p : P) :
    ∃ Φ : PartialDiffeomorph J I M P ∞, π p ∈ Φ.source ∧ Φ (π p) = p ∧
      (∀ x ∈ Φ.source, π (Φ x) = x) ∧ ∀ q ∈ Φ.target, Φ (π q) = q :=
  ⟨(hπ p).localInverse, (hπ p).localInverse_mem_source,
    (hπ p).localInverse_left_inv (hπ p).localInverse_mem_target,
    fun _ hx => (hπ p).localInverse_right_inv hx, fun _ hq => (hπ p).localInverse_left_inv hq⟩

/-- A function near a point descends along a local diffeomorphism, with its differential. -/
theorem exists_function_descend {π : P → M} (hπ : IsLocalDiffeomorph I J ∞ π) (p : P)
    {φ : P → ℝ} (hφ : MDifferentiableAt I 𝓘(ℝ, ℝ) φ p) :
    ∃ ψ : M → ℝ, MDifferentiableAt J 𝓘(ℝ, ℝ) ψ (π p) ∧ (∀ᶠ q in 𝓝 p, ψ (π q) = φ q) ∧
      ∀ w : E', @Eq ℝ (mfderiv J 𝓘(ℝ, ℝ) ψ (π p) w)
        (mfderiv I 𝓘(ℝ, ℝ) φ p ((diffEquiv hπ p).symm w)) := by
  obtain ⟨Φ, h0, hΦ0, hright, hleft⟩ := exists_section hπ p
  have hΦd : MDifferentiableAt J I Φ (π p) := Φ.mdifferentiableAt (by simp) h0
  have hφ' : MDifferentiableAt I 𝓘(ℝ, ℝ) φ (Φ (π p)) := by rwa [hΦ0]
  refine ⟨φ ∘ Φ, hφ'.comp _ hΦd, ?_, fun w => ?_⟩
  · have hp : p ∈ Φ.target := hΦ0 ▸ Φ.toPartialEquiv.map_source h0
    filter_upwards [Φ.open_target.mem_nhds hp] with q hq
    rw [Function.comp_apply, hleft q hq]
  · have key : ∀ q, Φ (π p) = q → @Eq ℝ (mfderiv J 𝓘(ℝ, ℝ) (φ ∘ Φ) (π p) w)
        (mfderiv I 𝓘(ℝ, ℝ) φ q ((diffEquiv hπ q).symm w)) := by
      rintro _ rfl
      have h2 : mfderiv J J (π ∘ Φ) (π p) = mfderiv J J (id : M → M) (π p) :=
        Filter.EventuallyEq.mfderiv_eq
          (Filter.eventuallyEq_of_mem (Φ.open_source.mem_nhds h0) hright)
      rw [mfderiv_comp _ (hπ.mdifferentiable (by simp) _) hΦd, mfderiv_id] at h2
      rw [mfderiv_comp _ hφ' hΦd]
      refine congrArg (mfderiv I 𝓘(ℝ, ℝ) φ (Φ (π p))) ?_
      exact ((diffEquiv hπ (Φ (π p))).symm_apply_eq.2 (DFunLike.congr_fun h2 w).symm).symm
    exact key p hΦ0

/-- If `π ∘ τ = π` near `p`, the differential of `τ` at `p` is the differential of `π` at `p`
followed by the inverse of that at `τ p`. -/
theorem diffEquiv_transition {π : P → M} (hπ : IsLocalDiffeomorph I J ∞ π) {τ : P → P} {p : P}
    (hd : MDifferentiableAt I I τ p) (hτ : ∀ᶠ z in 𝓝 p, π (τ z) = π z) (v : E) :
    diffEquiv hπ (τ p) (mfderiv I I τ p v) = diffEquiv hπ p v := by
  have h1 : mfderiv I J (π ∘ τ) p = mfderiv I J π p := Filter.EventuallyEq.mfderiv_eq hτ
  rw [mfderiv_comp p (hπ.mdifferentiable (by simp) _) hd] at h1
  exact DFunLike.congr_fun h1 v

/-- If `π ∘ τ = π` near `p` and `τ` carries the orientation `o` at `p` to the orientation `o'` at
`τ p`, then `π` carries `o` at `p` and `o'` at `τ p` to the same orientation of `M`. -/
theorem congr_diffEquiv_eq [FiniteDimensional ℝ E] [IsManifold I 1 P] {π : P → M}
    (hπ : IsLocalDiffeomorph I J ∞ π) {o o' : Manifold.Orientation I P} {τ : P → P} {p : P}
    (h : o.PreservesAt o' τ p) (hd : MDifferentiableAt I I τ p)
    (hτ : ∀ᶠ z in 𝓝 p, π (τ z) = π z) :
    Orientation.congr (V := E) (W := E') (diffEquiv hπ p).toLinearEquiv (o.toFun p) =
      Orientation.congr (V := E) (W := E') (diffEquiv hπ (τ p)).toLinearEquiv
        (o'.toFun (τ p)) := by
  obtain ⟨A, hA, hAo⟩ := h
  have h1 : (diffEquiv hπ p).toLinearEquiv =
      (show E ≃ₗ[ℝ] E from A).trans (diffEquiv hπ (τ p)).toLinearEquiv :=
    LinearEquiv.ext fun v => ((congrArg _ (hA v)).trans (diffEquiv_transition hπ hd hτ v)).symm
  rw [h1]
  refine (Orientation.congr_trans_apply (V := E) (W := E) (U := E') A _ _).trans ?_
  exact congrArg (Orientation.congr (V := E) (W := E') (diffEquiv hπ (τ p)).toLinearEquiv) hAo

variable [FiniteDimensional ℝ E] [IsManifold I ∞ P] [FiniteDimensional ℝ E'] [IsManifold J ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ P] [FiniteDimensional ℝ E'] [IsManifold J ∞ M] in
/-- The images of the vectors of a frame under the differential of a local diffeomorphism are a
frame with the carried orientation. -/
theorem exists_pushFrame {π : P → M} (hπ : IsLocalDiffeomorph I J ∞ π)
    (e : finrank ℝ E = finrank ℝ E') {q : P} {x : M} (hqx : π q = x)
    (z : Fin (finrank ℝ E) → TangentBundle I P)
    (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I q))
    (hb : ∀ i, (z i).proj = q ∧ b i = (z i).2) :
    ∃ c : Basis (Fin (finrank ℝ E')) ℝ (TangentSpace J x),
      (∀ i, (tangentMap I J π (z ((finCongr e).symm i))).proj = x ∧
        c i = (tangentMap I J π (z ((finCongr e).symm i))).2) ∧
      c.orientation =
        Orientation.congr (V := E) (W := E') (diffEquiv hπ q).toLinearEquiv b.orientation := by
  let b₁ : Basis (Fin (finrank ℝ E)) ℝ E := b
  have h1 : ∀ i, z i = ⟨q, b₁ i⟩ := fun i => by
    obtain ⟨h1, h2⟩ := hb i
    revert h1 h2
    generalize z i = y
    intro h1 h2
    obtain ⟨q', w⟩ := y
    obtain rfl : q' = q := h1
    exact congrArg (Bundle.TotalSpace.mk q') h2.symm
  let c : Basis (Fin (finrank ℝ E')) ℝ E' :=
    (b₁.map (diffEquiv hπ q).toLinearEquiv).reindex (finCongr e)
  have hc : ∀ i, c i = diffEquiv hπ q (b₁ ((finCongr e).symm i)) := fun i => by
    simp [c]
  refine ⟨c, fun i => ⟨?_, (hc i).trans ?_⟩,
    (Orientation.congr_basis_orientation (diffEquiv hπ q).toLinearEquiv b₁).symm⟩
  · rw [h1]
    exact hqx
  · rw [h1]
    rfl

/-- **A disorientation descends** along a surjective local diffeomorphism if it has the same seam,
orientation and fringe, as seen from below, at points with the same image. -/
def descend (d : Khovanov.DisorientedManifold I P) {π : P → M} (hπ : IsLocalDiffeomorph I J ∞ π)
    (hsurj : Function.Surjective π)
    (hseam : ∀ p q, π p = π q → p ∈ d.seam → q ∈ d.seam)
    (horient : ∀ p q, π p = π q → ∀ hp hq,
      Orientation.congr (V := E) (W := E') (diffEquiv hπ p).toLinearEquiv (d.orient p hp) =
        Orientation.congr (V := E) (W := E') (diffEquiv hπ q).toLinearEquiv (d.orient q hq))
    (hfringe : ∀ p q, π p = π q → ∀ hp hq,
      (diffEquiv hπ p).symm ⁻¹' d.fringe p hp = (diffEquiv hπ q).symm ⁻¹' d.fringe q hq) :
    Khovanov.DisorientedManifold J M :=
  let r := Function.surjInv hsurj
  have hr : ∀ x, π (r x) = x := Function.surjInv_eq hsurj
  have hT : Continuous (tangentMap I J π) := hπ.contMDiff.continuous_tangentMap (by simp)
  { seam := {x | r x ∈ d.seam}
    orient := fun x hx =>
      Orientation.congr (V := E) (W := E') (diffEquiv hπ (r x)).toLinearEquiv (d.orient (r x) hx)
    fringe := fun x hx => (diffEquiv hπ (r x)).symm ⁻¹' d.fringe (r x) hx
    exists_frame := fun x₀ hx₀ => by
      obtain ⟨U, hU, hUs, v, hv, s, hs⟩ := d.exists_frame (r x₀) hx₀
      have e := (diffEquiv hπ (r x₀)).toLinearEquiv.finrank_eq
      obtain ⟨Φ, h0, hΦ0, hright, -⟩ := exists_section hπ (r x₀)
      rw [hr] at h0 hΦ0
      have hcont : ContinuousOn Φ Φ.source := Φ.contMDiffOn_toFun.continuousOn
      refine ⟨Φ.source ∩ Φ ⁻¹' U, inter_mem (Φ.open_source.mem_nhds h0)
          ((hcont.continuousAt (Φ.open_source.mem_nhds h0)).preimage_mem_nhds (by rwa [hΦ0])),
        fun x hx h => hUs _ hx.2 (hseam _ _ ((hr x).trans (hright x hx.1).symm) h),
        fun i x => tangentMap I J π (v ((finCongr e).symm i) (Φ x)),
        fun i => hT.comp_continuousOn
          ((hv _).comp (hcont.mono inter_subset_left) fun x hx => hx.2), s, fun x hx => ?_⟩
      obtain ⟨b, hb, hbs⟩ := hs (Φ x) hx.2
      obtain ⟨c, hc, hcb⟩ := exists_pushFrame hπ e (hright x hx.1) _ b hb
      refine ⟨c, hc, Iff.trans ?_ hbs⟩
      have hΦs : Φ x ∉ d.seam := hUs _ hx.2
      have hq : π (r x) = π (Φ x) := (hr x).trans (hright x hx.1).symm
      rw [hcb]
      exact (Eq.congr_right (horient (r x) (Φ x) hq (fun h => hΦs (hseam _ _ hq h)) hΦs)).trans
        (Orientation.congr (V := E) (W := E') (diffEquiv hπ (Φ x)).toLinearEquiv).injective.eq_iff
    exists_defining_function := fun x₀ hx₀ => by
      obtain ⟨U, hU, φ, hφ, hz, hreg, hfr, ⟨v, hv, s, hs⟩, hcl⟩ :=
        d.exists_defining_function (r x₀) hx₀
      have e := (diffEquiv hπ (r x₀)).toLinearEquiv.finrank_eq
      obtain ⟨Φ, h0, hΦ0, hright, hleft⟩ := exists_section hπ (r x₀)
      rw [hr] at h0 hΦ0
      have hcont : ContinuousOn Φ Φ.source := Φ.contMDiffOn_toFun.continuousOn
      have hq : ∀ x ∈ Φ.source, π (r x) = π (Φ x) := fun x hx => (hr x).trans (hright x hx).symm
      have hW : IsOpen (Φ.source ∩ Φ ⁻¹' interior U) :=
        hcont.isOpen_inter_preimage Φ.open_source isOpen_interior
      have hφd : ∀ p ∈ interior U, MDifferentiableAt I 𝓘(ℝ, ℝ) φ p := fun p hp =>
        ((hφ.contMDiffAt (mem_interior_iff_mem_nhds.1 hp)).mdifferentiableAt (by simp))
      have hD : ∀ x ∈ Φ.source ∩ Φ ⁻¹' interior U, ∀ w : E',
          @Eq ℝ (mfderiv J 𝓘(ℝ, ℝ) (φ ∘ Φ) x w)
            (mfderiv I 𝓘(ℝ, ℝ) φ (Φ x) ((diffEquiv hπ (Φ x)).symm w)) := fun x hx w => by
        have hΦd : MDifferentiableAt J I Φ x := Φ.mdifferentiableAt (by simp) hx.1
        have h1 : ∀ u : E', diffEquiv hπ (Φ x) (mfderiv J I Φ x u) = u := fun u => by
          have h2 : mfderiv J J (π ∘ Φ) x = mfderiv J J (id : M → M) x :=
            Filter.EventuallyEq.mfderiv_eq
              (Filter.eventuallyEq_of_mem (Φ.open_source.mem_nhds hx.1) hright)
          rw [mfderiv_comp x (hπ.mdifferentiable (by simp) _) hΦd, mfderiv_id] at h2
          exact DFunLike.congr_fun h2 u
        rw [mfderiv_comp x (hφd _ hx.2) hΦd]
        refine congrArg (mfderiv I 𝓘(ℝ, ℝ) φ (Φ x)) ?_
        exact ((diffEquiv hπ (Φ x)).symm_apply_eq.2 (h1 w).symm).symm
      refine ⟨Φ.source ∩ Φ ⁻¹' interior U, hW.mem_nhds ⟨h0, ?_⟩, φ ∘ Φ, ?_, fun x hx => ?_,
        fun x hx hxs => ?_, fun x hx hxs => ?_, ⟨fun i x => tangentMap I J π
          (v ((finCongr e).symm i) (Φ x)), fun i => hT.comp_continuousOn
          ((hv _).comp (hcont.mono inter_subset_left) fun x hx => interior_subset hx.2), s,
          fun x hx => ?_⟩, fun x hx hxs => ?_⟩
      · rw [mem_preimage, hΦ0]
        exact mem_interior_iff_mem_nhds.2 hU
      · exact hφ.comp (Φ.contMDiffOn_toFun.mono inter_subset_left)
          fun x hx => interior_subset (s := U) hx.2
      · exact (hz _ (interior_subset hx.2)).trans
          ⟨hseam _ _ (hq x hx.1).symm, hseam _ _ (hq x hx.1)⟩
      · intro h
        refine hreg (Φ x) (interior_subset hx.2) (hseam _ _ (hq x hx.1) hxs) ?_
        refine ContinuousLinearMap.ext fun u => ?_
        have h1 := hD x hx (diffEquiv hπ (Φ x) u)
        rw [h] at h1
        exact (congrArg (mfderiv I 𝓘(ℝ, ℝ) φ (Φ x))
          ((diffEquiv hπ (Φ x)).symm_apply_apply u)).symm.trans h1.symm
      · have hΦs : Φ x ∈ d.seam := hseam _ _ (hq x hx.1) hxs
        refine (hfringe _ _ (hq x hx.1) hxs hΦs).trans ?_
        rw [hfr _ (interior_subset hx.2) hΦs]
        ext w
        show (0 : ℝ) < _ ↔ (0 : ℝ) < _
        rw [hD x hx w]
      · obtain ⟨b, hb, hbs⟩ := hs (Φ x) (interior_subset hx.2)
        obtain ⟨c, hc, hcb⟩ := exists_pushFrame hπ e (hright x hx.1) _ b hb
        refine ⟨c, hc, fun hxs => ?_⟩
        have hΦs : Φ x ∉ d.seam := fun h => hxs (hseam _ _ (hq x hx.1).symm h)
        refine Iff.trans ?_ (hbs hΦs)
        rw [hcb]
        exact (Eq.congr_right (horient (r x) (Φ x) (hq x hx.1) hxs hΦs)).trans
          (Orientation.congr (V := E) (W := E')
            (diffEquiv hπ (Φ x)).toLinearEquiv).injective.eq_iff
      · have hΦs : Φ x ∈ d.seam := hseam _ _ (hq x hx.1) hxs
        have hside : ∀ A : Set ℝ, Φ x ∈ closure {q | q ∈ U ∧ φ q ∈ A} →
            x ∈ closure {y | y ∈ Φ.source ∩ Φ ⁻¹' interior U ∧ (φ ∘ Φ) y ∈ A} := by
          intro A hA
          rw [mem_closure_iff_nhds] at hA ⊢
          intro t ht
          obtain ⟨q, ⟨⟨hqt, hqU⟩, hqT⟩, -, hqA⟩ := hA (π ⁻¹' t ∩ interior U ∩ Φ.target)
            (inter_mem (inter_mem (hπ.contMDiff.continuous.continuousAt.preimage_mem_nhds
              (by rwa [hright x hx.1])) (isOpen_interior.mem_nhds hx.2))
              (Φ.open_target.mem_nhds (Φ.toPartialEquiv.map_source hx.1)))
          have h1 : π q ∈ Φ.source := by
            have h2 := Φ.toPartialEquiv.map_target hqT
            have h3 := hright _ h2
            rw [Φ.toPartialEquiv.right_inv hqT] at h3
            rwa [h3]
          refine ⟨π q, hqt, ⟨h1, ?_⟩, ?_⟩
          · rw [mem_preimage, hleft q hqT]
            exact hqU
          · rw [Function.comp_apply, hleft q hqT]
            exact hqA
        exact ⟨hside (Ioi 0) (hcl _ (interior_subset hx.2) hΦs).1,
          hside (Iio 0) (hcl _ (interior_subset hx.2) hΦs).2⟩ }

section descend

variable {d : Khovanov.DisorientedManifold I P} {π : P → M} {hπ : IsLocalDiffeomorph I J ∞ π}
  {hsurj : Function.Surjective π} {hseam : ∀ p q, π p = π q → p ∈ d.seam → q ∈ d.seam}
  {horient : ∀ p q, π p = π q → ∀ hp hq,
    Orientation.congr (V := E) (W := E') (diffEquiv hπ p).toLinearEquiv (d.orient p hp) =
      Orientation.congr (V := E) (W := E') (diffEquiv hπ q).toLinearEquiv (d.orient q hq)}
  {hfringe : ∀ p q, π p = π q → ∀ hp hq,
    (diffEquiv hπ p).symm ⁻¹' d.fringe p hp = (diffEquiv hπ q).symm ⁻¹' d.fringe q hq}

/-- The seam of the descended disorientation is the image of the seam. -/
theorem mem_seam_descend_iff (p : P) :
    π p ∈ (descend d hπ hsurj hseam horient hfringe).seam ↔ p ∈ d.seam := by
  have h : π (Function.surjInv hsurj (π p)) = π p := Function.surjInv_eq hsurj _
  exact ⟨hseam _ _ h, hseam _ _ h.symm⟩

/-- The differential carries the orientation to that of the descended disorientation. -/
theorem orient_descend (p : P) (hp : p ∉ d.seam)
    (hp' : π p ∉ (descend d hπ hsurj hseam horient hfringe).seam) :
    (descend d hπ hsurj hseam horient hfringe).orient (π p) hp' =
      Orientation.congr (V := E) (W := E') (diffEquiv hπ p).toLinearEquiv (d.orient p hp) :=
  horient _ _ (Function.surjInv_eq hsurj _) _ _

/-- The differential carries the fringe to that of the descended disorientation. -/
theorem fringe_descend (p : P) (hp : p ∈ d.seam)
    (hp' : π p ∈ (descend d hπ hsurj hseam horient hfringe).seam) :
    (descend d hπ hsurj hseam horient hfringe).fringe (π p) hp' =
      (diffEquiv hπ p).symm ⁻¹' d.fringe p hp :=
  hfringe _ _ (Function.surjInv_eq hsurj _) _ _

end descend

end FurtherTheory.Disorientation
