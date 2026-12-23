/-
Quotients of symmetric sums: the involution moves sections.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.ConjugateSum
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.MovedForms

/-!
# The involution of a symmetric sum on the sections

A four-manifold is the sum of a cylinder and the projective plane, with an involution which is
complex conjugation on the side of the plane.  If the involution of the slice moves a section at
each point, so does the involution of the sum: the real points of the plane are not isolated.

## Main result

* `FurtherProofs.Orbifold.IsSymmetricSum.isMoving`
-/

open scoped Manifold ContDiff Topology Quaternion ComplexConjugate
open Set Manifold Filter
open Kirby (ProjectivePlane)
open Kirby.ProjectivePlane (chartFun chartInv chartFun_chartInv chartInv_chartFun)
open FurtherProofs.InstantonKnot (CircleSum latitudeFrame latitudeMap tubeBox tubeBox_mono)
open FurtherProofs.InstantonKnot.Circuit (conjugate contMDiff_conjugate conjugate_chartInv
  imagTurn)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- The derivative of a map keeps the velocity of a curve of fixed points. -/
theorem exists_mfderiv_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : M → M} {g : M → V}
    {γ : ℝ → M} {v w : V} (hw : w ≠ 0) (hf : MDifferentiableAt I I f (γ 0))
    (hg : MDifferentiableAt I 𝓘(ℝ, V) g (γ 0)) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ 0)
    (h : ∀ᶠ t in 𝓝 0, f (γ t) = γ t ∧ g (γ t) = v + t • w) :
    ∃ u : E, u ≠ 0 ∧ (mfderiv I I f (γ 0) : E → E) u = u := by
  refine ⟨(mfderiv 𝓘(ℝ, ℝ) I γ 0 : ℝ → E) 1, fun h0 => hw ?_, ?_⟩
  · have h1 : HasDerivAt (g ∘ γ) w 0 := by
      have h1 : HasDerivAt (fun t : ℝ => v + t • w) ((1 : ℝ) • w) 0 :=
        ((hasDerivAt_id 0).smul_const w).const_add v
      rw [one_smul] at h1
      exact h1.congr_of_eventuallyEq (h.mono fun t ht => ht.2)
    rw [← h1.deriv, ← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv, mfderiv_comp 0 hg hγ]
    exact (congrArg (mfderiv I 𝓘(ℝ, V) g (γ 0) : E → V) h0).trans (map_zero _)
  · have h1 := mfderiv_comp 0 hf hγ
    rw [EventuallyEq.mfderiv_eq (h.mono fun t ht => ht.1 : f ∘ γ =ᶠ[𝓝 0] γ)] at h1
    exact (congrArg (fun L : ℝ →L[ℝ] E => L 1) h1).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {N : SliceDatum (𝓡 3)} [CompactSpace (Cover (𝓡 3) N.Slice)]
  {m' : Move (𝓡 3) N.Slice} {m : Move I X}
  {s' : Finset (Move (𝓡 3) N.Slice)} {s : Finset (Move I X)}
  {S : CircleSum N.onCover.Slice ProjectivePlane (Cover I X) (latitudeMap (1 / 2)) Real.pi}
  {T : MetricFrame I X 4} {F : QuaternionBundle T}

/-- **The involution moves sections** of the bundle if it does so over the slice. -/
theorem IsSymmetricSum.isMoving [I.Boundaryless] [T2Space X] (hS : IsSymmetricSum m' m S)
    (h : IsConjugateSum F N.onCover m S) (hs : OrbifoldSpace.IsInvolution s m)
    (hs' : OrbifoldSpace.IsInvolution s' m') (hN : N.bundle.IsMoving m') : F.IsMoving m := by
  obtain ⟨O, hO, U, hU, hFU, hSO⟩ := h.exists_isCovered
  have hO' : IsOpen (O ∩ proj '' S.inner.target) :=
    hO.inter (isOpenMap_proj _ S.inner.open_target)
  have hmm := hs.move_move
  refine QuaternionBundle.isMoving_of_isCovered hs hs' hN hO' hU
    (.of_forall fun x hx => ⟨U, .rfl, .ofSet O hO, hx.1, .of_forall fun _ => rfl, hFU⟩) ?_
    h.isIdentification (fun q hq => ⟨?_, hS.move_outer hq⟩) fun y => ?_
  · rintro y ⟨-, z, hz, hzy⟩ hy
    obtain rfl : y = z := (hs.eq_or_eq_move hzy).elim id fun h1 => by
      rw [← hy, h1, hmm]
    obtain ⟨p, hp, rfl⟩ := S.inner.image_source_eq_target.symm ▸ hz
    have hp' : conjugate p = p :=
      S.inner.injOn (conjugate_mem_source hp) hp ((hS.move_inner hp).symm.trans hy)
    obtain ⟨k, hk⟩ := Kirby.ProjectivePlane.exists_mem_affine p
    obtain ⟨x, rfl⟩ : ∃ x, chartInv k x = p := ⟨_, chartInv_chartFun hk⟩
    have hx : imagTurn (-1) x = x := by
      rw [← chartFun_chartInv k (imagTurn (-1) x), ← conjugate_chartInv, hp', chartFun_chartInv]
    let e : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
    let γ (t : ℝ) := chartInv k (x + t • e)
    have h0 : γ 0 = chartInv k x := congrArg (chartInv k) (by simp)
    have h1 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 4) ∞ γ :=
      (Kirby.ProjectivePlane.contMDiff_chartInv k).comp (ContDiff.contMDiff (by fun_prop))
    have h2 (i) : imagTurn (-1) x i = x i := congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y i) hx
    have h3 (t : ℝ) : conjugate (γ t) = γ t := by
      refine (conjugate_chartInv _ _).trans (congrArg (chartInv k) ?_)
      ext i
      have h4 := h2 i
      fin_cases i <;> simp [imagTurn, e] at h4 ⊢ <;> exact h4
    have h4 : ∀ᶠ t in 𝓝 0, γ t ∈ S.inner.source :=
      h1.continuous.continuousAt (S.inner.open_source.mem_nhds (by rwa [h0]))
    have h5 : (S.inner ∘ γ) 0 = S.inner (chartInv k x) := congrArg S.inner h0
    have h6 : (S.inner ∘ γ) 0 ∈ S.inner.target := h5 ▸ S.inner.map_source hp
    refine h5 ▸ exists_mfderiv_eq_self (g := chartFun k ∘ S.inner.symm) (v := x) (w := e)
      (by simp [e])
      ((contMDiffOn_univ.1 (hs.source_eq ▸ contMDiffOn_move m)).mdifferentiable (by simp) _)
      (MDifferentiableAt.comp _ ((Kirby.ProjectivePlane.contMDiffAt_chartFun ?_).mdifferentiableAt
        (by simp)) ((h.isPositive.contMDiffOn_symm.contMDiffAt
          (S.inner.open_target.mem_nhds h6)).mdifferentiableAt (by simp)))
      (MDifferentiableAt.comp _ ((h.isPositive.contMDiffOn.contMDiffAt
        (S.inner.open_source.mem_nhds (by rwa [h0]))).mdifferentiableAt (by simp))
          (h1.mdifferentiable (by simp) 0))
      (h4.mono fun t ht => ⟨(hS.move_inner ht).trans (congrArg S.inner (h3 t)),
        (congrArg (chartFun k) (S.inner.left_inv ht)).trans (chartFun_chartInv _ _)⟩)
    rw [h5, S.inner.left_inv hp]
    exact hk
  · rw [S.source_outer] at hq ⊢
    rintro ⟨h1, ⟨z, w⟩, h2, h3⟩
    refine hq ⟨h1, (z⁻¹, conj w), (Complex.norm_conj w).trans_le h2, ?_⟩
    exact (hS.move_tube z w).symm.trans ((congrArg (move m') h3).trans (hs'.move_move q.2))
  · obtain ⟨q, hq, rfl⟩ | ⟨p, hp, rfl⟩ := S.exists_eq y
    · refine .inr (S.outer.map_source ?_)
      rw [S.source_outer]
      exact fun h => hq (tubeBox_mono (S.strictMono_size.monotone (Fin.zero_le _)) h)
    · have hp' : p ∈ S.inner.source := by
        rw [S.source_inner]
        exact fun h => hp (image_mono (fun v hv => le_trans hv (S.strictMono_radius.monotone
          (Fin.zero_le _))) h)
      exact .inl ⟨hSO p hp', mem_image_of_mem _ (S.inner.map_source hp')⟩

end FurtherProofs.Orbifold
