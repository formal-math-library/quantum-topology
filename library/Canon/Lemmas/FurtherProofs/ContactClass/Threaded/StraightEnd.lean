/-
A curve that crosses the zeros of a complex function, in suitable coordinates.
-/
import Canon.Lemmas.Manifold.ExistsMFDerivEq
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.Plane
import Canon.Lemmas.Tangle.Reparam
import Canon.Manifold3.OrientedSurgery

/-!
# Straight ends

Let a curve on a three-manifold cross the regular zeros of a complex function so that the function
is real along the curve and grows.  There are coordinates in which the function is the second
coordinate and the curve is the real axis.

## Main results

* `FurtherProofs.ContactClass.exists_straightGerm`: the coordinates.
-/

open Set Function Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- The reflection of the line reverses the orientation of its product with the plane. -/
theorem preservesAt_neg_reflect (p : ℝ × ℂ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (-Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (fun q : ℝ × ℂ => (-q.1, q.2)) p := by
  let A : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ := (ContinuousLinearEquiv.neg ℝ).prodCongr
    (ContinuousLinearEquiv.refl ℝ ℂ)
  have h : _root_.Orientation.map _ A.toLinearEquiv Manifold3.stdOrientationRealComplex =
      -Manifold3.stdOrientationRealComplex := by
    refine (_root_.Orientation.map_eq_neg_iff_det_neg _ _ (by simp)).2 ?_
    have h1 := HalfTwist.det_triangular_real_complex (b := -1) (c := 1) 0
      (D := (A.toLinearEquiv : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ)) fun v => Prod.ext (by simp [A]) (by simp [A])
    rw [h1]
    norm_num
  refine ⟨A.toLinearEquiv, fun v => ?_, (Manifold.Orientation.reindex_finCongr_self _ _).trans h⟩
  rw [mfderiv_eq_fderiv, show (fun q : ℝ × ℂ => (-q.1, q.2)) = A from rfl, A.fderiv]
  rfl

/-- A surjective map of a space of dimension three onto the plane is a part of an isomorphism. -/
theorem exists_functional_of_surjective {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hV : finrank ℝ V = 3) {D : V →L[ℝ] ℂ} (hD : Surjective D) :
    ∃ α : V →L[ℝ] ℝ, ∀ v, D v = 0 → α v = 0 → v = 0 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (D : V →ₗ[ℝ] ℂ)
  rw [LinearMap.range_eq_top.2 hD, finrank_top, Complex.finrank_real_complex, hV] at h1
  let K := LinearMap.ker (D : V →ₗ[ℝ] ℂ)
  have h2 : finrank ℝ K = finrank ℝ ℝ := by
    rw [finrank_self]
    exact Nat.add_left_cancel h1
  let f := LinearEquiv.ofFinrankEq K ℝ h2
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (f : K →ₗ[ℝ] ℝ)
  refine ⟨LinearMap.toContinuousLinearMap g, fun v hv hg0 => ?_⟩
  have h3 : f ⟨v, hv⟩ = 0 := (DFunLike.congr_fun hg ⟨v, hv⟩).symm.trans hg0
  exact congrArg Subtype.val (f.map_eq_zero_iff.1 h3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M]

/-- **A curve across the zeros is straight** in suitable oriented coordinates. -/
theorem exists_straightGerm (o : Manifold.Orientation (𝓡 3) M) {s : M → ℂ} {γ : ℝ → M}
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ s)
    (hsur : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s (γ 0)))
    (hγ : ∀ᶠ v in 𝓝 (0 : ℝ), ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ v) {G : ℝ → ℝ}
    (hG : TangleB.IsIncrDiffeo G) (hG0 : G 0 = 0) (hGγ : ∀ᶠ v in 𝓝 (0 : ℝ), s (γ v) = G v) :
    ∃ e : ℝ × ℂ → M, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ e 0 ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).PreservesAt o e 0 ∧
      (∀ᶠ p in 𝓝 (0 : ℝ × ℂ), s (e p) = p.2) ∧
      ∀ᶠ y : ℝ in 𝓝 0, e (0, (y : ℂ)) = γ (invFun G y) := by
  let κ : ℝ → ℝ := invFun G
  have hκ : ContDiff ℝ ∞ κ := hG.invFun.contDiff
  have hκ0 : κ 0 = 0 := by
    have := hG.invFun_apply 0
    rwa [hG0] at this
  have hs0 : s (γ 0) = 0 := by
    rw [hGγ.self_of_nhds, hG0, Complex.ofReal_zero]
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s (γ 0)
  obtain ⟨α, hα⟩ := exists_functional_of_surjective (by simp) (D := D) hsur
  obtain ⟨h, hh⟩ := Manifold.exists_contMDiffMap_mfderiv_eq (γ 0) α
  -- the coordinates
  let q : ℝ → ℝ := fun y => h (γ (κ y))
  have hκt : Tendsto κ (𝓝 0) (𝓝 0) := by
    simpa only [hκ0] using hκ.continuous.tendsto 0
  have hq : ∀ᶠ y in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ q y := by
    filter_upwards [hκt.eventually hγ] with y hy
    exact (h.contMDiff.contMDiffAt.comp y (hy.comp y hκ.contMDiff.contMDiffAt)).contDiffAt
  let P : M → ℝ × ℂ := fun x => (h x - q (s x).re, s x)
  have hre : Tendsto (fun x => (s x).re) (𝓝 (γ 0)) (𝓝 0) := by
    have h1 := (Complex.continuous_re.comp hs.continuous).tendsto (γ 0)
    rwa [comp_apply, hs0, Complex.zero_re] at h1
  have hP : ∀ᶠ x in 𝓝 (γ 0), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ P x := by
    filter_upwards [hre.eventually hq] with x hx
    exact (h.contMDiff.contMDiffAt.sub (hx.contMDiffAt.comp x
      (Complex.reCLM.contMDiff.contMDiffAt.comp x (hs x)))).prodMk_space (hs x)
  have hPγ : P (γ 0) = 0 := by
    have h1 : q (s (γ 0)).re = h (γ 0) := by
      rw [hs0, Complex.zero_re]
      exact congrArg (fun v => h (γ v)) hκ0
    exact Prod.ext (sub_eq_zero.2 h1.symm) hs0
  have hPd := hP.self_of_nhds.mdifferentiableAt (by simp)
  -- a function of the coordinates with a small differential
  have hQ : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {Q : ℝ × ℂ → F} {v},
      DifferentiableAt ℝ Q (P (γ 0)) → mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) P (γ 0) v = 0 →
      mfderiv (𝓡 3) 𝓘(ℝ, F) (Q ∘ P) (γ 0) v = 0 := fun {F _ _ Q v} hQ hv => by
    rw [mfderiv_comp_apply _ hQ.mdifferentiableAt hPd, hv, map_zero]
  have hbij : Bijective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) P (γ 0)) := by
    have hi : Injective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) P (γ 0)) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      refine hα v (hQ differentiableAt_snd hv) ?_
      have h1 : DifferentiableAt ℝ (fun p : ℝ × ℂ => p.1 + q p.2.re) (P (γ 0)) := by
        rw [hPγ]
        have h2 := hq.self_of_nhds.differentiableAt (by simp)
        exact differentiableAt_fst.add (DifferentiableAt.comp (g := q)
          (f := fun p : ℝ × ℂ => p.2.re) 0 h2 (by fun_prop))
      have h3 := hQ h1 hv
      rwa [show (fun p : ℝ × ℂ => p.1 + q p.2.re) ∘ P = h from
        funext fun x => sub_add_cancel _ _, hh] at h3
    refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (show EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ × ℂ from
        (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) P (γ 0)).toLinearMap)) ?_).1 hi⟩
    simp [Complex.finrank_real_complex]
  have hloc := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint hP hbij
  have he := hloc.localInverse_isLocalDiffeomorphAt
  have he1 := hloc.localInverse_eventuallyEq_right
  have he2 := hloc.localInverse_eventuallyEq_left
  generalize (hloc.localInverse : ℝ × ℂ → M) = e at he he1 he2
  rw [hPγ] at he he1
  have h1 : ∀ᶠ p in 𝓝 (0 : ℝ × ℂ), s (e p) = p.2 := he1.mono fun p hp => congrArg Prod.snd hp
  have h2 : ∀ᶠ y : ℝ in 𝓝 0, e (0, (y : ℂ)) = γ (κ y) := by
    have h3 : Tendsto (fun y => γ (κ y)) (𝓝 0) (𝓝 (γ 0)) :=
      hγ.self_of_nhds.continuousAt.tendsto.comp hκt
    filter_upwards [h3.eventually he2, hκt.eventually hGγ] with y hy hy'
    have h4 : s (γ (κ y)) = y := by rw [hy', hG.apply_invFun]
    have h5 : P (γ (κ y)) = (0, (y : ℂ)) := by
      refine Prod.ext (sub_eq_zero.2 ?_) h4
      show h (γ (κ y)) = h (γ (κ (s (γ (κ y))).re))
      rw [h4, Complex.ofReal_re]
    rw [← h5]
    exact hy
  rcases Manifold.Orientation.preservesAt_or_neg
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex) o
    (he.mfderivToContinuousLinearEquiv (by simp)).bijective with h3 | h3
  · exact ⟨e, he, h3, h1, h2⟩
  -- reflect the first coordinate
  let R : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ := (ContinuousLinearEquiv.neg ℝ).prodCongr
    (ContinuousLinearEquiv.refl ℝ ℂ)
  have hR0 : R 0 = 0 := map_zero R
  refine ⟨e ∘ R, IsLocalDiffeomorphAt.comp _ _ (R.toDiffeomorph.isLocalDiffeomorph 0)
    (by rwa [← hR0] at he), Manifold.Orientation.PreservesAt.comp
      (by rw [hR0]; exact Manifold.Orientation.preservesAt_neg_left_iff.2 h3)
      (preservesAt_neg_reflect 0) (by rw [hR0]; exact he.mdifferentiableAt (by simp))
      R.toContinuousLinearMap.mdifferentiableAt, ?_, ?_⟩
  · filter_upwards [(R.continuous.tendsto' 0 0 hR0).eventually h1] with p hp using hp
  · filter_upwards [h2] with y hy
    rw [comp_apply, ← hy]
    exact congrArg e (Prod.ext neg_zero rfl)

end FurtherProofs.ContactClass
