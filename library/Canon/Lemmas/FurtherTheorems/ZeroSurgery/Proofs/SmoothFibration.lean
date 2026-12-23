/-
A bundle of closed surfaces over the circle is homotopic to a smooth submersion.
-/
import Canon.Lemmas.CircleFibration.SmoothForward
import Canon.Manifold3.Fibration.Proofs.SmoothBundle
import Canon.Topology.FiberBundle.Classical

/-!
# Smoothing a bundle over the circle

A bundle of a closed smooth three-manifold over the circle whose fibre is a closed surface with a
smooth structure is homotopic to a smooth submersion with the same fibre.

## Main result

* `FurtherTheorems.ZeroSurgery.exists_smooth_fibration_of_isManifold`
-/

open scoped Manifold ContDiff
open Bundle Set Filter Topology

noncomputable section

namespace FurtherTheorems.ZeroSurgery

/-- A smooth surface bundle over the circle is smooth as a complex function. -/
theorem contMDiff_of_isSmoothSurfaceBundle {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] {f : N → Circle}
    (hf : Manifold3.IsSmoothSurfaceBundle f) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (f y : ℂ) :=
  Circle.contMDiff_of_trivializations (n := 3) (J := 𝓡∂ 2) fun b => by
    obtain ⟨F, i₁, i₂, -, e, he, hes, -⟩ := hf b
    exact ⟨F, i₁, i₂, e, he, hes⟩

/-- A smooth surface bundle over the circle is a submersion. -/
theorem mfderiv_ne_zero_of_isSmoothSurfaceBundle {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] {f : N → Circle}
    (hf : Manifold3.IsSmoothSurfaceBundle f) (x : N) :
    mfderiv (𝓡∂ 3) 𝓘(ℝ, ℂ) (fun y => (f y : ℂ)) x ≠ 0 := by
  have hs := contMDiff_of_isSmoothSurfaceBundle hf
  obtain ⟨F, _, _, _, e, hb, -, hes⟩ := hf (f x)
  have hxs : x ∈ e.source := e.mem_source.2 hb
  set q : ℝ → Circle × F := fun s => (Circle.exp s * f x, (e x).2) with hq
  have hq0 : q 0 = e x := Prod.ext (by simp [hq, e.coe_fst hxs]) rfl
  have hqs : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡∂ 2)) ∞ q :=
    ((contMDiff_mul_right (a := f x)).comp (contMDiff_circleExp.of_le le_top)).prodMk
      contMDiff_const
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), q s ∈ e.target :=
    hqs.continuous.continuousAt.preimage_mem_nhds
      (e.open_target.mem_nhds (hq0 ▸ e.toOpenPartialHomeomorph.map_source hxs))
  set γ : ℝ → N := fun s => e.toOpenPartialHomeomorph.symm (q s) with hγ
  have hγ0 : γ 0 = x := by
    simp only [hγ, hq0]
    exact e.toOpenPartialHomeomorph.left_inv hxs
  have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) γ 0 :=
    (((hes _ hev.self_of_nhds).contMDiffAt (e.open_target.mem_nhds hev.self_of_nhds)).comp 0
      (hqs 0)).mdifferentiableAt (by simp)
  have h1 : HasDerivAt (fun s : ℝ => Complex.exp (s * Complex.I) * (f x : ℂ))
      (Complex.I * f x) 0 := by
    simpa using ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I).cexp).mul_const
      (f x : ℂ)
  have h2 : HasDerivAt (fun s => (f (γ s) : ℂ)) (Complex.I * f x) 0 := by
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hev] with s hs
    have hps : f (γ s) = (q s).1 := by
      rw [← e.coe_fst (e.toOpenPartialHomeomorph.map_target hs)]
      exact congrArg Prod.fst (e.toOpenPartialHomeomorph.right_inv hs)
    rw [hps, hq, Circle.coe_mul, Circle.coe_exp]
  intro h0
  have h := mfderiv_comp_apply (0 : ℝ) (((hs (γ 0))).mdifferentiableAt (by simp)) hγd (1 : ℝ)
  rw [hγ0, h0, mfderiv_eq_fderiv] at h
  exact mul_ne_zero Complex.I_ne_zero (Circle.coe_ne_zero (f x)) (h2.deriv.symm.trans h)

/-- **Smoothing a bundle with a smoothable fibre.**  A bundle of a closed smooth 3-manifold over the
circle, whose fibre is homeomorphic to a closed connected smooth surface, is homotopic to a smooth
submersion with the same fibre. -/
theorem exists_smooth_fibration_of_isManifold {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {F : Type*} [TopologicalSpace F] [ConnectedSpace F] {S : Type}
    [TopologicalSpace S] [T2Space S] [CompactSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] (ε : F ≃ₜ S) {p : C(M, Circle)} (hp : Bundle.IsFiberBundle F p) :
    ∃ q : C(M, Circle), q.Homotopic p ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun x => (q x : ℂ)) ∧
      (∀ x, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun x => (q x : ℂ)) x ≠ 0) ∧
      ∀ z, Nonempty (F ≃ₜ ↥(q ⁻¹' {z})) := by
  let D := Manifold.OverHalfSpace.diffeomorph 3 M ∞
  have : CompactSpace (Manifold.OverHalfSpace 3 M) := D.toHomeomorph.compactSpace
  have : ConnectedSpace (Manifold.OverHalfSpace 3 M) :=
    D.surjective.connectedSpace D.continuous
  let f : C(Manifold.OverHalfSpace 3 M, Circle) := p.comp (D.symm.toHomeomorph : C(_, M))
  have hf : ∀ b : Circle, ∃ e : Trivialization F f, b ∈ e.baseSet := fun b => by
    obtain ⟨e, he⟩ := hp b
    exact ⟨e.compHomeomorph D.symm.toHomeomorph, he⟩
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (Manifold.OverHalfSpace 3 M))
  obtain ⟨e₀, he₀⟩ := hf (f x₀)
  let ε₀ : ↥(f ⁻¹' {f x₀}) ≃ₜ F := e₀.preimageSingletonHomeomorph he₀
  have : ConnectedSpace ↥(f ⁻¹' {f x₀}) := ε₀.symm.surjective.connectedSpace ε₀.symm.continuous
  let δ := Manifold.OverHalfSpace.diffeomorph 2 S ∞
  have : CompactSpace (Manifold.OverHalfSpace 2 S) := δ.toHomeomorph.compactSpace
  obtain ⟨q, hq, hqf, hqS⟩ := Manifold3.exists_isSmoothSurfaceBundle_homotopic f
    (fun b => by
      obtain ⟨e, he⟩ := hf b
      exact ⟨e.transFiberHomeomorph (e.preimageSingletonHomeomorph he).symm, he⟩) x₀
    (((Homeomorph.setCongr (PreconnectedSpace.connectedComponent_eq_univ _)).trans
      (Homeomorph.Set.univ _)).trans ((ε₀.trans ε).trans δ.toHomeomorph))
  refine ⟨q.comp (D.toHomeomorph : C(M, _)), ?_, ?_, fun x => ?_, fun z => ?_⟩
  · refine ((hqf.comp (ContinuousMap.Homotopic.refl (D.toHomeomorph : C(M, _))))).trans ?_
    refine (ContinuousMap.ext fun x => ?_ : f.comp (D.toHomeomorph : C(M, _)) = p) ▸ .refl _
    exact congrArg p (D.symm_apply_apply x)
  · exact (contMDiff_of_isSmoothSurfaceBundle hq).comp D.contMDiff
  · intro h0
    have hd := mfderiv_comp x (((contMDiff_of_isSmoothSurfaceBundle hq) (D x)).mdifferentiableAt
      (by simp)) (D.contMDiff.mdifferentiableAt (by simp))
    refine mfderiv_ne_zero_of_isSmoothSurfaceBundle hq (D x) ?_
    ext v
    obtain ⟨u, rfl⟩ := (D.mfderivToContinuousLinearEquiv (by simp) x).surjective v
    exact congrArg (fun A => A u) (hd.symm.trans h0)
  · obtain ⟨ι⟩ := hqS (isPreconnected_iff_preconnectedSpace.2 inferInstance) z
    exact ⟨(((ε.trans δ.toHomeomorph).trans ι).trans
      (D.symm.toHomeomorph.image _)).trans (Homeomorph.setCongr
        (D.symm.toHomeomorph.toEquiv.image_eq_preimage_symm _))⟩

end FurtherTheorems.ZeroSurgery
