/-
Levels of a function on a sheet at which all critical points are non-degenerate.
-/
import Canon.Lemmas.Links2.Proofs.Morse.MorseFunction
import Canon.Lemmas.Manifold.LevelBicollar.Fields
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Morse

/-!
# Morse levels

A sheet in a piece of a three-manifold is a surface, cut out by the equation `φ = 1`.  The proofs
call a level of a function on it a Morse level when each point of the sheet on it is regular, or has
coordinates of the three-manifold in which the sheet is a plane and the Hessian of the function on
this plane is non-degenerate.  For smooth functions this says that the critical points of the
restriction to the sheet on this level are non-degenerate in the official sense.

## Main statements

* `Published2.Links.Sutured.isMorseLevel_iff`: the Morse levels.
* `Published2.Links.Sutured.exists_surface`: the surface that the statement asks for exists.
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff
open Canon Canon.Sutured

namespace Published2.Links.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]

/-- Coordinates of the three-manifold in which a surface is a coordinate plane give a chart of the
surface. -/
theorem exists_planeChart {ι : Y → N} (hι : IsSurfaceIn ι) {q : N → ℝ} {O : Set N} (hO : IsOpen O)
    (hιO : range ι = O ∩ q ⁻¹' {0}) {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) N}
    (he : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡 3) ∞ e e.source)
    (he' : ContMDiffOn (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞ e.symm e.target)
    (hq : ∀ p ∈ e.source, q (e p) = p.2) {y : Y} (hy : ι y ∈ e.target) :
    ∃ c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ Y, y ∈ c.source ∧ c y = (e.symm (ι y)).1 ∧
      ∀ u ∈ c.target, ι (c.symm u) = e (u, 0) := by
  have := hι.isManifold
  have : Nonempty Y := ⟨y⟩
  have hflat : ∀ w, ι w ∈ e.target → ((e.symm (ι w)).1, (0 : ℝ)) = e.symm (ι w) := fun w hw =>
    Prod.ext rfl <| by
      rw [← hq _ (e.map_target hw), e.right_inv hw]
      exact ((hιO ▸ mem_range_self w : ι w ∈ O ∩ q ⁻¹' {0}).2).symm
  set T := {u : EuclideanSpace ℝ (Fin 2) | (u, (0 : ℝ)) ∈ e.source ∩ e ⁻¹' O}
  have hplane : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞
      fun u : EuclideanSpace ℝ (Fin 2) => (u, (0 : ℝ)) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  have hσ : ∀ u ∈ T, ι (invFun ι (e (u, 0))) = e (u, 0) := fun u hu =>
    invFun_eq (hιO.symm ▸ ⟨hu.2, hq _ hu.1⟩ : e (u, 0) ∈ range ι)
  have hsm : ContMDiffOn (𝓡 2) (𝓡 3) ∞ (fun u => e (u, 0)) T :=
    he.comp hplane.contMDiffOn fun u hu => hu.1
  have hfst : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡 2) ∞
      fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.1 := contDiff_fst.contMDiff
  let c : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 2)) :=
    { toFun := fun w => (e.symm (ι w)).1
      invFun := fun u => invFun ι (e (u, 0))
      source := ι ⁻¹' e.target
      target := T
      map_source' := fun w hw => by
        show ((e.symm (ι w)).1, (0 : ℝ)) ∈ e.source ∩ e ⁻¹' O
        rw [hflat w hw]
        refine ⟨e.map_target hw, ?_⟩
        rw [mem_preimage, e.right_inv hw]
        exact (hιO ▸ mem_range_self w : ι w ∈ O ∩ q ⁻¹' {0}).1
      map_target' := fun u hu => by
        show ι (invFun ι (e (u, 0))) ∈ e.target
        rw [hσ u hu]
        exact e.map_source hu.1
      left_inv' := fun w hw => by
        rw [hflat w hw, e.right_inv hw]
        exact leftInverse_invFun hι.isEmbedding.injective w
      right_inv' := fun u hu => by rw [hσ u hu, e.left_inv hu.1]
      open_source := e.open_target.preimage hι.contMDiff.continuous
      open_target := (e.isOpen_inter_preimage hO).preimage (by fun_prop)
      continuousOn_toFun := continuous_fst.comp_continuousOn
        (e.symm.continuousOn.comp hι.contMDiff.continuous.continuousOn fun _ hw => hw)
      continuousOn_invFun := hι.isEmbedding.isInducing.continuousOn_iff.2
        (hsm.continuousOn.congr fun u hu => hσ u hu) }
  refine ⟨c, ?_, hy, rfl, hσ⟩
  exact c.mem_maximalAtlas_of_contMDiffOn
    ((hfst.comp_contMDiffOn (he'.comp hι.contMDiff.contMDiffOn fun _ hw => hw)).congr
      fun _ _ => rfl)
    fun u hu => (hι.contMDiffAt_of_comp_o
      ((hsm.contMDiffAt (c.open_target.mem_nhds hu)).congr_of_eventuallyEq
        (eventually_of_mem (c.open_target.mem_nhds hu) fun u hu => hσ u hu))).contMDiffWithinAt

/-- Non-degeneracy of a critical point on the surface may be read in these coordinates. -/
theorem isNondegenerateCriticalPointB_iff [IsManifold (𝓡 2) 2 Y] {ι : Y → N} (hι : IsSurfaceIn ι)
    {q z : N → ℝ} (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z) {O : Set N} (hO : IsOpen O)
    (hιO : range ι = O ∩ q ⁻¹' {0}) {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) N}
    (he : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡 3) ∞ e e.source)
    (he' : ContMDiffOn (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞ e.symm e.target)
    (hq : ∀ p ∈ e.source, q (e p) = p.2) (h0 : (0, 0) ∈ e.source) {y : Y} (hy : e (0, 0) = ι y)
    (hc : IsCriticalPoint (𝓡 2) (z ∘ ι) y) :
    Manifold.IsNondegenerateCriticalPointB (𝓡 2) (z ∘ ι) y ↔
      ∀ u, (∀ v, fderiv ℝ (fderiv ℝ fun y => z (e (y, 0))) 0 u v = 0) → u = 0 := by
  have := hι.isManifold
  have hf : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) 2 (z ∘ ι) y :=
    ((hz.comp hι.contMDiff) y).of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨c, hcm, hyc, hcy, hcu⟩ := exists_planeChart hι hO hιO he he' hq (hy ▸ e.map_source h0)
  have hc0 : c y = 0 := hcy.trans (by rw [← hy, e.left_inv h0])
  have hce : (z ∘ ι) ∘ (c.extend (𝓡 2)).symm = (z ∘ ι) ∘ c.symm ∧ c.extend (𝓡 2) y = 0 := by
    simp [hc0]
  have hev : (fun u => z (e (u, 0))) =ᶠ[𝓝 0] (z ∘ ι) ∘ c.symm := by
    filter_upwards [c.open_target.mem_nhds (hc0 ▸ c.map_source hyc)] with u hu
    exact congrArg z (hcu u hu).symm
  rw [← Morse.isNondegenerateCriticalPoint_iff hf,
    isNondegenerateCriticalPoint_iff_of_mem_maximalAtlas hcm hyc
      BoundarylessManifold.isInteriorPoint hf,
    ← isCriticalPoint_iff_fderiv_extend_eq_zero hcm hyc BoundarylessManifold.isInteriorPoint hf,
    and_iff_right hc, hce.1, hce.2, hev.fderiv.fderiv_eq]

/-- About a regular zero of a function there are coordinates of which it is the last. -/
theorem exists_levelCoordinates [IsManifold (𝓡 3) ∞ N] {q : N → ℝ}
    (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q) {x : N} (hx : q x = 0)
    (hd : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) q x ≠ 0) :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) N, (0, 0) ∈ e.source ∧
      e (0, 0) = x ∧ ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡 3) ∞ e e.source ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞ e.symm e.target ∧
      ∀ p ∈ e.source, q (e p) = p.2 := by
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡 3) 𝓘(ℝ, ℝ) q x v ≠ (0 : ℝ) := by
    by_contra! h
    exact hd (ContinuousLinearMap.ext h)
  obtain ⟨ψ, hψx, -, hψq, hψs, hψs'⟩ :=
    Chartwise.exists_levelCoordinates isOpen_univ hq.contMDiffOn (mem_univ x) hv
  let L : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [Complex.finrank_real_complex]; simp)
  set u := L (ψ x).1
  let A : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₜ (ℂ × ℝ) :=
    ((Homeomorph.addRight u).trans L.symm.toHomeomorph).prodCongr (Homeomorph.refl ℝ)
  have hA : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 2) × ℝ => (L.symm (p.1 + u), p.2) :=
    (L.symm.contDiff.comp (contDiff_fst.add contDiff_const)).prodMk contDiff_snd
  have hA' : ContDiff ℝ ∞ fun p : ℂ × ℝ => (L p.1 + -u, p.2) :=
    ((L.contDiff.comp contDiff_fst).add contDiff_const).prodMk contDiff_snd
  have hA0 : A (0, 0) = ψ x := Prod.ext
    ((congrArg L.symm (zero_add u)).trans (L.symm_apply_apply _)) (hx.symm.trans (hψq x hψx).symm)
  refine ⟨A.toOpenPartialHomeomorph.trans ψ.symm, ⟨trivial, ?_⟩, ?_,
    hψs'.comp hA.contMDiff.contMDiffOn fun p hp => hp.2,
    hA'.contMDiff.comp_contMDiffOn (hψs.mono fun x hx => hx.1), fun p hp => ?_⟩
  · exact (congrArg (· ∈ ψ.target) hA0).mpr (ψ.map_source hψx)
  · exact (congrArg ψ.symm hA0).trans (ψ.left_inv hψx)
  · exact (hψq _ (ψ.map_target hp.2)).symm.trans (congrArg Prod.snd (ψ.right_inv hp.2))

/-- A sheet lies on an embedded surface that is given near the sheet by the same equation. -/
theorem exists_surface [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ} (hφ : P.IsSheet φ) :
    ∃ (O : TopologicalSpace.Opens N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) {x : O // (φ x).im = 0}),
      P.sheet φ ⊆ O ∧ IsSurfaceIn (fun y : {x : O // (φ x).im = 0} => (y.1 : N)) ∧
        range (fun y : {x : O // (φ x).im = 0} => (y.1 : N)) =
          (O : Set N) ∩ {x | (φ x).im = 0} := by
  have hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => (φ x).im :=
    Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff
  let O : TopologicalSpace.Opens N := ⟨_, Manifold.isOpen_setOf_mfderiv_ne_zero hq⟩
  obtain ⟨cs, hι⟩ := exists_isSurfaceIn_zeros (hq.comp (contMDiff_subtype_val (U := O)))
    fun x _ hd => x.2 <| ContinuousLinearMap.ext fun u => by
      have h := (((hq x).mdifferentiableAt (by simp)).hasMFDerivAt.comp x
        ((contMDiff_subtype_val (U := O) x).mdifferentiableAt (by simp :
          (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt).mfderiv
      rw [mfderiv_subtypeVal_opens] at h
      exact (DFunLike.congr_fun (h.symm.trans hd) u).trans rfl
  refine ⟨O, cs, fun x hx => hφ.regular x hx.1 hx.2, hι.comp_subtypeVal, ?_⟩
  ext x
  exact ⟨fun ⟨y, hy⟩ => hy ▸ ⟨y.1.2, y.2⟩, fun hx => ⟨⟨⟨x, hx.1⟩, hx.2⟩, rfl⟩⟩

/-- **Morse levels**: let the sheet of a piece lie on an embedded surface that is given near the
sheet by the same equation.  The level `c` of a smooth function is a Morse level exactly when every
critical point on it of the restriction to the sheet is non-degenerate in the official sense. -/
theorem isMorseLevel_iff [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 2) 2 Y] {P : Piece N} {φ : N → ℂ}
    (hφ : P.IsSheet φ) {z : N → ℝ} (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z) {ι : Y → N}
    (hι : IsSurfaceIn ι) {O : Set N} (hO : IsOpen O) (hιO : range ι = O ∩ {x | (φ x).im = 0})
    (hPO : P.sheet φ ⊆ O) (c : ℝ) :
    P.IsMorseLevel φ z c ↔ ∀ y, ι y ∈ P.sheet φ → z (ι y) = c →
      Manifold.IsCriticalPoint (𝓡 2) (z ∘ ι) y →
        Manifold.IsNondegenerateCriticalPointB (𝓡 2) (z ∘ ι) y := by
  have hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => (φ x).im :=
    Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff
  have h0 : ∀ y, (φ (ι y)).im = 0 := fun y =>
    (hιO ▸ mem_range_self y : ι y ∈ O ∩ {x | (φ x).im = 0}).2
  have hreg : ∀ y, ι y ∈ P.sheet φ → (Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun x => ((φ x).im, z x)) (ι y)) ↔ ¬Manifold.IsCriticalPoint (𝓡 2) (z ∘ ι) y) := by
    intro y hy
    rw [← hι.surjective_mfderiv_comp_iff ((hq _).mdifferentiableAt (by simp)) h0
      (hφ.regular _ hy.1 hy.2) ((hz _).mdifferentiableAt (by simp))]
    refine ⟨fun h hc => ?_, fun h => ?_⟩
    · obtain ⟨u, hu⟩ := h (1 : ℝ)
      rw [hc.2] at hu
      exact (zero_ne_one : (0 : ℝ) ≠ 1) hu
    · exact LinearMap.surjective (f := (show EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ from
        mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (z ∘ ι) y).toLinearMap)
        fun e => h ⟨((hz.comp hι.contMDiff) y).mdifferentiableAt (by simp),
          ContinuousLinearMap.coe_injective e⟩
  constructor
  · intro h y hy hc hcrit
    rcases h _ hy hc with hs | ⟨e, he0, hex, he, he', heq, hnd⟩
    · exact absurd hcrit ((hreg y hy).1 hs)
    · exact (isNondegenerateCriticalPointB_iff hι hz hO hιO he he' heq he0 hex hcrit).2 hnd
  · intro h x hx hc
    obtain ⟨y, rfl⟩ : x ∈ range ι := hιO.symm ▸ ⟨hPO hx, by simp [hx.2]⟩
    by_cases hcrit : Manifold.IsCriticalPoint (𝓡 2) (z ∘ ι) y
    · obtain ⟨e, he0, hex, he, he', heq⟩ :=
        exists_levelCoordinates hq (h0 y) (hφ.regular _ hx.1 hx.2)
      exact .inr ⟨e, he0, hex, he, he', heq, (isNondegenerateCriticalPointB_iff hι hz hO hιO he he'
        heq he0 hex hcrit).1 (h y hx hc hcrit)⟩
    · exact .inl ((hreg y hx).2 hcrit)

end Published2.Links.Sutured
