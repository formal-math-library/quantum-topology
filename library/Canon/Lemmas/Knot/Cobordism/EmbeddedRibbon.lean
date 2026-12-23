/-
Link cobordisms whose surface is the image of an abstract surface: concordances and ribbon heights.
-/
import Canon.Knot.RibbonConcordance
import Canon.Lemmas.Knot.Cobordism.ChartOrientation
import Canon.Lemmas.Knot.Cobordism.OrientedSurface
import Canon.Lemmas.Manifold.Morse.Basic

/-!
# Ribbon concordances as embedded surfaces

The surface of a link cobordism is the image of an abstract compact surface `F`.  The cobordism is a
concordance if the components of `F` are annuli that meet both ends, and its height is ribbon if the
height is a Morse function on `F` whose critical points have the index `0` or `1`.

## Main results

* `Knot.LinkCobordism.isConcordance_iff_of_surface_eq`
* `Knot.LinkCobordism.hasRibbonHeight_of_surface_eq`
-/

open scoped Manifold ContDiff Topology
open Set Filter Module Knot.OrientedSurface

noncomputable section

namespace Knot.LinkCobordism

/-- The space of the links. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {n₀ n₁ : ℕ} {L₀ : Link 𝓘(ℝ, E3) E3 n₀} {L₁ : Link 𝓘(ℝ, E3) E3 n₁} (S : LinkCobordism L₀ L₁)
  {F : Type*} [TopologicalSpace F] {g : F → E3 × ℝ}

/-- A link cobordism is a concordance if and only if the components of its surface, given as an
embedded abstract surface, are annuli that meet both ends. -/
theorem isConcordance_iff_of_surface_eq (hg : Topology.IsEmbedding g) (hS : S.surface = range g) :
    S.IsConcordance ↔ ∀ x : F, Nonempty (connectedComponent x ≃ₜ Circle × unitInterval) ∧
      (∃ y ∈ connectedComponent x, (g y).2 = 0) ∧ ∃ y ∈ connectedComponent x, (g y).2 = 1 := by
  have hc : ∀ x, connectedComponentIn S.surface (g x) = g '' connectedComponent x := fun x => by
    have h1 := hg.toHomeomorph.image_connectedComponentIn (mem_univ x)
    rw [connectedComponentIn_univ, image_univ_of_surjective hg.toHomeomorph.surjective,
      connectedComponentIn_univ] at h1
    rw [hS, connectedComponentIn_eq_image (mem_range_self x)]
    exact (congrArg (image Subtype.val) h1.symm).trans (image_image _ _ _)
  have key : ∀ x, (Nonempty (connectedComponentIn S.surface (g x) ≃ₜ Circle × unitInterval) ∧
      (∃ q ∈ connectedComponentIn S.surface (g x), q.2 = 0) ∧
      ∃ q ∈ connectedComponentIn S.surface (g x), q.2 = 1) ↔
      Nonempty (connectedComponent x ≃ₜ Circle × unitInterval) ∧
      (∃ y ∈ connectedComponent x, (g y).2 = 0) ∧ ∃ y ∈ connectedComponent x, (g y).2 = 1 :=
    fun x => by
      rw [hc x, exists_mem_image, exists_mem_image]
      exact and_congr_left fun _ => ⟨fun ⟨h⟩ => ⟨(hg.homeomorphImage _).trans h⟩,
        fun ⟨h⟩ => ⟨(hg.homeomorphImage _).symm.trans h⟩⟩
  constructor
  · exact fun h x => (key x).1 (h (g x) (hS ▸ mem_range_self x))
  · intro h p hp
    rw [hS] at hp
    obtain ⟨x, rfl⟩ := hp
    exact (key x).2 (h x)

/-- Over its two collars a link cobordism has no critical point of the height. -/
theorem fderiv_height_ne_zero_of_collar {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → E3 × ℝ}
    (hφ : IsPositiveChart S.carrier S.coframe V φ) {q : ℝ × ℝ} (hq : q ∈ V) {J : Set ℝ}
    (hJ : IsOpen J) {n : ℕ} {L : Link 𝓘(ℝ, E3) E3 n}
    (hL : ∀ t ∈ J, ∀ x, (x, t) ∈ S.carrier ↔ x ∈ L.carrier) (hqJ : (φ q).2 ∈ J) :
    fderiv ℝ (fun r => (φ r).2) q ≠ 0 := by
  obtain ⟨i, s, hs⟩ := mem_iUnion.1 ((hL _ hqJ _).1 (hφ.mapsTo hq))
  obtain ⟨w, hw⟩ := hφ.fderiv_mem_range_of_eventually_mem (Φ := fun r : ℝ × ℝ => (L i r.1, r.2))
    (q := (s, (φ q).2)) ((L.contDiff_cylinderMap i).differentiable (by simp) _)
    (((hJ.preimage (continuous_snd (X := ℝ))).eventually_mem hqJ).mono fun r hr =>
      (hL r.2 hr _).2 (mem_iUnion.2 ⟨i, r.1, rfl⟩)) hq (Prod.ext hs rfl) (0, 1)
  rw [L.fderiv_cylinderMap_snd] at hw
  intro h0
  have h1 : (fderiv ℝ φ q w).2 = fderiv ℝ (fun r => (φ r).2) q w := by
    rw [(hφ.differentiableAt hq).hasFDerivAt.snd.fderiv]
    rfl
  have h2 : (fderiv ℝ φ q w).2 = 1 := congrArg Prod.snd hw
  rw [h1, h0] at h2
  exact zero_ne_one h2

/-- A symmetric bilinear form on a plane with no kernel and an index less than two is positive on
some vector. -/
private theorem exists_pos_of_index {W : Type*} [AddCommGroup W] [Module ℝ W] (B : W → W → ℝ)
    (hadd : ∀ u v w, B (u + v) w = B u w + B v w) (hsmul : ∀ (r : ℝ) u w, B (r • u) w = r * B u w)
    (hsymm : ∀ u v, B u v = B v u) (hker : ∀ u ≠ 0, ∃ v, B u v ≠ 0)
    (hneg : ¬ ∀ v ≠ 0, B v v < 0) : ∃ v, 0 < B v v := by
  by_contra! h
  refine hneg fun v hv => lt_of_le_of_ne (h v) fun h0 => ?_
  obtain ⟨w, hw⟩ := hker v hv
  have h1 : ∀ r : ℝ, B w w + 2 * r * B v w ≤ 0 := fun r => by
    have h2 := h (w + r • v)
    have h3 : B (w + r • v) (w + r • v) = B w w + 2 * r * B v w := by
      rw [hadd, hsmul, hsymm w, hsymm v, hadd, hsmul, hadd, hsmul, h0, hsymm w v]
      ring
    rwa [h3] at h2
  have h4 := h1 ((1 - B w w) / (2 * B v w))
  have h5 : 2 * ((1 - B w w) / (2 * B v w)) * B v w = 1 - B w w := by
    field_simp
  linarith

variable [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]

/-- A link cobordism has a ribbon height if the height of its surface, given as an embedded abstract
surface, is a Morse function whose critical points have the index `0` or `1`. -/
theorem hasRibbonHeight_of_surface_eq (hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E3 × ℝ) ∞ g)
    (hd : ∀ x, Function.Injective (tangentMap g x)) (hS : S.surface = range g)
    (h : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 2) (fun y => (g y).2) x →
      Manifold.IsNondegenerateCriticalPointB (𝓡∂ 2) (fun y => (g y).2) x ∧
        Manifold.morseIndexB (𝓡∂ 2) (fun y => (g y).2) x ≤ 1) : S.HasRibbonHeight := by
  intro V φ hφ q hq hc
  obtain ⟨ε₀, hε₀, hb⟩ := S.bottom'
  obtain ⟨ε₁, hε₁, ht⟩ := S.top'
  by_cases h0 : (φ q).2 < ε₀
  · exact absurd hc (S.fderiv_height_ne_zero_of_collar hφ hq isOpen_Iio (fun t h => (hb t h).1) h0)
  by_cases h1 : 1 - ε₁ < (φ q).2
  · exact absurd hc (S.fderiv_height_ne_zero_of_collar hφ hq isOpen_Ioi (fun t h => (ht t h).1) h1)
  obtain ⟨x, hx⟩ : φ q ∈ range g := by
    rw [← hS]
    exact ⟨hφ.mapsTo hq, by linarith, by linarith⟩
  have hgS : ∀ y, g y ∈ S.carrier := fun y => by
    have h2 : g y ∈ S.surface := hS ▸ mem_range_self y
    exact h2.1
  -- the surface in the coordinates of the parametrization
  obtain ⟨κ, hκ⟩ := hφ.exists_lift hg hgS (x := x) ⟨q, hq, hx.symm⟩
  obtain ⟨hκs, hκV, hκx⟩ := hκ.self_of_nhds
  obtain rfl : κ x = q := hφ.injOn hκV hq (hκx.symm.trans hx)
  have hφs : ContDiffAt ℝ ∞ φ (κ x) := hφ.contDiffOn.contDiffAt (hφ.isOpen.mem_nhds hq)
  have hG : ContDiffAt ℝ ∞ (fun r => (φ r).2) (κ x) := contDiffAt_snd.comp _ hφs
  have hev : (fun y => (g y).2) =ᶠ[𝓝 x] (fun r => (φ r).2) ∘ κ :=
    hκ.mono fun y hy => congrArg Prod.snd hy.2.2
  obtain ⟨D, hD⟩ : ∃ D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ,
      D = mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) κ x := ⟨_, rfl⟩
  have hκd : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) κ x D :=
    hD ▸ (hκs.mdifferentiableAt (by simp)).hasMFDerivAt
  have hDi : Function.Injective D := by
    have h2 := ((hφs.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt.comp x
      hκd).congr_of_eventuallyEq (hκ.mono fun y hy => hy.2.2)
    have h3 : tangentMap g x = (fderiv ℝ φ (κ x)).comp D := h2.mfderiv
    exact fun u v huv => hd x (by
      rw [h3]
      exact congrArg (fderiv ℝ φ (κ x)) huv)
  have hDs : Function.Surjective D := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ × ℝ)) (by simp)).1 hDi
  obtain ⟨hnd, hidx⟩ := h x (by
    have h2 := ((hG.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt.comp x
      hκd).congr_of_eventuallyEq hev
    refine ⟨h2.mdifferentiableAt, h2.mfderiv.trans ?_⟩
    rw [hc]
    exact ContinuousLinearMap.zero_comp D)
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := ENat.LEInfty.out
  have hess : ∀ u v : EuclideanSpace ℝ (Fin 2),
      Manifold.chartHessianB (𝓡∂ 2) (fun y => (g y).2) x u v =
        fderiv ℝ (fderiv ℝ fun r => (φ r).2) (κ x) (D u) (D v) := fun u v => by
    rw [hD]
    exact Manifold.chartHessian_of_eventuallyEq_comp hnd.1 (hκs.of_le h2) (hG.of_le h2) hc hev u v
  have hker : ∀ w ≠ 0, ∃ w', fderiv ℝ (fderiv ℝ fun r => (φ r).2) (κ x) w w' ≠ 0 := by
    intro w hw
    obtain ⟨u, rfl⟩ := hDs w
    obtain ⟨v, hv⟩ := hnd.2.2 u fun hu => hw (by rw [hu, map_zero])
    exact ⟨D v, hess u v ▸ hv⟩
  refine ⟨(injective_iff_map_eq_zero _).2 fun w hw => ?_,
    exists_pos_of_index (fun u v => fderiv ℝ (fderiv ℝ fun r => (φ r).2) (κ x) u v)
      (fun u v w => by simp) (fun r u w => by simp) (fun u v => ?_) hker fun hneg => ?_⟩
  · by_contra h3
    obtain ⟨w', hw'⟩ := hker w h3
    exact hw' (by rw [hw]; rfl)
  · exact hG.isSymmSndFDerivAt (by simpa using h2) u v
  · have h3 : 2 ≤ Manifold.morseIndexB (𝓡∂ 2) (fun y => (g y).2) x := by
      refine le_csSup ⟨2, fun n hn => by simpa using hn.1⟩ ⟨by simp, ⊤, by simp, fun hx' => ?_,
        fun v _ hv => ?_⟩
      · exact absurd hnd.1 (((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint x).1 hx')
      · rw [hess]
        exact hneg _ fun h0 => hv (hDi (h0.trans (map_zero D).symm))
    omega

end Knot.LinkCobordism
