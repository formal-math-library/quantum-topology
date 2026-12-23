/-
The surgery map whose image misses a given core.
-/
import Canon.Lemmas.FloerLinks.Greene.DualClass
import Canon.Lemmas.Knot.CoreGeneralPosition
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold3.OrientedSurgeryDual
import Canon.Lemmas.Manifold3.OrientedSurgeryTwist
import Canon.Lemmas.Manifold3.SurgeryMap
import Canon.Lemmas.Manifold3.SurgeryMapDiffeomorph
import Canon.Topology.ThreeManifold.SmoothUniqueness.Proofs

/-!
# The surgery map of a dual knot

A knot of a surgered manifold is the dual knot when its complement is glued to that of the old
knot by the rule of the surgery.  The gluing is only a homeomorphism; it extends over the two
solid tori, where it is smooth, so it is replaced by a diffeomorphism, and the dual knot is what
a surgery map leaves out.

## Main results

* `FurtherProofs.TorsionIdentity.exists_homeomorph_of_tube`: the extension over a solid torus.
* `FurtherProofs.TorsionIdentity.tendsto_meridian`: the meridians of the new solid torus shrink to
  its core.
* `FurtherProofs.TorsionIdentity.exists_isSurgeryMap_of_isSurgeryCore`: the surgery map.
-/

open Filter Set Topology Metric
open scoped Manifold ContDiff

noncomputable section

-- the statements were elaborated without these instances of `Geometry.Manifold.VectorField`
attribute [local instance 50] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 instIsManifoldMinSmoothnessOfNatWithTopENat
  instIsManifoldMinSmoothnessOfNatWithTopENat_1

namespace FurtherProofs.TorsionIdentity

open Knot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A point off the complement of a knot is a point of the knot. -/
theorem mem_complement_or_exists [T2Space M] (C : Link (𝓡 3) M 1) (x : M) :
    x ∈ C.complement ∨ ∃ t, C 0 t = x := by
  by_cases hx : x ∈ C.complement
  · exact .inl hx
  · rw [Link.mem_complement] at hx
    push Not at hx
    obtain ⟨i, t, rfl⟩ := hx
    exact .inr ⟨t, by rw [Subsingleton.elim i 0]⟩

/-- A continuous map of the complements of two knots that carries a tube to a tube extends over
the knots. -/
theorem exists_continuous_of_tube [T2Space M] {C : Link (𝓡 3) M 1} {C' : Link (𝓡 3) N 1}
    (U : Tube C) (U' : Tube C') {f : C.complement → N} (hf : Continuous f)
    (h : ∀ (x : C.complement) (t : ℝ) (w : ℂ), (x : M) = U 0 (t, w) → f x = U' 0 (t, w)) :
    ∃ F : M → N, Continuous F ∧ (∀ x : C.complement, F x = f x) ∧ ∀ x, F (U 0 x) = U' 0 x := by
  classical
  choose! τ hτ using fun x => (mem_complement_or_exists C x).resolve_left
  let F : M → N := fun x => if hx : x ∈ C.complement then f ⟨x, hx⟩ else C' 0 (τ x)
  have hF : ∀ x : C.complement, F x = f x := fun x => dif_pos x.2
  have hU : ∀ x, F (U 0 x) = U' 0 x := by
    rintro ⟨t, w⟩
    by_cases hx : U 0 (t, w) ∈ C.complement
    · exact (hF ⟨_, hx⟩).trans (h _ t w rfl)
    · have hw : w = 0 := by
        by_contra hw
        exact hx (U.mem_complement 0 t hw)
      subst hw
      have h1 : C 0 (τ (U 0 (t, 0))) = C 0 t := (hτ _ hx).trans (U.core 0 t)
      obtain ⟨-, k, hk⟩ := C.injective h1
      refine (dif_neg hx).trans ?_
      rw [← U'.core, U'.apply_eq_iff]
      exact ⟨rfl, rfl, k, hk⟩
  refine ⟨F, continuous_iff_continuousAt.2 fun x => ?_, hF, hU⟩
  by_cases hx : x ∈ C.complement
  · exact (C.complement.isOpen.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨x, hx⟩)).1
      (hf.continuousAt.congr (.of_forall fun y => (hF y).symm))
  · obtain ⟨t, rfl⟩ : ∃ t, U 0 (t, 0) = x := ⟨τ x, (U.core 0 _).trans (hτ x hx)⟩
    have h1 : Tendsto (F ∘ U 0) (𝓝 (t, 0)) (𝓝 (F (U 0 (t, 0)))) := by
      rw [show F ∘ U 0 = U' 0 from funext hU, hU]
      exact (U'.continuous 0).continuousAt
    exact (tendsto_map'_iff.2 h1).mono_left ((U.isOpenMap 0).nhds_le _)

/-- **The extension over a solid torus.**  A homeomorphism of the complements of two knots that
carries a tube to a tube extends to the manifolds. -/
theorem exists_homeomorph_of_tube [T2Space M] [T2Space N] {C : Link (𝓡 3) M 1}
    {C' : Link (𝓡 3) N 1} (U : Tube C) (U' : Tube C') (Φ : C.complement ≃ₜ C'.complement)
    (h : ∀ (x : C.complement) (t : ℝ) (w : ℂ), (x : M) = U 0 (t, w) → (Φ x : N) = U' 0 (t, w)) :
    ∃ H : M ≃ₜ N, (∀ x : C.complement, H x = Φ x) ∧ ∀ x, H (U 0 x) = U' 0 x := by
  obtain ⟨F, hF, hFΦ, hFU⟩ := exists_continuous_of_tube U U'
    (continuous_subtype_val.comp Φ.continuous) h
  obtain ⟨G, hG, hGΦ, hGU⟩ := exists_continuous_of_tube U' U
    (continuous_subtype_val.comp Φ.symm.continuous) fun x t w hx => by
      have hw : w ≠ 0 := by
        rintro rfl
        rw [U'.core] at hx
        exact (Link.mem_complement _ _).1 x.2 0 t hx.symm
      have h1 := h ⟨_, U.mem_complement 0 t hw⟩ t w rfl
      exact congrArg Subtype.val (Φ.symm_apply_eq.2 (Subtype.ext (hx.trans h1.symm)))
  refine ⟨⟨⟨F, G, fun x => ?_, fun x => ?_⟩, hF, hG⟩, hFΦ, hFU⟩
  · obtain hx | ⟨t, rfl⟩ := mem_complement_or_exists C x
    · rw [hFΦ ⟨x, hx⟩]
      exact (hGΦ _).trans (congrArg Subtype.val (Φ.symm_apply_apply _))
    · rw [← U.core, hFU, hGU]
  · obtain hx | ⟨t, rfl⟩ := mem_complement_or_exists C' x
    · rw [hGΦ ⟨x, hx⟩]
      exact (hFΦ _).trans (congrArg Subtype.val (Φ.apply_symm_apply _))
    · rw [← U'.core, hGU, hFU]

open FloerLinks.Greene (IsSurgeryCore)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- **The meridians of the new solid torus shrink to its core.**  In a surgery with coefficient `n`,
the points of the old tube at a small distance from its core, on the curve that is a meridian of the
new solid torus, tend to one point of the new core. -/
theorem tendsto_meridian [T2Space N] {K : Link (𝓡 3) N 1} {T : Tube K} {n r s : ℤ}
    (hrs : s * n - r = 1) {g : N → M} {h : ℝ × ℂ → M} (hh : Continuous h)
    (hg : ∀ (y : K.complement) (t u θ : ℝ), (y : N) = T 0 (θ + (s : ℝ) * t,
        Complex.exp ((u : ℂ) + (((n : ℝ) * θ + (r : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      g y = h (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) (φ t : ℝ) :
    Tendsto (fun ε : ℝ => g (T 0 (φ, ε * Complex.exp (((n * φ - t : ℝ) : ℂ) * Complex.I))))
      (𝓝[>] 0) (𝓝 (h (t, 0))) := by
  have h1 : Tendsto (fun ε : ℝ => h (t, ε * Complex.exp (((φ - s * t : ℝ) : ℂ) * Complex.I)))
      (𝓝[>] 0) (𝓝 (h (t, 0))) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  refine h1.congr' (eventually_mem_nhdsWithin.mono fun ε hε => ?_)
  have hε : 0 < ε := hε
  have h2 (x : ℝ) : (ε : ℂ) * Complex.exp ((x : ℂ) * Complex.I) =
      Complex.exp ((Real.log ε : ℂ) + (x : ℂ) * Complex.I) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hε]
  have hrs' : (s : ℝ) * n - r = 1 := mod_cast hrs
  simp only [h2]
  refine (hg ⟨_, T.mem_complement 0 φ (Complex.exp_ne_zero _)⟩ t _ _ ?_).symm
  rw [sub_add_cancel, show (n : ℝ) * (φ - s * t) + r * t = n * φ - t by
    linear_combination -t * hrs']

/-- **The surgery map of a dual knot.**  Every knot that is the core of a surgery is what some
surgery map leaves out, and the meridians of the new solid torus shrink to it. -/
theorem exists_isSurgeryMap_of_isSurgeryCore
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Tube K} {n : ℤ}
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [ConnectedSpace M] {oM : Manifold.Orientation (𝓡 3) M}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![n] ![1] oM)
    {C : Link (𝓡 3) M 1} (hC : IsSurgeryCore T n oM C) :
    ∃ g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M,
      Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T ![n] ![1] oM g ∧
      (g '' (K.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))ᶜ = range (C 0) ∧
      ∀ φ t : ℝ, Tendsto
        (fun ε : ℝ => g (T 0 (φ, ε * Complex.exp (((n * φ - t : ℝ) : ℂ) * Complex.I))))
        (𝓝[>] 0) (𝓝 (C 0 t)) := by
  have : T2Space M := hM.1
  obtain ⟨g, hg⟩ := (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap ..).1 hM
  obtain ⟨-, -, h, r₀, s₀, he, -, -, hhs, hho, hcov, hdet, hglue, -, -⟩ := id hg
  obtain ⟨C₀, U₀, hU₀⟩ := Manifold3.SurgeryData.exists_tube he.isEmbedding hhs
    (fun i x => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hdet hglue
  have hr := Manifold3.SurgeryData.range_eq_complement he.isInducing
    (fun i => (hhs i).continuous) hcov hglue fun i t => by rw [← U₀.core, hU₀]
  obtain ⟨U, r, s, Φ, hU, hrs, hΦ⟩ : ∃ (U : Tube C) (r s : ℤ) (Φ : K.complement ≃ₜ C.complement),
    U.PreservesOrientation oM ∧ s * n - r = 1 ∧ ∀ (y : K.complement) (t u θ : ℝ),
      (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T 0 (θ + (s : ℝ) * t,
        Complex.exp ((u : ℂ) + (((n : ℝ) * θ + (r : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      (Φ y : M) = U 0 (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) := hC
  let Φ₀ := Manifold3.SurgeryData.complementHomeomorph he.isEmbedding hr
  set k : ℤ := s₀ 0 - s with hk
  -- the homeomorphism that carries the core of the surgery map to the given one
  obtain ⟨H, -, hH⟩ := exists_homeomorph_of_tube U₀ (U.twist fun _ => k) (Φ₀.symm.trans Φ)
    fun x t w hx => by
      have hw : w ≠ 0 := by
        rintro rfl
        rw [U₀.core] at hx
        exact (Link.mem_complement _ _).1 x.2 0 t hx.symm
      obtain ⟨u, θ, rfl⟩ : ∃ u θ : ℝ, w = Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I) :=
        ⟨(Complex.log w).re, (Complex.log w).im, by rw [Complex.re_add_im, Complex.exp_log hw]⟩
      have hn : (s₀ 0 : ℝ) * n - r₀ 0 = 1 := by exact_mod_cast by simpa using hdet 0
      have hn' : (s : ℝ) * n - r = 1 := by exact_mod_cast hrs
      let y : K.complement := ⟨T 0 (θ + (s₀ 0 : ℝ) * t,
        Complex.exp ((u : ℂ) + (((n : ℝ) * θ + (r₀ 0 : ℝ) * t : ℝ) : ℂ) * Complex.I)),
        T.mem_complement 0 _ (Complex.exp_ne_zero _)⟩
      have hy : Φ₀ y = x := Subtype.ext (by
        rw [hx, hU₀]
        exact hglue 0 y t u θ (by simp [y]))
      rw [← hy, Homeomorph.trans_apply, Homeomorph.symm_apply_apply, U.twist_apply_exp]
      refine hΦ y t u _ ?_
      show T 0 _ = T 0 _
      have e₁ : θ + (s₀ 0 : ℝ) * t = θ + (k : ℝ) * t + s * t := by
        rw [hk]; push_cast; ring
      have e₂ : (n : ℝ) * θ + (r₀ 0 : ℝ) * t = n * (θ + (k : ℝ) * t) + r * t := by
        rw [hk]; push_cast; linear_combination t * hn' - t * hn
      rw [e₁, e₂]
  have hHt : ∀ t, H (C₀ 0 t) = C 0 t := fun t => by rw [← U₀.core, hH, Tube.core]
  have hreg : C₀.carrier ⊆ {x | IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ H x} := fun x hx => by
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    rw [Subsingleton.elim i 0, ← U₀.core]
    exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (U₀.isLocalDiffeomorphAt_self 0 _)
      ((U.twist fun _ => k).isLocalDiffeomorphAt_self 0 _) (.of_forall hH)
  have hopen : IsOpen {x | IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ H x} :=
    isOpen_iff_mem_nhds.2 fun x ⟨Ψ, hx, hΨ⟩ =>
      mem_of_superset (Ψ.open_source.mem_nhds hx) fun y hy => ⟨Ψ, hy, hΨ⟩
  obtain ⟨P, hP, hCP, hPr⟩ := exists_compact_between C₀.isCompact_carrier hopen hreg
  obtain ⟨D, hD, -⟩ :=
    Manifold3.SmoothUniqueness.exists_diffeomorph_eqOn_homotopic H hP.isClosed hPr
  have hDt : ∀ t, D (C₀ 0 t) = C 0 t := fun t =>
    (hD (interior_subset (hCP (mem_iUnion.2 ⟨0, t, rfl⟩)))).trans (hHt t)
  -- the orientation is that of the tubes
  have h0 : oM.PreservesAt oM H (U₀ 0 (0, 0)) := by
    have hU₀o := hho 0
    rw [← show U₀ 0 = h 0 from funext (hU₀ 0)] at hU₀o
    refine (hU₀o (0, 0)).of_comp_right ?_ ((hreg (mem_iUnion.2 ⟨0, 0, ?_⟩)).mdifferentiableAt
      (by simp)) ((U₀.isLocalDiffeomorphAt_self 0 _).mdifferentiableAt (by simp))
    · rw [show H ∘ U₀ 0 = (U.twist fun _ => k) 0 from funext hH]
      exact Tube.twist_preserves _ (hU 0) _
    · exact (U₀.core 0 0).symm
  have hDo : oM.Preserves oM D := fun y =>
    (h0.congr_of_eventuallyEq (eventually_of_mem (mem_interior_iff_mem_nhds.1
      (hCP (mem_iUnion.2 ⟨0, 0, (U₀.core 0 0).symm⟩))) fun z hz =>
        (hD hz).symm)).of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      isPreconnected_univ (fun z _ => D.isLocalDiffeomorph z) (mem_univ _) (mem_univ y)
  refine ⟨_, hg.comp_diffeomorph D hDo, ?_, fun φ t => ?_⟩
  swap
  · have h1 := tendsto_meridian (by simpa using hdet 0) (hhs 0).continuous
      (fun y t u θ hy => hglue 0 y t u θ (by simpa using hy)) φ t
    rw [← hDt, ← U₀.core, hU₀]
    exact (D.continuous.tendsto _).comp h1
  ext x
  constructor
  · intro hx
    obtain hc | ⟨t, ht⟩ := mem_complement_or_exists C₀ (D.symm x)
    · obtain ⟨y, hy⟩ := hr.symm.subset hc
      exact absurd ⟨y, y.2, (congrArg D hy).trans (D.apply_symm_apply x)⟩ hx
    · exact ⟨t, by rw [← hDt, ht, D.apply_symm_apply]⟩
  · rintro ⟨t, rfl⟩ ⟨y, hy, hx⟩
    exact (Link.mem_complement _ _).1 (hr.subset ⟨⟨y, hy⟩, rfl⟩) 0 t
      (D.injective ((hDt t).trans hx.symm))

end FurtherProofs.TorsionIdentity

end
