/-
The circle round the hole of the ring, as a band above.
-/
import Canon.Lemmas.FurtherTheory.GraphLike.Closed
import Canon.Lemmas.FurtherTheory.GraphLike.Squeeze
import Canon.Lemmas.FurtherTheory.GraphPoints.Basic
import Canon.Lemmas.Skein.StripGraphExamples
import Canon.WRT.LollipopTree

/-!
# The circle round a hole as a band above

A flat band over the loop coloured one, at the height `3/4`, gives the action of the circle
round the hole of that loop; for the loop of the annulus there is such a band over the core
circle, and the relative graph-like elements of all colours exist.

## Main results

* `FurtherTheory.exists_isLoopAction`.
* `FurtherTheory.exists_isRelGraphLikeElement_ring`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace FurtherTheory

open Skein WRT

section General

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  [IsManifold (𝓡 2) ∞ F] {nV nE g k : ℕ} {G : StripGraph F nV nE} {loop : Fin g → Fin nE}

/-- A flat band over the loop coloured one at the height `3/4` gives an action of the circle
round its hole. -/
theorem exists_isLoopAction (o : Manifold.Orientation (𝓡 2) F) (A : ℂˣ) {ξ : Fin k → ℝ → F × ℝ}
    (hξ : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, (ξ j t).2 = 0 ∧ ξ j t ∈ (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ∩
      regionBoundary ((𝓡 2).prod 𝓘(ℝ, ℝ)) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1))
    {i : Fin g} {D : ∀ e, TemperleyLiebB.Diagram ((Pi.single (loop i) 1 : Fin nE → ℕ) e)
      ((Pi.single (loop i) 1 : Fin nE → ℕ) e)} {C : Set F} {Z : Set (F × ℝ)}
    (hC : G.IsTangleState (Pi.single (loop i) 1) D C) (hZ : Z ⊆ univ ×ˢ {3 / 4})
    (hZC : IsRelFramingOf ((𝓡 2).prod 𝓘(ℝ, ℝ)) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1)
      (Fin.elim0 : Fin 0 → ℝ → F × ℝ) Z (C ×ˢ {3 / 4})) :
    ∃ T, IsLoopAction G loop o A ξ i T := by
  obtain ⟨n, m, c, a, hc, hZc, -⟩ := hZC.2
  have hZc' : Z = bandSet c := hZc.trans (union_arcSet_eq hc)
  obtain ⟨T, hT⟩ := exists_linearMap_squeezeBeside o hξ hc.1
    (fun x ⟨j, s, r, hr, he⟩ => he ▸ hc.2.1 j s r hr)
    (fun x hx => by
      rw [show x.2 = 3 / 4 from (hZ (hZc' ▸ hx)).2]
      norm_num) ℂ A
  exact ⟨T, D, C, Z, hC, hZ, hZC, fun L hL => hZc' ▸ hT L hL⟩

end General

section Ring

open RingGraph StripGraphExamples

/-- The flat band round the ring at the height `3/4`. -/
def ringBand (_ : Fin 1) (q : ℝ × ℝ) : region × ℝ := (half true (2 * q.1, q.2 / 2), 3 / 4)

/-- The band is a band family inside the thickened ring. -/
theorem isRelLinkParam_ringBand :
    IsRelLinkParam ((𝓡 2).prod 𝓘(ℝ, ℝ)) (ring.pointSurface ×ˢ Icc (-1 : ℝ) 1)
      (Fin.elim0 : Fin 0 → ℝ → region × ℝ) ringBand (Fin.elim0 : Fin 0 → ℝ × ℝ → region × ℝ) := by
  have hsurf : ring.pointSurface =
      {x : region | ‖(x : EuclideanSpace ℝ (Fin 2))‖ ∈ Icc (3 / 2 : ℝ) (5 / 2)} := by
    rw [GraphPoints.pointSurface_eq_support (fun v => by
      rw [Subsingleton.elim v 0, StripGraphExamples.card_halfEdges_ring]; omega), support_ring]
  have hl : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((2 * q.1, q.2 / 2) : ℝ × ℝ) :=
    (contDiff_const.mul contDiff_fst).prodMk (contDiff_snd.div_const 2)
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (ringBand 0) :=
    ((contMDiff_half true).comp hl.contMDiff).prodMk contMDiff_const
  refine ⟨⟨fun _ => hsm, fun _ s t => ?_, fun _ s t _ => ?_, fun i j s t s' t' _ _ he => ?_,
    fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩, fun _ s t ht => ?_, fun j => j.elim0,
    fun j => j.elim0, fun j => j.elim0, fun _ j => j.elim0,
    fun j => j.elim0, fun j => j.elim0, fun i => i.elim0⟩
  · refine Prod.ext (Subtype.ext ?_) rfl
    show halfPlane true (2 * (s + 1), t / 2) = halfPlane true (2 * s, t / 2)
    simp only [halfPlane]
    rw [show Real.pi * (2 * (s + 1)) = Real.pi * (2 * s) + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.cos_add_two_pi]
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hband : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (ringBand 0) (s, t) :=
      (hsm (s, t)).mdifferentiableAt (by simp)
    have hπ : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 2) 1
        fun x : region × ℝ => (x.1 : EuclideanSpace ℝ (Fin 2)) :=
      contMDiff_subtype_val.comp contMDiff_fst
    have hcomp := mfderiv_comp (s, t) ((hπ (ringBand 0 (s, t))).mdifferentiableAt one_ne_zero) hband
    have hl' : HasFDerivAt (fun q : ℝ × ℝ => ((2 * q.1, q.2 / 2) : ℝ × ℝ))
        (((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((2⁻¹ : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, t) := by
      simp only [div_eq_inv_mul]
      exact (hasFDerivAt_fst.const_mul 2).prodMk (hasFDerivAt_snd.const_mul 2⁻¹)
    have hf : fderiv ℝ (fun q : ℝ × ℝ => halfPlane true (2 * q.1, q.2 / 2)) (s, t) = _ :=
      (((contMDiff_halfPlane true).contDiff.differentiable (by simp) _).hasFDerivAt.comp (s, t)
        hl').fderiv
    have h0 : fderiv ℝ (fun q : ℝ × ℝ => halfPlane true (2 * q.1, q.2 / 2)) (s, t) v = 0 := by
      rw [← mfderiv_eq_fderiv, show (fun q : ℝ × ℝ => halfPlane true (2 * q.1, q.2 / 2)) =
        (fun x : region × ℝ => (x.1 : EuclideanSpace ℝ (Fin 2))) ∘ ringBand 0 from rfl, hcomp]
      exact (congrArg (⇑(mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 2)
        (fun x : region × ℝ => (x.1 : EuclideanSpace ℝ (Fin 2))) (ringBand 0 (s, t)))) hv).trans
        (ContinuousLinearMap.map_zero _)
    rw [hf] at h0
    have h1 := (injective_iff_map_eq_zero _).1 (fderiv_halfPlane_injective true _) _ h0
    have h2 := Prod.mk.inj h1
    have e₁ : (2 : ℝ) * (v : ℝ × ℝ).1 = 0 := h2.1
    have e₂ : (2⁻¹ : ℝ) * (v : ℝ × ℝ).2 = 0 := h2.2
    exact Prod.ext ((mul_eq_zero.1 e₁).resolve_left two_ne_zero)
      ((mul_eq_zero.1 e₂).resolve_left (by norm_num))
  · have hv : halfPlane true (2 * s, t / 2) = halfPlane true (2 * s', t' / 2) :=
      congrArg (fun x : region × ℝ => (x.1 : EuclideanSpace ℝ (Fin 2))) he
    have hr : radius (t / 2) = radius (t' / 2) := by
      rw [← norm_halfPlane true (2 * s, t / 2), hv, norm_halfPlane]
    have ht : t = t' := by linarith [radius_strictMono.injective hr]
    subst ht
    refine ⟨Subsingleton.elim i j, rfl, ?_⟩
    have hne : radius (t / 2) ≠ 0 := (zero_lt_one.trans (radius_mem_Ioo _).1).ne'
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) hv
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) hv
    simp [halfPlane_apply_zero, halfPlane_apply_one, sign, hne] at h0 h1
    have hc : Real.cos (Real.pi * (2 * s') - Real.pi * (2 * s)) = 1 := by
      rw [Real.cos_sub, h0, h1]
      linarith [Real.sin_sq_add_cos_sq (Real.pi * (2 * s'))]
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 hc
    exact ⟨n, mul_left_cancel₀ (mul_pos two_pos Real.pi_pos).ne' (by linarith)⟩
  · rw [interior_prod_eq, interior_Icc]
    refine ⟨?_, by constructor <;> norm_num [ringBand]⟩
    refine interior_maximal (s := ring.pointSurface)
      (t := {x : region | ‖(x : EuclideanSpace ℝ (Fin 2))‖ ∈ Ioo (3 / 2 : ℝ) (5 / 2)}) ?_
      (isOpen_Ioo.preimage (continuous_norm.comp continuous_subtype_val)) ?_
    · rw [hsurf]
      exact fun x hx => Ioo_subset_Icc_self hx
    · show ‖halfPlane true (2 * s, t / 2)‖ ∈ Ioo (3 / 2 : ℝ) (5 / 2)
      rw [norm_halfPlane]
      obtain ⟨h₁, h₂⟩ := abs_le.1 ht
      have e₁ : radius 1 = 5 / 2 := by rw [radius, Real.arctan_one]; field_simp; ring
      have e₀ : radius (-1) = 3 / 2 := by
        rw [radius, Real.arctan_neg, Real.arctan_one]; field_simp; ring
      exact ⟨e₀ ▸ radius_strictMono (by linarith), e₁ ▸ radius_strictMono (by linarith)⟩

/-- The circle round the hole of the ring acts from above. -/
theorem exists_isLoopAction_ring (o : Manifold.Orientation (𝓡 2) region) (A : ℂˣ)
    (ξ : Fin 0 → ℝ → region × ℝ) (i : Fin 1) :
    ∃ T, IsLoopAction ring (id : Fin 1 → Fin 1) o A ξ i T := by
  have hone : (Pi.single (id i) 1 : Fin 1 → ℕ) = fun _ => 1 :=
    funext fun j => by simp [Subsingleton.elim j i]
  have hv : ∀ v, (ring.halfEdges v).card ≠ 1 := fun v => by
    rw [Subsingleton.elim v 0, StripGraphExamples.card_halfEdges_ring]; omega
  obtain ⟨D, hD⟩ : ∃ D, ring.IsTangleState (Pi.single (id i) 1) D core := by
    rw [hone]
    exact ⟨_, (GraphPoints.isTangleState_iff_isState hv _ _ _).2
      StripGraphExamples.isState_ring_core⟩
  refine exists_isLoopAction o A (fun j => j.elim0) hD
    (Z := bandSet ringBand) (fun x ⟨_, _, _, _, he⟩ => he ▸ ⟨mem_univ _, rfl⟩) ?_
  have harc : bandSet ringBand =
      bandSet ringBand ∪ arcSet (Fin.elim0 : Fin 0 → ℝ × ℝ → region × ℝ) :=
    (union_arcSet_eq isRelLinkParam_ringBand).symm
  refine ⟨⟨_, _, _, _, isRelBandSystem_fin_zero_iff.2 isRelLinkParam_ringBand, harc⟩,
    _, _, _, _, isRelLinkParam_ringBand, harc, ?_⟩
  ext ⟨x, y⟩
  constructor
  · rintro ⟨hx, hy⟩
    obtain ⟨s, rfl⟩ := range_core.symm.subset hx
    exact Or.inl ⟨0, s, Prod.ext (by simp [ringBand]) hy.symm⟩
  · rintro (⟨_, s, he⟩ | ⟨j, -⟩)
    · cases he
      exact ⟨range_core.subset ⟨s, by simp⟩, rfl⟩
    · exact j.elim0

/-- The relative graph-like elements of the ring exist, for every colour of the loop. -/
theorem exists_isRelGraphLikeElement_ring (hlol : IsLollipopTree ring (id : Fin 1 → Fin 1))
    (o : Manifold.Orientation (𝓡 2) region) (A : ℂˣ) (ξ : Fin 0 → ℝ → region × ℝ) (a : ℕ) :
    ∃ x, IsRelGraphLikeElement ring (id : Fin 1 → Fin 1) o A (fun _ => a) ξ x := by
  have hhalf : halfStickColouring ring (id : Fin 1 → Fin 1) (fun _ => a) = 0 := by
    funext e
    unfold halfStickColouring stickColour
    rw [dif_pos ⟨e, rfl⟩, Pi.zero_apply, Nat.div_eq_zero_iff]
    refine Or.inr ?_
    rw [Finset.sum_eq_zero fun h hh => absurd (Subsingleton.elim h.1 _) (Finset.mem_filter.1 hh).2]
    omega
  choose T hT using exists_isLoopAction_ring o A ξ
  exact ⟨_, hlol, T, _, hT, (show halfStickColouring ring
    (id : Fin 1 → Fin 1) (fun _ => a) = fun _ => 0 from hhalf) ▸
    (GraphPoints.isColouredRelSkein_zero_iff (G := ring) (ξ := ξ) o A _).2 rfl, rfl⟩

end Ring

end FurtherTheory

end
