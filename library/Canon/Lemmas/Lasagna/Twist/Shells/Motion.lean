/-
Isotopies of link cobordisms as motions of the shell.
-/
import Canon.Lasagna.KhovanovRozanskyTheory
import Canon.Lemmas.Knot.Beside.Support
import Canon.Lemmas.Lasagna.UnitBall.RadialImmersion
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.SupportedFamilyConj

/-!
# Isotopic cobordisms in the shell

An isotopy of link cobordisms can be stopped far from the surface, and is then carried by
`Lasagna.radialPoint` to a motion of `ℝ⁴` supported near the shell `1/2 ≤ ‖v‖ ≤ 1`.  Its end is a
diffeomorphism that fixes the points outside the open shell and takes the one surface in the
shell to the other.

## Main results

* `Lasagna.exists_diffeomorph_of_slabFamily`, `Lasagna.exists_diffeomorph_of_isotopicB`: the
  diffeomorphism.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Space times time. -/
private abbrev E31 : Type := EuclideanSpace ℝ (Fin 3) × ℝ

/-- The radius of a point of the shell. -/
theorem norm_radialPoint {q : EuclideanSpace ℝ (Fin 3) × ℝ} (hq : -1 ≤ q.2) :
    ‖radialPoint q‖ = (1 + q.2) / 2 :=
  RadialProduct.norm_radial hq

/-- `radialPoint` is smooth. -/
theorem contDiff_radialPoint : ContDiff ℝ ∞ radialPoint :=
  RadialProduct.contDiff_radial

/-- `radialPoint` is injective above the time `-1`. -/
theorem injOn_radialPoint : InjOn radialPoint {q : EuclideanSpace ℝ (Fin 3) × ℝ | -1 < q.2} :=
  RadialProduct.injOn_radial

/-- `radialPoint` is an immersion above the time `-1`. -/
theorem injective_fderiv_radialPoint {q : EuclideanSpace ℝ (Fin 3) × ℝ} (hq : -1 < q.2) :
    Injective (fderiv ℝ radialPoint q) :=
  RadialProduct.injective_fderiv_radial hq

/-- A diffeomorphism that fixes the points outside the open slab and carries one carrier to
another carries the surface to the surface. -/
theorem _root_.Knot.LinkCobordism.image_surface_of_fixed {m m' n n' : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'} (S : Knot.LinkCobordism L L')
    {M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {M' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n'} {S' : Knot.LinkCobordism M M'}
    (ψ : E31 ≃ₘ⟮𝓘(ℝ, E31), 𝓘(ℝ, E31)⟯ E31)
    (hfix : ∀ p, p.2 ≤ 0 ∨ 1 ≤ p.2 → ψ p = p) (himg : ψ '' S.carrier = S'.carrier) :
    ψ '' S.surface = S'.surface := by
  have hs : ∀ p, ¬ (0 < p.2 ∧ p.2 < 1) → ψ p = p := fun p hp =>
    hfix p ((not_and_or.1 hp).imp not_lt.1 not_lt.1)
  have hmem : ∀ p : E31, (0 ≤ p.2 ∧ p.2 ≤ 1) ↔ (0 ≤ (ψ p).2 ∧ (ψ p).2 ≤ 1) := fun p => by
    by_cases hp : 0 < p.2 ∧ p.2 < 1
    · refine iff_of_true ⟨hp.1.le, hp.2.le⟩ ?_
      by_contra hn
      have e := ψ.injective (hs (ψ p) fun h => hn ⟨h.1.le, h.2.le⟩)
      exact hn (e.symm ▸ ⟨hp.1.le, hp.2.le⟩)
    · rw [hs p hp]
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨p, ⟨hp, hl⟩, rfl⟩
    exact ⟨himg.subset (mem_image_of_mem _ hp), (hmem p).1 hl⟩
  · obtain ⟨p, hp, rfl⟩ := himg.symm.subset hy.1
    exact ⟨p, ⟨hp, (hmem p).2 hy.2⟩, rfl⟩

/-- **Motions of the slab in the shell.**  If a family of diffeomorphisms of space times time
that rests outside the open slab carries one cobordism to the other, an orientation-preserving
diffeomorphism of `ℝ⁴`, the identity outside the open shell, carries the surface of the one to that
of the other. -/
theorem exists_diffeomorph_of_slabFamily {m m' n n' : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'}
    {M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {M' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n'} {S : Knot.LinkCobordism L L'}
    {S' : Knot.LinkCobordism M M'}
    (ψ : ℝ → E31 ≃ₘ⟮𝓘(ℝ, E31), 𝓘(ℝ, E31)⟯ E31)
    (hψ : ContDiff ℝ ∞ fun p : ℝ × E31 => ψ p.1 p.2) (h0 : ∀ p, ψ 0 p = p)
    (hfix : ∀ u p, p.2 ≤ 0 ∨ 1 ≤ p.2 → ψ u p = p) (himg : ψ 1 '' S.carrier = S'.carrier) :
    ∃ f : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4,
      (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) f ∧
      (∀ x : E4, ‖x‖ ≤ 1 / 2 ∨ 1 ≤ ‖x‖ → f x = x) ∧
      f '' closedBall 0 1 = closedBall 0 1 ∧
      f '' (radialPoint '' S.surface) = radialPoint '' S'.surface := by
  obtain ⟨A, hA, hSA⟩ := S.exists_isCompact_levels
  obtain ⟨ψ', hψ', h0', hfix', ⟨B, hB, hout⟩, heq⟩ :=
    Knot.exists_family_eq_on_prod ψ hψ h0 hfix hA
  -- the motion on a copy of `ℝ⁴`
  let e : E4 ≃L[ℝ] E31 := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let G : Set E4 := e ⁻¹' {q | -1 < q.2}
  let Θ : ℝ → E4 → E4 := fun u x => e.symm (ψ' u (e x))
  have hinv : ContDiff ℝ ∞ fun p : ℝ × E31 => (ψ' p.1).symm p.2 :=
    Knot.contDiff_symm_family ψ' hψ'
  have hsup : Manifold.IsSupportedFamily G Θ := by
    refine ⟨e.symm.contDiff.comp (hψ'.comp (contDiff_fst.prodMk (e.contDiff.comp contDiff_snd))),
      fun x => by simp [Θ, h0'], ⟨fun u x => e.symm ((ψ' u).symm (e x)),
        e.symm.contDiff.comp (hinv.comp (contDiff_fst.prodMk (e.contDiff.comp contDiff_snd))),
        fun u x => by simp [Θ]⟩, e.symm '' (B ×ˢ Icc (0 : ℝ) 1),
      (hB.prod isCompact_Icc).image e.symm.continuous, ?_, fun u x hx => ?_⟩
    · rintro _ ⟨⟨y, t⟩, hy, rfl⟩
      have := hy.2.1
      show -1 < (e (e.symm (y, t))).2
      rw [e.apply_symm_apply]
      linarith
    · show e.symm (ψ' u (e x)) = x
      have hm : e x ∉ B ×ˢ Icc (0 : ℝ) 1 := fun hm => hx ⟨e x, hm, e.symm_apply_apply x⟩
      rw [mem_prod, not_and_or] at hm
      rcases hm with hm | hm
      · rw [hout u _ hm, e.symm_apply_apply]
      · rw [hfix' u _ ?_, e.symm_apply_apply]
        rcases lt_or_ge (e x).2 0 with ht | ht
        · exact .inl ht.le
        · exact .inr (le_of_lt (not_le.1 fun ht' => hm ⟨ht, ht'⟩))
  -- carried into the shell
  obtain ⟨Ξ, hΞ, hΞeq⟩ := hsup.exists_conj (φ := fun x => radialPoint (e x))
    ((isOpen_lt continuous_const continuous_snd).preimage e.continuous)
    (contDiff_radialPoint.comp e.contDiff).contDiffOn
    (fun x hx y hy h => e.injective (injOn_radialPoint hx hy h)) fun x hx => by
      have hd : fderiv ℝ (fun x => radialPoint (e x)) x =
          (fderiv ℝ radialPoint (e x)).comp (e : E4 →L[ℝ] E31) := by
        rw [show (fun x => radialPoint (e x)) = radialPoint ∘ e from rfl,
          fderiv_comp x (contDiff_radialPoint.differentiable (by simp) _) e.differentiableAt,
          e.fderiv]
      rw [hd]
      have hi : Injective ((fderiv ℝ radialPoint (e x)).comp (e : E4 →L[ℝ] E31)) :=
        (injective_fderiv_radialPoint hx).comp e.injective
      exact ⟨hi, (LinearMap.injective_iff_surjective
        (f := ((fderiv ℝ radialPoint (e x)).comp (e : E4 →L[ℝ] E31)).toLinearMap)).1 hi⟩
  have happ : ∀ q : E31, -1 < q.2 → Ξ 1 (radialPoint q) = radialPoint (ψ' 1 q) := fun q hq => by
    simpa [Θ] using hΞeq 1 (e.symm q) (by show -1 < (e (e.symm q)).2; simpa using hq)
  -- it is still outside the open shell
  have hstill : ∀ x : E4, ‖x‖ ≤ 1 / 2 ∨ 1 ≤ ‖x‖ → Ξ 1 x = x := fun x hx => by
    by_cases hm : x ∈ (fun x => radialPoint (e x)) '' G
    · obtain ⟨y, hy, rfl⟩ := hm
      have hy' : -1 < (e y).2 := hy
      rw [norm_radialPoint hy'.le] at hx
      rw [happ _ hy', hfix' 1 _ (hx.imp (fun h => by linarith) fun h => by linarith)]
    · exact hΞ.eq_of_notMem 1 hm
  obtain ⟨Ξ', hΞ', hinv'⟩ := hΞ.exists_inverse
  refine ⟨⟨⟨Ξ 1, Ξ' 1, fun x => (hinv' 1 x).1, fun x => (hinv' 1 x).2⟩,
      (hΞ.contDiff 1).contMDiff, (hΞ'.contDiff 1).contMDiff⟩,
    fun p => Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (hΞ.det_fderiv_pos 1 p),
    hstill, ?_, ?_⟩
  · ext y
    have hb : ∀ x : E4, x ∉ closedBall (0 : E4) 1 → Ξ 1 x = x := fun x hx =>
      hstill x (.inr (le_of_lt (not_le.1 fun hle => hx (mem_closedBall_zero_iff.2 hle))))
    constructor
    · rintro ⟨x, hx, rfl⟩
      change Ξ 1 x ∈ closedBall (0 : E4) 1
      by_contra hy
      have he : Ξ 1 x = x := (hΞ.bijective 1).1 (hb _ hy)
      exact hy (he.symm ▸ hx)
    · intro hy
      obtain ⟨x, rfl⟩ := (hΞ.bijective 1).2 y
      refine ⟨x, ?_, rfl⟩
      by_contra hx
      rw [hb x hx] at hy
      exact hx hy
  · -- the surfaces correspond
    have hψS := S.image_surface_of_fixed (ψ 1) (hfix 1) himg
    rw [← hψS, image_image, image_image]
    refine image_congr fun q hq => ?_
    have hq0 : (0 : ℝ) ≤ q.2 := hq.2.1
    change Ξ 1 (radialPoint q) = _
    rw [happ q (by linarith), heq q (hSA q hq.1)]

/-- **Isotopic cobordisms in the shell.**  An orientation-preserving diffeomorphism of `ℝ⁴`, the
identity outside the open shell, carries the surface of the one to that of the other. -/
theorem exists_diffeomorph_of_isotopicB {m m' : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'} {S S' : Knot.LinkCobordism L L'}
    (h : S.IsotopicB S') :
    ∃ f : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4,
      (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) f ∧
      (∀ x : E4, ‖x‖ ≤ 1 / 2 ∨ 1 ≤ ‖x‖ → f x = x) ∧
      f '' closedBall 0 1 = closedBall 0 1 ∧
      f '' (radialPoint '' S.surface) = radialPoint '' S'.surface := by
  obtain ⟨ψ, hψ, h0, hfix, himg, -⟩ := h
  exact exists_diffeomorph_of_slabFamily ψ hψ h0 hfix himg

end Lasagna

end
