/-
Regular triangulations exist, and projective maps carry them to regular triangulations.
-/
import Canon.Lemmas.Links3.Geometry.Refinement
import Mathlib.Algebra.Module.Submodule.Union

/-!
# Regular triangulations: existence and projective maps

For almost all heights of finitely many points, the lower facets are simplices.  A projective map
that is defined on the convex hull of the points carries a regular triangulation to a regular
triangulation: the heights are multiplied by the denominator.

## Main definitions

* `Published3.RegularFlip.IsProjective P p p' s`: the points correspond by a projective map.

## Main results

* `Published3.RegularFlip.exists_isRegularTriangulation`: existence.
* `Published3.RegularFlip.IsProjective.isRegularTriangulation`: projective maps.
-/

open Set Function

namespace Published3.RegularFlip

variable {E E' ι : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']

/-- The points of a set are affinely independent if every function on the set extends to an affine
function. -/
theorem affineIndependent_of_exists_affineMap_eq {F : Set E}
    (h : ∀ k : E → ℝ, ∃ g : E →ᵃ[ℝ] ℝ, ∀ x ∈ F, g x = k x) :
    AffineIndependent ℝ ((↑) : F → E) := by
  classical
  refine affineIndependent_iff.2 fun s w hw hw' => ?_
  obtain ⟨g, hg⟩ := h fun x => if hx : x ∈ F then w ⟨x, hx⟩ else 0
  have hsum : ∑ e ∈ s, w e * w e = 0 := by
    have h1 : ∀ e ∈ s, w e * w e = g.linear (w e • (e : E)) + w e * g 0 := fun e _ => by
      have := hg e e.2
      rw [dif_pos e.2, show g e = g.linear e + g 0 from congrFun g.decomp e] at this
      rw [map_smul, smul_eq_mul, ← mul_add, this]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← map_sum, hw', map_zero,
      ← Finset.sum_mul, hw, zero_mul, add_zero]
  exact fun e he => mul_self_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun e _ => mul_self_nonneg (w e)).1 hsum e he)

/-- **Finitely many points have a regular triangulation**: the one for heights without a relation
with the coefficients of an affine dependence. -/
theorem exists_isRegularTriangulation {A : Set E} (hA : A.Finite) :
    ∃ R, Geometry.IsRegularTriangulation A R := by
  classical
  lift A to Finset E using hA
  set D : Set (Set E) := {F | F ⊆ A ∧ ¬AffineIndependent ℝ ((↑) : F → E)}
  have : Finite D := (A.finite_toSet.finite_subsets.subset fun F hF => hF.1).to_subtype
  have hdep : ∀ F : D, ∃ w : E → ℝ, IsDependence A F w ∧ w ≠ 0 := fun F => by
    have := mt (affineIndependent_iff_dependence F.2.1).2 F.2.2
    push Not at this
    exact this
  choose w hw hw0 using hdep
  obtain ⟨h, hh⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun F => ∑ p ∈ A, w F p • (LinearMap.proj p : (E → ℝ) →ₗ[ℝ] ℝ)) fun F => by
      obtain ⟨p, hp⟩ := Function.ne_iff.1 (hw0 F)
      have hpA : p ∈ A := F.2.1 (not_not.1 fun h => hp ((hw F).1 p h))
      exact ⟨Pi.single p 1, by simpa [Pi.single_apply, hpA] using hp⟩
  refine ⟨_, A.finite_toSet, h, fun F ⟨f, _, hF, _⟩ => ?_, rfl⟩
  by_contra hi
  let G : D := ⟨F, hF ▸ fun p hp => hp.1, hi⟩
  have h1 : ∀ p ∈ A, w G p * h p = w G p * f p := fun p hp => by
    by_cases hpF : f p = h p
    · rw [hpF]
    · rw [(hw G).1 p fun h' => hpF (hF.subset h').2, zero_mul, zero_mul]
  refine hh G ?_
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    smul_eq_mul]
  rw [Finset.sum_congr rfl h1, sum_mul_apply, (hw G).2.1, (hw G).2.2, map_zero, zero_mul, add_zero]

variable {P : Set ι} {p : ι → E} {p' : ι → E'}

omit [AddCommGroup E] [Module ℝ E] in
/-- A function with given values at different points. -/
theorem exists_apply_eq (hp : InjOn p P) (c : ι → ℝ) : ∃ k : E → ℝ, ∀ i ∈ P, k (p i) = c i :=
  ⟨Function.extend (fun i : P => p i) (fun i => c i) 0, fun i hi =>
    hp.injective.extend_apply (fun i : P => c i) 0 ⟨i, hi⟩⟩

/-- The points `p i` and `p' i` with `i ∈ P` correspond by a projective map with the positive
denominators `(s i)⁻¹`: an affine function at the points `p' i` is an affine function at the points
`p i` times `s i`. -/
structure IsProjective (P : Set ι) (p : ι → E) (p' : ι → E') (s : ι → ℝ) : Prop where
  pos : ∀ i ∈ P, 0 < s i
  injOn : InjOn p P
  injOn' : InjOn p' P
  exists_affineMap : ∀ f : E →ᵃ[ℝ] ℝ, ∃ f' : E' →ᵃ[ℝ] ℝ, ∀ i ∈ P, f' (p' i) = s i * f (p i)
  exists_affineMap' : ∀ f' : E' →ᵃ[ℝ] ℝ, ∃ f : E →ᵃ[ℝ] ℝ, ∀ i ∈ P, f' (p' i) = s i * f (p i)

namespace IsProjective

variable {s : ι → ℝ} (H : IsProjective P p p' s)
include H

theorem symm : IsProjective P p' p fun i => (s i)⁻¹ where
  pos i hi := inv_pos.2 (H.pos i hi)
  injOn := H.injOn'
  injOn' := H.injOn
  exists_affineMap f' := (H.exists_affineMap' f').imp fun f hf i hi => by
    rw [hf i hi, inv_mul_cancel_left₀ (H.pos i hi).ne']
  exists_affineMap' f := (H.exists_affineMap f).imp fun f' hf i hi => by
    rw [hf i hi, inv_mul_cancel_left₀ (H.pos i hi).ne']

/-- Lower facets correspond. -/
theorem isLowerFacet {η : E → ℝ} {η' : E' → ℝ} (hη : ∀ i ∈ P, η' (p' i) = s i * η (p i))
    {G : Set ι} (hG : G ⊆ P) (h : Geometry.IsLowerFacet (p '' P) η (p '' G)) :
    Geometry.IsLowerFacet (p' '' P) η' (p' '' G) := by
  obtain ⟨f, hle, he, hs⟩ := h
  obtain ⟨f', hf'⟩ := H.exists_affineMap f
  refine ⟨f', ?_, ?_, ?_⟩
  · rintro _ ⟨i, hi, rfl⟩
    rw [hf' i hi, hη i hi]
    exact mul_le_mul_of_nonneg_left (hle _ ⟨i, hi, rfl⟩) (H.pos i hi).le
  · have key : ∀ i ∈ P, f' (p' i) = η' (p' i) ↔ i ∈ G := fun i hi => by
      rw [hf' i hi, hη i hi, mul_right_inj' (H.pos i hi).ne', ← H.injOn.mem_image_iff hG hi, he]
      exact ⟨fun h => ⟨⟨i, hi, rfl⟩, h⟩, fun h => h.2⟩
    ext q
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hG hi, rfl⟩, (key i (hG hi)).2 hi⟩
    · rintro ⟨⟨i, hi, rfl⟩, h⟩
      exact ⟨i, (key i hi).1 h, rfl⟩
  · by_contra hne
    rcases P.eq_empty_or_nonempty with rfl | hP
    · rw [subset_empty_iff.1 hG] at hne
      exact hne rfl
    obtain ⟨g', hg', _, ⟨i, hi, rfl⟩, hi'⟩ := Geometry.exists_affineMap_vanishing (hP.image p')
      (image_mono hG) hne
    obtain ⟨g, hg⟩ := H.exists_affineMap' g'
    refine hi' ?_
    rw [hg i hi, show g (p i) = 0 from ?_, mul_zero]
    refine AffineMap.eqOn_affineSpan (f := g) (g := AffineMap.const ℝ E 0) (s := p '' G) ?_
      (hs ▸ subset_affineSpan ℝ _ ⟨i, hi, rfl⟩)
    rintro _ ⟨j, hj, rfl⟩
    exact (mul_eq_zero.1 ((hg j (hG hj)).symm.trans (hg' _ ⟨j, hj, rfl⟩))).resolve_left
      (H.pos j (hG hj)).ne'

/-- **Projective maps carry regular triangulations to regular triangulations.** -/
theorem isRegularTriangulation {T : Set (Set ι)} (hT : ∀ G ∈ T, G ⊆ P)
    (hR : Geometry.IsRegularTriangulation (p '' P) (Set.image p '' T)) :
    Geometry.IsRegularTriangulation (p' '' P) (Set.image p' '' T) := by
  obtain ⟨hfin, η, hi, hη⟩ := hR
  obtain ⟨η', hη'⟩ := exists_apply_eq H.injOn' fun i => s i * η (p i)
  have hη'' : ∀ i ∈ P, η (p i) = (s i)⁻¹ * η' (p' i) := fun i hi => by
    rw [hη' i hi, inv_mul_cancel_left₀ (H.pos i hi).ne']
  have hback : ∀ F, Geometry.IsLowerFacet (p' '' P) η' F →
      ∃ G ∈ T, p' '' G = F := fun F hF => by
    have hFP : F ⊆ p' '' P := by
      obtain ⟨f, -, rfl, -⟩ := hF
      exact fun q hq => hq.1
    obtain ⟨G, hG, rfl⟩ := subset_image_iff.1 hFP
    obtain ⟨G', hG', e⟩ := hη.symm.subset (H.symm.isLowerFacet hη'' hG hF)
    exact ⟨G', hG', by rw [(H.injOn.image_eq_image_iff (hT G' hG') hG).1 e]⟩
  refine ⟨(hfin.of_finite_image H.injOn).image p', η', fun F hF => ?_,
    Set.ext fun F => ⟨?_, hback F⟩⟩
  · obtain ⟨G, hG, rfl⟩ := hback F hF
    refine affineIndependent_of_exists_affineMap_eq fun k => ?_
    obtain ⟨c, hc⟩ := exists_apply_eq H.injOn fun i => (s i)⁻¹ * k (p' i)
    obtain ⟨g, hg⟩ := exists_affineMap_eq (hi _ (hη.subset ⟨G, hG, rfl⟩)) c
    obtain ⟨g', hg'⟩ := H.exists_affineMap g
    refine ⟨g', ?_⟩
    rintro _ ⟨i, hi, rfl⟩
    have hiP := hT G hG hi
    rw [hg' i hiP, hg _ ⟨i, hi, rfl⟩, hc i hiP, mul_inv_cancel_left₀ (H.pos i hiP).ne']
  · rintro ⟨G, hG, rfl⟩
    exact H.isLowerFacet hη' (hT G hG) (hη.subset ⟨G, hG, rfl⟩)

end IsProjective

end Published3.RegularFlip
