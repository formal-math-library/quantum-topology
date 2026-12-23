/-
Link cobordisms between links with other parameters.
-/
import Canon.Lemmas.FurtherTheory.MovieGeneric.Steps
import Canon.Lemmas.Knot.Cobordism.Isotopy
import Canon.Lemmas.Knot.Cobordism.Reverse
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedFamilies.Reparam

/-!
# Cobordisms between links with other parameters

The surface of a link cobordism is also one between links that run like its ends.

## Main definitions

* `FurtherTheorems.TangleCobordism.withEnds`: the same surface between links that run like its ends.
* `FurtherTheorems.TangleCobordism.stillCobordism`: the product surface between two such links.

## Main results

* `FurtherTheorems.TangleCobordism.isotopicB_stack_stillCobordism`
-/

open Set Knot
open scoped Manifold ContDiff

namespace FurtherTheorems.TangleCobordism

section Coframes

variable {A : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
  {c c' : EuclideanSpace ℝ (Fin 3) × ℝ →
    ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)}

/-- On the set `A` the exterior products of the two pairs of forms are positive multiples of each
other. -/
def SameSide (A : Set (EuclideanSpace ℝ (Fin 3) × ℝ))
    (c c' : EuclideanSpace ℝ (Fin 3) × ℝ →
      ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)) : Prop :=
  ∀ p ∈ A, ∃ r : ℝ, 0 < r ∧ ∀ u w, wedge (c' p) u w = r * wedge (c p) u w

/-- The positive parametrized pieces depend on the side only. -/
theorem SameSide.isPositiveChart (h : SameSide A c c') {V : Set (ℝ × ℝ)}
    {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} (hφ : IsPositiveChart A c V φ) :
    IsPositiveChart A c' V φ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hφ
  refine ⟨h1, h2, h3, h4, fun q hq => ?_⟩
  obtain ⟨U, -, hU⟩ := h4 V subset_rfl h1
  obtain ⟨r, hr, hw⟩ := h (φ q) (hU.subset (mem_image_of_mem φ hq)).1
  rw [hw]
  exact mul_pos hr (h5 q hq)

/-- The pair of forms of a collar over a curve that is run faster. -/
theorem wedge_collarCoframe_smul (r : ℝ) (v : EuclideanSpace ℝ (Fin 3))
    (u w : EuclideanSpace ℝ (Fin 3) × ℝ) :
    wedge (collarCoframe (r • v)) u w = r * wedge (collarCoframe v) u w := by
  simp [wedge, collarCoframe]
  ring

end Coframes

variable {m n m' n' : ℕ}
  {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {L₀' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m'}
  {L₁' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n'}
  {e₀ : Fin m' ≃ Fin m} {φ₀ : Fin m' → ℝ → ℝ} {e₁ : Fin n' ≃ Fin n} {φ₁ : Fin n' → ℝ → ℝ}

/-- Links that run alike have velocities in one direction. -/
theorem RunsLike.exists_velocityAt (h : RunsLike L₀' L₀ e₀ φ₀) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ L₀.carrier) : ∃ r : ℝ, 0 < r ∧ L₀'.velocityAt x = r • L₀.velocityAt x := by
  rw [← h.carrier_eq] at hx
  obtain ⟨i, s, rfl⟩ := Link.mem_carrier.1 hx
  refine ⟨_, (h.isCircleReparam i).2.2 s, ?_⟩
  rw [L₀'.velocityAt_apply, h.deriv_eq, h.apply_eq, L₀.velocityAt_apply]

/-- The pair of forms of a link cobordism, changed near the ends so that it suits the links `L₀'`
and `L₁'`. -/
noncomputable def endsCoframe (S : LinkCobordism L₀ L₁)
    (L₀' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m')
    (L₁' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n')
    (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) :=
  if p.2 < min S.bottom'.choose (1 / 2) then collarCoframe (L₀'.velocityAt p.1)
  else if 1 - min S.top'.choose (1 / 2) < p.2 then collarCoframe (L₁'.velocityAt p.1)
  else S.coframe p

/-- The new pair of forms orients the surface as the old one. -/
theorem sameSide_endsCoframe (S : LinkCobordism L₀ L₁) (h₀ : RunsLike L₀' L₀ e₀ φ₀)
    (h₁ : RunsLike L₁' L₁ e₁ φ₁) : SameSide S.carrier S.coframe (endsCoframe S L₀' L₁') := by
  rintro ⟨x, t⟩ hp
  rw [endsCoframe]
  obtain ⟨-, h2⟩ := S.bottom'.choose_spec
  obtain ⟨-, h3⟩ := S.top'.choose_spec
  split_ifs with h4 h5
  · obtain ⟨h6, h7⟩ := h2 t (h4.trans_le (min_le_left _ _))
    obtain ⟨r, hr, hv⟩ := h₀.exists_velocityAt ((h6 x).1 hp)
    obtain ⟨i, s, rfl⟩ := Link.mem_carrier.1 ((h6 x).1 hp)
    refine ⟨r, hr, fun u w => ?_⟩
    rw [hv, wedge_collarCoframe_smul, h7, L₀.velocityAt_apply]
  · obtain ⟨h6, h7⟩ := h3 t (lt_of_le_of_lt (sub_le_sub_left (min_le_left _ _) _) h5)
    obtain ⟨r, hr, hv⟩ := h₁.exists_velocityAt ((h6 x).1 hp)
    obtain ⟨i, s, rfl⟩ := Link.mem_carrier.1 ((h6 x).1 hp)
    refine ⟨r, hr, fun u w => ?_⟩
    rw [hv, wedge_collarCoframe_smul, h7, L₁.velocityAt_apply]
  · exact ⟨1, one_pos, fun u w => (one_mul _).symm⟩

/-- The same surface, between links that run like its ends. -/
noncomputable def withEnds (S : LinkCobordism L₀ L₁) (h₀ : RunsLike L₀' L₀ e₀ φ₀)
    (h₁ : RunsLike L₁' L₁ e₁ φ₁) : LinkCobordism L₀' L₁' where
  carrier := S.carrier
  coframe := endsCoframe S L₀' L₁'
  exists_chart' p hp := by
    obtain ⟨V, φ, hφ, hpφ⟩ := S.exists_chart' p hp
    exact ⟨V, φ, (sameSide_endsCoframe S h₀ h₁).isPositiveChart hφ, hpφ⟩
  isCompact' := S.isCompact'
  bottom' := by
    obtain ⟨h1, h2⟩ := S.bottom'.choose_spec
    refine ⟨min S.bottom'.choose (1 / 2), lt_min h1 (by norm_num), fun t ht => ⟨fun x => ?_,
      fun i s => ?_⟩⟩
    · rw [h₀.carrier_eq]
      exact (h2 t (ht.trans_le (min_le_left _ _))).1 x
    · rw [endsCoframe, if_pos ht, L₀'.velocityAt_apply]
  top' := by
    obtain ⟨h1, h2⟩ := S.top'.choose_spec
    refine ⟨min S.top'.choose (1 / 2), lt_min h1 (by norm_num), fun t ht => ⟨fun x => ?_,
      fun i s => ?_⟩⟩
    · rw [h₁.carrier_eq]
      exact (h2 t (lt_of_le_of_lt (sub_le_sub_left (min_le_left _ _) _) ht)).1 x
    · have h3 := min_le_right S.bottom'.choose (1 / 2 : ℝ)
      have h4 := min_le_right S.top'.choose (1 / 2 : ℝ)
      have ht' : 1 - min S.top'.choose (1 / 2) < t := ht
      rw [endsCoframe, if_neg (not_lt.2 (by show _ ≤ t; linarith)), if_pos ht,
        L₁'.velocityAt_apply]

/-- The product surface of a link, as a cobordism from a link that runs like it. -/
noncomputable def stillCobordism (h₀ : RunsLike L₀' L₀ e₀ φ₀) : LinkCobordism L₀' L₀ :=
  withEnds (LinkCobordism.cylinder L₀) h₀ (RunsLike.refl L₀)

theorem mem_stillCobordism (h₀ : RunsLike L₀' L₀ e₀ φ₀) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (x, t) ∈ (stillCobordism h₀).carrier ↔ x ∈ L₀.carrier := Iff.rfl

/-- Two cobordisms with one surface that orient it alike are isotopic. -/
theorem isotopicB_of_sameSide {S S' : LinkCobordism L₀ L₁} (hc : S.carrier = S'.carrier)
    (h : SameSide S.carrier S.coframe S'.coframe) : S.IsotopicB S' :=
  ⟨fun _ => Diffeomorph.refl _ _ _, contDiff_snd, fun _ => rfl, fun _ _ _ => rfl,
    (image_id _).trans hc, fun _ _ hφ => hc ▸ h.isPositiveChart hφ⟩

/-- Rescaled pairs of forms whose exterior products are positive multiples of each other. -/
theorem exists_wedge_rescaleCoframe
    {ab ab' : ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)}
    (h : ∃ r : ℝ, 0 < r ∧ ∀ u w, wedge ab' u w = r * wedge ab u w) (a : ℝ) :
    ∃ r : ℝ, 0 < r ∧
      ∀ u w, wedge (rescaleCoframe a ab') u w = r * wedge (rescaleCoframe a ab) u w := by
  obtain ⟨r, hr, h⟩ := h
  refine ⟨r, hr, fun u w => ?_⟩
  rw [wedge_rescaleCoframe, wedge_rescaleCoframe, h]
  ring

/-- A cobordism is isotopic to the same surface up to a link that runs like its end, followed by the
product surface. -/
theorem isotopicB_stack_stillCobordism (S : LinkCobordism L₀ L₁) (h₁ : RunsLike L₁' L₁ e₁ φ₁) :
    S.IsotopicB ((withEnds S (RunsLike.refl L₀) h₁).stack (stillCobordism h₁)) := by
  refine FurtherTheory.MovieGeneric.isotopicB_trans S.isotopic_stack_cylinder
    (isotopicB_of_sameSide rfl ?_)
  rintro ⟨x, t⟩ hp
  rcases le_or_gt t (1 / 2) with ht | ht
  · have h : (x, 2 * t) ∈ S.carrier := by
      rcases hp with h | h
      · exact h.2
      · obtain rfl : t = 1 / 2 := le_antisymm ht h.1
        have h2 := h.2
        simp only at h2
        norm_num at h2 ⊢
        exact (mem_carrier_one_iff_mem_carrier_zero S (LinkCobordism.cylinder L₁) x).2 h2
    obtain ⟨r, hr, h2⟩ := exists_wedge_rescaleCoframe
      (sameSide_endsCoframe S (RunsLike.refl L₀) h₁ (x, 2 * t) h) 2
    refine ⟨r, hr, fun u w => ?_⟩
    simp only [LinkCobordism.stack, if_pos ht]
    exact h2 u w
  · have h : (x, 2 * t - 1) ∈ (LinkCobordism.cylinder L₁).carrier := by
      rcases hp with h | h
      · exact absurd h.1 (not_le.2 ht)
      · exact h.2
    obtain ⟨r, hr, h2⟩ := exists_wedge_rescaleCoframe
      (sameSide_endsCoframe (LinkCobordism.cylinder L₁) h₁ (RunsLike.refl L₁) (x, 2 * t - 1) h) 2
    refine ⟨r, hr, fun u w => ?_⟩
    simp only [LinkCobordism.stack, if_neg (not_le.2 ht)]
    exact h2 u w

end FurtherTheorems.TangleCobordism
