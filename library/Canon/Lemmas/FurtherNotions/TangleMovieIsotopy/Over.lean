/-
Isotopies of link cobordisms that rest outside a region of the plane.
-/
import Canon.Lemmas.Knot.Cobordism.TrackOrientation
import Canon.FurtherNotions.TangleMovieIsotopy

/-!
# Isotopies over a region

The isotopies of link cobordisms that rest outside a region of the plane can be run backwards, and
cobordisms that rest everywhere are isotopic over every region.

## Main results

* `FurtherNotions.IsotopicOver.symm`: isotopies over a region can be run backwards.
* `FurtherNotions.isotopicOver_of_still`: cobordisms in which nothing moves.
-/

open Knot Set
open scoped Manifold ContDiff

namespace FurtherNotions

variable {n₀ n₁ : ℕ} {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {D : Set (EuclideanSpace ℝ (Fin 2))} {S S' : LinkCobordism L₀ L₁}

/-- An isotopy over a region is an isotopy relative to the boundary. -/
theorem IsotopicOver.isotopicB (h : IsotopicOver D S S') : S.IsotopicB S' := by
  obtain ⟨-, ψ, h₁, h₂, h₃, h₄⟩ := h
  refine ⟨ψ, h₁, h₂, fun u p hp => h₃ u p fun h => ?_, h₄⟩
  exact hp.elim (fun h' => (h.2.1.trans_le h').false) fun h' => (h.2.2.trans_le h').false

/-- Both cobordisms of an isotopy over a region rest outside it. -/
theorem IsotopicOver.mem_iff (h : IsotopicOver D S S') {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∉ vertCylinder D) (t : ℝ) : (x, t) ∈ S'.carrier ↔ x ∈ L₀.carrier := by
  obtain ⟨hS, ψ, -, -, h₃, h₄, -⟩ := h
  have h := h₃ 1 (x, t) fun h => hx h.1
  rw [← hS x hx t, ← h₄]
  constructor
  · rintro ⟨p, hp, hpx⟩
    rwa [← (ψ 1).injective (hpx.trans h.symm)]
  · exact fun hp => ⟨_, hp, h⟩

/-- Isotopies over a region can be run backwards. -/
theorem IsotopicOver.symm (h : IsotopicOver D S S') : IsotopicOver D S' S := by
  refine ⟨fun x hx t => h.mem_iff hx t, ?_⟩
  obtain ⟨-, ψ, hsm, h0, hfix, himg, hch⟩ := h
  have hone : ∀ p, ((ψ 1).symm.trans (ψ (1 - 1))) p = (ψ 1).symm p := fun p => by
    show ψ (1 - 1) ((ψ 1).symm p) = _
    rw [sub_self, h0]
  refine ⟨fun u => (ψ 1).symm.trans (ψ (1 - u)), ?_, fun p => ?_, fun u p hp => ?_, ?_,
    fun V φ hφ => ?_⟩
  · exact hsm.comp ((contDiff_const.sub contDiff_fst).prodMk
      ((ψ 1).symm.contMDiff.contDiff.comp contDiff_snd))
  · show ψ (1 - 0) ((ψ 1).symm p) = p
    rw [sub_zero, Diffeomorph.apply_symm_apply]
  · show ψ (1 - u) ((ψ 1).symm p) = p
    have h1 := congrArg (ψ 1).symm (hfix 1 p hp)
    rw [Diffeomorph.symm_apply_apply] at h1
    rw [← h1, hfix _ p hp]
  · rw [Set.image_congr fun p _ => hone p, ← himg, Set.image_image]
    simp
  · have : (⇑((ψ 1).symm.trans (ψ (1 - 1))) ∘ φ) = (ψ 1).symm ∘ φ := funext fun q => hone (φ q)
    rw [this]
    exact LinkCobordism.isPositiveChart_symm_comp (ψ 1) himg hch hφ

/-- Two cobordisms from a link to itself in which nothing moves are isotopic over every region: they have
the same points and the same orientation. -/
theorem isotopicOver_of_still {S S' : LinkCobordism L₀ L₀}
    (hS : ∀ t x, (x, t) ∈ S.carrier ↔ x ∈ L₀.carrier)
    (hS' : ∀ t x, (x, t) ∈ S'.carrier ↔ x ∈ L₀.carrier) : IsotopicOver D S S' := by
  have hcar : S.carrier = S'.carrier := Set.ext fun p => (hS p.2 p.1).trans (hS' p.2 p.1).symm
  refine ⟨fun x _ t => hS t x, fun _ => Diffeomorph.refl _ _ _, contDiff_snd, fun _ => rfl,
    fun _ _ _ => rfl, (image_id _).trans hcar, fun V φ hφ =>
      ⟨hφ.1, hφ.2.1, hφ.2.2.1, hcar ▸ hφ.2.2.2.1, fun v hv => ?_⟩⟩
  obtain ⟨i, s, hs⟩ := mem_iUnion.1 ((hS _ _).1 (hφ.mapsTo hv))
  have hL : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => L₀ i p.2 := fun i =>
    (L₀.contDiff i).comp contDiff_snd
  have hg : ContDiff ℝ ∞ fun q : ℝ × ℝ => (L₀ i q.1, q.2) :=
    ((L₀.contDiff i).comp contDiff_fst).prodMk contDiff_snd
  have hgv : (L₀ i s, (φ v).2) = φ v := Prod.ext hs rfl
  obtain ⟨m, hm⟩ := hφ.exists_wedge_eq_mul (q := (s, (φ v).2)) (hg.differentiable (by simp) _)
    (.of_forall fun q => (hS _ _).2 (mem_iUnion.2 ⟨i, q.1, rfl⟩)) hv hgv
  have h1 := LinkCobordism.wedge_coframe_traceMap_pos S (Φ := fun _ => L₀) hL hS (fun _ _ => rfl) i (s, (φ v).2)
  have h2 := LinkCobordism.wedge_coframe_traceMap_pos S' (Φ := fun _ => L₀) hL hS' (fun _ _ => rfl) i (s, (φ v).2)
  rw [hm, hgv] at h1 h2
  exact (mul_pos_iff_of_pos_left ((mul_pos_iff_of_pos_right (hφ.2.2.2.2 v hv)).1 h1)).1 h2

end FurtherNotions
