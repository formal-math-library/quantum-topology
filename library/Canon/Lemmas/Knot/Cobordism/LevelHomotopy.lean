/-
Cobordisms whose levels are two homotopic families of links.
-/
import Canon.Lemmas.Knot.Cobordism.PathTrack
import Canon.Lemmas.Knot.Cobordism.TrackOrientation

/-!
# Cobordisms swept out by homotopic families

If the levels of two cobordisms between the same links are the links of two members of a smooth
homotopy of families that does not move near the ends, the cobordisms are isotopic.  The families
need not begin or end at the parametrizations of the links at the ends.

## Main results

* `Knot.LinkCobordism.isotopicB_of_homotopic_levels`.
-/

open scoped Manifold ContDiff Topology
open Filter Set

noncomputable section

namespace Knot.LinkCobordism

variable {n n₀ n₁ : ℕ}
  {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- Cobordisms whose levels are families that are homotopic relative to neighbourhoods of the
ends, and begin at the first link in some numbering, are isotopic. -/
theorem isotopicB_of_homotopic_levels (S S' : LinkCobordism K K')
    {H : ℝ → ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hH : ∀ i, ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => H q.1.1 q.1.2 i q.2)
    {ε : ℝ} (hε : 0 < ε) (hend : ∀ r r' t, t < ε ∨ 1 - ε < t → H r t = H r' t) (a b : ℝ)
    (hS : ∀ t x, (x, t) ∈ S.carrier ↔ x ∈ (H a t).carrier)
    (hS' : ∀ t x, (x, t) ∈ S'.carrier ↔ x ∈ (H b t).carrier)
    (h0 : ∀ t < 0, ∀ i, ∃ j, ∀ s, H a t i s = K j s) : S.IsotopicB S' := by
  obtain ⟨ψ, hψ, hψ0, -, hψfix, hψ1⟩ := exists_diffeomorph_family_timePreserving
    (F := fun r t i s => H r t i s) hH (fun r t i => (H r t).periodic i)
    (fun r t i s => (H r t).deriv_ne_zero i s) (fun r t _ _ _ _ h => (H r t).injective h) hε
    (fun r r' t ht => by rw [hend r r' t ht]) a b
  have him : ψ 1 '' S.carrier = S'.carrier := by
    ext ⟨x, t⟩
    constructor
    · rintro ⟨⟨y, u⟩, hy, hyx⟩
      obtain ⟨i, s, rfl⟩ := mem_iUnion.1 ((hS u y).1 hy)
      rw [hψ1 u i s, Prod.mk.injEq] at hyx
      obtain ⟨rfl, rfl⟩ := hyx
      exact (hS' _ _).2 (mem_iUnion.2 ⟨i, s, rfl⟩)
    · intro hx
      obtain ⟨i, s, rfl⟩ := mem_iUnion.1 ((hS' t x).1 hx)
      exact ⟨_, (hS _ _).2 (mem_iUnion.2 ⟨i, s, rfl⟩), hψ1 t i s⟩
  have hsm : ∀ r i, ContDiff ℝ ∞ fun p : ℝ × ℝ => H r p.1 i p.2 := fun r i =>
    (hH i).comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
  have h0' : ∀ t < 0, ∀ i, ∃ j, ∀ s, H b t i s = K j s := fun t ht i => by
    rw [hend b a t (.inl (ht.trans hε))]
    exact h0 t ht i
  refine ⟨ψ, hψ, hψ0, hψfix, him, fun V φ hφ => ?_⟩
  have hψc : ContDiff ℝ ∞ (ψ 1) := (ψ 1).contMDiff.contDiff
  have key := hφ.comp_homeomorph (ψ 1).toHomeomorph hψc (c' := S'.coframe) fun q hq => by
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 ((hS (φ q).2 (φ q).1).1 (hφ.mapsTo hq))
    set ξ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ := fun w => (H a w.2 i w.1, w.2)
    set T : EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) × ℝ :=
      fderiv ℝ (ψ 1) (φ q)
    have hqr : ξ (s, (φ q).2) = φ q := Prod.ext hs rfl
    have hξc : ∀ r, ContDiff ℝ ∞ fun w : ℝ × ℝ => (H r w.2 i w.1, w.2) := fun r =>
      ((hsm r i).comp (contDiff_snd.prodMk contDiff_fst)).prodMk contDiff_snd
    have hξd : DifferentiableAt ℝ ξ (s, (φ q).2) := (hξc a).differentiable (by simp) _
    obtain ⟨m, hm⟩ := hφ.exists_wedge_eq_mul hξd
      (Eventually.of_forall fun w => (hS w.2 _).2 (mem_iUnion.2 ⟨i, w.1, rfl⟩)) hq hqr
    have hpa := wedge_coframe_traceMap_pos_of_relabelled S (hsm a) hS h0 i (s, (φ q).2)
    have hpb := wedge_coframe_traceMap_pos_of_relabelled S' (hsm b) hS' h0' i (s, (φ q).2)
    change 0 < wedge (S.coframe (ξ (s, (φ q).2))) _ _ at hpa
    rw [hm, hqr] at hpa
    have hmpos : 0 < m := (mul_pos_iff_of_pos_right (hφ.2.2.2.2 q hq)).1 hpa
    have hD : T.comp (fderiv ℝ ξ (s, (φ q).2)) =
        fderiv ℝ (fun w : ℝ × ℝ => (H b w.2 i w.1, w.2)) (s, (φ q).2) := by
      rw [show (fun w : ℝ × ℝ => (H b w.2 i w.1, w.2)) = fun w => ψ 1 (ξ w) from
          funext fun w => (hψ1 w.2 i w.1).symm,
        fderiv_fun_comp _ ((hψc.differentiable (by simp)) _) hξd, hqr]
    have hpt : ψ 1 (φ q) = (H b (φ q).2 i s, (φ q).2) := by
      rw [← hqr]
      exact hψ1 _ i s
    rw [← hD] at hpb
    show 0 < wedge (S'.coframe (ψ 1 (φ q))) (T (fderiv ℝ φ q (1, 0))) (T (fderiv ℝ φ q (0, 1)))
    rw [hpt]
    set ab := S'.coframe (H b (φ q).2 i s, (φ q).2)
    have e := hm (ab.1.comp T, ab.2.comp T)
    refine (mul_pos_iff_of_pos_left hmpos).1 (lt_of_lt_of_eq hpb ?_)
    simpa [wedge] using e
  have hset : (ψ 1).toHomeomorph '' S.carrier = S'.carrier := him
  rw [hset] at key
  exact key

end Knot.LinkCobordism

end
