import Canon.Bridge.Proofs.Knot.Cobordism
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.CollarRest

/-!
# Isotopy of link cobordisms

`Knot.LinkCobordism` is the official notion of a cobordism between two links of `ℝ³`, and
`Knot.LinkCobordism.IsotopicB` its isotopy relative to the boundary. The proofs work with surfaces
in the slab `ℝ³ × [0, 1]`, with their isotopy `Canon.LinkCobordism.IsIsotopicRelBoundary`. The two
notions of isotopy agree: two official cobordisms are isotopic exactly when their surfaces in the
slab are.

## Main results

* `Published2.Links.CobordismIsotopy.isIsotopicRelBoundary_toSlab_iff`: the two notions of isotopy
  agree.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Filter Topology Knot

namespace Published2.Links.CobordismIsotopy

open Canon (SpaceTime)

variable {n₀ n₁ : ℕ} {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {S S' : LinkCobordism L₀ L₁}

/-- An official link cobordism, cut to the slab, is a product near both ends. -/
theorem isCollared_toSlab (S : LinkCobordism L₀ L₁) : S.toSlab.IsCollared := by
  obtain ⟨ε, hε, h⟩ := S.bottom'
  obtain ⟨ε', hε', h'⟩ := S.top'
  refine ⟨min (min ε ε' / 2) 1, by positivity, fun x t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · rw [Link.image_toPeriodOne]
    have h1 : t < ε := by
      have := min_le_left (min ε ε' / 2) 1
      linarith [ht.2, min_le_left ε ε', lt_min hε hε']
    refine ⟨fun hx => ((h t h1).1 x).1 hx.1, fun hx => ⟨((h t h1).1 x).2 hx, ht.1, ?_⟩⟩
    exact ht.2.trans (min_le_right _ _)
  · rw [Link.image_toPeriodOne]
    have h1 : 1 - ε' < t := by
      have := min_le_left (min ε ε' / 2) 1
      linarith [ht.1, min_le_right ε ε', lt_min hε hε']
    refine ⟨fun hx => ((h' t h1).1 x).1 hx.1, fun hx => ⟨((h' t h1).1 x).2 hx, ?_, ht.2⟩⟩
    linarith [ht.1, min_le_right (min ε ε' / 2) 1]

/-- Outside the slab two official cobordisms between the same links have the same points and the
same orienting forms. -/
theorem mem_carrier_iff_of_outside {p : SpaceTime} (hp : p.2 ≤ 0 ∨ 1 ≤ p.2) :
    (p ∈ S.carrier ↔ p ∈ S'.carrier) ∧ (p ∈ S.carrier → S.coframe p = S'.coframe p) := by
  obtain ⟨n, L, h, h'⟩ : ∃ (n : ℕ)
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n),
      ((∀ x, (x, p.2) ∈ S.carrier ↔ x ∈ L.carrier) ∧
        ∀ i s, S.coframe (L i s, p.2) = collarCoframe (deriv (L i) s)) ∧
      ((∀ x, (x, p.2) ∈ S'.carrier ↔ x ∈ L.carrier) ∧
        ∀ i s, S'.coframe (L i s, p.2) = collarCoframe (deriv (L i) s)) := by
    rcases hp with hp | hp
    · obtain ⟨ε, hε, h⟩ := S.bottom'
      obtain ⟨ε', hε', h'⟩ := S'.bottom'
      exact ⟨n₀, L₀, h _ (hp.trans_lt hε), h' _ (hp.trans_lt hε')⟩
    · obtain ⟨ε, hε, h⟩ := S.top'
      obtain ⟨ε', hε', h'⟩ := S'.top'
      exact ⟨n₁, L₁, h _ (by linarith), h' _ (by linarith)⟩
  refine ⟨(h.1 p.1).trans (h'.1 p.1).symm, fun hpS => ?_⟩
  obtain ⟨i, s, hs⟩ := mem_iUnion.1 ((h.1 p.1).1 hpS)
  have e : p = (L i s, p.2) := Prod.ext hs.symm rfl
  rw [e, h.2, h'.2]

/-- An isotopy of the surfaces in the slab that rests near both ends is an official isotopy. -/
theorem isotopicB_of_isIsotopicRelCollars (h : S.toSlab.IsIsotopicRelCollars S'.toSlab) :
    S.IsotopicB S' := by
  obtain ⟨F, hF, hG, h0, ⟨ε, hε, hfix⟩, himg, hpos⟩ := h
  have hF1 : ∀ u, ContDiff ℝ ∞ (F u) := fun u => hF.comp (contDiff_const.prodMk contDiff_id)
  have hG1 : ∀ u, ContDiff ℝ ∞ (F u).symm := fun u => hG.comp (contDiff_const.prodMk contDiff_id)
  have hout : ∀ u (p : SpaceTime), p.2 ≤ 0 ∨ 1 ≤ p.2 → F u p = p := fun u p hp =>
    hfix u p fun hm => by rcases hp with hp | hp <;> linarith [hm.1, hm.2]
  have hcar : F 1 '' S.carrier = S'.carrier := by
    ext p
    by_cases hp : p.2 ≤ 0 ∨ 1 ≤ p.2
    · rw [← (mem_carrier_iff_of_outside (S := S) hp).1]
      conv_lhs => rw [← hout 1 p hp]
      exact (F 1).injective.mem_set_image
    · push Not at hp
      have hI : 0 ≤ p.2 ∧ p.2 ≤ 1 := ⟨hp.1.le, hp.2.le⟩
      have hS' : p ∈ S'.carrier ↔ p ∈ F 1 '' S.surface := by
        rw [show F 1 '' S.surface = S'.surface from himg]
        exact ⟨fun h => ⟨h, hI⟩, fun h => h.1⟩
      rw [hS']
      refine ⟨?_, fun ⟨q, hq, hqp⟩ => ⟨q, hq.1, hqp⟩⟩
      rintro ⟨q, hq, rfl⟩
      refine ⟨q, ⟨hq, ?_⟩, rfl⟩
      by_contra hc
      have hq2 : q.2 ≤ 0 ∨ 1 ≤ q.2 := by
        rw [mem_ofPred_eq, not_and_or, not_le, not_le] at hc
        exact hc.imp le_of_lt le_of_lt
      rw [hout 1 q hq2] at hp
      rcases hq2 with h | h <;> linarith [hp.1, hp.2]
  let Ψ : SpaceTime ≃ₜ SpaceTime :=
    ⟨F 1, (hF1 1).continuous, (hG1 1).continuous⟩
  refine ⟨fun u => ⟨F u, (hF1 u).contMDiff, (hG1 u).contMDiff⟩, hF, fun p =>
    congrArg (fun e : SpaceTime ≃ SpaceTime => e p) h0, hout, hcar, fun V φ hφ => ?_⟩
  rw [← hcar]
  refine hφ.comp_homeomorph Ψ (hF1 1) fun q hq => ?_
  change 0 < wedge (S'.coframe (F 1 (φ q))) (fderiv ℝ (F 1) (φ q) _) (fderiv ℝ (F 1) (φ q) _)
  by_cases hp : (φ q).2 ≤ 0 ∨ 1 ≤ (φ q).2
  · have hev : ∀ᶠ p in 𝓝 (φ q), F 1 p = p := by
      have ho : IsOpen {p : SpaceTime | p.2 ∉ Icc ε (1 - ε)} :=
        (isClosed_Icc.preimage continuous_snd).isOpen_compl
      filter_upwards [ho.mem_nhds (show φ q ∈ _ from fun hm => by
        rcases hp with hp | hp <;> linarith [hm.1, hm.2])] with p hp' using hfix 1 p hp'
    have hd : fderiv ℝ (F 1) (φ q) = ContinuousLinearMap.id ℝ SpaceTime := by
      rw [Filter.EventuallyEq.fderiv_eq (f₁ := F 1) (f := id) hev]
      exact fderiv_id
    rw [hd, hout 1 _ hp, ← (mem_carrier_iff_of_outside hp).2 (hφ.mapsTo hq)]
    exact hφ.wedge_pos hq
  · push Not at hp
    have hmem : φ q ∈ S.surface := ⟨hφ.mapsTo hq, hp.1.le, hp.2.le⟩
    exact (hpos _ _ _ ((S.isPositiveFrame_toSlab_iff hφ hq hmem).2
      ⟨(0, 1), (1, 0), rfl, rfl, by norm_num⟩)).2.2.2

/-- **Isotopy of link cobordisms.** Two official link cobordisms are isotopic relative to the
boundary exactly when their surfaces in the slab are so in the sense of the proofs. -/
theorem isIsotopicRelBoundary_toSlab_iff :
    S.toSlab.IsIsotopicRelBoundary S'.toSlab ↔ S.IsotopicB S' :=
  ⟨fun h => isotopicB_of_isIsotopicRelCollars
    (h.isIsotopicRelCollars (isCollared_toSlab S) (isCollared_toSlab S')),
    LinkCobordism.isIsotopicRelBoundary_toSlab⟩

end Published2.Links.CobordismIsotopy
