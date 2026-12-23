/-
Cobordisms between tangles, embedded in the product of a disc, a line and an interval.
-/
import Canon.Lemmas.Diagram.PlaneIsotopyLink
import Canon.Lemmas.Knot.Cobordism.SweptIsotopy
import Canon.FurtherNotions.TangleMovieIsotopy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Cobordisms between tangles in a can

A cobordism between two tangles over a disc `D` of the plane is a surface in the can
`D × ℝ × [0, 1]`.  Its boundary consists of the two tangles, at the bottom and at the top, and of
the vertical lines over their common ends.  Its isotopies move the interior of the can and rest near
the boundary.  A link cobordism that rests outside a smaller disc has such a surface over `D`, and
the isotopies over `D` are those of the surfaces in the can.

## Main definitions

* `FurtherNotions.CrossesRim`: links whose strands cross the rim of a disc.
* `FurtherNotions.Can`: cobordisms between tangles in `D × ℝ × [0, 1]`.
* `FurtherNotions.Can.IsIsotopic`: their isotopies.
* `FurtherNotions.Can.IsPartOf`: what a link cobordism has over `D`, if it rests elsewhere.

## Main results

* `FurtherNotions.exists_isPartOf`: the part of a link cobordism that rests outside a smaller disc.
* `FurtherNotions.Can.IsIsotopic.isotopicOver`: isotopies in the can are isotopies over `D`.
* `FurtherNotions.Can.isIsotopic_of_rest`: isotopies over a smaller disc are isotopies in the can.
-/

open Knot Set Filter
open scoped Manifold ContDiff Topology

namespace FurtherNotions

variable {n₀ n₁ m₀ m₁ : ℕ} {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {N₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m₀}
  {N₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m₁}
  {D : Set (EuclideanSpace ℝ (Fin 2))}

/-- The interior of the can `D × ℝ × [0, 1]`. -/
def openCan (D : Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  vertCylinder (interior D) ×ˢ Ioo 0 1

/-- The strands of the link `L` **cross the rim** of the region `D` of the plane: where a strand
meets the rim, it comes from the inside and leaves the region. -/
def CrossesRim (D : Set (EuclideanSpace ℝ (Fin 2))) {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  ∀ i s, L i s ∈ vertCylinder (frontier D) → ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ r in 𝓝[>] 0,
    L i (s + σ * r) ∈ vertCylinder (interior D) ∧ L i (s - σ * r) ∉ vertCylinder D

/-- A **cobordism between two tangles in a can**: a compact oriented surface in `D × ℝ × [0, 1]`
whose boundary consists of a tangle at the time `0`, a tangle at the time `1` and the vertical lines
over their common ends on the rim of the disc `D`.  The tangles are what the links `L₀` and `L₁`
have over `D`; at the ends their strands cross the rim.  Near its boundary the surface is a product.

See more: bar-natan-tangles-cobordisms p.32
Convention: the line takes the place of the interval `(-ε, ε)`; the surface is a product near its boundary, and oriented as in `Knot.LinkCobordism`. -/
structure Can (D : Set (EuclideanSpace ℝ (Fin 2)))
    (L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀)
    (L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁) where
  /-- The surface. -/
  carrier : Set (EuclideanSpace ℝ (Fin 3) × ℝ)
  /-- Two fields of linear forms whose exterior product orients the surface. -/
  coframe : EuclideanSpace ℝ (Fin 3) × ℝ →
    ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)
  /-- The surface lies in the can. -/
  subset' : carrier ⊆ vertCylinder D ×ˢ Icc 0 1
  /-- The surface is compact. -/
  isCompact' : IsCompact carrier
  /-- Inside the can every point lies in a parametrized piece on which `coframe` is positive. -/
  exists_chart' : ∀ p ∈ carrier ∩ openCan D, ∃ V φ,
    IsPositiveChart (carrier ∩ openCan D) coframe V φ ∧ p ∈ φ '' V
  /-- Near the bottom the surface is the product of the first tangle with the times. -/
  bottom' : ∃ ε > 0, ∀ t ∈ Ico 0 ε, (∀ x ∈ vertCylinder D, (x, t) ∈ carrier ↔ x ∈ L₀.carrier) ∧
    ∀ i s, coframe (L₀ i s, t) = collarCoframe (deriv (L₀ i) s)
  /-- Near the top the surface is the product of the last tangle with the times. -/
  top' : ∃ ε > 0, ∀ t ∈ Ioc (1 - ε) 1, (∀ x ∈ vertCylinder D, (x, t) ∈ carrier ↔ x ∈ L₁.carrier) ∧
    ∀ i s, coframe (L₁ i s, t) = collarCoframe (deriv (L₁ i) s)
  /-- Near the rim the surface is the product of the first tangle with the times. -/
  side' : ∃ K ⊆ interior D, IsCompact K ∧ ∀ x ∈ vertCylinder (D \ K), ∀ t ∈ Icc 0 1,
    (x, t) ∈ carrier ↔ x ∈ L₀.carrier
  /-- The ends lie on the rim. -/
  ends' : CrossesRim D L₀

namespace Can

/-- Two cobordisms in a can are **isotopic**: a smooth family of diffeomorphisms of the can, which
begins with the identity and rests near the boundary of the can, carries the first surface with its
orientation to the second one.

See more: bar-natan-tangles-cobordisms p.32
Convention: the diffeomorphisms are prolonged by the identity outside the can. -/
def IsIsotopic (C C' : Can D L₀ L₁) : Prop :=
  ∃ ψ : ℝ → (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)⟯ (EuclideanSpace ℝ (Fin 3) × ℝ),
    ContDiff ℝ ∞ (fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => ψ p.1 p.2) ∧ (∀ p, ψ 0 p = p) ∧
      (∃ K ⊆ interior D, IsCompact K ∧ ∃ δ > 0,
        ∀ u, ∀ p ∉ vertCylinder K ×ˢ Icc δ (1 - δ), ψ u p = p) ∧
      ψ 1 '' C.carrier = C'.carrier ∧
      ∀ V φ, IsPositiveChart (C.carrier ∩ openCan D) C.coframe V φ →
        IsPositiveChart (C'.carrier ∩ openCan D) C'.coframe V (ψ 1 ∘ φ)

/-- The cobordism in the can is **what the link cobordism `S` has over `D`**, and elsewhere `S`
rests: it is the product of its first link with the times there.  The links of `S` are any links
that continue the two tangles. -/
def IsPartOf (C : Can D L₀ L₁) (S : LinkCobordism N₀ N₁) : Prop :=
  S.carrier ∩ vertCylinder D ×ˢ Icc 0 1 = C.carrier ∧ (∀ p ∈ C.carrier, S.coframe p = C.coframe p) ∧
    ∀ x ∉ vertCylinder D, ∀ t, (x, t) ∈ S.carrier ↔ x ∈ N₀.carrier

end Can

/-! ### The interior of a can -/

theorem isClosed_vertCylinder {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsClosed K) :
    IsClosed (vertCylinder K) :=
  hK.preimage Diagram.contDiff_vertProj.continuous

theorem isOpen_openCan : IsOpen (openCan D) :=
  (isOpen_interior.preimage Diagram.contDiff_vertProj.continuous).prod isOpen_Ioo

theorem openCan_subset : openCan D ⊆ vertCylinder D ×ˢ Icc 0 1 := fun _ hp =>
  ⟨interior_subset (s := D) hp.1, hp.2.1.le, hp.2.2.le⟩

theorem subset_openCan {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : K ⊆ interior D) {δ : ℝ}
    (hδ : 0 < δ) : vertCylinder K ×ˢ Icc δ (1 - δ) ⊆ openCan D := fun _ hp =>
  ⟨hK hp.1, hδ.trans_le hp.2.1, hp.2.2.trans_lt (by linarith)⟩

/-! ### Where a link cobordism rests -/

/-- Near a vertical line at which two link cobordisms rest they have the same orientation. -/
theorem wedge_coframe_pos_of_rest {S S' : LinkCobordism L₀ L₁} {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : IsOpen U) (hS : ∀ x ∈ U, ∀ t, (x, t) ∈ S.carrier ↔ x ∈ L₀.carrier)
    (hS' : ∀ x ∈ U, ∀ t, (x, t) ∈ S'.carrier ↔ x ∈ L₀.carrier) {V : Set (ℝ × ℝ)}
    {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} (hφ : IsPositiveChart S.carrier S.coframe V φ)
    {v : ℝ × ℝ} (hv : v ∈ V) (hx : (φ v).1 ∈ U) :
    0 < wedge (S'.coframe (φ v)) (fderiv ℝ φ v (1, 0)) (fderiv ℝ φ v (0, 1)) := by
  obtain ⟨i, s₀, hs⟩ := mem_iUnion.1 ((hS _ hx _).1 (hφ.mapsTo hv))
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 ((L₀.contDiff i).continuous.continuousAt
    |>.preimage_mem_nhds (hU.mem_nhds (hs ▸ hx : L₀ i s₀ ∈ U)))
  let γ : ℝ → ℝ := fun s => s₀ + ε / 2 * Real.arctan s
  have hγ : ∀ s, HasDerivAt γ (ε / 2 * (1 / (1 + s ^ 2))) s := fun s =>
    ((Real.hasDerivAt_arctan s).const_mul (ε / 2)).const_add s₀
  have hγU : ∀ s, L₀ i (γ s) ∈ U := fun s => hεU (by
    have h1 := Real.arctan_lt_pi_div_two s
    have h2 := Real.neg_pi_div_two_lt_arctan s
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos (half_pos hε)]
    have h3 : |Real.arctan s| < 2 := abs_lt.2 ⟨by linarith [Real.pi_le_four],
      by linarith [Real.pi_le_four]⟩
    nlinarith)
  let g : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ := fun q => (L₀ i (γ q.1), q.2)
  have hg : ContDiff ℝ ∞ g := ((L₀.contDiff i).comp (contDiff_const.add (contDiff_const.mul
    (Real.contDiff_arctan.comp contDiff_fst)))).prodMk contDiff_snd
  have hmem : ∀ q, g q ∈ S.carrier := fun q => (hS _ (hγU _) _).2 (mem_iUnion.2 ⟨i, _, rfl⟩)
  have hmem' : ∀ q, g q ∈ S'.carrier := fun q => (hS' _ (hγU _) _).2 (mem_iUnion.2 ⟨i, _, rfl⟩)
  have hi : ∀ q, Function.Injective (fderiv ℝ g q) := fun q => by
    have h1 : HasFDerivAt g ((((ContinuousLinearMap.toSpanSingleton ℝ (deriv (L₀ i) (γ q.1))).comp
        (ContinuousLinearMap.toSpanSingleton ℝ (ε / 2 * (1 / (1 + q.1 ^ 2))))).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
      ((((L₀.contDiff i).differentiable (by simp) _).hasDerivAt.hasFDerivAt.comp q.1
        (hγ q.1).hasFDerivAt).comp q hasFDerivAt_fst).prodMk hasFDerivAt_snd
    rw [h1.fderiv, injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hab
    have h2 : (a * (ε / 2 * (1 / (1 + q.1 ^ 2)))) • deriv (L₀ i) (γ q.1) = 0 :=
      congrArg Prod.fst hab
    have h3 : b = 0 := congrArg Prod.snd hab
    have h4 : ε / 2 * (1 / (1 + q.1 ^ 2)) ≠ 0 := by positivity
    have h5 := (smul_eq_zero.1 h2).resolve_right (L₀.deriv_ne_zero i _)
    exact Prod.ext ((mul_eq_zero.1 h5).resolve_right h4) h3
  have hgv : g (0, (φ v).2) = φ v := Prod.ext (by simp [g, γ, hs]) rfl
  have h1 := decide_eq_decide.1 ((S.isLocallyConstant_sign hg hmem hi)
    |>.apply_eq_of_preconnectedSpace (0, (φ v).2) (0, -1))
  have h2 := decide_eq_decide.1 ((S'.isLocallyConstant_sign hg hmem' hi)
    |>.apply_eq_of_preconnectedSpace (0, (φ v).2) (0, -1))
  rw [S.coframe_eq_of_outside S' (hmem (0, -1)) (.inl (by simp [g]))] at h2
  obtain ⟨m, hm⟩ := hφ.exists_wedge_eq_mul (hg.differentiable (by simp) _) (.of_forall hmem) hv hgv
  have h3 := h1.trans h2.symm
  have h4 := S'.wedge_coframe_ne_zero hg hmem' (hi (0, (φ v).2))
  rw [hm, hgv] at h4
  rw [hm, hm, hgv, mul_pos_iff_of_pos_right (hφ.wedge_pos hv)] at h3
  rcases (left_ne_zero_of_mul h4).lt_or_gt with h | h
  · refine (right_ne_zero_of_mul h4).lt_or_gt.resolve_left fun h' => ?_
    exact (h3.2 (mul_pos_of_neg_of_neg h h')).not_gt h
  · exact (mul_pos_iff_of_pos_left h).1 (h3.1 h)

namespace Can

variable {C C' : Can D L₀ L₁} {S S' : LinkCobordism N₀ N₁}

theorem IsPartOf.inter_openCan (h : C.IsPartOf S) :
    S.carrier ∩ openCan D = C.carrier ∩ openCan D ∩ openCan D := by
  rw [← h.1, inter_assoc, inter_assoc, inter_self, inter_eq_self_of_subset_right openCan_subset]

/-- Outside the can a link cobordism is given by its links. -/
theorem IsPartOf.mem_iff_of_notMem (h : C.IsPartOf S) (h' : C'.IsPartOf S')
    {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : p ∉ vertCylinder D ×ˢ Icc 0 1) :
    p ∈ S.carrier ↔ p ∈ S'.carrier := by
  obtain ⟨x, t⟩ := p
  by_cases hx : x ∈ vertCylinder D
  · have ht : t ∉ Icc (0 : ℝ) 1 := fun ht => hp ⟨hx, ht⟩
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht
    · obtain ⟨ε, hε, hb⟩ := S.bottom'
      obtain ⟨ε', hε', hb'⟩ := S'.bottom'
      exact ((hb t (by linarith)).1 x).trans ((hb' t (by linarith)).1 x).symm
    · obtain ⟨ε, hε, hb⟩ := S.top'
      obtain ⟨ε', hε', hb'⟩ := S'.top'
      exact ((hb t (by linarith)).1 x).trans ((hb' t (by linarith)).1 x).symm
  · exact (h.2.2 x hx t).trans (h'.2.2 x hx t).symm

/-- Outside a compact set in the interior of `D` a link cobordism with a part in the can rests. -/
theorem IsPartOf.exists_isCompact (h : C.IsPartOf S) : ∃ K ⊆ interior D, IsCompact K ∧
    ∀ x ∉ vertCylinder K, ∀ t, (x, t) ∈ S.carrier ↔ x ∈ N₀.carrier := by
  obtain ⟨K, hKD, hK, hC⟩ := C.side'
  obtain ⟨ε, hε, hb⟩ := S.bottom'
  have h0 : ∀ x ∈ vertCylinder (D \ K), ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ S.carrier ↔ x ∈ L₀.carrier :=
    fun x hx t ht => by
      rw [← hC x hx t ht, ← h.1]
      exact (and_iff_left ⟨hx.1, ht⟩).symm
  have h1 : ∀ x ∈ vertCylinder (D \ K), ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ S.carrier ↔ x ∈ N₀.carrier :=
    fun x hx t ht => by
      rw [h0 x hx t ht, ← h0 x hx 0 ⟨le_rfl, zero_le_one⟩]
      exact (hb 0 hε).1 x
  refine ⟨K, hKD, hK, fun x hx t => ?_⟩
  by_cases hxD : x ∈ vertCylinder D
  · have hx' : x ∈ vertCylinder (D \ K) := ⟨hxD, hx⟩
    rcases lt_or_ge t 0 with ht | ht
    · exact (hb t (by linarith)).1 x
    rcases le_or_gt t 1 with ht' | ht'
    · exact h1 x hx' t ⟨ht, ht'⟩
    · obtain ⟨ε, hε, hb⟩ := S.top'
      rw [(hb t (by linarith)).1 x, ← (hb 1 (by linarith)).1 x]
      exact h1 x hx' 1 ⟨zero_le_one, le_rfl⟩
  · exact h.2.2 x hxD t

/-- **Isotopies in the can are isotopies over the disc.**  If two cobordisms in a can are isotopic,
then the link cobordisms with these parts, which rest elsewhere, are isotopic over the disc. -/
theorem IsIsotopic.isotopicOver (hC : C.IsIsotopic C') (h : C.IsPartOf S) (h' : C'.IsPartOf S') :
    IsotopicOver D S S' := by
  obtain ⟨ψ, hψ, h0, ⟨K, hKD, hK, δ, hδ, hfix⟩, himg, hor⟩ := hC
  have hsub := subset_openCan hKD hδ
  have hout : ∀ p ∉ vertCylinder D ×ˢ Icc 0 1, ψ 1 p = p := fun p hp =>
    hfix 1 p fun h => hp (openCan_subset (hsub h))
  have himg' : ψ 1 '' S.carrier = S'.carrier := by
    ext p
    by_cases hp : p ∈ vertCylinder D ×ˢ Icc 0 1
    · constructor
      · rintro ⟨q, hq, rfl⟩
        have hq' : q ∈ vertCylinder D ×ˢ Icc 0 1 := by
          by_contra h
          exact h (hout q h ▸ hp)
        have h1 : ψ 1 q ∈ C'.carrier := himg ▸ mem_image_of_mem _ (h.1 ▸ ⟨hq, hq'⟩)
        exact (h'.1.superset h1).1
      · intro hpS
        have h1 : p ∈ C'.carrier := h'.1.subset ⟨hpS, hp⟩
        obtain ⟨q, hq, rfl⟩ := himg.superset h1
        exact ⟨q, (h.1.superset hq).1, rfl⟩
    · rw [← h.mem_iff_of_notMem h' hp]
      constructor
      · rintro ⟨q, hq, hqp⟩
        rwa [← (ψ 1).injective (hqp.trans (hout p hp).symm)]
      · exact fun hp' => ⟨p, hp', hout p hp⟩
  have hΨ : ContDiff ℝ ∞ (ψ 1) := (ψ 1).contMDiff.contDiff
  refine ⟨h.2.2, ψ, hψ, h0, fun u p hp => hfix u p fun hp' => ?_, himg', fun V φ hφ => ?_⟩
  · exact hp ⟨interior_subset (s := D) (hsub hp').1, (hsub hp').2⟩
  refine himg' ▸ hφ.comp_homeomorph (ψ 1).toHomeomorph hΨ fun v hv => ?_
  show 0 < wedge (S'.coframe (ψ 1 (φ v))) (fderiv ℝ (ψ 1) (φ v) (fderiv ℝ φ v (1, 0)))
    (fderiv ℝ (ψ 1) (φ v) (fderiv ℝ φ v (0, 1)))
  by_cases hp : φ v ∈ openCan D
  · -- inside the can the isotopy of the can respects the orientation
    have h1 := (hφ.mono inter_subset_left (hφ.contDiffOn.continuousOn.isOpen_inter_preimage
      hφ.isOpen isOpen_openCan)).of_inter_eq (c' := C.coframe) isOpen_openCan h.inter_openCan
        (fun q hq => hq.2)
          fun q hq => (h.2.1 _ (h.1.subset ⟨hφ.mapsTo hq.1, openCan_subset hq.2⟩)).symm
    have h2 := (hor _ φ h1).wedge_pos ⟨hv, hp⟩
    rw [fderiv_comp v (hΨ.differentiable (by simp) _) (hφ.differentiableAt hv)] at h2
    have h3 : S'.coframe (ψ 1 (φ v)) = C'.coframe (ψ 1 (φ v)) :=
      h'.2.1 _ ((hor _ φ h1).mapsTo ⟨hv, hp⟩).1
    rwa [h3]
  · -- elsewhere nothing moves
    have h1 : ψ 1 =ᶠ[𝓝 (φ v)] id := by
      filter_upwards [((isClosed_vertCylinder hK.isClosed).prod isClosed_Icc).isOpen_compl.mem_nhds
        fun h => hp (hsub h)] with p hp using hfix 1 p hp
    rw [h1.fderiv_eq, fderiv_id, h1.self_of_nhds]
    show 0 < wedge (S'.coframe (φ v)) (fderiv ℝ φ v (1, 0)) (fderiv ℝ φ v (0, 1))
    by_cases ht : (φ v).2 ≤ 0 ∨ 1 ≤ (φ v).2
    · rw [S.coframe_eq_of_outside S' (hφ.mapsTo hv) ht]
      exact hφ.wedge_pos hv
    · rw [not_or, not_le, not_le] at ht
      obtain ⟨K₁, hK₁, hc₁, h₁⟩ := h.exists_isCompact
      obtain ⟨K₂, hK₂, hc₂, h₂⟩ := h'.exists_isCompact
      exact wedge_coframe_pos_of_rest (isClosed_vertCylinder (hc₁.union hc₂).isClosed).isOpen_compl
        (fun x hx => h₁ x fun h => hx (.inl h)) (fun x hx => h₂ x fun h => hx (.inr h)) hφ hv
        fun h => hp ⟨h.elim (fun h => hK₁ h) fun h => hK₂ h, ht⟩

/-- **Isotopies over a smaller disc are isotopies in the can**, if they also rest near the bottom
and the top. -/
theorem isIsotopic_of_rest {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKD : K ⊆ interior D) {δ : ℝ} (hδ : 0 < δ) (h : C.IsPartOf S) (h' : C'.IsPartOf S')
    {ψ : ℝ → (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)⟯ (EuclideanSpace ℝ (Fin 3) × ℝ)}
    (hψ : ContDiff ℝ ∞ (fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => ψ p.1 p.2))
    (h0 : ∀ p, ψ 0 p = p) (hfix : ∀ u, ∀ p ∉ vertCylinder K ×ˢ Icc δ (1 - δ), ψ u p = p)
    (himg : ψ 1 '' S.carrier = S'.carrier)
    (hor : ∀ V φ, IsPositiveChart S.carrier S.coframe V φ →
      IsPositiveChart S'.carrier S'.coframe V (ψ 1 ∘ φ)) : C.IsIsotopic C' := by
  have hsub := subset_openCan hKD hδ
  have hmaps : ∀ {A : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}, openCan D ⊆ A →
      ∀ p, ψ 1 p ∈ A ↔ p ∈ A := by
    intro A hA p
    by_cases hp : p ∈ vertCylinder K ×ˢ Icc δ (1 - δ)
    · refine iff_of_true ?_ (hA (hsub hp))
      by_contra h
      have h1 := (ψ 1).injective (hfix 1 (ψ 1 p) fun h' => h (hA (hsub h')))
      exact h (h1.symm ▸ hA (hsub hp))
    · rw [hfix 1 p hp]
  refine ⟨ψ, hψ, h0, ⟨K, hKD, hK, δ, hδ, hfix⟩, ?_, fun V φ hφ => ?_⟩
  · rw [← h.1, ← h'.1, ← himg]
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, hq.1, rfl⟩, (hmaps openCan_subset q).2 hq.2⟩
    · rintro ⟨⟨q, hq, rfl⟩, hp⟩
      exact ⟨q, ⟨hq, (hmaps openCan_subset q).1 hp⟩, rfl⟩
  · have h1 := hor V φ (hφ.of_inter_eq isOpen_openCan h.inter_openCan.symm
      (fun q hq => (hφ.mapsTo hq).2) fun q hq => h.2.1 _ (hφ.mapsTo hq).1)
    have h2 : ∀ q ∈ V, (ψ 1 ∘ φ) q ∈ openCan D := fun q hq =>
      (hmaps subset_rfl _).2 (hφ.mapsTo hq).2
    exact h1.of_inter_eq isOpen_openCan h'.inter_openCan h2 fun q hq =>
      (h'.2.1 _ (h'.1.subset ⟨h1.mapsTo hq, openCan_subset (h2 q hq)⟩)).symm

end Can

/-- **The part over a disc.**  A link cobordism that rests outside a compact set in the interior of
the disc has a cobordism between tangles over the disc, if the strands cross the rim. -/
theorem exists_isPartOf {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKD : K ⊆ interior D) (hD : IsClosed D) (S : LinkCobordism L₀ L₁)
    (hS : ∀ x ∉ vertCylinder K, ∀ t, (x, t) ∈ S.carrier ↔ x ∈ L₀.carrier)
    (hends : CrossesRim D L₀) :
    ∃ C : Can D L₀ L₁, C.IsPartOf S := by
  refine ⟨{
    carrier := S.carrier ∩ vertCylinder D ×ˢ Icc 0 1
    coframe := S.coframe
    subset' := inter_subset_right
    isCompact' := ?_
    exists_chart' := ?_
    bottom' := ?_
    top' := ?_
    side' := ⟨K, hKD, hK, fun x hx t ht => (and_iff_left ⟨hx.1, ht⟩).trans (hS x hx.2 t)⟩
    ends' := hends },
      rfl, fun _ _ => rfl, fun x hx => hS x fun h => hx (interior_subset (s := D) (hKD h))⟩
  · convert S.isCompact'.inter_right ((isClosed_vertCylinder hD).prod isClosed_univ) using 1
    exact Set.ext fun p => ⟨fun hp => ⟨⟨hp.1, hp.2.2⟩, hp.2.1, trivial⟩,
      fun hp => ⟨hp.1.1, hp.2.1, hp.1.2⟩⟩
  · rintro p ⟨hp, hpD⟩
    obtain ⟨V, φ, hφ, v, hv, rfl⟩ := S.exists_chart' p hp.1
    refine ⟨V ∩ φ ⁻¹' openCan D, φ, ?_, v, ⟨hv, hpD⟩, rfl⟩
    refine (hφ.mono inter_subset_left (hφ.contDiffOn.continuousOn.isOpen_inter_preimage hφ.isOpen
      isOpen_openCan)).of_inter_eq isOpen_openCan ?_ (fun q hq => hq.2) fun _ _ => rfl
    rw [inter_assoc, inter_assoc, inter_self, inter_eq_self_of_subset_right openCan_subset]
  · obtain ⟨ε, hε, hb⟩ := S.bottom'
    exact ⟨min ε 1, lt_min hε one_pos, fun t ht => ⟨fun x hx => (and_iff_left ⟨hx, ht.1,
      (ht.2.trans_le (min_le_right _ _)).le⟩).trans ((hb t (ht.2.trans_le (min_le_left _ _))).1 x),
      (hb t (ht.2.trans_le (min_le_left _ _))).2⟩⟩
  · obtain ⟨ε, hε, hb⟩ := S.top'
    have h1 : ∀ t ∈ Ioc (1 - min ε 1) 1, 0 ≤ t ∧ 1 - ε < t := fun t ht =>
      ⟨by linarith [ht.1, min_le_right ε 1], by linarith [ht.1, min_le_left ε 1]⟩
    exact ⟨min ε 1, lt_min hε one_pos, fun t ht => ⟨fun x hx => (and_iff_left ⟨hx, (h1 t ht).1,
      ht.2⟩).trans ((hb t (h1 t ht).2).1 x), (hb t (h1 t ht).2).2⟩⟩

end FurtherNotions
