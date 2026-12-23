/-
A manifold is recovered from its cut along a disc.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Discs.Dent
import Canon.Lemmas.FurtherProofs.UniversalPairing.Discs.Proofs.Capping
import Canon.Lemmas.FurtherProofs.UniversalPairing.Recognition.Proofs.SmoothRel
import Canon.Lemmas.FieldTheoryResults.UniversalPairing.FiniteGroupCount

/-!
# Recovering a manifold from its cut along a disc

Let two manifolds bounded by a surface `S` be cut along discs over the same annulus of `S` and
completed by two boundary points.  If the results are equivalent, so are the manifolds: each of them
is the result of its cut, embedded with two dents at the new points, together with a thick disc, and
the two parts meet in two discs which are known on the new surface.

## Main results

* `UniversalPairing.IsDiscCut.exists_embedding`: the embedding of the cut manifold.
* `UniversalPairing.IsDiscCut.equiv`: equivalence of the manifolds.
-/

open Set Function Topology BordismB KneserMilnor
open scoped Manifold ContDiff

noncomputable section

namespace UniversalPairing

variable {S S' : ClosedOrientedManifold 2} {A B : SigmaManifold S} {A' B' : SigmaManifold S'}
  {k : Circle × ℝ → S.carrier} {d : Disc × ℝ → A.carrier} {d' : Disc × ℝ → B.carrier}
  {i : EuclideanSpace ℝ (Fin 2) ⊕ EuclideanSpace ℝ (Fin 2) → S'.carrier}
  {e : S.carrier → S'.carrier} {j : EuclideanHalfSpace 3 ⊕ EuclideanHalfSpace 3 → A'.carrier}
  {f : A.carrier → A'.carrier} {j' : EuclideanHalfSpace 3 ⊕ EuclideanHalfSpace 3 → B'.carrier}
  {f' : B.carrier → B'.carrier}

/-- The caps are glued along polar coordinates. -/
theorem IsDiscCut.apply_halfPolar (h : IsDiscCut A A' k d i e j f) (b : Bool)
    {x : EuclideanHalfSpace 3} (hx : x ≠ 0) :
    d (halfPolar b x) ∉ d '' {q | q.2 = 0} ∧ f (d (halfPolar b x)) = j (onSide b x) := by
  have hz : onSide b x ∉ centres (0 : EuclideanHalfSpace 3) := fun hz =>
    hx (onSide_mem_centres_iff.1 hz)
  rw [← bandEnds_onSide halfPolar d b x]
  exact ⟨h.isCapped.notMem _ hz, h.isCapped.apply_eq _ hz⟩

/-- **The cut manifold with two dents** is the manifold without an open thick disc. -/
theorem IsDiscCut.exists_embedding (h : IsDiscCut A A' k d i e j f) :
    ∃ J : A'.carrier → A.carrier, Continuous J ∧ Injective J ∧
      (∀ a q, J a = d q → 1 ≤ |q.2|) ∧ (∀ x, (∀ q, d q = x → 1 ≤ |q.2|) → x ∈ range J) ∧
      (∀ b x a, J a = d (halfPolar b (dent x)) ↔ a = j (onSide b x)) ∧
      ∀ p, (∀ q, k q = p → 1 ≤ |q.2|) → J (A'.boundaryMap (e p)) = A.boundaryMap p := by
  have hj : IsOpenEmbedding j := .of_continuous_injective_isOpenMap
    h.isCapped.isLocalDiffeomorph.contMDiff.continuous h.isCapped.injective
    h.isCapped.isLocalDiffeomorph.isOpenMap
  have hd := h.isThickDisc.isOpenEmbedding
  set K := d '' {q | q.2 = 0} with hK
  have hF : IsOpenEmbedding (Kᶜ.domRestrict f) := h.isCapping.isPuncturing.1
  let P : EuclideanHalfSpace 3 ⊕ EuclideanHalfSpace 3 →
      EuclideanHalfSpace 3 ⊕ EuclideanHalfSpace 3 := Sum.map dent dent
  have hP : ∀ b x, P (onSide b x) = onSide b (dent x) := by
    intro b x
    cases b <;> rfl
  have hne : ∀ x, dent x ≠ 0 := fun x hx => by
    have h1 := one_le_norm_dent x
    rw [hx, show (0 : EuclideanHalfSpace 3).1 = 0 from rfl, norm_zero] at h1
    exact absurd h1 (by norm_num)
  have hN : IsCompact {z | ∃ b, ∃ x : EuclideanHalfSpace 3, onSide b x = z ∧ ‖x.1‖ ≤ 3} := by
    have hc : IsCompact {x : EuclideanHalfSpace 3 | ‖x.1‖ ≤ 3} := by
      have h1 : IsClosedEmbedding (Subtype.val : EuclideanHalfSpace 3 → EuclideanSpace ℝ (Fin 3)) :=
        (isClosed_le continuous_const
          (EuclideanSpace.proj (0 : Fin 3)).continuous).isClosedEmbedding_subtypeVal
      have h2 := h1.isCompact_preimage
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 3)
      rwa [show Subtype.val ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 3 =
        {x : EuclideanHalfSpace 3 | ‖x.1‖ ≤ 3} from
          Set.ext fun x => mem_closedBall_zero_iff] at h2
    convert (hc.image continuous_inl).union (hc.image continuous_inr) using 1
    ext z
    constructor
    · rintro ⟨b, x, rfl, hx⟩
      cases b
      exacts [.inr ⟨x, hx, rfl⟩, .inl ⟨x, hx, rfl⟩]
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      exacts [⟨true, x, rfl, hx⟩, ⟨false, x, rfl, hx⟩]
  obtain ⟨Q, hQ, hQj, hQr⟩ := exists_continuous_extend_id hj
    (continuous_dent.sumMap continuous_dent) hN fun z hz => by
      obtain ⟨b, x, rfl⟩ := exists_onSide z
      exact (hP b x).trans (congrArg (onSide b)
        (dent_eq_self (le_of_not_ge fun hx => hz ⟨b, x, rfl, hx⟩)))
  replace hQj : ∀ b x, Q (j (onSide b x)) = j (onSide b (dent x)) := fun b x =>
    (hQj _).trans (congrArg j (hP b x))
  have hcase : ∀ a, (∃ b x, a = j (onSide b x)) ∨ a ∉ range j := fun a => by
    by_cases ha : a ∈ range j
    · obtain ⟨z, rfl⟩ := ha
      obtain ⟨b, x, rfl⟩ := exists_onSide z
      exact .inl ⟨b, x, rfl⟩
    · exact .inr ha
  have hQi : Injective Q := by
    intro a a' haa
    rcases hcase a with ⟨b, x, rfl⟩ | ha <;> rcases hcase a' with ⟨b', x', rfl⟩ | ha'
    · rw [hQj, hQj] at haa
      obtain ⟨rfl, hx⟩ := onSide_injective (h.isCapped.injective haa)
      rw [dent_injective hx]
    · rw [hQj, hQr _ ha'] at haa
      exact absurd ⟨_, haa⟩ ha'
    · rw [hQj, hQr _ ha] at haa
      exact absurd ⟨_, haa.symm⟩ ha
    · rwa [hQr _ ha, hQr _ ha'] at haa
  have hQmem : ∀ a, Q a ∈ range (Kᶜ.domRestrict f) := by
    intro a
    rw [range_domRestrict, h.isCapped.image_compl]
    rintro ⟨z, hz, hza⟩
    rcases hcase a with ⟨b, x, rfl⟩ | ha
    · rw [hQj] at hza
      rw [h.isCapped.injective hza] at hz
      exact hne x (onSide_mem_centres_iff.1 hz)
    · exact ha ⟨z, hza.trans (hQr a ha)⟩
  let g := hF.isEmbedding.toHomeomorph
  let J : A'.carrier → A.carrier := fun a => g.symm ⟨Q a, hQmem a⟩
  have hJK : ∀ a, J a ∉ K := fun a => (g.symm ⟨Q a, hQmem a⟩).2
  have hJf : ∀ a, f (J a) = Q a := fun a =>
    congrArg Subtype.val (g.apply_symm_apply ⟨Q a, hQmem a⟩)
  have hJ : ∀ a x, x ∉ K → (J a = x ↔ Q a = f x) := fun a x hx => by
    rw [← hJf]
    exact ⟨fun h' => congrArg f h', fun h' => h.isCapped.injOn (hJK a) hx h'⟩
  have hpol : ∀ b (x : EuclideanHalfSpace 3), |(halfPolar b x).2| = ‖x.1‖ :=
    isPolar_halfPolar.abs_snd
  refine ⟨J, continuous_subtype_val.comp (g.symm.continuous.comp (hQ.subtype_mk _)),
    fun a a' haa => hQi ((hJf a).symm.trans ((congrArg f haa).trans (hJf a'))), fun a q haq => ?_,
    fun x hx => ?_, fun b x a => ?_, fun p hp => ?_⟩
  · have hq : q.2 ≠ 0 := fun hq => hJK a ⟨q, hq, haq.symm⟩
    obtain ⟨b, y, hy, rfl⟩ := isPolar_halfPolar.exists_onSide_eq hq
    obtain ⟨h1, h2⟩ := h.apply_halfPolar b hy
    rw [hJ a _ h1, h2] at haq
    rcases hcase a with ⟨b', x, rfl⟩ | ha
    · rw [hQj] at haq
      rw [hpol, ← (onSide_injective (h.isCapped.injective haq)).2]
      exact one_le_norm_dent x
    · exact absurd ⟨_, haq.symm.trans (hQr a ha)⟩ ha
  · have hxK : x ∉ K := fun ⟨q, hq, hqx⟩ => by
      have := hx q hqx
      rw [show q.2 = 0 from hq, abs_zero] at this
      exact absurd this (by norm_num)
    rcases hcase (f x) with ⟨b, y, hy⟩ | hr
    · have hy0 : y ≠ 0 := fun hy0 => by
        have : f x ∈ f '' Kᶜ := ⟨x, hxK, rfl⟩
        rw [h.isCapped.image_compl] at this
        exact this ⟨_, onSide_mem_centres_iff.2 hy0, hy.symm⟩
      obtain ⟨h1, h2⟩ := h.apply_halfPolar b hy0
      have h3 := hx _ (h.isCapped.injOn h1 hxK (h2.trans hy.symm))
      rw [hpol] at h3
      obtain ⟨z, rfl⟩ := exists_dent_eq h3
      exact ⟨j (onSide b z), (hJ _ _ hxK).2 ((hQj b z).trans hy.symm)⟩
    · exact ⟨f x, (hJ _ _ hxK).2 (hQr _ hr)⟩
  · obtain ⟨h1, h2⟩ := h.apply_halfPolar b (hne x)
    rw [hJ _ _ h1, h2, ← hQj, hQi.eq_iff]
  · have hpL : p ∉ k '' {q | q.2 = 0} := fun ⟨q, hq, hqp⟩ => by
      have := hp q hqp
      rw [show q.2 = 0 from hq, abs_zero] at this
      exact absurd this (by norm_num)
    have hpK : A.boundaryMap p ∉ K := fun h' => hpL ((h.isCapping.boundaryMap_mem_iff p).1 h')
    have hfp := h.apply_boundaryMap p hpL
    rw [hJ _ _ hpK, hfp]
    rcases hcase (A'.boundaryMap (e p)) with ⟨b, x, hx⟩ | hr
    · have hx0 : x ≠ 0 := fun hx0 => by
        have : f (A.boundaryMap p) ∈ f '' Kᶜ := ⟨_, hpK, rfl⟩
        rw [h.isCapped.image_compl] at this
        exact this ⟨_, onSide_mem_centres_iff.2 hx0, hx.symm.trans hfp.symm⟩
      obtain ⟨h1, h2⟩ := h.apply_halfPolar b hx0
      have h3 := h.isCapped.injOn h1 hpK (h2.trans (hx.symm.trans hfp.symm))
      have h4 := h.isThickDisc.norm_eq _ ⟨p, h3.symm⟩
      obtain ⟨w, hw⟩ := exists_rimPoint_eq h4
      have h5 : k (w, (halfPolar b x).2) = p := by
        refine A.isBoundary_boundaryMap.2.1.injective ?_
        rw [← h.isThickDisc.apply_rimPoint, hw, ← h3]
      have h6 := hp _ h5
      rw [hpol] at h6
      have h7 := (one_add_norm_sq_spherical (b := b) (norm_add_pos hx0)).2
      rw [show ‖(spherical b x.1).1‖ = 1 from h4] at h7
      obtain ⟨v, rfl⟩ := exists_floor_eq (x := x) (by linarith)
      rw [hx, hQj, dent_floor (by rwa [norm_floor] at h6)]
    · exact hQr _ hr

/-- **The manifolds are homeomorphic relative to the surface** if their cuts are. -/
theorem IsDiscCut.exists_homeomorph (h : IsDiscCut A A' k d i e j f)
    (h' : IsDiscCut B B' k d' i e j' f') (Φ : A'.carrier ≃ₜ B'.carrier)
    (hΦ : ∀ p, Φ (A'.boundaryMap p) = B'.boundaryMap p) :
    ∃ Ψ : A.carrier ≃ₜ B.carrier, ∀ p, Ψ (A.boundaryMap p) = B.boundaryMap p := by
  obtain ⟨J, hJ, hJi, hJ1, hJ2, hJ3, hJ4⟩ := h.exists_embedding
  obtain ⟨J', hJ', hJi', hJ1', hJ2', hJ3', hJ4'⟩ := h'.exists_embedding
  have hd := h.isThickDisc.isOpenEmbedding
  have hd' := h'.isThickDisc.isOpenEmbedding
  let V : Set (Disc × ℝ) := {q | |q.2| ≤ 1}
  have hV : CompactSpace V := by
    have : V = univ ×ˢ Icc (-1) 1 := by
      ext q
      simp [V, abs_le]
    rw [this]
    exact isCompact_iff_compactSpace.1 (isCompact_univ.prod isCompact_Icc)
  have hcov : ∀ {X : Type} {δ : Disc × ℝ → X} {R : Set X},
      (∀ x, (∀ q, δ q = x → 1 ≤ |q.2|) → x ∈ R) → R ∪ range (fun q : V => δ q) = univ := by
    intro X δ R hR
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : ∃ q, δ q = x ∧ |q.2| ≤ 1
    · obtain ⟨q, hq, hq1⟩ := hx
      exact .inr ⟨⟨q, hq1⟩, hq⟩
    · exact .inl (hR x fun q hq => le_of_lt (not_le.1 fun hq1 => hx ⟨q, hq, hq1⟩))
  -- the two parts meet in two discs
  have heq : ∀ a (q : V), J a = d q ↔ (J' ∘ Φ) a = d' q := by
    intro a q
    by_cases hq : |(q : Disc × ℝ).2| = 1
    · obtain ⟨b, y, hy, hyq⟩ := isPolar_halfPolar.exists_onSide_eq (q := q.1) fun h0 => by
        rw [h0, abs_zero] at hq
        exact zero_ne_one hq
      have hy1 : ‖y.1‖ = 1 := by rw [← isPolar_halfPolar.abs_snd b y, hyq, hq]
      obtain ⟨v, rfl⟩ := exists_dent_floor_eq hy1
      rw [comp_apply, ← hyq, hJ3, hJ3', ← h.boundaryMap_onSide, ← h'.boundaryMap_onSide, ← hΦ,
        Φ.injective.eq_iff]
    · exact iff_of_false (fun h0 => hq (le_antisymm q.2 (hJ1 _ _ h0)))
        fun h0 => hq (le_antisymm q.2 (hJ1' _ _ h0))
  obtain ⟨Ψ, hΨ, hΨ'⟩ := FieldTheoryResults.UniversalPairing.exists_homeomorph_of_covers
    (i := J) (j := fun q : V => d q) (i' := J' ∘ Φ) (j' := fun q : V => d' q) hJ
    (hd.continuous.comp continuous_subtype_val) (hJ'.comp Φ.continuous)
    (hd'.continuous.comp continuous_subtype_val) hJi (hd.injective.comp Subtype.val_injective)
    (hJi'.comp Φ.injective) (hd'.injective.comp Subtype.val_injective) (hcov hJ2)
    (by rw [Φ.surjective.range_comp]; exact hcov hJ2') heq
  refine ⟨Ψ, fun p => ?_⟩
  by_cases hp : ∃ q, k q = p ∧ |q.2| ≤ 1
  · obtain ⟨⟨u, t⟩, rfl, ht⟩ := hp
    rw [← h.isThickDisc.apply_rimPoint, ← h'.isThickDisc.apply_rimPoint]
    exact hΨ' ⟨(rimPoint u, t), ht⟩
  · replace hp : ∀ q, k q = p → 1 ≤ |q.2| := fun q hq =>
      le_of_lt (not_le.1 fun hq1 => hp ⟨q, hq, hq1⟩)
    rw [← hJ4 p hp, hΨ, comp_apply, hΦ, hJ4' p hp]

/-- **A manifold is recovered from its cut along a disc.** -/
theorem IsDiscCut.equiv (h : IsDiscCut A A' k d i e j f) (h' : IsDiscCut B B' k d' i e j' f')
    (hconn : ∀ x : A.carrier, ∃ p, A.boundaryMap p ∈ connectedComponent x) (hAB : A'.Equiv B') :
    A.Equiv B := by
  obtain ⟨Φ, -, hΦ⟩ := hAB
  obtain ⟨Ψ, hΨ⟩ := h.exists_homeomorph h' Φ.toHomeomorph hΦ
  exact equiv_of_homeomorph hconn Ψ hΨ

end UniversalPairing
