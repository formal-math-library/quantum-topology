import Canon.Lemmas.Links3.Proofs.Knot.SeifertMatrix
import Canon.Other.Proofs.Lemmas.Knot.SeifertCollar.Cut
import Canon.Published3.Knot.SeifertCut
import Canon.Published3.Knot.SeifertPushOff

/-!
# The complement of a Seifert surface and its two sides

The proofs cut the complement of a link along a Seifert surface with unit normal field `n`: the
pieces of `Canon.SeifertSurface.cut` are the complement of the surface and the sets of the points
`p + s n(p)` for all small `s`, for small positive `s` and for small negative `s`. They push the
first homology of the surface into that of its complement by `Canon.SeifertSurface.sideClass`, with
any base points.

The official notions are `Published3.IsSeifertCut`, for any bicollar of the surface, and
`Published3.seifertPushOffHom`, with the pushed base point. Both ask for a normal field on all of
space; the normal of a surface of the proofs extends to one by
`Published3.Links.exists_isOrientedSurface_eqOn_normal`.

## Main results

* `Published3.Links.isSeifertCut_cut`: the cut of the proofs is an official one.
* `Published3.Links.sideClass_eq`: the two push-offs agree, up to the change of the base point.
* `Published3.Links.eventually_isPushOffLength`: the official push-offs exist for small amounts.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold

namespace Published3.Links

variable {n : ℕ} {k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  (S : Canon.SeifertSurface k.toPeriodOne)
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {δ ε : ℝ}

/-- The line as a bounded interval, by `t ↦ (2 δ / π) arctan t`. -/
private def squeeze (hδ : 0 < δ) : ℝ ≃ₜ ↥(Ioo (-δ) δ) :=
  Real.tanOrderIso.symm.toHomeomorph.trans <|
    (Homeomorph.mulLeft₀ (2 * δ / Real.pi) (by positivity)).subtype fun s => by
      have h : 2 * δ / Real.pi * (Real.pi / 2) = δ := by field_simp
      have h0 : 0 < 2 * δ / Real.pi := by positivity
      rw [Homeomorph.coe_mulLeft₀, mem_Ioo, mem_Ioo, ← mul_lt_mul_iff_right₀ h0,
        ← mul_lt_mul_iff_right₀ (b := s) h0, mul_neg, h]

private theorem squeeze_apply (hδ : 0 < δ) (t : ℝ) :
    (squeeze hδ t : ℝ) = 2 * δ / Real.pi * Real.arctan t := rfl

/-- **Cutting along a Seifert surface.** The pieces into which the proofs cut the complement of a
link along a Seifert surface are, as subsets of space, the pieces of an official cut. -/
theorem isSeifertCut_cut (hν : Knot.IsSeifertMatrix.IsOrientedSurface k S.carrier ν)
    (hS : EqOn ν S.normal S.carrier) (hδ : 0 < δ)
    (hinj : InjOn (fun q : EuclideanSpace ℝ (Fin 3) × ℝ => S.pushOff q.2 q.1)
      (S.carrier ×ˢ Ioo (-δ) δ))
    (hemb : IsOpenEmbedding fun q : ↥(S.carrier \ k.toPeriodOne.image) × ↥(Ioo (-δ) δ) =>
      S.pushOff q.2 (q.1 : EuclideanSpace ℝ (Fin 3))) :
    IsSeifertCut k S.carrier ν (Subtype.val '' (S.cut hinj hemb hδ).M)
      (Subtype.val '' (S.cut hinj hemb hδ).N) (Subtype.val '' (S.cut hinj hemb hδ).P)
      (Subtype.val '' (S.cut hinj hemb hδ).Q) := by
  have hL : k.toPeriodOne.image = k.carrier := k.image_toPeriodOne
  have hpart {a b : ℝ} (hab : Ioo a b ⊆ Ioo (-δ) δ) : Subtype.val '' S.collarPart a b =
      (fun q : EuclideanSpace ℝ (Fin 3) × ℝ => S.pushOff q.2 q.1) ''
        ((S.carrier \ k.carrier) ×ˢ Ioo a b) := by
    rw [Canon.SeifertSurface.collarPart, Subtype.image_preimage_coe, hL]
    refine inter_eq_right.2 ?_
    rintro _ ⟨q, ⟨hq, hs⟩, rfl⟩
    exact S.pushOff_notMem_image hinj (hL ▸ hq) (hab hs)
  -- the bicollar of the official cut, parametrized by the line
  let e : ↥(S.carrier \ k.carrier) × ℝ ≃ₜ
      ↥(S.carrier \ k.toPeriodOne.image) × ↥(Ioo (-δ) δ) :=
    (Homeomorph.setCongr (by rw [hL])).prodCongr (squeeze hδ)
  have hemb' := hemb.comp e.isOpenEmbedding
  have himage {a b : ℝ} (hab : Ioo a b ⊆ Ioo (-δ) δ) (T : Set ℝ)
      (hT : ∀ t, (squeeze hδ t : ℝ) ∈ Ioo a b ↔ t ∈ T) : Subtype.val '' S.collarPart a b =
        (fun q : ↥(S.carrier \ k.carrier) × ℝ => S.pushOff (squeeze hδ q.2) q.1) ''
          {q | q.2 ∈ T} := by
    rw [hpart hab]
    ext y
    constructor
    · rintro ⟨q, ⟨hq, hs⟩, rfl⟩
      exact ⟨(⟨q.1, hq⟩, (squeeze hδ).symm ⟨q.2, hab hs⟩), (hT _).1 (by simpa using hs), by simp⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(q.1, squeeze hδ q.2), ⟨q.1.2, (hT _).2 hq⟩, rfl⟩
  refine ⟨hν, ?_, ⟨⟨⟨_, hemb'.continuous⟩, hemb', fun x => ?_⟩, ?_, ?_, ?_⟩, ?_, fun x hx => ?_⟩
  · exact (Subtype.image_preimage_coe _ _).trans
      (inter_eq_right.2 (compl_subset_compl.2 S.image_subset))
  · change S.pushOff (squeeze hδ 0) x = x
    simp [squeeze_apply, Canon.SeifertSurface.pushOff]
  · exact (himage subset_rfl univ fun t => iff_of_true (squeeze hδ t).2 trivial).trans image_univ
  · refine himage (Ioo_subset_Ioo_left (by linarith)) (Ioi 0) fun t => ?_
    rw [mem_Ioo, and_iff_left (squeeze hδ t).2.2, squeeze_apply,
      mul_pos_iff_of_pos_left (by positivity), Real.arctan_pos, mem_Ioi]
  · refine himage (Ioo_subset_Ioo_right hδ.le) (Iio 0) fun t => ?_
    rw [mem_Ioo, and_iff_right (squeeze hδ t).2.1, squeeze_apply, ← smul_eq_mul,
      smul_neg_iff_of_pos_left (by positivity), Real.arctan_lt_zero, mem_Iio]
  · rw [← hL, disjoint_left]
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  · filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    rw [hS hx.1]
    exact (hpart (Ioo_subset_Ioo_left (by linarith))).superset ⟨(x, t), ⟨hx, ht⟩, rfl⟩

/-- **Push-offs of a Seifert surface.** Pushed by an official push-off length, the classes of the
surface go to the same classes of its complement in both senses, once the base point is moved. -/
theorem sideClass_eq (hν : Knot.IsSeifertMatrix.IsOrientedSurface k S.carrier ν)
    (hS : EqOn ν S.normal S.carrier) (hε : IsPushOffLength S.carrier ν ε) :
    ∃ h : ∀ p ∈ S.carrier, S.pushOff ε p ∉ S.carrier, ∀ (x : S.carrier) (y : ↥S.carrierᶜ)
      (a : Path (seifertPushOff hν hε x) y) c,
      S.sideClass ε h x y c =
        Canon.AbelianizedFundamentalGroup.conj a (seifertPushOffHom hν hε x c) := by
  have h : ∀ p ∈ S.carrier, S.pushOff ε p ∉ S.carrier := fun p hp => by
    simpa [Canon.SeifertSurface.pushOff, ← hS hp] using hε 1 ⟨one_pos, le_rfl⟩ p hp
  have hside : seifertPushOff hν hε = S.side ε h :=
    ContinuousMap.ext fun p => Subtype.ext (congrArg ((p : EuclideanSpace ℝ (Fin 3)) + ε • ·)
      (hS p.2))
  refine ⟨h, fun x y => ?_⟩
  rw [seifertPushOffHom]
  generalize seifertPushOff hν hε = f at hside
  subst hside
  exact S.sideClass_eq h

/-- Every small amount except zero is an official push-off length of a surface of the proofs. -/
theorem eventually_isPushOffLength (hS : EqOn ν S.normal S.carrier) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ), IsPushOffLength S.carrier ν ε := by
  obtain ⟨δ, ⟨hinj, -⟩, hδ⟩ := (S.eventually_collar.and self_mem_nhdsWithin).exists
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hδ), self_mem_nhdsWithin]
    with ε hε h0 s hs x hx
  rw [hS hx]
  refine S.pushOff_notMem hinj hx (abs_lt.1 ?_) (mul_ne_zero hs.1.ne' h0)
  rw [abs_mul, abs_of_pos hs.1]
  exact (mul_le_of_le_one_left (abs_nonneg ε) hs.2).trans_lt (by simpa using hε)

end Published3.Links
