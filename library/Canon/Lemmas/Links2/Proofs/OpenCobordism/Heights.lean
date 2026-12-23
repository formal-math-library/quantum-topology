/-
The part of an open cobordism does not depend on the heights.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Links2.Proofs.OpenCobordism.Part
import Canon.Lemmas.Manifold.SupportedConj

/-!
# Change of heights

The official bordism that is cut out of an open cobordism at two heights of its ends does not depend
on the heights: the ends can be pushed up and down.

## Main results

* `Published2.Links.OpenCobordism.IsPart.exists_lower`, `IsPart.exists_raise`: a part between two
  heights is also the part between a lower and a higher one.
* `Published2.Links.OpenCobordism.IsPart.equiv`: two official bordisms that are parts of one open
  cobordism are equivalent.
-/

open BordismB BordismPresentation.Signature Function Manifold Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Published2.Links.OpenCobordism

variable {Y Y' : ClosedOrientedManifold 3} {H : EndCobordism Y Y'} {a b : ℝ} {W : BordismB Y Y'}
  {j : W.carrier → H.carrier}

/-- The part of the incoming end below a height can be pushed down by a diffeomorphism that fixes
the outgoing end from a little before its height on. -/
theorem exists_push (h : Disjoint (H.inMap '' {p | p.1 ≤ a}) (H.outMap '' {p | b ≤ p.1})) {a' : ℝ}
    (ha : a' ≤ a) : ∃ (Θ : H.carrier ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ H.carrier) (δ : ℝ), 0 < δ ∧
      H.orientation.Preserves H.orientation Θ ∧
      (∀ p, p.1 < a + δ → Θ (H.inMap p) = H.inMap (p.1 + (a' - a), p.2)) ∧
      ∀ p, b - δ < p.1 → Θ (H.outMap p) = H.outMap p := by
  obtain ⟨δ, hδ, hd⟩ := exists_disjoint_add_sub h
  obtain ⟨θ, -, hθd, hθ0, hθ1, -, hθ1'⟩ := SmoothReparam.exists_diffeomorph_eq_affine
    (a := a + δ / 4) (b := a + δ / 2) (α₀ := 1) (β₀ := a' - a) (α₁ := 1) (β₁ := 0)
    (by linarith) one_pos one_pos (by linarith)
  let K : Set (ℝ × Y.carrier) := {p | p.1 ≤ a + δ / 2}
  have hfix (p) (hp : p ∉ K) : Prod.map θ id p = p :=
    Prod.ext ((hθ1 p.1 (le_of_not_ge hp)).trans (by ring)) rfl
  have hfix' (p) (hp : p ∉ K) : Prod.map θ.symm id p = p := by
    have hp : ¬ p.1 ≤ a + δ / 2 := hp
    exact Prod.ext ((hθ1' p.1 (by linarith)).trans (by ring)) rfl
  let Θ : H.carrier ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ H.carrier :=
    { toFun := collarConj H.inMap (Prod.map θ id)
      invFun := collarConj H.inMap (Prod.map θ.symm id)
      left_inv w := (collarConj_collarConj H.injective_inMap _ _ w).trans
        (collarConj_of_forall_eq (Θ := Prod.map θ.symm id ∘ Prod.map θ id) H.injective_inMap
          (fun q => Prod.ext (θ.symm_apply_apply q.1) rfl) w)
      right_inv w := (collarConj_collarConj H.injective_inMap _ _ w).trans
        (collarConj_of_forall_eq (Θ := Prod.map θ id ∘ Prod.map θ.symm id) H.injective_inMap
          (fun q => Prod.ext (θ.apply_symm_apply q.1) rfl) w)
      contMDiff_toFun := contMDiff_collarConj_of_isClosed H.isLocalDiffeomorph_inMap
        H.injective_inMap (θ.contMDiff.prodMap contMDiff_id) (H.isClosed_image_le _) hfix
      contMDiff_invFun := contMDiff_collarConj_of_isClosed H.isLocalDiffeomorph_inMap
        H.injective_inMap (θ.symm.contMDiff.prodMap contMDiff_id) (H.isClosed_image_le _) hfix' }
  have hin (p) : Θ (H.inMap p) = H.inMap (θ p.1, p.2) := collarConj_apply H.injective_inMap _ p
  have hoff (w) (hw : w ∉ H.inMap '' K) : Θ w = w := by
    by_cases hr : w ∈ range H.inMap
    · obtain ⟨q, rfl⟩ := hr
      exact collarConj_apply_of_eq H.injective_inMap (hfix q fun hq => hw ⟨q, hq, rfl⟩)
    · exact collarConj_of_notMem_range hr _
  refine ⟨Θ, δ / 4, by linarith, fun w => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · by_cases hw : w ∈ range H.inMap
    · obtain ⟨p, rfl⟩ := hw
      have h1 : (lineOrientation.prod Y.orientation).PreservesAt H.orientation
          (H.inMap ∘ Prod.map θ id) p :=
        (H.preserves_inMap _).comp (Orientation.Preserves.prodMap
          (fun t => Orientation.preservesAt_ofModel_of_hasDerivAt_pos
            (θ.mdifferentiable (by simp) t).differentiableAt.hasDerivAt (hθd t) _)
          (fun y => Y.orientation.preservesAt_id y) (θ.mdifferentiable (by simp))
          mdifferentiable_id p) ((H.isLocalDiffeomorph_inMap _).mdifferentiableAt (by simp))
          ((θ.contMDiff.prodMap contMDiff_id).mdifferentiable (by simp) p)
      exact (H.preserves_inMap p).of_comp_right
        (h1.congr_of_eventuallyEq (.of_forall fun q => (hin q).symm))
        (Θ.mdifferentiable (by simp) _) ((H.isLocalDiffeomorph_inMap _).mdifferentiableAt (by simp))
    · refine (H.orientation.preservesAt_id w).congr_of_eventuallyEq ?_
      filter_upwards [(H.isClosed_image_le _).isOpen_compl.mem_nhds
        fun hw' => hw (image_subset_range _ _ hw')] with v hv
      exact (hoff v hv).symm
  · rw [hin, hθ0 _ hp.le, one_mul]
  · refine hoff _ fun ⟨q, hq, he⟩ => ?_
    have hq : q.1 ≤ a + δ / 2 := hq
    exact disjoint_left.1 hd ⟨q, (show q.1 ≤ a + δ by linarith), rfl⟩
      ⟨p, (show b - δ ≤ p.1 by linarith), he.symm⟩

/-- The incoming height of a part can be lowered. -/
theorem IsPart.exists_lower (h : IsPart H a b W j) {a' : ℝ} (ha : a' ≤ a) :
    ∃ j' : W.carrier → H.carrier, IsPart H a' b W j' := by
  obtain ⟨Θ, δ, hδ, ho, hin, hout⟩ := exists_push h.disjoint ha
  have himage : Θ '' between H a b = between H a' b := by
    refine (image_compl_eq Θ.bijective).trans (congrArg compl ?_)
    rw [image_union]
    refine congrArg₂ _ ?_ ?_
    · rw [← image_comp]
      ext w
      constructor
      · rintro ⟨p, hp, rfl⟩
        have hp : p.1 < a := hp
        exact ⟨(p.1 + (a' - a), p.2), (show p.1 + (a' - a) < a' by linarith),
          (hin p (by linarith)).symm⟩
      · rintro ⟨p, hp, rfl⟩
        have hp : p.1 < a' := hp
        refine ⟨(p.1 + (a - a'), p.2), (show p.1 + (a - a') < a by linarith),
          (hin _ (show p.1 + (a - a') < a + δ by linarith)).trans ?_⟩
        exact congrArg H.inMap (Prod.ext (by ring) rfl)
    · rw [← image_comp]
      exact image_congr fun p hp => hout p (by linarith [show b < p.1 from hp])
  obtain ⟨ε, hε, hj⟩ := h.exists_inCollar
  obtain ⟨ε', hε', hj'⟩ := h.exists_outCollar
  refine ⟨Θ ∘ j, h.disjoint.mono_left (image_mono fun p (hp : p.1 ≤ a') => hp.trans ha),
    Θ.injective.comp h.injective, by rw [range_comp, h.range_eq, himage],
    fun w hw => (h.isLocalDiffeomorphAt w hw).comp _ _ (Θ.isLocalDiffeomorph _),
    fun w hw => (ho _).comp (h.preservesAt w hw) (Θ.mdifferentiable (by simp) _)
      ((h.isLocalDiffeomorphAt w hw).mdifferentiableAt (by simp)),
    ⟨min ε δ, lt_min hε hδ, fun p hp => ?_⟩, ⟨min ε' δ, lt_min hε' hδ, fun p hp => ?_⟩⟩
  · rw [comp_apply, hj p (hp.trans_le (min_le_left _ _)),
      hin _ (show a + p.1.1 0 < a + δ by linarith [hp.trans_le (min_le_right ε δ)])]
    exact congrArg H.inMap (Prod.ext (by ring) rfl)
  · rw [comp_apply, hj' p (hp.trans_le (min_le_left _ _)),
      hout _ (show b - δ < b - p.1.1 0 by linarith [hp.trans_le (min_le_right ε' δ)])]

/-- The outgoing height of a part can be raised. -/
theorem IsPart.exists_raise (h : IsPart H a b W j) {b' : ℝ} (hb : b ≤ b') :
    ∃ j' : W.carrier → H.carrier, IsPart H a b' W j' := by
  obtain ⟨j', h'⟩ := h.flip.exists_lower (neg_le_neg hb)
  exact ⟨j', isPart_flip_iff.1 h'⟩

/-- **The part does not depend on the heights.**  Two official bordisms that are parts of one open
cobordism, between whatever heights, are equivalent. -/
theorem IsPart.equiv {a' b' : ℝ} {W' : BordismB Y Y'} {j' : W'.carrier → H.carrier}
    (h : IsPart H a b W j) (h' : IsPart H a' b' W' j') : W.Equiv W' := by
  obtain ⟨i, hi⟩ := h.exists_lower (min_le_left a a')
  obtain ⟨i', hi'⟩ := h'.exists_lower (min_le_right a a')
  obtain ⟨k, hk⟩ := hi.exists_raise (le_max_left b b')
  obtain ⟨k', hk'⟩ := hi'.exists_raise (le_max_right b b')
  exact hk.equiv_of_isPart hk'

end Published2.Links.OpenCobordism
