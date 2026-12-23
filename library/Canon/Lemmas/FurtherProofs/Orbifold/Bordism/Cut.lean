/-
Bordisms over orbifolds which are cut along slices.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Part

/-!
# Parts of four-orbifolds which meet in necks

Two parts of a four-orbifold which meet in the middles of necks make up a composite.

## Main results

* `FurtherProofs.Orbifold.agreesAlong_lateEnd`,
  `FurtherProofs.Orbifold.agreesAlong_earlyEnd`: the bundle at the new ends.
* `FurtherProofs.Orbifold.Bordism.IsEmbedded.isComposite`: composites.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot.Join OrbifoldSpace SliceType

variable {𝒮 : Type*} [SliceType 𝒮]

/-! ### The bundle at the new ends -/

private theorem contDiffOn_inv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {s : Set ℝ}
    (h : ∀ t ∈ s, f t ≠ 0) : ContDiffOn ℝ ∞ (fun t => (f t)⁻¹) s := hf.contDiffOn.inv h

theorem agreesAlong_lateTime (K : 𝒮) : (datum K).bundle.cylinder.AgreesAlong
    (datum K).bundle.cylinder.toMetricBundle (lateTime.prod (.refl (datum K).Slice)) := by
  have h0 (t : ℝ) (ht : t ∈ lateTime.source) : 1 + t ≠ 0 := by
    have : 0 < t := ht
    positivity
  have h1 (s : ℝ) (hs : s ∈ lateTime.target) : s ≠ 0 := hs.2.ne
  refine (MetricBundle.AgreesAlong.refl (datum K).bundle.toMetricBundle).prod
    (contDiffOn_inv (contDiff_const.add contDiff_id) h0).neg
    ((contDiffOn_inv contDiff_id h1).neg.sub contDiffOn_const) fun t ht => ?_
  have h2 : HasDerivAt lateTime (- -(1 / (1 + t) ^ 2)) t := by
    have h3 := (((hasDerivAt_id t).const_add 1).inv (h0 t ht)).neg
    exact h3.congr_deriv (by simp [neg_div])
  rw [h2.deriv, neg_neg]
  have := sq_pos_of_ne_zero (h0 t ht)
  positivity

theorem agreesAlong_earlyTime (K : 𝒮) : (datum K).bundle.cylinder.AgreesAlong
    (datum K).bundle.cylinder.toMetricBundle (earlyTime.prod (.refl (datum K).Slice)) := by
  have h0 (t : ℝ) (ht : t ∈ earlyTime.source) : 1 - t ≠ 0 := by
    have : t < 0 := ht
    exact (by linarith : 0 < 1 - t).ne'
  have h1 (s : ℝ) (hs : s ∈ earlyTime.target) : s ≠ 0 := hs.1.ne'
  refine (MetricBundle.AgreesAlong.refl (datum K).bundle.toMetricBundle).prod
    (contDiffOn_inv (contDiff_const.sub contDiff_id) h0)
    (contDiffOn_const.sub (contDiffOn_inv contDiff_id h1)) fun t ht => ?_
  have h2 : HasDerivAt earlyTime (1 / (1 - t) ^ 2) t :=
    (((hasDerivAt_id t).const_sub 1).inv (h0 t ht)).congr_deriv (by simp)
  rw [h2.deriv]
  have := sq_pos_of_ne_zero (h0 t ht)
  positivity

variable {M : Type} [TopologicalSpace M] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M]
  {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {F : QuaternionBundle T}

theorem agreesAlong_lateEnd {K : 𝒮} {c : OpenPartialHomeomorph (ℝ × (datum K).Slice) M}
    (h : (datum K).bundle.cylinder.AgreesAlong F.toMetricBundle c) :
    (datum K).bundle.cylinder.AgreesAlong F.toMetricBundle (lateEnd c) :=
  (agreesAlong_lateTime K).trans h

theorem agreesAlong_earlyEnd {K : 𝒮} {c : OpenPartialHomeomorph (ℝ × (datum K).Slice) M}
    (h : (datum K).bundle.cylinder.AgreesAlong F.toMetricBundle c) :
    (datum K).bundle.cylinder.AgreesAlong F.toMetricBundle (earlyEnd c) :=
  (agreesAlong_earlyTime K).trans h

/-! ### Composites -/

variable {ι₁ ι₂ κ₁ κ₂ η η' : Type} {N₁ : ι₁ → 𝒮} {N₂ : ι₂ → 𝒮}
  {N₁' : κ₁ → 𝒮} {N₂' : κ₂ → 𝒮} {K : η → 𝒮} {K' : η' → 𝒮}

/-- **Two parts of a four-orbifold which meet in necks** make up a composite. -/
theorem Bordism.IsEmbedded.isComposite {X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂')}
    {L : Bordism (Sum.elim N₁ K') (Sum.elim N₁' K)} {R : Bordism (Sum.elim N₂ K) (Sum.elim N₂' K')}
    {e : ∀ i, OpenPartialHomeomorph (ℝ × (datum (Sum.elim N₁ N₂ i)).Slice) M}
    {e' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (Sum.elim N₁' N₂' k)).Slice) M}
    {c : ∀ k, OpenPartialHomeomorph (ℝ × (datum (K k)).Slice) M}
    {c' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (K' k)).Slice) M} {U V : Set M}
    {a : OpenPartialHomeomorph X.Space M} {b : OpenPartialHomeomorph L.Space M}
    {b' : OpenPartialHomeomorph R.Space M} (hX : X.IsEmbedded F univ e e' a)
    (hL : L.IsEmbedded F U (Sum.rec (fun i => e (.inl i)) fun k => earlyEnd (c' k))
      (Sum.rec (fun k => e' (.inl k)) fun k => lateEnd (c k)) b)
    (hR : R.IsEmbedded F V (Sum.rec (fun i => e (.inr i)) fun k => earlyEnd (c k))
      (Sum.rec (fun k => e' (.inr k)) fun k => lateEnd (c' k)) b')
    (h : IsCut c c' U V)
    (hc : ∀ k, (datum (K k)).bundle.cylinder.AgreesAlong F.toMetricBundle (c k))
    (hc' : ∀ k, (datum (K' k)).bundle.cylinder.AgreesAlong F.toMetricBundle (c' k))
    (hd : Pairwise (onFun Disjoint (Sum.elim (fun k => (c k).target) fun k => (c' k).target))) :
    X.IsComposite L R (b.trans a.symm) (b'.trans a.symm) (fun k => (c k).trans a.symm)
      fun k => (c' k).trans a.symm := by
  have hlate {K : 𝒮} {d : OpenPartialHomeomorph (ℝ × (datum K).Slice) M} (t : ℝ)
      (y : (datum K).Slice) : d (-t, y) = lateEnd d (1 / t - 1, y) := by simp [lateEnd_apply]
  have hearly {K : 𝒮} {d : OpenPartialHomeomorph (ℝ × (datum K).Slice) M} (t : ℝ)
      (y : (datum K).Slice) : d (t, y) = earlyEnd d (1 - 1 / t, y) := by simp [earlyEnd_apply]
  have hat (x : M) : x ∈ a.target := hX.target_eq ▸ mem_univ x
  have hau (x : X.Space) : x ∈ a.source := hX.source_eq ▸ mem_univ x
  have hsource {Q : Type} [TopologicalSpace Q] (f : OpenPartialHomeomorph Q M) :
      (f.trans a.symm).source = f.source := inter_eq_left.2 fun p _ => hat (f p)
  have htarget {Q : Type} [TopologicalSpace Q] (f : OpenPartialHomeomorph Q M) :
      (f.trans a.symm).target = a ⁻¹' f.target := by
    show a.source ∩ a ⁻¹' f.target = _
    rw [hX.source_eq, univ_inter]
  have ha := hX.agreesAlong.symm
  refine ⟨(hsource b).trans hL.source_eq, (hsource b').trans hR.source_eq, hL.agreesAlong.trans ha,
    hR.agreesAlong.trans ha, ?_,
    fun k => ⟨(hsource _).trans (h.source_eq k), (hc k).trans ha, fun t y h0 h1 => ?_,
      fun t y h0 h1 => ?_⟩,
    fun k => ⟨(hsource _).trans (h.source_eq' k), (hc' k).trans ha, fun t y h0 h1 => ?_,
      fun t y h0 h1 => ?_⟩,
    fun i j hij => ?_, ?_, fun i p hp => ?_, fun i p hp => ?_, fun k p hp => ?_, fun k p hp => ?_⟩
  · rw [htarget, htarget, hL.target_eq, hR.target_eq]
    exact h.disjoint.preimage a
  · exact congrArg a.symm ((hlate t y).trans
      (hL.outgoing (.inr k) _ (sub_pos.2 (one_lt_one_div h0 h1))).symm)
  · exact congrArg a.symm ((hearly t y).trans
      (hR.incoming (.inr k) _ (sub_neg.2 (one_lt_one_div h0 h1))).symm)
  · exact congrArg a.symm ((hlate t y).trans
      (hR.outgoing (.inr k) _ (sub_pos.2 (one_lt_one_div h0 h1))).symm)
  · exact congrArg a.symm ((hearly t y).trans
      (hL.incoming (.inr k) _ (sub_neg.2 (one_lt_one_div h0 h1))).symm)
  · have h1 := (hd hij).preimage a
    rcases i with i | i <;> rcases j with j | j <;> simpa only [onFun, Sum.elim_inl,
      Sum.elim_inr, htarget] using h1
  · rw [htarget, htarget, hL.target_eq, hR.target_eq, ← preimage_union, ← preimage_compl,
      h.compl_eq, preimage_union, preimage_iUnion, preimage_iUnion]
    have h1 {Q : Type} (f : Q → M) : a ⁻¹' range f = range fun y => a.symm (f y) := by
      ext x
      exact exists_congr fun y => ⟨fun h2 => (congrArg a.symm h2).trans (a.left_inv (hau x)),
        fun h2 => h2 ▸ (a.right_inv (hat _)).symm⟩
    simp only [h1]
    rfl
  · exact (a.left_inv (hau _)).symm.trans (congrArg a.symm
      ((hX.incoming (.inl i) p hp).trans (hL.incoming (.inl i) p hp).symm))
  · exact (a.left_inv (hau _)).symm.trans (congrArg a.symm
      ((hX.incoming (.inr i) p hp).trans (hR.incoming (.inl i) p hp).symm))
  · exact (a.left_inv (hau _)).symm.trans (congrArg a.symm
      ((hX.outgoing (.inl k) p hp).trans (hL.outgoing (.inl k) p hp).symm))
  · exact (a.left_inv (hau _)).symm.trans (congrArg a.symm
      ((hX.outgoing (.inr k) p hp).trans (hR.outgoing (.inl k) p hp).symm))

end FurtherProofs.Orbifold
