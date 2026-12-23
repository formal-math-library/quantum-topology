/-
A map of a closed manifold extends over an open manifold with an end exactly when it bounds.
-/
import Canon.Bordism.SingularBordismGroup
import Canon.Lemmas.Bordism.InteriorEnd
import Canon.Lemmas.Bordism.OpenSurgery.LevelEnd
import Canon.Lemmas.Bordism.OpenSurgery.LevelCut
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Interior

/-!
# Maps that extend over a manifold with an end

A map from a closed oriented manifold `F` to a space extends over an open manifold with `F` as end
exactly when its class in the oriented bordism group of the space is zero.

## Main results

* `Published3.Links.EndExtension.mk_eq_zero_iff`
-/

open BordismB Function Set Topology
open scoped Manifold ContDiff

namespace Published3.Links.EndExtension

variable {k : ℕ} {F : ClosedOrientedManifold k} {Y : Type} [TopologicalSpace Y]
  {u : C(F.carrier, Y)}

/-- A map which extends over an open manifold with an end bounds: the manifold is cut along a level
of the end. -/
private theorem isBordantMap_of_isEndExtendable (h : IsEndExtendable u) :
    IsBordantMap (emptyMap Y k) u := by
  obtain ⟨Q, _, _, _, _, _, oQ, e, v, hinj, hd, ho, hcl, hcp, hv⟩ := h
  let ι : Q ≃ₘ^∞⟮𝓡 (k + 1), 𝓡∂ (k + 1)⟯ Manifold.OverHalfSpace (k + 1) Q :=
    Manifold.OverHalfSpace.diffeomorph (k + 1) Q ∞
  have : IsManifold (𝓡 (k + 1)) 1 Q := IsManifold.of_le (n := ∞) (by simp)
  have : T2Space (Manifold.OverHalfSpace (k + 1) Q) := ι.symm.toHomeomorph.isEmbedding.t2Space
  obtain ⟨oX, hoX, -⟩ := Manifold.Orientation.existsUnique_preserves_diffeomorph (n := ∞)
    (by simp) oQ ι
  have hd' : ∀ p, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 k)) (𝓡∂ (k + 1)) ∞ (ι ∘ e) p := fun p =>
    (hd p).comp _ _ (ι.isLocalDiffeomorph _)
  have ho' : ∀ p, (Manifold.lineOrientation.prod F.orientation).PreservesAt oX (ι ∘ e) p := fun p =>
    (hoX _).comp (ho p) (ι.mdifferentiable (by simp) _) ((hd p).mdifferentiableAt (by simp))
  let β : ℝ × F.carrier → Manifold.OverHalfSpace (k + 1) Q := fun p => ι (e (-p.1, p.2))
  have hβ : ∀ p, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 k)) (𝓡∂ (k + 1)) ∞ β p := fun p =>
    (((ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph.isLocalDiffeomorph p.1).prodMap
      ((Diffeomorph.refl (𝓡 k) F.carrier ∞).isLocalDiffeomorph p.2)).comp _ _ (hd' _)
  have hβi : Injective β := fun p q h => by
    have h' := Prod.ext_iff.1 (hinj (ι.injective h))
    exact Prod.ext (neg_injective h'.1) h'.2
  have hP : ∀ p : ℝ × F.carrier, β p ∈ ι '' (e '' {p | 0 < p.1})ᶜ ↔ 0 ≤ p.1 := fun p => by
    refine (Injective.mem_set_image (f := ι) ι.injective).trans ?_
    rw [mem_compl_iff, hinj.mem_set_image]
    exact ⟨fun h => not_lt.1 fun h0 => h (neg_pos.2 h0), fun h h0 => (neg_pos.1 h0).not_ge h⟩
  have hfr : frontier (ι '' (e '' {p | 0 < p.1})ᶜ) ⊆ β '' {p | p.1 = 0} := by
    have hU : IsOpen (ι '' (e '' {p | 0 < p.1})) := by
      rw [← image_comp]
      exact (IsLocalDiffeomorph.isLocalHomeomorph hd').isOpenMap _
        (isOpen_lt continuous_const continuous_fst)
    have hC : IsClosed (ι '' (e '' {p | 0 ≤ p.1})) := ι.toHomeomorph.isClosedMap _ (hcl 0)
    rw [image_compl_eq (f := ι) ι.bijective, frontier_compl, hU.frontier_eq]
    rintro x ⟨hx, hx'⟩
    have hsub : {p : ℝ × F.carrier | 0 < p.1} ⊆ {p | 0 ≤ p.1} := fun p hp =>
      show 0 ≤ p.1 from le_of_lt hp
    obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := closure_minimal (image_mono (image_mono hsub)) hC hx
    have hp0 : p.1 = 0 := le_antisymm (not_lt.1 fun h => hx' ⟨_, ⟨p, h, rfl⟩, rfl⟩) hp
    refine ⟨p, hp0, ?_⟩
    show ι (e (-p.1, p.2)) = ι (e p)
    rw [hp0, neg_zero, ← hp0]
  obtain ⟨W, j, hj, -, -, -, -, ε, hε, -, hjout⟩ :=
    exists_of_bicollars oX (ClosedOrientedManifold.empty k) F (fun p => isEmptyElim p.2) β
      (ι '' (e '' {p | 0 < p.1})ᶜ) one_pos (hcp.image ι.continuous)
      (fun x _ => BoundarylessManifold.isInteriorPoint) (fun p => isEmptyElim p.2) (fun p _ => hβ p)
      (fun p => isEmptyElim p.2) hβi.injOn (disjoint_left.2 fun x ⟨p, _⟩ => isEmptyElim p.2)
      (fun p => isEmptyElim p.2)
      (fun p _ => Manifold.Orientation.PreservesAt.halfCollar_neg (ho' _)
        ((hd' _).mdifferentiableAt (by simp)))
      (fun p => isEmptyElim p.2) (fun p _ => hP p) (hfr.trans subset_union_right)
  refine ⟨W, v.comp ⟨ι.symm ∘ j, ι.symm.continuous.comp hj.continuous⟩, fun x => isEmptyElim x,
    fun y => ?_⟩
  show v (ι.symm (j (W.outCollar (Manifold.halfLineMk 0, y)))) = u y
  rw [hjout _ (by simpa [Manifold.halfLineMk] using hε)]
  exact (congrArg v (ι.symm_apply_apply _)).trans (hv _)

/-- The passage from the line to the half line, `s ↦ exp (1 - exp s)`, is a local diffeomorphism on
products. -/
private theorem isLocalDiffeomorph_height :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 k)) ((𝓡∂ 1).prod (𝓡 k)) ∞
      fun p : ℝ × F.carrier => (Manifold.halfLineMk (Real.exp (1 - Real.exp p.1)), p.2) := fun p =>
  Manifold.isRealCoord_real.isLocalDiffeomorphAt_prod (I := 𝓡 k) (N := F.carrier)
    Manifold.isRealCoord_halfLine (U := univ) (V := Ioo 0 (Real.exp 1)) isOpen_univ isOpen_Ioo
    (φ := fun s => Real.exp (1 - Real.exp s)) (ψ := fun t => Real.log (1 - Real.log t))
    (Real.contDiff_exp.comp (contDiff_const.sub Real.contDiff_exp)).contDiffOn
    ((contDiffOn_const.sub (Real.contDiffOn_log.mono fun t ht => ht.1.ne')).log fun t ht =>
      (sub_pos.2 ((Real.log_lt_iff_lt_exp ht.1).2 ht.2)).ne')
    (fun t _ _ => ⟨⟨Real.exp_pos _, Real.exp_lt_exp.2 (by linarith [Real.exp_pos t])⟩,
      (Real.exp_pos _).le⟩)
    (fun s _ _ => ⟨trivial, trivial⟩) (fun t _ _ => by simp)
    (fun s hs _ => by
      simp [Real.exp_log (sub_pos.2 ((Real.log_lt_iff_lt_exp hs.1).2 hs.2)), Real.exp_log hs.1])
    (p := p) trivial

/-- The passage from the line to the half line reverses orientation. -/
private theorem reverses_height : Manifold.lineOrientation.Reverses halfLine
    fun s : ℝ => Manifold.halfLineMk (Real.exp (1 - Real.exp s)) := fun s => by
  have hd : HasDerivAt (fun s : ℝ => Real.exp (1 - Real.exp s))
      (Real.exp (1 - Real.exp s) * -Real.exp s) s := ((Real.hasDerivAt_exp s).const_sub 1).exp
  exact Manifold.Orientation.PreservesAt.comp (g := Manifold.halfLineMk)
    (f := fun s => Real.exp (1 - Real.exp s)) (Manifold.Orientation.preservesAt_neg_neg_iff.2
      (FusionFieldTheory.preservesAt_halfLineMk (Real.exp_pos _)))
    (Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg hd
      (mul_neg_of_pos_of_neg (Real.exp_pos _) (neg_lt_zero.2 (Real.exp_pos _))) _)
    (Manifold.hasMFDerivAt_halfLineMk (Real.exp_pos _)).mdifferentiableAt
    hd.differentiableAt.mdifferentiableAt

/-- A map which bounds extends over the interior of the manifold that it bounds. -/
private theorem isEndExtendable_of_isBordantMap (h : IsBordantMap (emptyMap Y k) u) :
    IsEndExtendable u := by
  obtain ⟨W, G, -, hG⟩ := h
  have : BoundarylessManifold (𝓡∂ (k + 1)) W.interiorOpens := ⟨fun x =>
    ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2
      ((ModelWithCorners.isInteriorPoint_or_isBoundaryPoint _).resolve_right x.2)⟩
  obtain ⟨Q, _, _, _, oQ, Φ, hΦ⟩ := Manifold.exists_euclidean_oriented (𝓡∂ (k + 1))
    finrank_euclideanSpace_fin W.interiorOpens (W.orientation.restrictOpens W.interiorOpens)
  have : T2Space Q := Φ.symm.toHomeomorph.isEmbedding.t2Space
  have : SigmaCompactSpace Q := by
    have : SecondCountableTopology (EuclideanHalfSpace (k + 1)) :=
      TopologicalSpace.Subtype.secondCountableTopology _
    have : SecondCountableTopology W.carrier :=
      ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace (k + 1)) W.carrier
    have : SecondCountableTopology Q := Φ.symm.toHomeomorph.isEmbedding.secondCountableTopology
    have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin (k + 1))) Q
    exact sigmaCompactSpace_of_locallyCompact_secondCountable
  let c : ℝ × F.carrier → W.interiorOpens := fun p => W.interiorEnd (1 - Real.exp p.1, Sum.inr p.2)
  have hcd : ∀ p, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 k)) (𝓡∂ (k + 1)) ∞
      (fun p => (c p : W.carrier)) p := fun p =>
    (isLocalDiffeomorph_height p).comp _ _ (W.isLocalDiffeomorph_outCollar _)
  have hcX : ∀ p, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 k)) (𝓡∂ (k + 1)) ∞ c p := fun p =>
    Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
      (Manifold.isLocalDiffeomorph_subtype_val W.interiorOpens _) (hcd p)
      (W.interiorEnd.continuous.comp ((continuous_const.sub (Real.continuous_exp.comp
        continuous_fst)).prodMk (continuous_inr.comp continuous_snd))).continuousAt
  have hci : Injective c := fun p q h => by
    have h' := Prod.ext_iff.1 (W.isOpenEmbedding_interiorEnd.injective h)
    exact Prod.ext (Real.exp_injective (sub_right_injective h'.1)) (Sum.inr_injective h'.2)
  have himg : ∀ A : Set ℝ, c '' {p | p.1 ∈ A} =
      W.interiorEnd '' (((fun s => 1 - Real.exp s) '' A) ×ˢ univ) := fun A => by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, ⟨⟨p.1, hp, rfl⟩, trivial⟩, rfl⟩
    · rintro ⟨⟨_, y | y⟩, ⟨⟨s, hs, rfl⟩, -⟩, rfl⟩
      · exact isEmptyElim y
      · exact ⟨(s, y), hs, rfl⟩
  let κ : ℝ → ℝ := fun t => max 0 (min t (2 * (t - 3)))
  have hκ : Continuous fun w => Manifold.collarTwist W.outCollar κ w :=
    (Manifold.continuous_collarTwist_family (T := ℝ) W.isOpenEmbedding_outCollar
      (φ := fun _ => κ) (by fun_prop) (R := 6) (fun _ t ht => by
        show max 0 (min t (2 * (t - 3))) = t
        rw [min_eq_left (by linarith), max_eq_right (by linarith)])).comp
      (Continuous.prodMk_right (0 : ℝ))
  refine ⟨Q, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, oQ, Φ ∘ c,
    G.comp ⟨fun x => Manifold.collarTwist W.outCollar κ (Φ.symm x), hκ.comp
      (continuous_subtype_val.comp Φ.symm.continuous)⟩, Φ.injective.comp hci,
    fun p => (hcX p).comp _ _ (Φ.isLocalDiffeomorph _), fun p => ?_, fun a => ?_, ?_, fun p => ?_⟩
  · have hs : (Manifold.lineOrientation.prod F.orientation).PreservesAt
        (-(halfLine.prod F.orientation))
        (fun p : ℝ × F.carrier => (Manifold.halfLineMk (Real.exp (1 - Real.exp p.1)), p.2)) p := by
      rw [← Manifold.Orientation.neg_prod]
      exact Manifold.Orientation.PreservesAt.prodMap (reverses_height p.1)
        (Manifold.Orientation.preservesAt_id F.orientation p.2)
        (MDifferentiableAt.comp (g := Manifold.halfLineMk)
          (f := fun s : ℝ => Real.exp (1 - Real.exp s)) p.1
          (Manifold.hasMFDerivAt_halfLineMk (Real.exp_pos _)).mdifferentiableAt
          ((Real.hasDerivAt_exp p.1).const_sub 1).exp.differentiableAt.mdifferentiableAt)
        mdifferentiableAt_id
    have hW : (Manifold.lineOrientation.prod F.orientation).PreservesAt W.orientation
        (fun p => (c p : W.carrier)) p := by
      have := ((Manifold.Orientation.preserves_neg_neg_iff.2 W.reverses_outCollar) _).comp hs
        (W.isLocalDiffeomorph_outCollar.contMDiff.mdifferentiable (by simp) _)
        (isLocalDiffeomorph_height.contMDiff.mdifferentiable (by simp) _)
      rwa [Manifold.Orientation.neg_neg] at this
    exact (hΦ _).comp (Manifold.Orientation.PreservesAt.of_comp_left
      (W.orientation.restrictOpens_preserves W.interiorOpens _) hW
      ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _)
      ((hcX p).mdifferentiableAt (by simp))) (Φ.mdifferentiable (by simp) _)
      ((hcX p).mdifferentiableAt (by simp))
  · have h : (fun s => 1 - Real.exp s) '' Ici a = Iic (1 - Real.exp a) := by
      ext t
      refine ⟨fun ⟨s, hs, hst⟩ => hst ▸ sub_le_sub_left (Real.exp_le_exp.2 hs) 1, fun ht => ?_⟩
      have h1 : Real.exp a ≤ 1 - t := le_sub_comm.1 ht
      exact ⟨Real.log (1 - t), (Real.le_log_iff_exp_le ((Real.exp_pos a).trans_le h1)).2 h1,
        by simp [Real.exp_log ((Real.exp_pos a).trans_le h1)]⟩
    rw [image_comp, show {p : ℝ × F.carrier | a ≤ p.1} = {p | p.1 ∈ Ici a} from rfl, himg, h]
    exact Φ.toHomeomorph.isClosedMap _ (W.isClosed_image_interiorEnd _)
  · have h : (fun s => 1 - Real.exp s) '' Ioi 0 = Iio 0 := by
      ext t
      refine ⟨fun ⟨s, hs, hst⟩ => hst ▸ sub_neg.2 (Real.one_lt_exp_iff.2 hs), fun ht => ?_⟩
      have h1 : 1 < 1 - t := by linarith [show t < 0 from ht]
      exact ⟨Real.log (1 - t), Real.log_pos h1, by simp [Real.exp_log (one_pos.trans h1)]⟩
    rw [image_comp, show {p : ℝ × F.carrier | 0 < p.1} = {p | p.1 ∈ Ioi 0} from rfl, himg, h,
      ← image_compl_eq (f := Φ) Φ.bijective]
    exact W.isCompact_compl_band_interiorEnd.image Φ.continuous
  · show G (Manifold.collarTwist W.outCollar κ (Φ.symm (Φ (c p)))) = u p.2
    have h3 : Real.exp (1 - Real.exp p.1) ≤ 3 :=
      (Real.exp_le_exp.2 (by linarith [Real.exp_pos p.1])).trans Real.exp_one_lt_three.le
    rw [Φ.symm_apply_apply]
    show G (Manifold.collarTwist W.outCollar κ
      (W.outCollar (Manifold.halfLineMk (Real.exp (1 - Real.exp p.1)), p.2))) = u p.2
    rw [Manifold.collarTwist_apply W.injective_outCollar,
      Manifold.halfLineMap_mk κ (Real.exp_pos _).le, ← hG]
    congr 4
    exact max_eq_left ((min_le_right _ _).trans (by linarith))

/-- **A map of a closed manifold extends over an open manifold with the manifold as end exactly when
it is zero in the bordism group.** -/
theorem mk_eq_zero_iff : SingularBordismGroup.mk u = 0 ↔ IsEndExtendable u :=
  ⟨fun h => isEndExtendable_of_isBordantMap (Quotient.exact h.symm), fun h =>
    (Quotient.sound (isBordantMap_of_isEndExtendable h)).symm⟩

end Published3.Links.EndExtension
