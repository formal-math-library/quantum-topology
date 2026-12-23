import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Twists.Braid

/-!
# The product of two twists carries one curve to the other

For curves `a` and `b` crossing once with left-handed twists `A` and `B`, the mapping class
`A * B` carries `a` to a curve isotopic to `b`. Of the two directions of `a`, one makes the band
about `b` that runs along `a` positive, and then the rounded crossing gives the claim.

## Main results

* `FurtherProofs.DInvariant.Surface.exists_image_eq_of_twistClass`: on a model surface.
* `FurtherProofs.DInvariant.Surface.IsLeftDehnTwist.exists_image_isotopic`: for curves crossing
  once. -/

open Set Function

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.Surface

open _root_.Surface

open FurtherProofs.DInvariant

open _root_.Canon

open Canon.Skein.Torus renaming planeManifoldOrientation → planeOr

variable {T : ClosedOrientedManifold 2}

/-- Two bands about one curve, running along another curve in its two directions, do not both
preserve one orientation. -/
theorem not_isOrientationPreserving_opposite {o : ManifoldOrientation (𝓡 2) T.carrier}
    {a b : SimpleClosedCurve (𝓡 2) T.carrier} {β β' : ℝ × ℝ → T.carrier} {r r' : ℝ} (hr : 0 < r)
    (hr' : 0 < r') (hβ : IsAnnularBand (𝓡 2) β) (hβ0 : ∀ x, β (x, 0) = b x)
    (hβs : ∀ s, β (0, s) = a (squeezeLine r s))
    (hβ' : IsAnnularBand (𝓡 2) β') (hβ'0 : ∀ x, β' (x, 0) = b x)
    (hβ's : ∀ s, β' (0, s) = a (-squeezeLine r' s))
    (hp : IsOrientationPreserving planeOr o β) : ¬ IsOrientationPreserving planeOr o β' := by
  intro hp'
  have htan : ∀ ρ : ℝ, HasDerivAt (fun t : ℝ => ((0 : ℝ), Real.tan (t * Real.pi / (2 * ρ))))
      ((0 : ℝ), Real.pi / (2 * ρ)) 0 := fun ρ => by
    have h1 : HasDerivAt (fun t : ℝ => t * Real.pi / (2 * ρ)) (Real.pi / (2 * ρ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const Real.pi).div_const (2 * ρ)
    have h2 : HasDerivAt Real.tan 1 ((0 : ℝ) * Real.pi / (2 * ρ)) := by
      rw [zero_mul, zero_div]
      simpa using Real.hasDerivAt_tan (x := 0) (by simp)
    simpa using (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (h2.comp (0 : ℝ) h1)
  have hcore : ∀ (γ : ℝ × ℝ → T.carrier) (_ : IsAnnularBand (𝓡 2) γ), (∀ t, γ (t, 0) = b t) →
      b.velocity 0 = Transversality.bandDiff γ ((1 : ℝ), (0 : ℝ)) := fun γ hγ hγ0 =>
    Transversality.velocity_eq_bandDiff hγ (z := fun t => (t, (0 : ℝ))) rfl
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
      (.of_forall fun t => by rw [hγ0, zero_add])
  have ha : a.velocity 0 = Transversality.bandDiff β ((0 : ℝ), Real.pi / (2 * r)) :=
    Transversality.velocity_eq_bandDiff hβ
      (z := fun t => ((0 : ℝ), Real.tan (t * Real.pi / (2 * r)))) (by simp) (htan r) (by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with t ht
      rw [hβs, squeezeLine_tan hr (by simpa [Real.dist_eq] using ht), zero_add])
  have ha' : a.velocity 0 = Transversality.bandDiff β' ((0 : ℝ), Real.pi / (2 * -r')) :=
    Transversality.velocity_eq_bandDiff hβ'
      (z := fun t => ((0 : ℝ), Real.tan (t * Real.pi / (2 * -r')))) (by simp) (htan (-r')) (by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr'] with t ht
      have ht' : |-t| < r' := by simpa [Real.dist_eq] using ht
      rw [hβ's, show t * Real.pi / (2 * -r') = -t * Real.pi / (2 * r') by ring,
        squeezeLine_tan hr' ht', neg_neg, zero_add])
  set κ := Real.pi / (2 * r) with hκdef
  set κ' := Real.pi / (2 * -r') with hκ'def
  have hκ : 0 < κ := by positivity
  have hκ' : κ' < 0 := div_neg_of_pos_of_neg Real.pi_pos
      (mul_neg_of_pos_of_neg zero_lt_two (neg_lt_zero.2 hr'))
  let M : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((κ / κ') • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hM : Transversality.bandDiff β' = (Transversality.bandDiff β).comp M := by
    apply ContinuousLinearMap.ext
    rintro ⟨u, v⟩
    rw [show ((u, v) : ℝ × ℝ) = u • ((1 : ℝ), (0 : ℝ)) + (v / κ') • ((0 : ℝ), κ') by
        ext <;> simp [div_mul_cancel₀ v hκ'.ne],
      map_add, map_add, map_smul, map_smul, map_smul, map_smul, ← hcore β' hβ' hβ'0, ← ha',
      hcore β hβ hβ0, ha, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    congr 3 <;> ext <;> simp [M, div_mul_cancel₀ κ hκ'.ne]
  have hd' := hp' (0, 0)
  have hd := hp (0, 0)
  rw [show β' (0, 0) = β (0, 0) by rw [hβ'0, hβ0]] at hd'
  change PreservesOrientation (Transversality.bandDiff β).toLinearMap _ _ at hd
  change PreservesOrientation (Transversality.bandDiff β').toLinearMap _ _ at hd'
  rw [hM] at hd'
  have hdet := (preservesOrientation_self_iff_det_pos M.toLinearMap _).1
    (PreservesOrientation.of_comp_left hd hd')
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two] at hdet
  simp [LinearMap.toMatrix_apply, M] at hdet
  exact (div_neg_of_pos_of_neg hκ hκ').not_ge hdet.le

/-- The product of the twists along positive bands about two curves meeting transversely in one
point has a representative carrying the first curve onto the second. -/
theorem exists_image_eq_of_twistClass {a b : SimpleClosedCurve (𝓡 2) T.carrier}
    (ht : a.IsTransverse b) (h1 : (a.range ∩ b.range).ncard = 1) {e e' : ℝ × ℝ → T.carrier}
    (he : IsAnnularBand (𝓡 2) e) (hp : IsOrientationPreserving planeOr T.orientation e)
    (hc : range (fun x : ℝ => e (x, 0)) = a.range) (he' : IsAnnularBand (𝓡 2) e')
    (hp' : IsOrientationPreserving planeOr T.orientation e')
    (hc' : range (fun x : ℝ => e' (x, 0)) = b.range) :
    ∃ φ : markedDiffeomorphismGroup T.orientation (∅ : Set T.carrier),
      MappingClassGroup.mk T.orientation ∅ φ =
        Band.twistClass T.orientation he 1 * Band.twistClass T.orientation he' 1 ∧
      (φ : T.carrier ≃ₜ T.carrier) '' a.range = b.range := by
  obtain ⟨a₁, b₁, hra, hrb, h0, ht', hone⟩ := exists_shift_crossing ht h1
  rw [← hra] at hc ⊢
  rw [← hrb] at hc' ⊢
  -- the claim for a direction of the first curve that makes the band positive
  suffices h : ∃ (a₂ : SimpleClosedCurve (𝓡 2) T.carrier) (β β' : ℝ × ℝ → T.carrier) (r : ℝ)
      (k k' : T.carrier → T.carrier), a₂.range = a₁.range ∧ 0 < r ∧ IsAnnularBand (𝓡 2) β ∧
      (∀ x, β (x, 0) = b₁ x) ∧ (∀ s, β (0, s) = a₂ (squeezeLine r s)) ∧
      IsAnnularBand (𝓡 2) β' ∧ (∀ x, β' (x, 0) = a₂ x) ∧
      (∀ s, β' (0, s) = b₁ (squeezeLine r s)) ∧
      IsIsotopicToIdIn (𝓡 2) univ k ∧ IsIsotopicToIdIn (𝓡 2) univ k' ∧
      k '' (Band.twist β 1 '' a₂.range) = k' '' (Band.twist β' 1 '' b₁.range) ∧
      IsOrientationPreserving planeOr T.orientation β by
    obtain ⟨a₂, β, β', r, k, k', hr₂, hr, hβ, hβ0, hβs, hβ', hβ'0, hβ's, hk, hk', heq, hpβ⟩ := h
    rw [← hr₂] at hc ⊢
    obtain ⟨K, hK, hKmk⟩ := Transitivity.exists_mk_eq_one_of_isIsotopicToIdIn T.orientation hk
    obtain ⟨K', hK', hK'mk⟩ :=
      Transitivity.exists_mk_eq_one_of_isIsotopicToIdIn T.orientation hk'
    have hB : Band.twistClass T.orientation hβ 1 = Band.twistClass T.orientation he' 1 :=
      DehnLickorish.twistClass_eq_of_range_core hβ he' hpβ hp'
        (by rw [hc']; exact congrArg range (funext hβ0)) 1
    have hA : Band.twistClass T.orientation hβ' 1 = (Band.twistClass T.orientation he 1)⁻¹ :=
      ((twistClass_eq_or_inv he hp hβ'
        (by rw [hc]; exact congrArg range (funext hβ'0))).resolve_left fun h =>
          not_isOrientationPreserving_pair hr hβ hβ0 hβs hβ' hβ'0 hβ's hpβ h.1).2
    refine ⟨(Band.twistDiffeo T.orientation hβ' 1)⁻¹ * K'⁻¹ * K *
      Band.twistDiffeo T.orientation hβ 1, ?_, ?_⟩
    · rw [map_mul, map_mul, map_mul, map_inv, map_inv, hKmk, hK'mk, inv_one, mul_one, mul_one]
      change (Band.twistClass T.orientation hβ' 1)⁻¹ * Band.twistClass T.orientation hβ 1 = _
      rw [hA, inv_inv, hB]
    · show (fun z => (Band.twistDiffeo T.orientation hβ' 1 : T.carrier ≃ₜ T.carrier).symm
        ((K' : T.carrier ≃ₜ T.carrier).symm
          ((K : T.carrier ≃ₜ T.carrier) (Band.twist β 1 z)))) '' a₂.range = b₁.range
      rw [← image_image
          (fun z => (Band.twistDiffeo T.orientation hβ' 1 : T.carrier ≃ₜ T.carrier).symm
            ((K' : T.carrier ≃ₜ T.carrier).symm ((K : T.carrier ≃ₜ T.carrier) z))) (Band.twist β 1),
        ← image_image
          (fun z => (Band.twistDiffeo T.orientation hβ' 1 : T.carrier ≃ₜ T.carrier).symm
            ((K' : T.carrier ≃ₜ T.carrier).symm z)) (K : T.carrier ≃ₜ T.carrier),
        hK, heq, ← hK', image_image, image_image]
      simp only [Homeomorph.symm_apply_apply]
      refine (image_congr fun z _ => ?_).trans (image_id _)
      exact (Band.twistDiffeo T.orientation hβ' 1 : T.carrier ≃ₜ T.carrier).symm_apply_apply z
  obtain ⟨β, β', r, k, k', hr, hβ, -, hβ0, hβs, hβ', -, hβ'0, hβ's, hk, hk', heq⟩ :=
    exists_bands_twist_eq T.orientation isOpen_univ (subset_univ a₁.range) (subset_univ b₁.range)
      h0 ht' hone
  rcases isOrientationPreserving_or_neg hβ with hpβ | hpβ
  · exact ⟨a₁, β, β', r, k, k', rfl, hr, hβ, hβ0, hβs, hβ', hβ'0, hβ's, hk, hk', heq, hpβ⟩
  have hu : SimpleClosedCurve.IsParameterChange fun t : ℝ => -t :=
    ⟨contDiff_neg, fun t => by simp, ⟨-1, .inr rfl, fun t => by push_cast; exact neg_add _ _⟩⟩
  set a₂ := a₁.reparam _ hu
  have hr₂ : a₂.range = a₁.range := a₁.range_reparam hu
  have ha₂ : ∀ t, a₂ t = a₁ (-t) := fun t => rfl
  obtain ⟨β₂, β₂', r₂, k₂, k₂', hr2, hβ₂, -, hβ₂0, hβ₂s, hβ₂', -, hβ₂'0, hβ₂'s, hk₂, hk₂', heq₂⟩ :=
    exists_bands_twist_eq T.orientation isOpen_univ (subset_univ a₂.range) (subset_univ b₁.range)
      (by rw [ha₂, neg_zero, h0]) (ht'.of_range_eq hr₂ rfl) fun s t h => by
        obtain ⟨⟨m, hm⟩, ht⟩ := hone (-s) t (by rw [← ha₂]; exact h)
        exact ⟨⟨-m, by push_cast; exact le_antisymm (le_neg.2 hm.ge) (neg_le.2 hm.le)⟩, ht⟩
  refine ⟨a₂, β₂, β₂', r₂, k₂, k₂', hr₂, hr2, hβ₂, hβ₂0, hβ₂s, hβ₂', hβ₂'0, hβ₂'s, hk₂, hk₂',
    heq₂, (isOrientationPreserving_or_neg hβ₂).resolve_right fun h => ?_⟩
  exact not_isOrientationPreserving_opposite (o := -T.orientation) hr hr2 hβ hβ0 hβs hβ₂ hβ₂0
    (fun s => (hβ₂s s).trans (ha₂ _)) hpβ h

variable {S : Type*} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {g : ℕ}

/-- The product of the left-handed twists about curves `c` and `d` crossing once carries `c` to a
curve isotopic to `d`. -/
theorem IsLeftDehnTwist.exists_image_isotopic [CompactSpace S] {Sg : ClosedOriented S g}
    {c d : Set S} {φ ψ : HomeoMod Sg.orientation (∅ : Set S)}
    (hφ : IsLeftDehnTwist Sg.orientation c φ) (hψ : IsLeftDehnTwist Sg.orientation d ψ)
    (hc : IsSimpleClosedCurve c) (hd : IsSimpleClosedCurve d) (h : CrossOnce c d) :
    ∃ f : homeoGroup Sg.orientation (∅ : Set S),
      (QuotientGroup.mk f : HomeoMod Sg.orientation (∅ : Set S)) = φ * ψ ∧
        IsotopicWithCompactSupport ((f : S ≃ₜ S) '' c) d := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨T, Φ, hΦ, hT⟩ := Sg.exists_model_other
  have : ConnectedSpace T.carrier := hT.connectedSpace
  obtain ⟨a, b, ht, h1, hca, hdb⟩ := exists_isTransverse_of_crossOnce
    (Manifold.Orientation.ofOther T.orientation) (hc.image Φ.toHomeomorph.isEmbedding)
    (hd.image Φ.toHomeomorph.isEmbedding) ((crossOnce_image_homeomorph Φ.toHomeomorph).2 h)
  have key : ∀ x : SimpleClosedCurve (𝓡 2) T.carrier,
      ∃ (e : ℝ × ℝ → T.carrier) (he : IsAnnularBand (𝓡 2) e)
        (f : diffeoGroup Sg.orientation (∅ : Set S)),
        IsOrientationPreserving planeOr T.orientation e ∧ range (fun t : ℝ => e (t, 0)) = x.range ∧
        IsPositiveDehnTwist Sg.orientation ∅ (Φ ⁻¹' x.range) (QuotientGroup.mk f) ∧
        modEquivOtherOfDiffeomorph Φ hΦ (QuotientGroup.mk f)⁻¹ =
          Band.twistClass T.orientation he 1 := by
    intro x
    obtain ⟨e, he, hcore, hp⟩ := x.exists_band T.orientation Canon.Skein.Torus.planeOrientation
    obtain ⟨θ, hθ⟩ := exists_isDehnTwist_of_twistClass Φ hΦ he hp
    have hr : range (fun t : ℝ => e (t, 0)) = x.range := congrArg range (funext hcore)
    rw [hr] at hθ
    obtain ⟨e₁, he₁, hp₁, hc₁, heq₁⟩ := exists_twistClass_of_isDehnTwist Φ hΦ hθ
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective θ
    refine ⟨e, he, f⁻¹, hp, hr, ?_, ?_⟩
    · rwa [IsPositiveDehnTwist, QuotientGroup.mk_inv, inv_inv]
    · rw [QuotientGroup.mk_inv, inv_inv, heq₁]
      exact DehnLickorish.twistClass_eq_of_range_core he₁ he hp₁ hp
        (hc₁.trans ((image_preimage_eq _ Φ.surjective).trans hr.symm)) 1
  obtain ⟨ea, hea, fa, hpa, hra, hfa, hma⟩ := key a
  obtain ⟨eb, heb, fb, hpb, hrb, hfb, hmb⟩ := key b
  -- on the model the inverse of the product in the other order does it
  obtain ⟨φ', hφ', him⟩ := exists_image_eq_of_twistClass (ht.symm) (by rwa [inter_comm])
    heb hpb hrb hea hpa hra
  set oT := Manifold.Orientation.ofOther T.orientation
  set f₀ : diffeoGroup Sg.orientation (∅ : Set S) :=
    (diffeoGroupCongr Φ hΦ).symm ((diffeoGroupEquivOther oT ∅).symm φ'⁻¹) with hf₀
  have hmod : (QuotientGroup.mk f₀ : Surface.Mod Sg.orientation (∅ : Set S)) =
      QuotientGroup.mk (fa * fb) := by
    refine (modEquivOtherOfDiffeomorph Φ hΦ).injective ?_
    show modEquivOther oT (modCongr Φ hΦ (QuotientGroup.mk f₀)) = _
    rw [modCongr_mk, modEquivOther_mk, hf₀, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    refine (map_inv (MappingClassGroup.mk T.orientation ∅) φ').trans (inv_injective ?_)
    rw [inv_inv, ← map_inv, QuotientGroup.mk_mul, mul_inv_rev, map_mul, hma, hmb]
    exact hφ'
  -- back to the curves
  have back : ∀ {u : Set S} {x : SimpleClosedCurve (𝓡 2) T.carrier}
      {f : diffeoGroup Sg.orientation (∅ : Set S)} {θ : HomeoMod Sg.orientation (∅ : Set S)},
      IsPositiveDehnTwist Sg.orientation ∅ (Φ ⁻¹' x.range) (QuotientGroup.mk f) →
      IsotopicWithCompactSupport (Φ.toHomeomorph '' u) x.range →
      IsLeftDehnTwist Sg.orientation u θ →
      θ = QuotientGroup.mk (Subgroup.inclusion (diffeoGroup_le_homeoGroup ∅) f) := by
    intro u x f θ hf hiso hθ
    refine hθ.eq_of_isotopic (c' := Φ ⁻¹' x.range)
      ⟨1, Subgroup.inclusion (diffeoGroup_le_homeoGroup ∅) f, f, _, rfl, hf, image_id _, by simp⟩ ?_
    have := IsotopicWithCompactSupport.image hiso Φ.toHomeomorph.symm
    rwa [← image_comp, Φ.toHomeomorph.symm_comp_self, image_id,
      Homeomorph.image_symm] at this
  refine ⟨Subgroup.inclusion (diffeoGroup_le_homeoGroup ∅) f₀, ?_, ?_⟩
  · rw [back hfa hca hφ, back hfb hdb hψ, ← QuotientGroup.mk_mul]
    exact HomeoMod.mk_eq_mk_of_mod rfl rfl hmod
  · -- the images
    have hdb' := IsotopicWithCompactSupport.image hdb Φ.toHomeomorph.symm
    have hcoe : ∀ z, (f₀ : S ≃ₜ S) z = Φ.symm ((φ' : T.carrier ≃ₜ T.carrier).symm (Φ z)) :=
      fun z => rfl
    have hA := IsotopicWithCompactSupport.image hca
      ((φ' : T.carrier ≃ₜ T.carrier).symm.trans Φ.toHomeomorph.symm)
    rw [← image_comp, Φ.toHomeomorph.symm_comp_self, image_id] at hdb'
    rw [← image_comp, show (((φ' : T.carrier ≃ₜ T.carrier).symm.trans Φ.toHomeomorph.symm) ∘
        Φ.toHomeomorph : S → S) = (f₀ : S ≃ₜ S) from funext fun z => (hcoe z).symm] at hA
    refine hA.trans ?_
    rw [← him, show ((φ' : T.carrier ≃ₜ T.carrier).symm.trans Φ.toHomeomorph.symm : _ → S) =
      Φ.toHomeomorph.symm ∘ (φ' : T.carrier ≃ₜ T.carrier).symm from rfl, image_comp,
      LeftInverse.image_image (φ' : T.carrier ≃ₜ T.carrier).symm_apply_apply]
    exact hdb'.symm

end FurtherProofs.DInvariant.Surface
