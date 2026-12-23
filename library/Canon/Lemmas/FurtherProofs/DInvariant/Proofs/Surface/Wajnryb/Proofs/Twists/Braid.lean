import Canon.Bridge.Proofs.Surface.DehnLickorish.Transversality
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Twists
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Twists.Crossing

/-!
# The braid relation

Of two smooth curves `a` and `b` meeting transversely in one point, the band about `b` that runs
along `a` and the band about `a` that runs along `b` have opposite orientations, and the twists
along them carry `a` and `b` to one curve up to isotopy.  So the product of the two twists carries
`a` to `b`, which is the braid relation.  Curves crossing once are isotopic to such curves.

## Main results

* `FurtherProofs.DInvariant.Surface.twistClass_braid`: the relation on a model surface.
* `FurtherProofs.DInvariant.Surface.IsLeftDehnTwist.braid`: the relation for twists about curves
  crossing once. -/

open Set Function

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.Surface

open _root_.Surface

open FurtherProofs.DInvariant

open _root_.Canon

open Canon.Skein.Torus renaming planeManifoldOrientation → planeOr

variable {T : ClosedOrientedManifold 2}

/-- A band preserves or reverses the orientation. -/
theorem isOrientationPreserving_or_neg {e : ℝ × ℝ → T.carrier} (he : IsAnnularBand (𝓡 2) e) :
    IsOrientationPreserving planeOr T.orientation e ∨
      IsOrientationPreserving planeOr (-T.orientation) e := by
  have h : ∀ o' : ManifoldOrientation (𝓡 2) T.carrier, PreservesOrientationAt planeOr o' e 0 →
      IsOrientationPreserving planeOr o' e := fun o' h0 q =>
    PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun y _ => (he.contMDiff.of_le (by simp)) y) (fun y _ => he.bijective_mfderiv y)
      (mem_univ 0) h0 (mem_univ q)
  exact (preservesOrientationAt_or_neg (o := planeOr) (o' := T.orientation) (f := e)
    (x := ((0, 0) : ℝ × ℝ)) (he.bijective_mfderiv _)).imp (h _) (h _)

/-- Two bands about two transverse curves, each running along the other curve and squeezed by the
same amount, do not both preserve one orientation. -/
theorem not_isOrientationPreserving_pair {o : ManifoldOrientation (𝓡 2) T.carrier}
    {a b : SimpleClosedCurve (𝓡 2) T.carrier} {β β' : ℝ × ℝ → T.carrier} {r : ℝ} (hr : 0 < r)
    (hβ : IsAnnularBand (𝓡 2) β) (hβ0 : ∀ x, β (x, 0) = b x)
    (hβs : ∀ s, β (0, s) = a (squeezeLine r s))
    (hβ' : IsAnnularBand (𝓡 2) β') (hβ'0 : ∀ x, β' (x, 0) = a x)
    (hβ's : ∀ s, β' (0, s) = b (squeezeLine r s))
    (hp : IsOrientationPreserving planeOr o β) : ¬ IsOrientationPreserving planeOr o β' := by
  intro hp'
  set κ := Real.pi / (2 * r) with hκdef
  have hκ : κ ≠ 0 := by positivity
  have key : ∀ (γ : ℝ × ℝ → T.carrier) (_ : IsAnnularBand (𝓡 2) γ)
      (x y : SimpleClosedCurve (𝓡 2) T.carrier), (∀ t, γ (t, 0) = y t) →
      (∀ s, γ (0, s) = x (squeezeLine r s)) →
      y.velocity 0 = Transversality.bandDiff γ ((1 : ℝ), (0 : ℝ)) ∧
        x.velocity 0 = Transversality.bandDiff γ ((0 : ℝ), κ) := by
    intro γ hγ x y hy hx
    refine ⟨Transversality.velocity_eq_bandDiff hγ (z := fun t => (t, (0 : ℝ))) rfl
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
      (.of_forall fun t => by rw [hy, zero_add]),
      Transversality.velocity_eq_bandDiff hγ
        (z := fun t => ((0 : ℝ), Real.tan (t * Real.pi / (2 * r)))) (by simp) ?_ ?_⟩
    · have h1 : HasDerivAt (fun t : ℝ => t * Real.pi / (2 * r)) κ 0 := by
        simpa [hκdef] using ((hasDerivAt_id (0 : ℝ)).mul_const Real.pi).div_const (2 * r)
      have h2 : HasDerivAt Real.tan 1 ((0 : ℝ) * Real.pi / (2 * r)) := by
        rw [zero_mul, zero_div]
        simpa using Real.hasDerivAt_tan (x := 0) (by simp)
      simpa using (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (h2.comp (0 : ℝ) h1)
    · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with t ht
      rw [hx, squeezeLine_tan hr (by simpa [Real.dist_eq] using ht), zero_add]
  obtain ⟨h1, h2⟩ := key β hβ a b hβ0 hβs
  obtain ⟨h1', h2'⟩ := key β' hβ' b a hβ'0 hβ's
  let M : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (κ⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (κ • ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hM : Transversality.bandDiff β' = (Transversality.bandDiff β).comp M := by
    apply ContinuousLinearMap.ext
    rintro ⟨u, v⟩
    rw [show ((u, v) : ℝ × ℝ) = u • ((1 : ℝ), (0 : ℝ)) + (v / κ) • ((0 : ℝ), κ) by
        ext <;> simp [div_mul_cancel₀ v hκ],
      map_add, map_add, map_smul, map_smul, map_smul, map_smul, ← h1', ← h2', h1, h2,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    congr 3 <;> ext <;> simp [M, inv_mul_cancel₀ hκ]
  have hpt : β (0, 0) = β' (0, 0) := by
    rw [hβ0, hβ's, show squeezeLine r 0 = 0 by simp [squeezeLine]]
  have hd' := hp' (0, 0)
  have hd := hp (0, 0)
  rw [← hpt] at hd'
  change PreservesOrientation (Transversality.bandDiff β).toLinearMap _ _ at hd
  change PreservesOrientation (Transversality.bandDiff β').toLinearMap _ _ at hd'
  rw [hM] at hd'
  have hdet := (preservesOrientation_self_iff_det_pos M.toLinearMap _).1
    (PreservesOrientation.of_comp_left hd hd')
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two] at hdet
  simp [LinearMap.toMatrix_apply, M, hκ] at hdet
  linarith

/-- The twist class of a band about a curve is the class of the positive band about it, or its
inverse if the band reverses the orientation. -/
theorem twistClass_eq_or_inv {e β : ℝ × ℝ → T.carrier} (he : IsAnnularBand (𝓡 2) e)
    (hp : IsOrientationPreserving planeOr T.orientation e) (hβ : IsAnnularBand (𝓡 2) β)
    (hc : range (fun x : ℝ => β (x, 0)) = range fun x : ℝ => e (x, 0)) :
    (IsOrientationPreserving planeOr T.orientation β ∧
      Band.twistClass T.orientation hβ 1 = Band.twistClass T.orientation he 1) ∨
    IsOrientationPreserving planeOr (-T.orientation) β ∧
      Band.twistClass T.orientation hβ 1 = (Band.twistClass T.orientation he 1)⁻¹ := by
  rcases isOrientationPreserving_or_neg hβ with h | h
  · exact .inl ⟨h, DehnLickorish.twistClass_eq_of_range_core hβ he h hp hc 1⟩
  refine .inr ⟨h, ?_⟩
  have hx := Band.isAnnularBand_exchange_sides hβ
  rw [← DehnLickorish.twistClass_eq_of_range_core hx he
    (hβ.isOrientationPreserving_exchange_sides h)
      hp (by simpa using hc) 1,
    show Band.twistClass T.orientation hx 1 = Band.twistClass T.orientation hβ (-1) from
      congrArg _ (Subtype.ext (Homeomorph.ext (congrFun (Band.twist_exchange_sides hβ 1)))),
    eq_inv_iff_mul_eq_one, ← Band.twistClass_add, add_neg_cancel,
    Transitivity.twistClass_zero]

/-- **The braid relation** for the twists along positive bands about two curves meeting
transversely in one point. -/
theorem twistClass_braid {a b : SimpleClosedCurve (𝓡 2) T.carrier} (ht : a.IsTransverse b)
    (h1 : (a.range ∩ b.range).ncard = 1) {e e' : ℝ × ℝ → T.carrier}
    (he : IsAnnularBand (𝓡 2) e) (hp : IsOrientationPreserving planeOr T.orientation e)
    (hc : range (fun x : ℝ => e (x, 0)) = a.range) (he' : IsAnnularBand (𝓡 2) e')
    (hp' : IsOrientationPreserving planeOr T.orientation e')
    (hc' : range (fun x : ℝ => e' (x, 0)) = b.range) :
    Band.twistClass T.orientation he 1 * Band.twistClass T.orientation he' 1 *
        Band.twistClass T.orientation he 1 =
      Band.twistClass T.orientation he' 1 * Band.twistClass T.orientation he 1 *
        Band.twistClass T.orientation he' 1 := by
  obtain ⟨a', b', hra, hrb, h0, ht', hone⟩ := exists_shift_crossing ht h1
  rw [← hra] at hc
  rw [← hrb] at hc'
  obtain ⟨β, β', r, k, k', hr, hβ, -, hβ0, hβs, hβ', -, hβ'0, hβ's, hk, hk', heq⟩ :=
    exists_bands_twist_eq T.orientation isOpen_univ (subset_univ a'.range) (subset_univ b'.range)
      h0 ht' hone
  obtain ⟨K, hK, hKmk⟩ :=
    Transitivity.exists_mk_eq_one_of_isIsotopicToIdIn T.orientation hk
  obtain ⟨K', hK', hK'mk⟩ :=
    Transitivity.exists_mk_eq_one_of_isIsotopicToIdIn T.orientation hk'
  -- the product carrying the one curve to the other
  obtain ⟨φ, hφ, him⟩ : ∃ φ : markedDiffeomorphismGroup T.orientation (∅ : Set T.carrier),
      MappingClassGroup.mk T.orientation ∅ φ =
        (Band.twistClass T.orientation hβ' 1)⁻¹ * Band.twistClass T.orientation hβ 1 ∧
      (φ : T.carrier ≃ₜ T.carrier) '' a'.range = b'.range := by
    refine ⟨(Band.twistDiffeo T.orientation hβ' 1)⁻¹ * K'⁻¹ * K *
      Band.twistDiffeo T.orientation hβ 1, ?_, ?_⟩
    · rw [map_mul, map_mul, map_mul, map_inv, map_inv, hKmk, hK'mk, inv_one, mul_one, mul_one]
      rfl
    · show (fun z => (Band.twistDiffeo T.orientation hβ' 1 : T.carrier ≃ₜ T.carrier).symm
        ((K' : T.carrier ≃ₜ T.carrier).symm
          ((K : T.carrier ≃ₜ T.carrier) (Band.twist β 1 z)))) '' a'.range = b'.range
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
  -- conjugation by it carries the one twist to the other
  have hconj := Band.conj_twistClass T.orientation he 1 φ
  rw [hφ, DehnLickorish.twistClass_eq_of_range_core (he.comp_diffeomorphism φ.2.1) he'
    (φ.2.2.1.comp hp (φ.2.1.1.mdifferentiable (by simp)) (he.contMDiff.mdifferentiable (by simp)))
    hp' (by rw [hc', ← him, ← hc, ← range_comp]; rfl) 1] at hconj
  have hcβ : range (fun x : ℝ => β (x, 0)) = range fun x : ℝ => e' (x, 0) := by
    rw [hc']; exact congrArg range (funext hβ0)
  have hcβ' : range (fun x : ℝ => β' (x, 0)) = range fun x : ℝ => e (x, 0) := by
    rw [hc]; exact congrArg range (funext hβ'0)
  set A := Band.twistClass T.orientation he 1
  set B := Band.twistClass T.orientation he' 1
  rcases twistClass_eq_or_inv he' hp' hβ hcβ with ⟨hpβ, hB⟩ | ⟨hpβ, hB⟩ <;>
    rcases twistClass_eq_or_inv he hp hβ' hcβ' with ⟨hpβ', hA⟩ | ⟨hpβ', hA⟩
  · exact absurd hpβ' (not_isOrientationPreserving_pair hr hβ hβ0 hβs hβ' hβ'0 hβ's hpβ)
  · rw [hA, hB, inv_inv] at hconj
    calc A * B * A = A * B * A * (A * B)⁻¹ * (A * B) := (inv_mul_cancel_right _ _).symm
      _ = B * A * B := by rw [hconj, mul_assoc]
  · rw [hA, hB] at hconj
    calc A * B * A = B * A * (A⁻¹ * B⁻¹ * A * (A⁻¹ * B⁻¹)⁻¹) := by group
      _ = B * A * B := by rw [hconj]
  · exact absurd hpβ' (not_isOrientationPreserving_pair hr hβ hβ0 hβs hβ' hβ'0 hβ's hpβ)

variable {S : Type*} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {g : ℕ}

/-- Left-handed Dehn twists about simple closed curves crossing once satisfy the braid
relation. -/
theorem IsLeftDehnTwist.braid [CompactSpace S] {Sg : ClosedOriented S g} {c d : Set S}
    {φ ψ : HomeoMod Sg.orientation (∅ : Set S)} (hφ : IsLeftDehnTwist Sg.orientation c φ)
    (hψ : IsLeftDehnTwist Sg.orientation d ψ) (hc : IsSimpleClosedCurve c)
    (hd : IsSimpleClosedCurve d) (h : CrossOnce c d) : φ * ψ * φ = ψ * φ * ψ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨T, Φ, hΦ, hT⟩ := Sg.exists_model_other
  have : ConnectedSpace T.carrier := hT.connectedSpace
  obtain ⟨a, b, ht, h1, hca, hdb⟩ := exists_isTransverse_of_crossOnce
    (Manifold.Orientation.ofOther T.orientation) (hc.image Φ.toHomeomorph.isEmbedding)
    (hd.image Φ.toHomeomorph.isEmbedding) ((crossOnce_image_homeomorph Φ.toHomeomorph).2 h)
  -- the twists about the smooth curves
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
  have hmod : (QuotientGroup.mk (fa * fb * fa) : Surface.Mod Sg.orientation (∅ : Set S)) =
      QuotientGroup.mk (fb * fa * fb) := by
    refine inv_injective ((modEquivOtherOfDiffeomorph Φ hΦ).injective ?_)
    simp only [QuotientGroup.mk_mul, mul_inv_rev, map_mul, hma, hmb, ← mul_assoc]
    exact twistClass_braid ht h1 hea hpa hra heb hpb hrb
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
  rw [back hfa hca hφ, back hfb hdb hψ, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
    ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
  exact HomeoMod.mk_eq_mk_of_mod rfl rfl hmod

end FurtherProofs.DInvariant.Surface
