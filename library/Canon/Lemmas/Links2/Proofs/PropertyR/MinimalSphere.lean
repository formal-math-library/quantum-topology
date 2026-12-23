/-
The minimal surgery spheres of the proof of Property R are the official minimal reducing spheres.
-/
import Canon.Lemmas.Links2.Proofs.PropertyR.SurgerySphere
import Canon.Lemmas.Links2.Proofs.PropertyR.UnknotSphere
import Canon.Lemmas.Manifold3.CliffordCurveComplements
import Canon.Other.Proofs.Lemmas.Knot.Seifert.TubeGerm
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Assembly.Irreducible
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.SettingSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Radial.Scale
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingUnique

/-!
# Minimal surgery spheres

A minimal surgery sphere meets the new solid torus in the smallest number of meridian discs that
occurs among the smooth reducing spheres of all zero surgeries on the knot.  The official minimal
reducing spheres are compared with the reducing spheres of one filled manifold, smooth or not.  The
two notions agree: zero surgery on a knotted knot has no reducing spheres, and for the unknot both
numbers are one.

## Main results

* `Published2.Links.PropertyR.isMinimal_iff`: the minimal spheres are the official ones.
-/

open Set Metric Topology Canon Canon.PropertyR
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.PropertyR

attribute [local instance] finrank_real_complex_fact'

variable {K : Knot}

/-- A homeomorphism of a closed 3-manifold shrinks the closed solid torus inside an open one
towards the core. -/
theorem exists_homeomorph_shrink {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    {σ : Circle × ℂ → M} (hσ : IsOpenEmbedding σ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ E : M ≃ₜ M, ∀ z w, ‖w‖ ≤ 1 → E (σ (z, w)) = σ (z, r • w) := by
  let f : ℝ → ℝ := fun u => r + (1 - r) * Real.smoothTransition (u - 1)
  have hf : Continuous f := by fun_prop
  have hpos : ∀ u, 0 < f u := fun u =>
    add_pos_of_pos_of_nonneg hr (mul_nonneg (sub_nonneg.2 hr1) (Real.smoothTransition.nonneg _))
  have hmono : Monotone f := fun u v h => by
    have := Real.smoothTransition.monotone (sub_le_sub_right h 1)
    have := mul_le_mul_of_nonneg_left this (sub_nonneg.2 hr1)
    exact add_le_add_right this r
  obtain ⟨E, hE⟩ := Manifold3.exists_homeomorph_extend hσ
    (g := Prod.map id (radialScaleAbout 0 f)) (A := univ ×ˢ closedBall 0 2)
    (by unfold radialScaleAbout; fun_prop)
    (Function.bijective_id.prodMap (radialScaleAbout_bijective hf hpos hmono))
    (isCompact_univ.prod (isCompact_closedBall _ _)) fun q hq => by
      have h2 : 2 < ‖q.2‖ := not_le.1 fun h => hq ⟨mem_univ _, mem_closedBall_zero_iff.2 h⟩
      have : f (‖q.2‖ ^ 2) = 1 := by
        simp only [f, Real.smoothTransition.one_of_one_le (show 1 ≤ ‖q.2‖ ^ 2 - 1 by nlinarith)]
        ring
      exact Prod.ext rfl (by simp [radialScaleAbout, this])
  refine ⟨E, fun z w hw => ?_⟩
  have : f (‖w‖ ^ 2) = r := by
    simp only [f, Real.smoothTransition.zero_of_nonpos
      (show ‖w‖ ^ 2 - 1 ≤ 0 by nlinarith [norm_nonneg w])]
    ring
  rw [hE]
  simp [radialScaleAbout, this]

/-- Two surgeries on one knot along tubes of framing zero give homeomorphic manifolds, and the
homeomorphism carries meridian discs of the first new solid torus to those of the second. -/
theorem exists_homeomorph_surgered (S T : SurgerySphere K) :
    ∃ (h : T.surgered.carrier ≃ₜ S.surgered.carrier) (e : Circle ≃ Circle),
      ∀ z w, ‖w‖ ≤ 1 → ∃ w', h (T.newTube (z, w')) = S.newTube (e z, w) := by
  obtain ⟨Φ, R, δ, hΦ, -, hR, hδ, hΦT⟩ := T.seifert.exists_diffeomorph_germ S.seifert
  have hR0 : ∀ q : Circle × ℂ, (R q).2 = 0 ↔ q.2 = 0 := by
    rcases hR with rfl | rfl
    · exact fun _ => Iff.rfl
    · exact fun q => by simp [tubeReversal_apply]
  have hRex : ∀ q : Circle × ℂ, q.2 ≠ 0 → R (exchangeCircles q) = exchangeCircles (R q) := by
    rcases hR with rfl | rfl
    · exact fun _ _ => rfl
    · exact fun q hq => tubeReversal_exchangeCircles hq
  have hRe : ∃ e : Circle ≃ Circle, ∀ z w, ∃ w', ‖w'‖ = ‖w‖ ∧ R (z, w') = (e z, w) := by
    rcases hR with rfl | rfl
    · exact ⟨.refl _, fun z w => ⟨w, rfl, rfl⟩⟩
    · exact ⟨.inv _, fun z w => ⟨starRingEnd ℂ w, by simp, by simp [tubeReversal_apply]⟩⟩
  have hl : IsFramedLinkTubes (ManifoldOrientation.sphere 3) fun _ : Unit => S.tube ∘ R :=
    { tube := fun i => by
        rcases hR with rfl | rfl
        · exact S.gluing.link.tube i
        · exact (S.gluing.link.tube i).comp_tubeReversal
      disjoint := fun i j hij => absurd (Subsingleton.elim i j) hij
      finite := inferInstance }
  obtain ⟨σ, hσ⟩ := (T.gluing.comp_diffeomorph Φ hΦ).of_germ hl (δ := fun _ => δ) (fun _ => hδ)
    fun _ q hq => (hΦT q hq).symm
  obtain ⟨f, -, hf⟩ := hσ.exists_diffeomorph
    (S.gluing.precomp (fun _ => R) (fun _ => R) hl (fun _ => hR0) (fun _ => hR0) fun _ => hRex)
  -- near the core the diffeomorphism carries the one new solid torus to the other
  have hne : ∀ q : Circle × ℂ, q.2 ≠ 0 → ‖q.2‖ < δ → f (T.newTube q) = S.newTube (R q) :=
    fun q hq hqδ => by
      have h1 : T.tube (exchangeCircles q) = Φ.symm (S.tube (R (exchangeCircles q))) := by
        rw [← hΦT _ (by rwa [norm_exchangeCircles_snd]), Φ.symm_apply_apply]
      have h2 : S.tube (R (exchangeCircles q)) ∈ (⋃ _ : Unit, coreCircle (S.tube ∘ R))ᶜ := by
        rw [iUnion_const]
        exact (hl.tube ()).notMem (exchangeCircles_snd_ne_zero hq)
      rw [T.gluing.newTube_eq () hq, h1]
      refine (hf _ h2).trans ?_
      rw [hRex q hq, S.gluing.newTube_eq () (mt (hR0 q).1 hq)]
  have heq : ∀ z w, ‖w‖ < δ → f (T.newTube (z, w)) = S.newTube (R (z, w)) := fun z w hw => by
    rcases eq_or_ne w 0 with rfl | h0
    · have hF : Continuous fun w : ℂ => f (T.newTube (z, w)) := f.continuous.comp
        ((T.gluing.newTube_isOpenEmbedding ()).continuous.comp (by fun_prop))
      have hG : Continuous fun w : ℂ => S.newTube (R (z, w)) :=
        (S.gluing.newTube_isOpenEmbedding ()).continuous.comp (R.continuous.comp (by fun_prop))
      refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] 0)
        ((hF.tendsto 0).mono_left nhdsWithin_le_nhds)
        ((hG.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) hδ)] with w hw0 hwδ
      exact hne (z, w) hw0 (mem_ball_zero_iff.1 hwδ)
    · exact hne (z, w) h0 hw
  obtain ⟨E, hE⟩ := exists_homeomorph_shrink (S.gluing.newTube_isOpenEmbedding ())
    (r := min (δ / 2) 1) (by positivity) (min_le_right _ _)
  obtain ⟨e, he⟩ := hRe
  refine ⟨f.toHomeomorph.trans E.symm, e, fun z w hw => ?_⟩
  obtain ⟨w', hw', hR'⟩ := he z (min (δ / 2) 1 • w)
  refine ⟨w', E.symm_apply_eq.2 ?_⟩
  rw [hE _ _ hw, ← hR']
  refine heq z w' ?_
  rw [hw', norm_smul, Real.norm_of_nonneg (by positivity)]
  calc min (δ / 2) 1 * ‖w‖ ≤ δ / 2 * 1 := by gcongr; exact min_le_left _ _
    _ < δ := by linarith

/-- A surgery sphere meets the new solid torus in as many meridian discs as it has marks. -/
theorem meetsInDiscs_carrier (S : SurgerySphere K) :
    DehnFilling.MeetsInDiscs (solidTorus S) S.carrier S.marks.card :=
  ⟨Finset.univ ×ˢ S.marks, by simp, fun i x => (S.newTube_mem_iff x.2 x.1).trans (by simp)⟩

/-- In the manifold of one surgery sphere there is, for every other one that bounds no ball, an
official reducing sphere that meets the new solid torus in as many meridian discs. -/
theorem exists_isReducingSphere_meetsInDiscs (S : SurgerySphere K) {T : SurgerySphere K}
    (hT : T.IsReducing) : ∃ A : Set S.surgered.carrier, ThreeManifold.IsReducingSphere A ∧
      DehnFilling.MeetsInDiscs (solidTorus S) A T.marks.card := by
  obtain ⟨h, e, he⟩ := exists_homeomorph_surgered S T
  refine ⟨h '' T.carrier, ⟨⟨h ∘ T.collar, h.isOpenEmbedding.comp T.collar_isOpenEmbedding,
    range_comp h fun x => T.collar (x, 0)⟩, fun hb => hT ?_⟩,
    Finset.univ ×ˢ T.marks.map e.toEmbedding, by simp, fun i x => ?_⟩
  · have := ((ThreeManifold.boundsBall_iff (isTopologicalManifold_surgered S)).2 hb).image h.symm
    rwa [← image_comp, h.symm_comp_self, image_id] at this
  · obtain ⟨w, hw⟩ := he (e.symm x.2) x.1 (mem_closedBall_zero_iff.1 x.1.2)
    rw [e.apply_symm_apply] at hw
    rw [solidTorus, ← hw, h.injective.mem_set_image]
    exact (T.newTube_mem_iff _ w).trans (by simp)

/-- An official reducing sphere that meets the new solid torus in meridian discs meets it. -/
theorem ne_zero_of_meetsInDiscs (S : SurgerySphere K) {A : Set S.surgered.carrier} {m : ℕ}
    (hA : ThreeManifold.IsReducingSphere A) (hm : DehnFilling.MeetsInDiscs (solidTorus S) A m) :
    m ≠ 0 := by
  rintro rfl
  obtain ⟨⟨c, hc, rfl⟩, hb⟩ := hA
  obtain ⟨F, hF0, hF⟩ := hm
  have he : IsEmbedding fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => c (x, 0) :=
    hc.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  refine hb ((ThreeManifold.boundsBall_iff (isTopologicalManifold_surgered S)).1
    (boundsBall_of_disjoint_newCore (f := S.tube) S.seifert.1.isOpenEmbedding S.isOpenEmbedding_map
      S.image_map he.toHomeomorph.symm
      ⟨fun q => c (he.toHomeomorph.symm q.1, q.2), hc.comp
        (he.toHomeomorph.symm.isOpenEmbedding.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal),
        fun x => congrArg Subtype.val (he.toHomeomorph.apply_symm_apply x)⟩
      (disjoint_left.2 ?_)))
  rintro x hx ⟨z, rfl⟩
  have := (hF () (⟨0, by simp⟩, z)).1 hx
  simp [Finset.card_eq_zero.1 hF0] at this

/-- **The minimal surgery spheres are the official minimal reducing spheres**, for all surgery
spheres. -/
theorem isMinimal_iff (S : SurgerySphere K) :
    S.IsMinimal ↔ DehnFilling.IsMinimalReducingSphere (solidTorus S) S.carrier := by
  constructor
  · rintro ⟨hS, hmin⟩
    refine ⟨(isReducing_iff S).1 hS, _, meetsInDiscs_carrier S, fun A m hA hm => ?_⟩
    -- a knot with a reducing sphere is unknotted, so it has one with a single mark
    have hK : IsUnknotInSphere K.1.sphereImage := by
      by_contra hK
      exact hS ((S.isZeroSurgery.isIrreducible_of_not_isUnknotInSphere
        (Link.IsKnot.isTameKnot_sphereImage K.2) hK).2 S.carrier ⟨S.homeomorphSphere⟩
          S.isTwoSided_carrier)
    obtain ⟨T, hT, hT1⟩ := exists_isReducing_card_marks_eq_one hK S.seifert
    exact (hT1 ▸ hmin T hT).trans (Nat.one_le_iff_ne_zero.2 (ne_zero_of_meetsInDiscs S hA hm))
  · rintro ⟨hS, n, ⟨F, rfl, hF⟩, hmin⟩
    obtain ⟨G, hG, hSG⟩ := meetsInDiscs_carrier S
    obtain rfl : F = G := Finset.ext fun p =>
      (hF p.1 (⟨0, by simp⟩, p.2)).symm.trans (hSG p.1 (⟨0, by simp⟩, p.2))
    refine ⟨(isReducing_iff S).2 hS, fun T hT => hG ▸ ?_⟩
    obtain ⟨A, hA, hm⟩ := exists_isReducingSphere_meetsInDiscs S hT
    exact hmin A _ hA hm

end Published2.Links.PropertyR
