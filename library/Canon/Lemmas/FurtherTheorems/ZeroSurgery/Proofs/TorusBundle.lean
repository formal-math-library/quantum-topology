/-
A torus bundle with the first homology of the circle is the zero surgery on a fibred knot.
-/
import Canon.Lemmas.Checks.AlexanderZeroSurgery
import Canon.Lemmas.FloerTheory.PoincareTopology.Proofs.Tube
import Canon.Lemmas.Knot.GenusOneFibred.Proofs.Classification
import Canon.Lemmas.Knot.TorusKnotReflect
import Canon.Lemmas.Manifold.Orientation.DiffeomorphSign
import Canon.Lemmas.Manifold3.OrientedSurgeryMirror
import Canon.Lemmas.Manifold3.TorusKnotSurgery.Unoriented
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.FibredSurgery
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.FigureEightFibred
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.SurfaceType
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.TorusMatrix
import Canon.Port.Manifold.Diffeomorph.Proofs

/-!
# Torus bundles as zero surgeries

The zero surgeries on the trefoil and on the figure-eight knot are the torus bundles of the
matrices of these knots.  Every closed oriented torus bundle over the circle with infinite cyclic
first homology is one of them, or the mirror image of one.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_fibredKnot_of_torusBundle`
-/

open scoped Manifold ContDiff MatrixGroups
open Metric Matrix Topology TorusBundle

namespace FurtherTheorems.ZeroSurgery

open Knot.GenusOneFibred in
/-- **The group of the zero surgery on a knot with a once-punctured torus as fibre.**  If the group
of a knot with its peripheral subgroup is the mapping torus group of a product of twists, the group
of the zero surgery is mapped onto that of the torus bundle of the matrix of this product. -/
theorem exists_surjective_deck
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {x : K.complement} {μ ℓ : FundamentalGroup K.complement x} (hp : Knot.IsPeripheralPair K μ ℓ)
    {w : FreeGroup (Fin 2)}
    (e : MappingTorusGroup (twistAction w) ≃* FundamentalGroup K.complement x)
    (he : (peripheral (twistAction w)).map e.toMonoidHom = Subgroup.closure {μ, ℓ}) :
    ∃ T : Knot.Tube K, T.IsZeroFramed ∧ T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      ∀ {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
        [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N},
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => 0) (fun _ => 1)
          oN → ∃ (y : N) (Φ : FundamentalGroup N y →* Deck (twistMatrix w)),
            Function.Surjective Φ := by
  obtain ⟨T, hT, hTo, γ, rfl, rfl⟩ := hp
  refine ⟨T, hT, hTo, fun {N} _ _ _ oN hs => ?_⟩
  have hY : Manifold3.IsIntegralHomologySphere (𝓡 3)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
    ⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance,
      Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace ULift.moduleEquiv⟩
  obtain ⟨-, -, -, -, -, hab, i, -, hi, hker⟩ := Checks.AlexanderZeroSurgery.exists_surgery hY hT hs
  set A := twistMatrix w with hA
  -- the homomorphism of the mapping torus group
  let t : FreeGroup (Fin 2) →* Deck A := MonoidHom.mk' (fun v => ⟨(abelianMap v).toAdd, 0⟩)
    fun u v => by rw [map_mul, toAdd_mul, Deck.translation_mul]
  obtain ⟨f, hf, hf1⟩ := exists_monoidHom (φ := twistAction w) t ⟨0, 1⟩ fun v => by
    rw [mul_inv_eq_iff_eq_mul]
    show (⟨0, 1⟩ : Deck A) * ⟨_, 0⟩ = ⟨(abelianMap (twistAction w v)).toAdd, 0⟩ * ⟨0, 1⟩
    rw [toAdd_abelianMap_twistAction]
    exact Deck.generator_mul_translation _
  have hfs : Function.Surjective f := fun g => by
    refine ⟨SemidirectProduct.inl (FreeGroup.of 0 ^ g.vec 0 * FreeGroup.of 1 ^ g.vec 1) *
      stableLetter _ ^ g.deg, ?_⟩
    rw [map_mul, map_zpow, hf, hf1]
    refine Eq.trans ?_ (Deck.eq_translation_mul_zpow g).symm
    congr 1
    refine Deck.ext (funext fun j => ?_) rfl
    show (abelianMap (FreeGroup.of 0 ^ g.vec 0 * FreeGroup.of 1 ^ g.vec 1)).toAdd j = g.vec j
    fin_cases j <;> simp [abelianMap]
  let P := FundamentalGroup.fundamentalGroupMulEquivOfPath γ
  let F : FundamentalGroup K.complement (T.basePoint 0) →* Deck A :=
    f.comp (P.trans e.symm).toMonoidHom
  have hFs : Function.Surjective F := hfs.comp (P.trans e.symm).surjective
  have hF : F (T.parallelClass 0) = 1 := by
    let d : Deck A →* Multiplicative ℤ :=
      MonoidHom.mk' (fun h => Multiplicative.ofAdd h.deg) fun a b => by rw [Deck.deg_mul]; rfl
    have h0 : (F (T.parallelClass 0)).deg = 0 := by
      have h := congrArg (Abelianization.lift (d.comp F)) hab
      rw [Abelianization.lift_apply_of, map_one] at h
      exact congrArg Multiplicative.toAdd h
    have hle : peripheral (twistAction w) ≤ (Subgroup.zpowers (⟨0, 1⟩ : Deck A)).comap f := by
      refine (Subgroup.closure_le _).2 ?_
      rintro _ (rfl | rfl)
      · refine ⟨0, (zpow_zero _).trans (Eq.trans ?_ (hf _).symm)⟩
        refine Deck.ext (funext fun j => ?_) rfl
        show (0 : ℤ) = (abelianMap boundaryWord).toAdd j
        simp [abelianMap, boundaryWord]
      · exact ⟨1, (zpow_one _).trans hf1.symm⟩
    obtain ⟨m, hm, hme⟩ : P (T.parallelClass 0) ∈
        (peripheral (twistAction w)).map e.toMonoidHom :=
      he ▸ Subgroup.subset_closure (Or.inr rfl)
    obtain ⟨j, hj⟩ := hle hm
    have h1 : F (T.parallelClass 0) = ⟨0, 1⟩ ^ j := by
      refine Eq.trans ?_ hj.symm
      show f (e.symm (P (T.parallelClass 0))) = f m
      rw [← hme]
      exact congrArg f (e.symm_apply_apply m)
    rw [h1, Deck.deg_zpow, mul_one] at h0
    rw [h1, h0, zpow_zero]
  refine ⟨_, (FundamentalGroup.map i (T.basePoint 0)).liftOfSurjective hi ⟨F, ?_⟩, fun g => ?_⟩
  · rw [hker]
    exact Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 hF)
  · obtain ⟨a, rfl⟩ := hFs g
    exact ⟨FundamentalGroup.map i _ a, MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _⟩

open Knot.GenusOneFibred in
/-- **The zero surgery on a fibred knot of genus one** is the torus bundle of its monodromy. -/
theorem exists_isPresentation_zeroSurgery
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : Knot.IsFibred K) (hg : Knot.genus K = 1) {x : K.complement}
    {μ ℓ : FundamentalGroup K.complement x} (hp : Knot.IsPeripheralPair K μ ℓ)
    {w : FreeGroup (Fin 2)}
    (e : MappingTorusGroup (twistAction w) ≃* FundamentalGroup K.complement x)
    (he : (peripheral (twistAction w)).map e.toMonoidHom = Subgroup.closure {μ, ℓ}) :
    ∃ T : Knot.Tube K, T.IsZeroFramed ∧ ∃ (N : Type) (_ : TopologicalSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N)
      (oN : Manifold.Orientation (𝓡 3) N) (q : (Circle × Circle) × ℝ → N),
      Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => 0) (fun _ => 1)
        oN ∧ MappingTorusB.IsPresentation
          (Manifold3.torusAutomorphism (twistMatrix w)).toHomeomorph q := by
  obtain ⟨T, hT, hTo, H⟩ := exists_surjective_deck hp e he
  obtain ⟨N, _, _, _, oN, hs⟩ := Manifold3.exists_isOrientedDehnSurgery_sphere T hTo
    (p := fun _ => 0) (q := fun _ => 1) fun _ => isCoprime_one_right
  have hW := Manifold3.TorusKnotSurgery.isDehnSurgery_of_isOrientedDehnSurgery hs
  obtain ⟨_, _⟩ := hW.compactSpace_and_t2Space
  have := hs.pathConnectedSpace_of_sphere
  obtain ⟨F, S, hF, hFg, hS⟩ := hW.exists_isCappedOff hT
  obtain ⟨-, p, z, hp', -⟩ := exists_isFiberBundle_of_isFibred hK hF hFg hS
  obtain ⟨A, q, hq⟩ := exists_isPresentation_torusAutomorphism oN
    (isOfType_of_isSurfaceOfType (hg ▸ isSurfaceOfType_of_isCappedOff hW hFg hS)) hp'
  obtain ⟨y, Φ, hΦ⟩ := H hs
  obtain ⟨E⟩ := hs.nonempty_abelianization_mulEquiv_zmod
    (T.isZeroFramed_iff_forall_hasFraming_zero.1 hT 0) y
  have htr := trace_eq_one_or_three hq E
  have hc := isQuotientCoveringMap_deck isOpenQuotientMap_torusProj torusProj_eq_iff
    (torusAutomorphism_torusProj A) hq
  obtain ⟨v, hv⟩ := hc.toIsQuotientMap.surjective y
  obtain ⟨P, hP⟩ := exists_conj_of_surjective (A := A) (B := twistMatrix w)
    (by rcases htr with h | h <;> rw [h] <;> decide)
    (φ := Φ.comp ((hc.fundamentalGroupEquiv ⟨v, hv⟩).trans
      (MulEquiv.inv' (Deck A)).symm).symm.toMonoidHom) (hΦ.comp (MulEquiv.surjective _))
  obtain ⟨r, hr⟩ := exists_isPresentation_of_conj hq hP
  exact ⟨T, hT, N, _, _, _, oN, r, hs, hr⟩

/-- A closed oriented manifold that is homeomorphic to the zero surgery on a fibred knot of genus
one is the zero surgery on this knot or on its mirror image. -/
theorem exists_fibredKnot_of_homeomorph {M N : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {oN : Manifold.Orientation (𝓡 3) N} (φ : N ≃ₜ M)
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
    (hT : T.IsZeroFramed) (hK : Knot.IsFibred K) (hg : Knot.genus K = 1)
    (hs : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => 0)
      (fun _ => 1) oN) :
    ∃ (J : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Knot.Tube J),
      T.IsZeroFramed ∧ Knot.IsFibred J ∧ Knot.genus J = 1 ∧
      Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => 0) (fun _ => 1)
        o := by
  have : T2Space N := φ.symm.t2Space
  have : CompactSpace N := φ.symm.compactSpace
  have : ConnectedSpace N := φ.symm.surjective.connectedSpace φ.symm.continuous
  obtain ⟨D⟩ := Canon.Port.nonempty_diffeomorph_of_homeomorph_proved ⟨oN⟩ ⟨o⟩ ⟨φ⟩
  rcases oN.preserves_or_neg_of_diffeomorph o D with h | h
  all_goals have h' := FloerTheory.PoincareTopology.isOrientedDehnSurgery_of_diffeomorph hs D h
  · exact ⟨K, T, hT, hK, hg, h'⟩
  · obtain ⟨Φ, hΦ, -⟩ := Knot.exists_reversing_diffeomorph_torusKnot_neg 1 1
      (by norm_num) (by norm_num)
    replace h' := h'.mapDiffeo_conj hΦ
    simp only [neg_zero, Manifold.Orientation.neg_neg] at h'
    exact ⟨K.mapDiffeo Φ, (T.mapDiffeo Φ).conj, (Knot.Tube.isZeroFramed_conj_iff _).2
      ((T.isZeroFramed_mapDiffeo_iff Φ).2 hT), (Knot.isFibred_mapDiffeo_iff K Φ).2 hK,
      (Knot.genus_mapDiffeo K Φ).trans hg, h'⟩

open Knot Knot.GenusOneFibred in
/-- The group of the trefoil with its peripheral subgroup is the mapping torus group of the trefoil
monodromy. -/
theorem exists_mulEquiv_trefoil (h : Int.gcd 3 2 = 1) :
    ∃ (x : (torusKnot 3 2 h).complement) (μ ℓ : FundamentalGroup (torusKnot 3 2 h).complement x)
      (e : MappingTorusGroup trefoilMonodromy ≃* FundamentalGroup (torusKnot 3 2 h).complement x),
      IsPeripheralPair (torusKnot 3 2 h) μ ℓ ∧
        (peripheral trefoilMonodromy).map e.toMonoidHom = Subgroup.closure {μ, ℓ} := by
  obtain ⟨x, μ, ℓ, ψ, hp, rfl | rfl, e, he⟩ := exists_mulEquiv_of_isFibreSurface
    (TrefoilFibre.isFibreSurface_closedFibre h 1) (Milnor.isOfType_closedFibre 1)
  · exact ⟨x, μ, ℓ, e, hp, he⟩
  · obtain ⟨x₈, μ₈, ℓ₈, e₈, hp₈, he₈⟩ := exists_mulEquiv_figureEight
    refine absurd ?_ (not_isotopicB_figureEight_torusKnot h)
    rcases isotopicB_of_coarseEquivalent figureEight_isotopic_reverse
      (coarseEquivalent_of_monodromy hp hp₈ e he e₈ he₈) with h | h
    · exact h.symm
    · exact (h.trans figureEight_isotopic_mirror.toSphere.symm).symm

/-- **Torus bundles with the first homology of the circle are zero surgeries.**  A closed oriented
three-manifold that is a bundle of tori over the circle and has infinite cyclic first homology is
the zero surgery on a fibred knot of genus one in the 3-sphere. -/
theorem exists_fibredKnot_of_torusBundle {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) {F : Type*} [TopologicalSpace F]
    (hF : Surface.IsOfType F 1 0 0) {p : C(M, Circle)} (hp : Bundle.IsFiberBundle F p) {x₀ : M}
    (E : Abelianization (FundamentalGroup M x₀) ≃* Multiplicative ℤ) :
    ∃ (J : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Knot.Tube J),
      T.IsZeroFramed ∧ Knot.IsFibred J ∧ Knot.genus J = 1 ∧
      Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => 0) (fun _ => 1)
        o := by
  obtain ⟨A, q, hq⟩ := exists_isPresentation_torusAutomorphism o hF hp
  obtain ⟨g, hg⟩ := Knot.GenusOneFibred.exists_conj_eq_model A (trace_eq_one_or_three hq E)
  have hgl : SpecialLinearGroup.toGL g * SpecialLinearGroup.toGL A * (SpecialLinearGroup.toGL g)⁻¹ =
      SpecialLinearGroup.toGL (g * A * g⁻¹) := by simp
  have h32 : Int.gcd 3 2 = 1 := by decide
  rcases or_assoc.2 hg with hg | hg
  · obtain ⟨x, μ, ℓ, e, hp, he⟩ := exists_mulEquiv_trefoil h32
    obtain ⟨T, hT, N, _, _, _, oN, r, hs, hr⟩ := exists_isPresentation_zeroSurgery
      (Knot.TrefoilFibre.isFibreSurface_closedFibre h32 1).isFibred
      (Knot.TrefoilFibre.genus_torusKnot_three_two h32) hp e he
    obtain ⟨q', hq'⟩ := exists_isPresentation_of_conj hq (P := SpecialLinearGroup.toGL g)
      (hg.imp (fun h => by rw [hgl, h]) fun h => by rw [hgl, h, map_inv])
    exact exists_fibredKnot_of_homeomorph o (hr.homeomorph hq') hT
      (Knot.TrefoilFibre.isFibreSurface_closedFibre h32 1).isFibred
      (Knot.TrefoilFibre.genus_torusKnot_three_two h32) hs
  · obtain ⟨x, μ, ℓ, e, hp, he⟩ := Knot.GenusOneFibred.exists_mulEquiv_figureEight
    obtain ⟨T, hT, N, _, _, _, oN, r, hs, hr⟩ := exists_isPresentation_zeroSurgery
      isFibred_figureEight genus_figureEight hp e he
    obtain ⟨q', hq'⟩ := exists_isPresentation_of_conj hq (P := SpecialLinearGroup.toGL g)
      (.inl (by rw [hgl, hg]))
    exact exists_fibredKnot_of_homeomorph o (hr.homeomorph hq') hT isFibred_figureEight
      genus_figureEight hs

end FurtherTheorems.ZeroSurgery
