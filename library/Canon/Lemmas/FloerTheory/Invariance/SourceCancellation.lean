/-
A chain map out of a complex with cancelling pairs is an isomorphism on homology in every flavour.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangular.LevelMatching
import Canon.Lemmas.FloerTheory.Invariance.TriangularCone

/-!
# Chain maps out of complexes with more generators

This is the algebra of a death of two crossings on the levels of each flavour.  Let the generators
of the source of a chain map be split into a set `A` and a set `Q`.  If the block out of `A` made
of the map and of the differential into `Q` is bijective on levels, the map induces an
isomorphism on homology.  The block is bijective when its leading coefficients are units and its
other steps make no cycle (Ozsváth and Szabó, *Holomorphic disks and topological invariants for
closed three-manifolds*, Section 9).

## Main definitions

* `FloerTheory.sourceBlockCoeff f c' h`: the coefficients of the block out of `A`.

## Main results

* `FloerTheory.nonempty_linearEquiv_of_sourceBlockBijective`: a bijective block gives an
  isomorphism.
* `FloerTheory.nonempty_linearEquiv_of_sourceMatching_zero`,
  `FloerTheory.nonempty_linearEquiv_of_sourceMatching`: the same from a matching without cycles.
-/

open HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis FloerAnalysis.FlavourLevels
open scoped Polynomial

noncomputable section

namespace FloerTheory

variable {R : Type*} [CommRing R] {G G' A Q : Type*} {c : G → G → ℤ → R} {c' : G' → G' → ℤ → R}
  {f : G' → G → ℤ → R} {h : A ⊕ Q ≃ G'} {L : Set ℤ}

/-- The coefficients of the block out of `A` of the map `f` to the target together with the
differential `c'` into the generators in `Q`. -/
def sourceBlockCoeff (f : G' → G → ℤ → R) (c' : G' → G' → ℤ → R) (h : A ⊕ Q ≃ G') :
    A → G ⊕ Q → ℤ → R :=
  fun a => Sum.elim (fun x => f (h (.inl a)) x) fun q => c' (h (.inl a)) (h (.inr q))

/-- The coefficients of the block vanish for negative multiplicities. -/
theorem sourceBlockCoeff_neg (hf : ∀ x y n, n < 0 → f x y n = 0)
    (hc' : ∀ x y n, n < 0 → c' x y n = 0) :
    ∀ a b n, n < 0 → sourceBlockCoeff f c' h a b n = 0 := by
  rintro a (x | q) n hn
  exacts [hf _ _ _ hn, hc' _ _ _ hn]

/-- The sums of the block are finite when those of its parts are. -/
theorem isSummable_sourceBlockCoeff (hf : IsSummable f L) (hc' : IsSummable c' L) :
    IsSummable (sourceBlockCoeff f c' h) L := by
  rintro a (x | q) i hi
  exacts [hf _ _ i hi, hc' _ _ i hi]

/-- The block has finite support when its parts have. -/
theorem hasFiniteSupport_sourceBlockCoeff (hf : HasFiniteSupport f) (hc' : HasFiniteSupport c') :
    HasFiniteSupport (sourceBlockCoeff f c' h) where
  neg := sourceBlockCoeff_neg hf.neg hc'.neg
  finite := by
    rintro a (x | q)
    exacts [hf.finite _ _, hc'.finite _ _]

/-- On the levels of a flavour `U` commutes with the differential. -/
private theorem commute_lowerLevel [Finite G] (F : Flavour) (hcF : IsSummable c F.levels)
    (hc : ∀ x y n, n < 0 → c x y n = 0) :
    Commute (lowerLevel R G F.levels) (levelDifferential c F.levels) := by
  refine LinearMap.ext fun v => ?_
  change lowerLevel R G F.levels (levelMap c F.levels v) =
    levelMap c F.levels (lowerLevel R G F.levels v)
  exact lowerLevel_levelMap F hcF hc v

/-- **A bijective block out of the source gives an isomorphism of homology over the
polynomials.** -/
theorem nonempty_linearEquiv_of_sourceBlockBijective [Finite G] [Finite A] [Finite Q]
    (F : Flavour) (h : A ⊕ Q ≃ G') (hc : ∀ x y n, n < 0 → c x y n = 0)
    (hc' : ∀ x y n, n < 0 → c' x y n = 0) (hf : ∀ x y n, n < 0 → f x y n = 0)
    (hcF : IsSummable c F.levels) (hcF' : IsSummable c' F.levels) (hfF : IsSummable f F.levels)
    (hsq' : ∀ w, levelMap c' F.levels (levelMap c' F.levels w) = 0)
    (hchain : ∀ v, levelMap c F.levels (levelMap f F.levels v) =
      levelMap f F.levels (levelMap c' F.levels v))
    (hbij : Function.Bijective (levelMap (sourceBlockCoeff f c' h) F.levels)) :
    Nonempty (levelHomology c' F.levels ≃ₗ[R[X]] levelHomology c F.levels) := by
  classical
  have : Finite G' := Finite.of_equiv _ h
  have hl : Function.Injective (Prod.map (h ∘ Sum.inl) id : A × F.levels → G' × F.levels) :=
    (h.injective.comp Sum.inl_injective).prodMap Function.injective_id
  have hr : Function.Injective (Prod.map (h ∘ Sum.inr) id : Q × F.levels → G' × F.levels) :=
    (h.injective.comp Sum.inr_injective).prodMap Function.injective_id
  let j : (A × F.levels →₀ R) →ₗ[R] (G' × F.levels →₀ R) :=
    Finsupp.lmapDomain R R (Prod.map (h ∘ Sum.inl) id)
  let π : (G' × F.levels →₀ R) →ₗ[R] (Q × F.levels →₀ R) := Finsupp.lcomapDomain _ hr
  have hb : IsSummable (sourceBlockCoeff f c' h) F.levels := isSummable_sourceBlockCoeff hfF hcF'
  have key : ∀ v, coneFst R G Q _ (levelMap (sourceBlockCoeff f c' h) F.levels v) =
      levelMap f F.levels (j v) ∧ coneSnd R G Q _ (levelMap (sourceBlockCoeff f c' h) F.levels v) =
        π (levelMap c' F.levels (j v)) := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha.1, hb.1, ha.2, hb.2]; exact ⟨trivial, trivial⟩
    | single p r =>
      obtain ⟨a, i⟩ := p
      constructor <;> refine Finsupp.ext fun ⟨y, k⟩ => ?_ <;>
        simp [j, π, levelMap_single_apply hb, levelMap_single_apply hfF,
          levelMap_single_apply hcF', sourceBlockCoeff, Prod.map]
  have hU := commute_lowerLevel (R := R) F hcF hc
  have hU' := commute_lowerLevel (R := R) F hcF' hc'
  have hker : ∀ v, π v = 0 → v ∈ LinearMap.range j := fun v hv => by
    refine ⟨Finsupp.lcomapDomain (R := R) _ hl v, Finsupp.ext fun ⟨y, k⟩ => ?_⟩
    obtain ⟨a | q, rfl⟩ := h.surjective y
    · exact Finsupp.mapDomain_apply hl (Finsupp.lcomapDomain _ hl v) (a, k)
    · have hnot : (h (.inr q), k) ∉
          Set.range (Prod.map (h ∘ Sum.inl) id : A × F.levels → G' × F.levels) := by
        rintro ⟨⟨a, i⟩, e⟩
        exact Sum.inl_ne_inr (h.injective (congrArg Prod.fst e))
      exact (Finsupp.mapDomain_of_notMem_range _ _ hnot).trans
        (DFunLike.congr_fun hv (q, k)).symm
  have hprod : Function.Bijective
      ((levelMap f F.levels ∘ₗ j).prod (π ∘ₗ levelMap c' F.levels ∘ₗ j)) := by
    refine ⟨fun a b hab => hbij.1 (cone_ext ?_ ?_), fun y => ?_⟩
    · rw [(key a).1, (key b).1]
      exact congrArg Prod.fst hab
    · rw [(key a).2, (key b).2]
      exact congrArg Prod.snd hab
    · obtain ⟨t, ht⟩ := hbij.2 (coneInl R G Q _ y.1 + coneInr R G Q _ y.2)
      exact ⟨t, Prod.ext (by simp [← (key t).1, ht]) (by simp [← (key t).2, ht])⟩
  obtain ⟨hi, hs⟩ := FarFloer.Signs.bijective_homology_of_bijective_source_part j π hsq'
    (fun v => (hchain v).symm) hker hprod
  obtain ⟨Φ, hΦ⟩ := FloerAnalysis.PolynomialHomology.exists_map hU' hU (levelMap f F.levels)
    (fun v hv => by
      change levelMap c F.levels (levelMap f F.levels v) = 0
      rw [hchain, show levelMap c' F.levels v = 0 from hv, map_zero])
    (fun v => ⟨levelMap f F.levels v, hchain v⟩)
    (fun v _ => by rw [lowerLevel_levelMap F hfF hf, sub_self]; exact zero_mem _)
  refine ⟨LinearEquiv.ofBijective Φ
    ⟨(injective_iff_map_eq_zero Φ).2 fun a ha => ?_, fun b => ?_⟩⟩
  · obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq hU' a
    rw [hΦ] at ha
    exact (cycleClass_eq_zero hU').2 (hi v hv ((cycleClass_eq_zero hU).1 ha))
  · obtain ⟨w, hw, rfl⟩ := exists_cycleClass_eq hU b
    obtain ⟨v, hv, t, ht⟩ := hs w hw
    exact ⟨cycleClass hU' v hv, (hΦ _ _).trans (cycleClass_eq hU ⟨-t, by
      show levelMap c F.levels (-t) = _
      rw [map_neg, ht, neg_sub]⟩)⟩

/-- **Cancelling a matching in the source, on levels bounded below.**  The generators of the
source are a partner of each generator of the target and the pairs of `Q`, first to second; the
leading coefficients are units, and the other steps of multiplicity zero make no cycle. -/
theorem nonempty_linearEquiv_of_sourceMatching_zero [Finite G] [Finite Q]
    (e : G ⊕ (Q ⊕ Q) ≃ G') (hc : ∀ x y n, n < 0 → c x y n = 0)
    (hc' : ∀ x y n, n < 0 → c' x y n = 0) (hf : ∀ x y n, n < 0 → f x y n = 0)
    (hsq' : convolve c' c' = 0) (hcomm : convolve f c = convolve c' f)
    (hpartner : ∀ x, IsUnit (f (e (.inl x)) x 0))
    (hpair : ∀ q, IsUnit (c' (e (.inr (.inl q))) (e (.inr (.inr q))) 0))
    (hcycle : ∀ a, ¬ Relation.TransGen (fun a b : G ⊕ Q => b ≠ a ∧
      sourceBlockCoeff f c' ((Equiv.sumAssoc G Q Q).trans e) a b 0 ≠ 0) a a)
    {F : Flavour} (hF : BddBelow F.levels) :
    Nonempty (levelHomology c' F.levels ≃ₗ[R[X]] levelHomology c F.levels) := by
  have : Finite G' := Finite.of_equiv _ e
  have := ordConnected_levels F
  have hcF := isSummable_of_bddBelow hc hF
  have hcF' := isSummable_of_bddBelow hc' hF
  have hfF := isSummable_of_bddBelow hf hF
  have hneg : ∀ x y n, n < 0 → convolve c' c' x y n = 0 := fun x y n hn => by
    simp [convolve, Finset.Icc_eq_empty (by omega : ¬ (0 : ℤ) ≤ n)]
  have hneg₁ : ∀ x y n, n < 0 → convolve f c x y n = 0 := fun x y n hn => by
    simp [convolve, Finset.Icc_eq_empty (by omega : ¬ (0 : ℤ) ≤ n)]
  refine nonempty_linearEquiv_of_sourceBlockBijective F ((Equiv.sumAssoc G Q Q).trans e) hc hc' hf
    hcF hcF' hfF (fun w => ?_) (fun v => ?_)
    (bijective_levelMap_of_triangular_zero (e := Equiv.refl _)
      (E := fun a : G ⊕ Q => {d | Relation.TransGen (fun a b : G ⊕ Q => b ≠ a ∧
        sourceBlockCoeff f c' ((Equiv.sumAssoc G Q Q).trans e) a b 0 ≠ 0) a d})
      (sourceBlockCoeff_neg hf hc') (fun a => ?_) (fun a b hab => ?_) hF)
  · rw [← LinearMap.comp_apply,
      levelMap_comp hc' hc' hcF' hcF' (isSummable_of_bddBelow hneg hF), hsq']
    simp [levelMap, Finsupp.linearCombination_apply]
  · rw [← LinearMap.comp_apply, ← LinearMap.comp_apply,
      levelMap_comp hf hc hfF hcF (isSummable_of_bddBelow hneg₁ hF),
      levelMap_comp hc' hf hcF' hfF (isSummable_of_bddBelow (hcomm ▸ hneg₁) hF), hcomm]
  · rcases a with x | q
    · simpa [sourceBlockCoeff] using hpartner x
    · simpa [sourceBlockCoeff] using hpair q
  · exact or_iff_not_imp_left.2 fun hne =>
      reachable_ssubset hcycle (show b ≠ a ∧ _ from ⟨hne, hab⟩)

/-- **Cancelling a matching in the source, in every flavour.**  With finite support it is enough
that the steps of all multiplicities make no cycle. -/
theorem nonempty_linearEquiv_of_sourceMatching [Finite G] [Finite Q] (e : G ⊕ (Q ⊕ Q) ≃ G')
    (hc : HasFiniteSupport c) (hc' : HasFiniteSupport c') (hf : HasFiniteSupport f)
    (hsq' : convolve c' c' = 0) (hcomm : convolve f c = convolve c' f)
    (hpartner : ∀ x, IsUnit (f (e (.inl x)) x 0))
    (hpair : ∀ q, IsUnit (c' (e (.inr (.inl q))) (e (.inr (.inr q))) 0))
    (hcycle : ∀ a, ¬ Relation.TransGen (fun a b : G ⊕ Q => ∃ n, (b ≠ a ∨ n ≠ 0) ∧
      sourceBlockCoeff f c' ((Equiv.sumAssoc G Q Q).trans e) a b n ≠ 0) a a) (F : Flavour) :
    Nonempty (levelHomology c' F.levels ≃ₗ[R[X]] levelHomology c F.levels) := by
  have : Finite G' := Finite.of_equiv _ e
  refine nonempty_linearEquiv_of_sourceBlockBijective F ((Equiv.sumAssoc G Q Q).trans e)
    hc.neg hc'.neg hf.neg (hc.isSummable _) (hc'.isSummable _) (hf.isSummable _) (fun w => ?_)
    (fun v => ?_) (bijective_levelMap_of_isTriangular (e := Equiv.refl _)
      (E := fun a : G ⊕ Q => {d | Relation.TransGen (fun a b : G ⊕ Q => ∃ n, (b ≠ a ∨ n ≠ 0) ∧
        sourceBlockCoeff f c' ((Equiv.sumAssoc G Q Q).trans e) a b n ≠ 0) a d})
      ⟨fun a => ?_, fun a b n hab => ?_⟩
      ((hasFiniteSupport_sourceBlockCoeff hf hc').isSummable _))
  · rw [levelMap_levelMap hc' hc' F, hsq']
    simp [levelMap, Finsupp.linearCombination_apply]
  · rw [levelMap_levelMap hf hc F, levelMap_levelMap hc' hf F, hcomm]
  · rcases a with x | q
    · simpa [sourceBlockCoeff] using hpartner x
    · simpa [sourceBlockCoeff] using hpair q
  · exact or_iff_not_imp_left.2 fun hne =>
      reachable_ssubset hcycle (show ∃ k, _ from ⟨n, not_and_or.1 hne, hab⟩)

end FloerTheory
