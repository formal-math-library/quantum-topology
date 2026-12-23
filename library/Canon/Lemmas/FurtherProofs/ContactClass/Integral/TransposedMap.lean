/-
The isomorphism of a transposed matching and the subcomplexes on given generators.
-/
import Canon.Lemmas.FloerTheory.Invariance.Dual.Transpose
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.MatchingMap

/-!
# The isomorphism of a transposed matching

The transpose of a chain map that cancels a matching leads from the larger of two hat complexes to
the smaller one.  It is onto, and its kernel is acyclic, also on the subcomplexes on sets of
generators whose complements the matching keeps.  So it induces an isomorphism of homology that
restricts to these subcomplexes.

## Main results

* `FurtherProofs.ContactClass.exists_equiv_of_isMatching_swap`: the isomorphism.
-/

open FloerAnalysis FloerAnalysis.FlavourLevels FloerTheory HeegaardFloer Set
open Function (swap)
open scoped Polynomial

noncomputable section

namespace FurtherProofs.ContactClass

variable {R : Type*} [CommRing R] {G G' Q : Type*} [Finite G] [Finite Q] {e : G ⊕ (Q ⊕ Q) ≃ G'}
  {c : G → G → ℤ → R} {c' : G' → G' → ℤ → R} {f : G' → G → ℤ → R}

/-- On the levels of a flavour `U` commutes with the differential. -/
private theorem commute_lowerLevel (F : Flavour) (hc : IsSummable c F.levels)
    (hneg : ∀ x y n, n < 0 → c x y n = 0) :
    Commute (lowerLevel R G F.levels) (levelDifferential c F.levels) := by
  refine LinearMap.ext fun v => ?_
  change lowerLevel R G F.levels (levelMap c F.levels v) =
    levelMap c F.levels (lowerLevel R G F.levels v)
  exact lowerLevel_levelMap F hc hneg v

/-- The entries of the image of a chain of a hat complex. -/
private theorem levelMap_hat_apply {A B : Type*} [Finite B] (k : A → B → ℤ → R)
    (v : A × Flavour.hat.levels →₀ R) (b : B) (i : Flavour.hat.levels) :
    levelMap k Flavour.hat.levels v (b, i) = v.sum fun p r => r * k p.1 b 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
    rw [map_add, Finsupp.add_apply, hv, hw, Finsupp.sum_add_index' (by simp)
      fun _ _ _ => add_mul _ _ _]
  | single p r =>
    rw [levelMap_single_apply (isSummable_hat k), show (p.2 : ℤ) = 0 from p.2.2,
      show (i : ℤ) = 0 from i.2, sub_zero]
    simp

variable (e) in
/-- The partners and the second members of the pairs. -/
private def lead (a : G ⊕ Q) : G' := e (a.map id Sum.inr)

variable (e f c') in
/-- The coefficients of the map, and of the differential into the first members of the pairs. -/
private def sourceCoeff (y : G') : G ⊕ Q → ℤ → R :=
  Sum.elim (f y) fun q => c' y (e (.inr (.inl q)))

variable (R e) in
/-- The chains on the partners and the second members of the pairs. -/
private def leadChains :
    ((G ⊕ Q) × Flavour.hat.levels →₀ R) →ₗ[R] (G' × Flavour.hat.levels →₀ R) :=
  Finsupp.lmapDomain R R (Prod.map (lead e) id)

omit [Finite G] [Finite Q] in
private theorem lead_injective : Function.Injective (lead e) :=
  e.injective.comp (Sum.map_injective.2 ⟨Function.injective_id, Sum.inr_injective⟩)

/-- **Lifts.**  Chains on `T` and on first members of pairs in `T'` are images of chains on `T'`. -/
private theorem exists_lift (h : IsMatching e (swap c) (swap c') (swap f) Flavour.hat) {T : Set G}
    {T' : Set G'} (hT : KeepsMatching e (swap c') (swap f) Tᶜ T'ᶜ)
    {u : (G ⊕ Q) × Flavour.hat.levels →₀ R}
    (hu : ∀ p, u p ≠ 0 → p.1.elim (· ∈ T) fun q => e (.inr (.inl q)) ∈ T') :
    ∃ v, leadChains R e v ∈ chainsOn R T' ∧
      levelMap (sourceCoeff e c' f) Flavour.hat.levels (leadChains R e v) = u := by
  classical
  set ψ := levelMap (sourceCoeff e c' f) Flavour.hat.levels
  set N := (chainsOn R {a : G ⊕ Q | lead e a ∈ T'}).map (ψ ∘ₗ leadChains R e)
  set r := fun b a : G ⊕ Q => Relation.TransGen
    (fun a b : G ⊕ Q => b ≠ a ∧ sourceCoeff e c' f (lead e a) b 0 ≠ 0) a b
  have hcycle : ∀ a, ¬ Relation.TransGen
      (fun a b : G ⊕ Q => b ≠ a ∧ sourceCoeff e c' f (lead e a) b 0 ≠ 0) a a :=
    not_transGen_of_swap (fun a => h.steps.elim (fun h' ha => h'.2.2.2 a (Relation.TransGen.mono
      (fun _ _ ⟨hn, hne⟩ => ⟨0, .inl hn, hne⟩) _ _ ha)) fun h' => h'.2 a) fun a b ⟨hab, hne⟩ =>
        ⟨hab.symm, by rcases a with x | q <;> rcases b with y | q' <;> exact hne⟩
  have hwf : WellFounded r :=
    have : IsTrans (G ⊕ Q) r := ⟨fun _ _ _ h h' => h'.trans h⟩
    have : Std.Irrefl r := ⟨hcycle⟩
    Finite.wellFounded_of_trans_of_irrefl _
  have key : ∀ (a : G ⊕ Q) (i : Flavour.hat.levels),
      (a.elim (· ∈ T) fun q => e (.inr (.inl q)) ∈ T') → Finsupp.single (a, i) 1 ∈ N := by
    intro a
    induction a using hwf.induction with
    | _ a ih =>
    intro i ha
    have hlead : lead e a ∈ T' := by
      rcases a with x | q
      · exact by_contra fun h' => hT.partner x h' ha
      · exact by_contra fun h' => hT.pair q h' ha
    set v := ψ (leadChains R e (Finsupp.single (a, i) 1))
    have hv : v ∈ N := ⟨_, Finsupp.single_mem_supported R 1 hlead, rfl⟩
    have hva : ∀ p, v p = sourceCoeff e c' f (lead e a) p.1 0 := fun ⟨b, j⟩ => by
      simp [v, ψ, leadChains, levelMap_hat_apply]
    have hunit : IsUnit (v (a, i)) := by
      rw [hva]
      rcases a with x | q
      exacts [h.partner x, h.pair q]
    have hrest : v.erase (a, i) ∈ N := by
      rw [← Finsupp.sum_single (v.erase (a, i))]
      refine Submodule.sum_mem _ fun p hp => ?_
      rw [Finsupp.support_erase, Finset.mem_erase, Finsupp.mem_support_iff] at hp
      obtain ⟨b, j⟩ := p
      obtain rfl : j = i := Subtype.ext (j.2.trans i.2.symm)
      have hb : b ≠ a := fun hb => hp.1 (by rw [hb])
      have hne := hva (b, j) ▸ hp.2
      rw [← Finsupp.smul_single_one]
      refine N.smul_mem _ (ih b (.single ⟨hb, hne⟩) j ?_)
      rcases b with x | q
      · exact by_contra fun hx => hne (hT.map x hx _ (not_not_intro hlead))
      · exact by_contra fun hq => hne (hT.differential _ hq _ (not_not_intro hlead))
    have h1 := N.sub_mem hv hrest
    rw [sub_eq_of_eq_add (Finsupp.single_add_erase (a, i) v).symm, ← Finsupp.smul_single_one] at h1
    exact (Submodule.smul_mem_iff_of_isUnit N hunit).1 h1
  have hmem : u ∈ N := by
    rw [← Finsupp.sum_single u]
    refine Submodule.sum_mem _ fun p hp => ?_
    rw [← Finsupp.smul_single_one]
    exact N.smul_mem _ (key p.1 p.2 (hu p (Finsupp.mem_support_iff.1 hp)))
  obtain ⟨v, hv, rfl⟩ := hmem
  exact ⟨v, Finsupp.supported_comap_lmapDomain R R _ {p : G' × Flavour.hat.levels | p.1 ∈ T'} hv,
    rfl⟩

/-- **Lifts**, in terms of the two maps. -/
private theorem exists_lift_pair (h : IsMatching e (swap c) (swap c') (swap f) Flavour.hat)
    {T : Set G} {T' : Set G'} (hT : KeepsMatching e (swap c') (swap f) Tᶜ T'ᶜ)
    {x : G × Flavour.hat.levels →₀ R} (hx : x ∈ chainsOn R T)
    {y : G' × Flavour.hat.levels →₀ R} (hy : y ∈ chainsOn R T') :
    ∃ w ∈ chainsOn R T', levelMap f Flavour.hat.levels w = x ∧ ∀ q i,
      levelMap c' Flavour.hat.levels w (e (.inr (.inl q)), i) = y (e (.inr (.inl q)), i) := by
  have : Finite Flavour.hat.levels := (finite_singleton (0 : ℤ)).to_subtype
  obtain ⟨v, hv, hvu⟩ := exists_lift h hT (u := Finsupp.equivFunOnFinite.symm fun p =>
    p.1.elim (fun z => x (z, p.2)) fun q => y (e (.inr (.inl q)), p.2)) fun p hp => by
      obtain ⟨z | q, i⟩ := p
      exacts [hx (Finsupp.mem_support_iff.2 hp), hy (Finsupp.mem_support_iff.2 hp)]
  have : Finite G' := Finite.of_equiv _ e
  have hw : ∀ b i, _ = _ := fun b i =>
    (levelMap_hat_apply (sourceCoeff e c' f) _ b i).symm.trans (DFunLike.congr_fun hvu (b, i))
  exact ⟨_, hv, Finsupp.ext fun ⟨z, i⟩ => (levelMap_hat_apply f _ z i).trans (hw (.inl z) i),
    fun q i => (levelMap_hat_apply c' _ _ i).trans (hw (.inr q) i)⟩

omit [Finite G] [Finite Q] in
private theorem keepsMatching_univ :
    KeepsMatching e (swap c') (swap f) (univ : Set G)ᶜ (univ : Set G')ᶜ :=
  ⟨fun _ h => absurd trivial h, fun _ h => absurd trivial h, fun _ h => absurd trivial h,
    fun _ h => absurd trivial h⟩

/-- A cycle of the kernel without first members of pairs vanishes. -/
private theorem eq_zero_of_levelMap_eq_zero
    (h : IsMatching e (swap c) (swap c') (swap f) Flavour.hat) {w : G' × Flavour.hat.levels →₀ R}
    (hw : ∀ q i, w (e (.inr (.inl q)), i) = 0) (hf : levelMap f Flavour.hat.levels w = 0)
    (hc : levelMap c' Flavour.hat.levels w = 0) : w = 0 := by
  have : Finite G' := Finite.of_equiv _ e
  have : Finite Flavour.hat.levels := (finite_singleton (0 : ℤ)).to_subtype
  have hinj := OrzechProperty.injective_of_surjective_endomorphism
    (levelMap (sourceCoeff e c' f) Flavour.hat.levels ∘ₗ leadChains R e) fun u => by
      obtain ⟨v, -, hv⟩ := exists_lift h keepsMatching_univ (u := u) fun p _ => by
        rcases p with ⟨x | q, i⟩ <;> trivial
      exact ⟨v, hv⟩
  set v : (G ⊕ Q) × Flavour.hat.levels →₀ R :=
    Finsupp.equivFunOnFinite.symm fun p => w (lead e p.1, p.2)
  have hv : leadChains R e v = w := by
    ext ⟨y, i⟩
    obtain ⟨x | q | q, rfl⟩ := e.surjective y
    · exact Finsupp.mapDomain_apply (lead_injective.prodMap Function.injective_id) v (.inl x, i)
    · refine (Finsupp.mapDomain_of_notMem_range _ _ ?_).trans (hw q i).symm
      rintro ⟨⟨x | q', j⟩, h1⟩
      · exact absurd (e.injective (congrArg Prod.fst h1)) (by simp)
      · exact absurd (e.injective (congrArg Prod.fst h1)) (by simp)
    · exact Finsupp.mapDomain_apply (lead_injective.prodMap Function.injective_id) v (.inr q, i)
  have h0 : v = 0 := hinj (Eq.trans (Finsupp.ext fun ⟨b, i⟩ => ?_) (map_zero _).symm)
  · rw [← hv, h0, map_zero]
  · rw [LinearMap.comp_apply, hv, levelMap_hat_apply]
    rcases b with x | q
    · exact (levelMap_hat_apply f w x i).symm.trans (DFunLike.congr_fun hf _)
    · exact (levelMap_hat_apply c' w _ i).symm.trans (DFunLike.congr_fun hc _)

/-- **The isomorphism of a transposed matching** restricts to the subcomplexes on sets of generators
whose complements are kept by the matching. -/
theorem exists_equiv_of_isMatching_swap
    (h : IsMatching e (swap c) (swap c') (swap f) Flavour.hat) {ι : Type*} [Preorder ι]
    {T : ι → Set G} {T' : ι → Set G'} (hT : Monotone T) (hT' : Monotone T')
    (hk : ∀ i, KeepsMatching e (swap c') (swap f) (T i)ᶜ (T' i)ᶜ) :
    ∃ E : levelHomology c' Flavour.hat.levels ≃ₗ[R[X]] levelHomology c Flavour.hat.levels,
      InducesOnHomology (levelMap f Flavour.hat.levels) E.toLinearMap ∧ RestrictsTo T' T E := by
  have : Finite G' := Finite.of_equiv _ e
  have := ordConnected_levels Flavour.hat
  set L := Flavour.hat.levels
  set F := levelMap f L
  set δ : Module.End R (G × L →₀ R) := levelMap c L
  set δ' : Module.End R (G' × L →₀ R) := levelMap c' L
  have hneg : ∀ x y n, n < 0 → f x y n = 0 := fun x y => h.neg y x
  have hnc : ∀ x y n, n < 0 → c x y n = 0 := fun x y => h.neg_source y x
  have hnc' : ∀ x y n, n < 0 → c' x y n = 0 := fun x y => h.neg_target y x
  have hcomm : convolve f c = convolve c' f := (convolve_swap (swap c) (swap f)).trans
    ((congrArg swap h.comm).symm.trans (convolve_swap (swap f) (swap c')).symm)
  have hδ : F ∘ₗ δ' = δ ∘ₗ F := by
    rw [levelMap_comp hnc' hneg (isSummable_hat c') (isSummable_hat f) (isSummable_hat _),
      levelMap_comp hneg hnc (isSummable_hat f) (isSummable_hat c) (isSummable_hat _), hcomm]
  have hU : F ∘ₗ lowerLevel R G' L = lowerLevel R G L ∘ₗ F :=
    LinearMap.ext fun v => (lowerLevel_levelMap Flavour.hat (isSummable_hat f) hneg v).symm
  have hsq : ∀ v, δ' (δ' v) = 0 := fun v => by
    have h1 : convolve c' c' = 0 :=
      (convolve_swap (swap c') (swap c')).trans (congrArg swap h.square)
    have h2 : δ' ∘ₗ δ' = 0 := by
      rw [levelMap_comp hnc' hnc' (isSummable_hat c') (isSummable_hat c') (isSummable_hat _), h1]
      ext
      simp [levelMap, Finsupp.linearCombination_apply]
    exact LinearMap.congr_fun h2 v
  have hδv : ∀ v, F (δ' v) = δ (F v) := LinearMap.congr_fun hδ
  have hcU := commute_lowerLevel (R := R) Flavour.hat (isSummable_hat c) hnc
  have hcU' := commute_lowerLevel (R := R) Flavour.hat (isSummable_hat c') hnc'
  -- the map is onto and its kernel is acyclic, on the generators in the sets too
  have hmap : ∀ {T : Set G} {T' : Set G'}, KeepsMatching e (swap c') (swap f) Tᶜ T'ᶜ →
      ∀ v ∈ chainsOn R T', F v ∈ chainsOn R T := by
    refine fun {T T'} hT v hv ⟨x, i⟩ hx => by_contra fun hxT => Finsupp.mem_support_iff.1 hx
      ((levelMap_hat_apply f v x i).trans (Finset.sum_eq_zero fun p hp => ?_))
    show _ * swap f x p.1 0 = 0
    rw [hT.map x hxT _ (not_not_intro (hv hp)), mul_zero]
  have hinj : ∀ {T : Set G} {T' : Set G'}, KeepsMatching e (swap c') (swap f) Tᶜ T'ᶜ →
      ∀ v ∈ chainsOn R T', δ' v = 0 → F v ∈ (chainsOn R T).map δ → v ∈ (chainsOn R T').map δ' := by
    rintro T T' hT v hv hv0 ⟨b, hb, hbv⟩
    obtain ⟨w, hw, h1, h2⟩ := exists_lift_pair h hT hb hv
    refine ⟨w, hw, (sub_eq_zero.1 (eq_zero_of_levelMap_eq_zero h (w := v - δ' w) (fun q i => ?_) ?_
      ?_)).symm⟩
    · rw [Finsupp.sub_apply, h2, sub_self]
    · show F _ = 0
      rw [map_sub, hδv, h1, hbv, sub_self]
    · show δ' _ = 0
      rw [map_sub, hsq, hv0, sub_self]
  have hsurj : ∀ {T : Set G} {T' : Set G'}, KeepsMatching e (swap c') (swap f) Tᶜ T'ᶜ →
      ∀ w ∈ chainsOn R T, δ w = 0 → ∃ v ∈ chainsOn R T', δ' v = 0 ∧ F v = w := by
    intro T T' hT w hw hw0
    obtain ⟨v, hv, h1, h2⟩ := exists_lift_pair h hT hw (zero_mem _)
    exact ⟨v, hv, eq_zero_of_levelMap_eq_zero h h2 (by rw [← hw0, ← h1]; exact hδv v) (hsq v), h1⟩
  obtain ⟨m, hm⟩ := exists_inducesOnHomology (cG := c') (cG' := c) hδ hU
  have hmi : Function.Injective m := (injective_iff_map_eq_zero m).2 fun a ha => by
    obtain ⟨v, hv, rfl⟩ := PolynomialHomology.exists_cycleClass_eq hcU' a
    obtain ⟨hfv, e₁⟩ := hm.2.2 v ((PolynomialHomology.mem_stableCycles hcU').2 hv)
    obtain ⟨w, hw⟩ := (PolynomialHomology.cycleClass_eq_zero hcU
      (hv := (PolynomialHomology.mem_stableCycles hcU).1 hfv)).1 (e₁.symm.trans ha)
    obtain ⟨b, -, hb⟩ :=
      hinj keepsMatching_univ v (fun _ _ => trivial) hv ⟨w, fun _ _ => trivial, hw⟩
    exact (PolynomialHomology.cycleClass_eq_zero hcU').2 ⟨b, hb⟩
  have hms : Function.Surjective m := fun b => by
    obtain ⟨w, hw, rfl⟩ := PolynomialHomology.exists_cycleClass_eq hcU b
    obtain ⟨v, -, hv, rfl⟩ := hsurj keepsMatching_univ w (fun _ _ => trivial) hw
    obtain ⟨_, e₁⟩ := hm.2.2 v ((PolynomialHomology.mem_stableCycles hcU').2 hv)
    exact ⟨_, e₁⟩
  refine ⟨LinearEquiv.ofBijective m ⟨hmi, hms⟩, hm, restrictsTo_of_inducesOnHomology hm hT' hT
    (fun i => hmap (hk i)) (fun i v hv => hinj (hk i) v hv.1 hv.2) fun i w hw => ?_⟩
  obtain ⟨v, hv, hv0, rfl⟩ := hsurj (hk i) w hw.1 hw.2
  exact ⟨v, ⟨hv, hv0⟩, by simp⟩

end FurtherProofs.ContactClass

end
