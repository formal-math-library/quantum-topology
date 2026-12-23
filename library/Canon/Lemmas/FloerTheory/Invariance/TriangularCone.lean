/-
A chain map with an invertible block is an isomorphism on homology in every flavour.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.TriangularMaps
import Canon.Lemmas.FloerAnalysis.Flavours.WeightedCone

/-!
# Chain maps into complexes with more generators

Let the generators of the target of a chain map be split into a set `B` and a set `Q`.  If the
block into `B` of the map on the source, together with the block of the differential from `Q`
into `B`, is bijective, then the map induces an isomorphism on homology: this is the cancellation
of the cone along an invertible block, over any ring and with no further hypothesis on the other
blocks.  In the proof of invariance of Heegaard Floer homology (Ozsváth and Szabó, *Holomorphic
disks and topological invariants for closed three-manifolds*, Sections 7 and 9) the generators of
the source go to their nearest points and the generators made by a move cancel in pairs along
small bigons and rectangles; both are leading units of the block for an energy that everything
else lowers, so the block is bijective.

## Main definitions

* `FloerTheory.blockCoeff f c' h`: the coefficients of the block into `B`.
* `FloerTheory.matchingSplit G Q`: the split of a target made of partners and pairs.

## Main results

* `FloerTheory.nonempty_linearEquiv_of_blockBijective`: a bijective block gives an isomorphism.
* `FloerTheory.nonempty_linearEquiv_of_blockTriangular_zero`: levels bounded below, from a block
  triangular in multiplicity zero.
* `FloerTheory.nonempty_linearEquiv_of_blockTriangular`: every flavour, with finite support.
* `FloerTheory.nonempty_linearEquiv_of_matching_zero`, `FloerTheory.nonempty_linearEquiv_of_matching`:
  the same from a matching of generators whose steps make no cycle.
-/

open HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis FloerAnalysis.FlavourLevels
open scoped Polynomial

noncomputable section

namespace FloerTheory

variable {R : Type*} [CommRing R]

section Module

variable {M M' B Q : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [AddCommGroup B] [Module R B] [AddCommGroup Q] [Module R Q]
  {U δ : Module.End R M} {U' δ' : Module.End R M'}

/-- **Cancellation of a block.**  A chain map `A` induces an isomorphism on homology when every
element killed by a projection `π` of the target comes from `Q` and the map that sends `(x, q)`
to `π (A x + δ' (ι q))` is injective and surjective. -/
theorem nonempty_linearEquiv_of_block (h : Commute U δ) (h' : Commute U' δ') (A : M →ₗ[R] M')
    (π : M' →ₗ[R] B) (ι : Q →ₗ[R] M') (hsq' : ∀ w, δ' (δ' w) = 0)
    (hA : ∀ v, A (δ v) = δ' (A v)) (hAU : ∀ v, A (U v) = U' (A v))
    (hexact : ∀ w, π w = 0 → ∃ q, ι q = w)
    (hinj : ∀ x q, π (A x + δ' (ι q)) = 0 → x = 0 ∧ q = 0)
    (hsurj : ∀ b, ∃ x q, π (A x + δ' (ι q)) = b) :
    Nonempty (polynomialHomology U δ ≃ₗ[R[X]] polynomialHomology U' δ') := by
  have hdec : ∀ w, ∃ x q q', w = A x + δ' (ι q) + ι q' := fun w => by
    obtain ⟨x, q, hxq⟩ := hsurj (π w)
    obtain ⟨q', hq'⟩ := hexact (w - (A x + δ' (ι q))) (by rw [map_sub, hxq, sub_self])
    exact ⟨x, q, q', by rw [hq']; abel⟩
  obtain ⟨Φ, hΦ⟩ := FloerAnalysis.PolynomialHomology.exists_map h h' A
    (fun v hv => by rw [← hA, hv, map_zero])
    (fun v => ⟨A v, (hA v).symm⟩) (fun v _ => by rw [hAU, sub_self]; exact zero_mem _)
  refine ⟨LinearEquiv.ofBijective Φ ⟨(injective_iff_map_eq_zero Φ).2 fun a ha => ?_, fun b => ?_⟩⟩
  · obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq h a
    rw [hΦ] at ha
    obtain ⟨w, hw⟩ := (cycleClass_eq_zero h').1 ha
    obtain ⟨x, q, q', rfl⟩ := hdec w
    rw [map_add, map_add, hsq', add_zero, ← hA] at hw
    have h0 : A (v - δ x) + δ' (ι (-q')) = 0 := by
      rw [map_sub, ← hw, map_neg, map_neg]
      abel
    exact (cycleClass_eq_zero h).2
      ⟨x, (sub_eq_zero.1 (hinj _ _ (by rw [h0, map_zero])).1).symm⟩
  · obtain ⟨w, hw, rfl⟩ := exists_cycleClass_eq h' b
    obtain ⟨x, q, q', rfl⟩ := hdec w
    have h0 : A (δ x) + δ' (ι q') = 0 := by
      rw [← hw, map_add, map_add, hsq', add_zero, hA]
    obtain ⟨hx, rfl⟩ := hinj _ _ (by rw [h0, map_zero])
    refine ⟨cycleClass h x hx, (hΦ _ _).trans (cycleClass_eq h' ⟨-ι q, ?_⟩)⟩
    rw [map_neg, map_zero]
    abel

end Module

variable {G G' B Q : Type*} {c : G → G → ℤ → R} {c' : G' → G' → ℤ → R} {f : G → G' → ℤ → R}
  {h : B ⊕ Q ≃ G'} {L : Set ℤ}

/-- The coefficients of the block into `B` of the map `f` on the source together with the
differential `c'` on the generators in `Q`. -/
def blockCoeff (f : G → G' → ℤ → R) (c' : G' → G' → ℤ → R) (h : B ⊕ Q ≃ G') :
    G ⊕ Q → B → ℤ → R :=
  Sum.elim (fun x b => f x (h (.inl b))) fun q b => c' (h (.inr q)) (h (.inl b))

/-- The coefficients of the block vanish for negative multiplicities. -/
theorem blockCoeff_neg (hf : ∀ x y n, n < 0 → f x y n = 0)
    (hc' : ∀ x y n, n < 0 → c' x y n = 0) : ∀ a b n, n < 0 → blockCoeff f c' h a b n = 0 := by
  rintro (x | q) b n hn
  exacts [hf _ _ _ hn, hc' _ _ _ hn]

/-- The sums of the block are finite when those of its parts are. -/
theorem isSummable_blockCoeff (hf : IsSummable f L) (hc' : IsSummable c' L) :
    IsSummable (blockCoeff f c' h) L := by
  rintro (x | q) b i hi
  exacts [hf _ _ i hi, hc' _ _ i hi]

/-- The block has finite support when its parts have. -/
theorem hasFiniteSupport_blockCoeff (hf : HasFiniteSupport f) (hc' : HasFiniteSupport c') :
    HasFiniteSupport (blockCoeff f c' h) where
  neg := blockCoeff_neg hf.neg hc'.neg
  finite := by
    rintro (x | q) b
    exacts [hf.finite _ _, hc'.finite _ _]

/-- The map of the block, in coordinates. -/
theorem levelMap_blockCoeff [Finite G'] [Finite B] (hf : IsSummable f L) (hc' : IsSummable c' L)
    (v : (G ⊕ Q) × L →₀ R) (b : B) (k : L) :
    levelMap (blockCoeff f c' h) L v (b, k) =
      (levelMap f L (coneFst R G Q L v) + levelMap c' L (Finsupp.lmapDomain R R
        (Prod.map (h ∘ Sum.inr) id) (coneSnd R G Q L v))) (h (.inl b), k) := by
  classical
  have hb : IsSummable (blockCoeff f c' h) L := isSummable_blockCoeff hf hc'
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a a' ha ha' => simp only [map_add, Finsupp.add_apply] at ha ha' ⊢; rw [ha, ha']; abel
  | single p r =>
    obtain ⟨x | x, i⟩ := p
    · rw [show Finsupp.single ((Sum.inl x : G ⊕ Q), i) r =
        coneInl R G Q L (Finsupp.single (x, i) r) by simp, cone_proj_incl.1, cone_proj_incl.2.1]
      rw [coneInl_single, levelMap_single_apply hb]
      simp [levelMap_single_apply hf, blockCoeff]
    · rw [show Finsupp.single ((Sum.inr x : G ⊕ Q), i) r =
        coneInr R G Q L (Finsupp.single (x, i) r) by simp, cone_proj_incl.2.2.1,
        cone_proj_incl.2.2.2]
      rw [coneInr_single, levelMap_single_apply hb]
      simp [levelMap_single_apply hc', blockCoeff, Prod.map]

/-- On the levels of a flavour `U` commutes with the differential. -/
private theorem commute_lowerLevel [Finite G] (F : Flavour) (hcF : IsSummable c F.levels)
    (hc : ∀ x y n, n < 0 → c x y n = 0) :
    Commute (lowerLevel R G F.levels) (levelDifferential c F.levels) := by
  refine LinearMap.ext fun v => ?_
  change lowerLevel R G F.levels (levelMap c F.levels v) =
    levelMap c F.levels (lowerLevel R G F.levels v)
  exact lowerLevel_levelMap F hcF hc v

/-- **A bijective block gives an isomorphism of homology over the polynomials.**  The chain map
need not map generators bijectively: the generators of the target in `Q` cancel against those in
`B`. -/
theorem nonempty_linearEquiv_of_blockBijective [Finite G] [Finite B] [Finite Q] (F : Flavour)
    (h : B ⊕ Q ≃ G') (hc : ∀ x y n, n < 0 → c x y n = 0)
    (hc' : ∀ x y n, n < 0 → c' x y n = 0) (hf : ∀ x y n, n < 0 → f x y n = 0)
    (hcF : IsSummable c F.levels) (hcF' : IsSummable c' F.levels) (hfF : IsSummable f F.levels)
    (hsq' : ∀ w, levelMap c' F.levels (levelMap c' F.levels w) = 0)
    (hchain : ∀ v, levelMap c' F.levels (levelMap f F.levels v) =
      levelMap f F.levels (levelMap c F.levels v))
    (hbij : Function.Bijective (levelMap (blockCoeff f c' h) F.levels)) :
    Nonempty (levelHomology c F.levels ≃ₗ[R[X]] levelHomology c' F.levels) := by
  have : Finite G' := Finite.of_equiv _ h
  have hl : Function.Injective (Prod.map (h ∘ Sum.inl) id : B × F.levels → G' × F.levels) :=
    (h.injective.comp Sum.inl_injective).prodMap Function.injective_id
  have hr : Function.Injective (Prod.map (h ∘ Sum.inr) id : Q × F.levels → G' × F.levels) :=
    (h.injective.comp Sum.inr_injective).prodMap Function.injective_id
  let π : (G' × F.levels →₀ R) →ₗ[R] (B × F.levels →₀ R) := Finsupp.lcomapDomain _ hl
  let ι : (Q × F.levels →₀ R) →ₗ[R] (G' × F.levels →₀ R) :=
    Finsupp.lmapDomain R R (Prod.map (h ∘ Sum.inr) id)
  have key : ∀ v, π (levelMap f F.levels (coneFst R G Q _ v) +
      levelMap c' F.levels (ι (coneSnd R G Q _ v))) = levelMap (blockCoeff f c' h) F.levels v :=
    fun v => Finsupp.ext fun ⟨b, k⟩ => (levelMap_blockCoeff hfF hcF' v b k).symm
  refine nonempty_linearEquiv_of_block (commute_lowerLevel F hcF hc)
    (commute_lowerLevel F hcF' hc') (levelMap f F.levels) π ι hsq' (fun v => (hchain v).symm)
    (fun v => (lowerLevel_levelMap F hfF hf v).symm) (fun w hw => ?_) (fun x q hxq => ?_)
    fun b => ?_
  · refine ⟨Finsupp.lcomapDomain (R := R) _ hr w, Finsupp.ext fun ⟨y, k⟩ => ?_⟩
    obtain ⟨b | q, rfl⟩ := h.surjective y
    · have hnot : (h (.inl b), k) ∉
          Set.range (Prod.map (h ∘ Sum.inr) id : Q × F.levels → G' × F.levels) := by
        rintro ⟨⟨q, j⟩, e⟩
        exact Sum.inr_ne_inl (h.injective (congrArg Prod.fst e))
      exact (Finsupp.mapDomain_of_notMem_range _ _ hnot).trans
        (DFunLike.congr_fun hw (b, k)).symm
    · exact Finsupp.mapDomain_apply hr (Finsupp.lcomapDomain _ hr w) (q, k)
  · set v := coneInl R G Q F.levels x + coneInr R G Q F.levels q
    have e₁ : coneFst R G Q F.levels v = x := by simp [v]
    have e₂ : coneSnd R G Q F.levels v = q := by simp [v]
    have hv : v = 0 := hbij.1 (by rw [← key, e₁, e₂, map_zero]; exact hxq)
    rw [← e₁, ← e₂, hv, map_zero, map_zero]
    exact ⟨rfl, rfl⟩
  · obtain ⟨v, hv⟩ := hbij.2 b
    exact ⟨coneFst R G Q _ v, coneSnd R G Q _ v, (key v).trans hv⟩

/-- **Isomorphism on levels bounded below from a block triangular in multiplicity zero.**  Every
generator of the source has a unit coefficient in multiplicity zero to its partner, every one in
`Q` one in the differential to its partner, and the other coefficients of multiplicity zero of
the block lower the energy; those of positive multiplicity are arbitrary. -/
theorem nonempty_linearEquiv_of_blockTriangular_zero [Finite G] [Finite B] [Finite Q] {α : Type*}
    [Preorder α] (h : B ⊕ Q ≃ G') {e : G ⊕ Q ≃ B} {E : B → α}
    (hc : ∀ x y n, n < 0 → c x y n = 0) (hc' : ∀ x y n, n < 0 → c' x y n = 0)
    (hf : ∀ x y n, n < 0 → f x y n = 0) (hsq' : convolve c' c' = 0)
    (hcomm : convolve f c' = convolve c f) (hunit : ∀ a, IsUnit (blockCoeff f c' h a (e a) 0))
    (hlt : ∀ a b, blockCoeff f c' h a b 0 ≠ 0 → b = e a ∨ E b < E (e a)) {F : Flavour}
    (hF : BddBelow F.levels) :
    Nonempty (levelHomology c F.levels ≃ₗ[R[X]] levelHomology c' F.levels) := by
  have : Finite G' := Finite.of_equiv _ h
  have := ordConnected_levels F
  have hcF := isSummable_of_bddBelow hc hF
  have hcF' := isSummable_of_bddBelow hc' hF
  have hfF := isSummable_of_bddBelow hf hF
  have hneg : ∀ {x : G'} {y : G'} {n : ℤ}, n < 0 → convolve c' c' x y n = 0 := fun {x y n} hn => by
    simp [convolve, Finset.Icc_eq_empty (by omega : ¬ (0 : ℤ) ≤ n)]
  have hneg₁ : ∀ x y n, n < 0 → convolve f c' x y n = 0 := fun x y n hn => by
    simp [convolve, Finset.Icc_eq_empty (by omega : ¬ (0 : ℤ) ≤ n)]
  refine nonempty_linearEquiv_of_blockBijective F h hc hc' hf hcF hcF' hfF
    (fun w => ?_) (fun v => ?_)
    (bijective_levelMap_of_triangular_zero (blockCoeff_neg hf hc') hunit hlt hF)
  · rw [← LinearMap.comp_apply,
      levelMap_comp hc' hc' hcF' hcF' (isSummable_of_bddBelow (fun _ _ _ => hneg) hF), hsq']
    simp [levelMap, Finsupp.linearCombination_apply]
  · rw [← LinearMap.comp_apply, ← LinearMap.comp_apply,
      levelMap_comp hf hc' hfF hcF' (isSummable_of_bddBelow hneg₁ hF),
      levelMap_comp hc hf hcF hfF (isSummable_of_bddBelow (hcomm ▸ hneg₁) hF), hcomm]

/-- **Isomorphism in every flavour from a triangular block with finite support.**  The chain map
may make generators: those of the target are the partners of the source and the cancelling
pairs, whose leading coefficients are units. -/
theorem nonempty_linearEquiv_of_blockTriangular [Finite G] [Finite B] [Finite Q] {α : Type*}
    [Preorder α] (h : B ⊕ Q ≃ G') {e : G ⊕ Q ≃ B} {E : B → α} (hc : HasFiniteSupport c)
    (hc' : HasFiniteSupport c') (hf : HasFiniteSupport f) (hsq' : convolve c' c' = 0)
    (hcomm : convolve f c' = convolve c f) (htri : IsTriangular e E (blockCoeff f c' h))
    (F : Flavour) :
    Nonempty (levelHomology c F.levels ≃ₗ[R[X]] levelHomology c' F.levels) := by
  have : Finite G' := Finite.of_equiv _ h
  refine nonempty_linearEquiv_of_blockBijective F h hc.neg hc'.neg hf.neg (hc.isSummable _)
    (hc'.isSummable _) (hf.isSummable _) (fun w => ?_) (fun v => ?_)
    (bijective_levelMap_of_isTriangular htri
      ((hasFiniteSupport_blockCoeff hf hc').isSummable _))
  · rw [levelMap_levelMap hc' hc' F, hsq']
    simp [levelMap, Finsupp.linearCombination_apply]
  · rw [levelMap_levelMap hf hc' F, levelMap_levelMap hc hf F, hcomm]

/-- The split of partners and pairs, each a source and a target, into the partners with the targets
and the sources. -/
def matchingSplit (G Q : Type*) : (G ⊕ Q) ⊕ Q ≃ G ⊕ (Q ⊕ Q) :=
  (Equiv.sumAssoc G Q Q).trans ((Equiv.refl G).sumCongr (Equiv.sumComm Q Q))

/-- A relation without cycles lowers an energy: the set of the elements that can be reached. -/
theorem reachable_ssubset {α : Type*} {r : α → α → Prop} (hr : ∀ a, ¬ Relation.TransGen r a a)
    {a b : α} (hab : r a b) : {d | Relation.TransGen r b d} ⊂ {d | Relation.TransGen r a d} :=
  ⟨fun _ hd => Relation.TransGen.head hab hd, fun hsub => hr b (hsub (.single hab))⟩

/-- **Cancelling a matching, on levels bounded below.**  The generators of the target are a
partner of each generator of the source and the pairs of `Q`, first to second; the partners have
unit coefficients in multiplicity zero, and the other steps of multiplicity zero from a source to
the target of another make no cycle. -/
theorem nonempty_linearEquiv_of_matching_zero [Finite G] [Finite Q] (e : G ⊕ (Q ⊕ Q) ≃ G')
    (hc : ∀ x y n, n < 0 → c x y n = 0) (hc' : ∀ x y n, n < 0 → c' x y n = 0)
    (hf : ∀ x y n, n < 0 → f x y n = 0) (hsq' : convolve c' c' = 0)
    (hcomm : convolve f c' = convolve c f) (hpartner : ∀ x, IsUnit (f x (e (.inl x)) 0))
    (hpair : ∀ q, IsUnit (c' (e (.inr (.inl q))) (e (.inr (.inr q))) 0))
    (hcycle : ∀ a, ¬ Relation.TransGen (fun a b : G ⊕ Q => b ≠ a ∧
      blockCoeff f c' ((matchingSplit G Q).trans e) a b 0 ≠ 0) a a)
    {F : Flavour} (hF : BddBelow F.levels) :
    Nonempty (levelHomology c F.levels ≃ₗ[R[X]] levelHomology c' F.levels) := by
  refine nonempty_linearEquiv_of_blockTriangular_zero ((matchingSplit G Q).trans e)
    (e := Equiv.refl _) (E := fun a : G ⊕ Q => {d | Relation.TransGen (fun a b : G ⊕ Q => b ≠ a ∧
      blockCoeff f c' ((matchingSplit G Q).trans e) a b 0 ≠ 0) a d}) hc hc' hf hsq' hcomm
    (fun a => ?_) (fun a b hab => ?_) hF
  · rcases a with x | q
    · simpa [blockCoeff, matchingSplit] using hpartner x
    · simpa [blockCoeff, matchingSplit] using hpair q
  · exact or_iff_not_imp_left.2 fun hne =>
      reachable_ssubset hcycle (show b ≠ a ∧ _ from ⟨hne, hab⟩)

/-- **Cancelling a matching, in every flavour.**  With finite support it is enough that the steps
of all multiplicities, a step back to the own target counting when its multiplicity is not zero,
make no cycle. -/
theorem nonempty_linearEquiv_of_matching [Finite G] [Finite Q] (e : G ⊕ (Q ⊕ Q) ≃ G')
    (hc : HasFiniteSupport c) (hc' : HasFiniteSupport c') (hf : HasFiniteSupport f)
    (hsq' : convolve c' c' = 0) (hcomm : convolve f c' = convolve c f)
    (hpartner : ∀ x, IsUnit (f x (e (.inl x)) 0))
    (hpair : ∀ q, IsUnit (c' (e (.inr (.inl q))) (e (.inr (.inr q))) 0))
    (hcycle : ∀ a, ¬ Relation.TransGen (fun a b : G ⊕ Q => ∃ n, (b ≠ a ∨ n ≠ 0) ∧
      blockCoeff f c' ((matchingSplit G Q).trans e) a b n ≠ 0) a a) (F : Flavour) :
    Nonempty (levelHomology c F.levels ≃ₗ[R[X]] levelHomology c' F.levels) := by
  refine nonempty_linearEquiv_of_blockTriangular ((matchingSplit G Q).trans e)
    (e := Equiv.refl _) (E := fun a : G ⊕ Q => {d | Relation.TransGen (fun a b : G ⊕ Q =>
      ∃ n, (b ≠ a ∨ n ≠ 0) ∧ blockCoeff f c' ((matchingSplit G Q).trans e) a b n ≠ 0) a d})
    hc hc' hf hsq' hcomm
    ⟨fun a => ?_, fun a b n hab => ?_⟩ F
  · rcases a with x | q
    · simpa [blockCoeff, matchingSplit] using hpartner x
    · simpa [blockCoeff, matchingSplit] using hpair q
  · exact or_iff_not_imp_left.2 fun hne =>
      reachable_ssubset hcycle (show ∃ k, _ from ⟨n, not_and_or.1 hne, hab⟩)

end FloerTheory
