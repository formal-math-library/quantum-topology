/-
Lemmas only: the isomorphism of a matching and the classes on given generators.
-/
import Canon.Lemmas.FloerTheory.Invariance.MatchingCore
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Subcomplexes
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.MatchedClasses

/-!
# The isomorphism of a matching

A chain map of hat complexes that cancels a matching induces an isomorphism of homology.  Let sets
of generators be given on both sides that the map and the differential of the second complex do not
leave, and let a partner or the second member of a pair lie in the set on the second side only if
the generator or the first member do.  Then the isomorphism matches the classes on the two sets, and
it restricts to the subcomplexes on them.

## Main definitions

* `FurtherProofs.ContactClass.KeepsMatching e c' f T T'`: such sets.

## Main results

* `FurtherProofs.ContactClass.exists_equiv_of_isMatching`: the isomorphism.
* `FurtherProofs.ContactClass.restrictsTo_of_isMatching`: it restricts to subcomplexes.
* `FurtherProofs.ContactClass.restrictsTo_of_triangular`: triangular maps restrict too.
-/

open FloerAnalysis FloerAnalysis.FlavourLevels FloerTheory HeegaardFloer Function
open scoped Polynomial

noncomputable section

namespace FurtherProofs.ContactClass

variable {R : Type*} [CommRing R] {G G' Q : Type*} {e : G ⊕ (Q ⊕ Q) ≃ G'}
  {c : G → G → ℤ → R} {c' : G' → G' → ℤ → R} {f : G → G' → ℤ → R} {T : Set G} {T' : Set G'}

/-- The map `f` and the differential `c'` do not leave the sets of generators, and of the partners
and the pairs those in `T'` come from generators in `T` and from first members in `T'`. -/
structure KeepsMatching (e : G ⊕ (Q ⊕ Q) ≃ G') (c' : G' → G' → ℤ → R) (f : G → G' → ℤ → R)
    (T : Set G) (T' : Set G') : Prop where
  /-- The map leads from `T` to `T'`. -/
  map : ∀ x ∈ T, ∀ y ∉ T', f x y 0 = 0
  /-- The differential keeps `T'`. -/
  differential : ∀ x ∈ T', ∀ y ∉ T', c' x y 0 = 0
  /-- The partners. -/
  partner : ∀ x, e (.inl x) ∈ T' → x ∈ T
  /-- The pairs. -/
  pair : ∀ q, e (.inr (.inr q)) ∈ T' → e (.inr (.inl q)) ∈ T'

variable (R) in
/-- The chains on the first members of the pairs. -/
private def pairChains (e : G ⊕ (Q ⊕ Q) ≃ G') :
    (Q × Flavour.hat.levels →₀ R) →ₗ[R] (G' × Flavour.hat.levels →₀ R) :=
  Finsupp.lmapDomain R R (Prod.map (fun q => e (.inr (.inl q))) id)

/-- Coefficients of hat complexes are summable. -/
theorem isSummable_hat (k : G → G' → ℤ → R) : IsSummable k Flavour.hat.levels :=
  fun _ _ _ _ => (Set.finite_singleton (0 : ℤ)).subset fun _ hk => hk.1

private theorem levelMap_hat_single [Finite G'] (k : G → G' → ℤ → R) (x : G)
    (i : Flavour.hat.levels) (p : G' × Flavour.hat.levels) :
    levelMap k Flavour.hat.levels (Finsupp.single (x, i) 1) p = k x p.1 0 := by
  rw [levelMap_single_apply (isSummable_hat k), one_mul,
    show (i : ℤ) = 0 from i.2, show (p.2 : ℤ) = 0 from p.2.2, sub_zero]

/-- On the levels of a flavour `U` commutes with the differential. -/
private theorem commute_lowerLevel [Finite G] (f : Flavour) (hc : IsSummable c f.levels)
    (hneg : ∀ x y n, n < 0 → c x y n = 0) :
    _root_.Commute (lowerLevel R G f.levels) (levelDifferential c f.levels) := by
  refine LinearMap.ext fun v => ?_
  change lowerLevel R G f.levels (levelMap c f.levels v) =
    levelMap c f.levels (lowerLevel R G f.levels v)
  exact lowerLevel_levelMap f hc hneg v

/-- A map that does not lead from `T` out of `T'` sends chains on `T` to chains on `T'`. -/
private theorem levelMap_mem_chainsOn [Finite G'] (h : ∀ x ∈ T, ∀ y ∉ T', f x y 0 = 0)
    {v : G × Flavour.hat.levels →₀ R} (hv : v ∈ chainsOn R T) :
    levelMap f Flavour.hat.levels v ∈ chainsOn R T' := by
  refine (Submodule.span_le.2 ?_ : _ ≤ (chainsOn R T').comap (levelMap f Flavour.hat.levels))
    ((Finsupp.supported_eq_span_single R _).le hv)
  rintro _ ⟨⟨x, j⟩, hx, rfl⟩
  exact fun p hp => by_contra fun hpT => Finsupp.mem_support_iff.1 hp
    ((levelMap_hat_single f x j p).trans (h x hx _ hpT))

/-- The steps of multiplicity zero of a matching make no cycle. -/
private theorem not_transGen_of_isMatching (h : IsMatching e c c' f Flavour.hat) (a : G ⊕ Q) :
    ¬ Relation.TransGen (fun a b : G ⊕ Q => b ≠ a ∧
      blockCoeff f c' ((matchingSplit G Q).trans e) a b 0 ≠ 0) a a :=
  h.steps.elim (fun h' ha => h'.2.2.2 a (Relation.TransGen.mono (fun _ _ ⟨hn, hne⟩ =>
    ⟨0, .inl hn, hne⟩) _ _ ha)) fun h' => h'.2 a

/-- A basis vector lies in a submodule with a vector whose other entries do. -/
private theorem single_mem_of_isUnit {I : Type*} {M : Submodule R (I →₀ R)} {v : I →₀ R}
    (hv : v ∈ M) {p : I} (hp : IsUnit (v p))
    (h : ∀ q, q ≠ p → v q ≠ 0 → Finsupp.single q 1 ∈ M) : Finsupp.single p 1 ∈ M := by
  obtain ⟨u, hu⟩ := hp
  have h₁ : v.erase p ∈ M := by
    rw [← Finsupp.sum_single (v.erase p)]
    refine Submodule.sum_mem _ fun q hq => ?_
    have hq' := Finsupp.mem_support_iff.1 hq
    have hqp : q ≠ p := fun e => hq' (e ▸ Finsupp.erase_same)
    rw [Finsupp.erase_ne hqp] at hq' ⊢
    have := M.smul_mem (v q) (h q hqp hq')
    rwa [Finsupp.smul_single, smul_eq_mul, mul_one] at this
  have h₂ := M.smul_mem (↑u⁻¹ : R) (M.sub_mem hv h₁)
  rwa [← Finsupp.single_add_erase p v, Finsupp.erase_add, Finsupp.erase_single, zero_add,
    Finsupp.erase_idem, add_sub_cancel_right, ← hu, Finsupp.smul_single, smul_eq_mul,
    Units.inv_mul] at h₂

variable [Finite G] [Finite Q]

/-- **Chains on the second set** are those that come from chains on the first one, up to the images
of the first members of the pairs there and these members. -/
private theorem exists_decomposition (h : IsMatching e c c' f Flavour.hat)
    (hT : KeepsMatching e c' f T T') {w : G' × Flavour.hat.levels →₀ R} (hw : w ∈ chainsOn R T') :
    ∃ x ∈ chainsOn R T, ∃ q ∈ chainsOn R {q | e (.inr (.inl q)) ∈ T'}, ∃ q',
      w = levelMap f Flavour.hat.levels x +
        levelMap c' Flavour.hat.levels (pairChains R e q) + pairChains R e q' := by
  classical
  have : Finite G' := Finite.of_equiv _ e
  set h₀ := (matchingSplit G Q).trans e
  set F := levelMap f Flavour.hat.levels
  set δ := levelMap c' Flavour.hat.levels
  set M : Submodule R (G' × Flavour.hat.levels →₀ R) :=
    (chainsOn R T).map F ⊔ (chainsOn R {q | e (.inr (.inl q)) ∈ T'}).map (δ ∘ₗ pairChains R e) ⊔
      LinearMap.range (pairChains R e) with hM
  have hfirst : ∀ q (i : Flavour.hat.levels), Finsupp.single (e (.inr (.inl q)), i) 1 ∈ M :=
    fun q i => Submodule.mem_sup_right ⟨Finsupp.single (q, i) 1, by simp [pairChains]⟩
  have hlead : ∀ (a : G ⊕ Q) (i : Flavour.hat.levels), h₀ (.inl a) ∈ T' →
      Finsupp.single (h₀ (.inl a), i) 1 ∈ M := by
    set r := fun b a : G ⊕ Q => Relation.TransGen (fun a b : G ⊕ Q => b ≠ a ∧
      blockCoeff f c' h₀ a b 0 ≠ 0) a b
    have hwf : WellFounded r :=
      have : IsTrans (G ⊕ Q) r := ⟨fun _ _ _ h h' => h'.trans h⟩
      have : Std.Irrefl r := ⟨not_transGen_of_isMatching h⟩
      Finite.wellFounded_of_trans_of_irrefl _
    intro a
    induction a using hwf.induction with
    | _ a ih =>
    intro i ha
    -- a vector of the submodule with the leading entry at the partner
    obtain ⟨v, hv, hva, hvT⟩ : ∃ v ∈ M, (∀ p, v p = (Sum.elim (fun x => f x p.1 0)
        fun q => c' (e (.inr (.inl q))) p.1 0) a) ∧ ∀ p, v p ≠ 0 → p.1 ∈ T' := by
      rcases a with x | q
      · have hx : x ∈ T := hT.partner x ha
        refine ⟨F (Finsupp.single (x, i) 1), Submodule.mem_sup_left (Submodule.mem_sup_left
          ⟨_, Finsupp.single_mem_supported R 1 hx, rfl⟩), levelMap_hat_single f x i, fun p hp => ?_⟩
        by_contra hpT
        exact hp ((levelMap_hat_single f x i p).trans (hT.map x hx _ hpT))
      · have hq : e (.inr (.inl q)) ∈ T' := hT.pair q ha
        have e₁ : (δ ∘ₗ pairChains R e) (Finsupp.single (q, i) 1) =
            δ (Finsupp.single (e (.inr (.inl q)), i) 1) := by simp [pairChains]
        refine ⟨_, Submodule.mem_sup_left (Submodule.mem_sup_right ⟨Finsupp.single (q, i) 1,
          Finsupp.single_mem_supported R 1 hq, e₁⟩), levelMap_hat_single c' _ i, fun p hp => ?_⟩
        by_contra hpT
        exact hp ((levelMap_hat_single c' _ i p).trans (hT.differential _ hq _ hpT))
    refine single_mem_of_isUnit hv ?_ fun p hp hp0 => ?_
    · rw [hva]
      rcases a with x | q
      exacts [h.partner x, h.pair q]
    · obtain ⟨y, j⟩ := p
      obtain ⟨b | q, rfl⟩ := h₀.surjective y
      · refine ih b (.single ⟨fun hb => hp ?_, ?_⟩) j (hvT _ hp0)
        · rw [hb, show j = i from Subtype.ext (j.2.trans i.2.symm)]
        · rw [hva] at hp0
          rcases a with x | q <;> exact hp0
      · exact hfirst q j
  have hle : w ∈ M := by
    rw [← Finsupp.sum_single w]
    refine Submodule.sum_mem _ fun p hp => ?_
    have hpM : Finsupp.single p 1 ∈ M := by
      obtain ⟨y, j⟩ := p
      obtain ⟨b | q, rfl⟩ := h₀.surjective y
      exacts [hlead b j (hw hp), hfirst q j]
    have := M.smul_mem (w p) hpM
    rwa [Finsupp.smul_single, smul_eq_mul, mul_one] at this
  obtain ⟨_, h₁, _, ⟨q', rfl⟩, rfl⟩ := Submodule.mem_sup.1 hle
  obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨q, hq, rfl⟩, rfl⟩ := Submodule.mem_sup.1 h₁
  exact ⟨x, hx, q, hq, q', rfl⟩

/-- The images of the chains and of the first members of the pairs are independent. -/
private theorem eq_zero_of_add_eq_zero (h : IsMatching e c c' f Flavour.hat)
    {x : G × Flavour.hat.levels →₀ R} {q : Q × Flavour.hat.levels →₀ R}
    (hxq : levelMap f Flavour.hat.levels x +
      levelMap c' Flavour.hat.levels (pairChains R e q) = 0) : x = 0 ∧ q = 0 := by
  have : Finite G' := Finite.of_equiv _ e
  set h₀ := (matchingSplit G Q).trans e
  have hbij := bijective_levelMap_of_triangular_zero (p := blockCoeff f c' h₀) (e := Equiv.refl _)
    (E := fun a : G ⊕ Q => {d | Relation.TransGen (fun a b : G ⊕ Q => b ≠ a ∧
      blockCoeff f c' h₀ a b 0 ≠ 0) a d}) (L := Flavour.hat.levels)
    (blockCoeff_neg h.neg h.neg_target)
    (by rintro (x | q); exacts [h.partner x, h.pair q])
    (fun a b hab => or_iff_not_imp_left.2 fun hne =>
      reachable_ssubset (not_transGen_of_isMatching h) (show b ≠ a ∧ _ from ⟨hne, hab⟩))
    (Set.finite_singleton (0 : ℤ)).bddBelow
  set v := coneInl R G Q Flavour.hat.levels x + coneInr R G Q Flavour.hat.levels q
  have e₁ : coneFst R G Q Flavour.hat.levels v = x := by simp [v]
  have e₂ : coneSnd R G Q Flavour.hat.levels v = q := by simp [v]
  have hv : v = 0 := hbij.1 <| Finsupp.ext fun ⟨b, k⟩ => by
    rw [levelMap_blockCoeff (isSummable_hat f) (isSummable_hat c'), e₁, e₂, map_zero]
    exact DFunLike.congr_fun hxq _
  rw [← e₁, ← e₂, hv, map_zero, map_zero]
  exact ⟨rfl, rfl⟩

/-- The differential of the second complex squares to zero. -/
private theorem levelMap_levelMap (h : IsMatching e c c' f Flavour.hat)
    (v : G' × Flavour.hat.levels →₀ R) :
    levelMap c' Flavour.hat.levels (levelMap c' Flavour.hat.levels v) = 0 := by
  have : Finite G' := Finite.of_equiv _ e
  have := ordConnected_levels Flavour.hat
  rw [← LinearMap.comp_apply, levelMap_comp h.neg_target h.neg_target (isSummable_hat c')
    (isSummable_hat c') (isSummable_hat _), h.square]
  simp [levelMap, Finsupp.linearCombination_apply]

/-- **The isomorphism of a matching** is induced by the chain map and matches the classes on sets of
generators that are kept. -/
theorem exists_equiv_of_isMatching (h : IsMatching e c c' f Flavour.hat) :
    ∃ E : levelHomology c Flavour.hat.levels ≃ₗ[R[X]] levelHomology c' Flavour.hat.levels,
      InducesOnHomology (levelMap f Flavour.hat.levels) E.toLinearMap ∧
        ∀ {T : Set G} {T' : Set G'}, KeepsMatching e c' f T T' → ∀ a,
          IsClassOn T a ↔ IsClassOn T' (E a) := by
  have : Finite G' := Finite.of_equiv _ e
  have := ordConnected_levels Flavour.hat
  set L := Flavour.hat.levels
  set F := levelMap f L
  set δ : Module.End R (G × L →₀ R) := levelMap c L
  set δ' : Module.End R (G' × L →₀ R) := levelMap c' L
  have hδ : F ∘ₗ δ = δ' ∘ₗ F := by
    rw [levelMap_comp h.neg_source h.neg (isSummable_hat c) (isSummable_hat f) (isSummable_hat _),
      levelMap_comp h.neg h.neg_target (isSummable_hat f) (isSummable_hat c') (isSummable_hat _),
      h.comm]
  have hU : F ∘ₗ lowerLevel R G L = lowerLevel R G' L ∘ₗ F :=
    LinearMap.ext fun v => (lowerLevel_levelMap Flavour.hat (isSummable_hat f) h.neg v).symm
  have hcU := commute_lowerLevel (R := R) Flavour.hat (isSummable_hat c) h.neg_source
  have hcU' := commute_lowerLevel (R := R) Flavour.hat (isSummable_hat c') h.neg_target
  obtain ⟨m, hm⟩ := exists_inducesOnHomology (cG := c) (cG' := c') hδ hU
  have hδv : ∀ v, F (δ v) = δ' (F v) := LinearMap.congr_fun hδ
  have hsqv : ∀ v, δ' (δ' v) = 0 := levelMap_levelMap h
  -- cycles on the second set come from cycles on the first one
  have hsurj : ∀ {T : Set G} {T' : Set G'}, KeepsMatching e c' f T T' → ∀ b, IsClassOn T' b →
      ∃ a, IsClassOn T a ∧ m a = b := by
    rintro T T' hT _ ⟨w, hw, hwT, rfl⟩
    obtain ⟨x, hx, q, -, q', rfl⟩ := exists_decomposition h hT fun p hp => hwT p hp
    obtain ⟨hx0, rfl⟩ := eq_zero_of_add_eq_zero h (x := δ x) (q := q') <| by
      refine Eq.trans ?_ ((PolynomialHomology.mem_stableCycles hcU').1 hw)
      refine Eq.symm ((map_add δ' _ _).trans ?_)
      exact congrArg (· + _) ((map_add δ' _ _).trans (by rw [hsqv, add_zero, ← hδv]))
    have hv := (PolynomialHomology.mem_stableCycles hcU).2 hx0
    obtain ⟨hfv, e₁⟩ := hm.2.2 x hv
    refine ⟨_, ⟨x, hv, hx, rfl⟩, e₁.trans (PolynomialHomology.cycleClass_eq hcU'
      (hv := (PolynomialHomology.mem_stableCycles hcU').1 hfv)
      (hw := (PolynomialHomology.mem_stableCycles hcU').1 hw) ⟨-pairChains R e q, ?_⟩)⟩
    refine (map_neg δ' _).trans ?_
    rw [map_zero]
    abel
  have huniv : KeepsMatching e c' f Set.univ Set.univ :=
    ⟨fun _ _ _ h => absurd trivial h, fun _ _ _ h => absurd trivial h, fun _ _ => trivial,
      fun _ _ => trivial⟩
  have hinj : Injective m := (injective_iff_map_eq_zero m).2 fun a ha => by
    obtain ⟨v, hv, rfl⟩ := PolynomialHomology.exists_cycleClass_eq hcU a
    obtain ⟨hfv, e₁⟩ := hm.2.2 v ((PolynomialHomology.mem_stableCycles hcU).2 hv)
    obtain ⟨w, hw⟩ := (PolynomialHomology.cycleClass_eq_zero hcU'
      (hv := (PolynomialHomology.mem_stableCycles hcU').1 hfv)).1 (e₁.symm.trans ha)
    obtain ⟨x, -, q, -, q', rfl⟩ := exists_decomposition h huniv (w := w) fun _ _ => trivial
    obtain ⟨hx0, -⟩ := eq_zero_of_add_eq_zero h (x := v - δ x) (q := -q') <| by
      have e₂ : F v = F (δ x) + δ' (pairChains R e q') := by
        refine hw.symm.trans ((map_add δ' _ _).trans ?_)
        exact congrArg (· + _) ((map_add δ' _ _).trans (by rw [hsqv, add_zero, ← hδv]))
      refine (congrArg₂ (· + ·) (map_sub F v (δ x))
        ((congrArg δ' (map_neg (pairChains R e) q')).trans (map_neg δ' _))).trans ?_
      rw [e₂]
      abel
    exact (PolynomialHomology.cycleClass_eq_zero hcU).2 ⟨x, (sub_eq_zero.1 hx0).symm⟩
  have hsurj' : Surjective m := fun b => by
    obtain ⟨w, hw, rfl⟩ := PolynomialHomology.exists_cycleClass_eq hcU' b
    obtain ⟨a, -, ha⟩ := hsurj huniv _ ⟨w, (PolynomialHomology.mem_stableCycles hcU').2 hw,
      fun _ _ => trivial, rfl⟩
    exact ⟨a, ha⟩
  refine ⟨LinearEquiv.ofBijective m ⟨hinj, hsurj'⟩, hm, fun hT a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · refine ha.map hm fun x hx y hy i hi j hj => ?_
    rw [show i = 0 from hi, show j = 0 from hj, sub_zero]
    exact hT.map x hx y hy
  · obtain ⟨a', ha', e₁⟩ := hsurj hT _ ha
    exact hinj e₁ ▸ ha'

/-- **The isomorphism of a matching restricts** to the subcomplexes on sets of generators that are
kept. -/
theorem restrictsTo_of_isMatching (h : IsMatching e c c' f Flavour.hat)
    {F : levelHomology c Flavour.hat.levels ≃ₗ[R[X]] levelHomology c' Flavour.hat.levels}
    (hF : InducesOnHomology (levelMap f Flavour.hat.levels) F.toLinearMap) {ι : Type*} [Preorder ι]
    {T : ι → Set G} {T' : ι → Set G'} (hT : Monotone T) (hT' : Monotone T')
    (hk : ∀ i, KeepsMatching e c' f (T i) (T' i)) : RestrictsTo T T' F := by
  have : Finite G' := Finite.of_equiv _ e
  set φ := levelMap f Flavour.hat.levels
  set δ : Module.End R (G × Flavour.hat.levels →₀ R) := levelDifferential c Flavour.hat.levels
  set δ' : Module.End R (G' × Flavour.hat.levels →₀ R) := levelDifferential c' Flavour.hat.levels
  have hd : ∀ v, φ (δ v) = δ' (φ v) := LinearMap.congr_fun hF.1
  have hsq : ∀ v, δ' (δ' v) = 0 := levelMap_levelMap h
  have hδ : ∀ x q q', δ' (φ x + δ' (pairChains R e q) + pairChains R e q') =
      φ (δ x) + δ' (pairChains R e q') := fun x q q' => by
    rw [map_add, map_add, hsq, add_zero, hd]
  refine restrictsTo_of_inducesOnHomology hF hT hT' (fun i v hv => ?_) (fun i v hv ⟨w, hw, e₁⟩ => ?_)
    fun i w hw => ?_
  · exact levelMap_mem_chainsOn (hk i).map hv
  · obtain ⟨x, hx, q, -, q', rfl⟩ := exists_decomposition h (hk i) hw
    obtain ⟨hx0, -⟩ := eq_zero_of_add_eq_zero h (x := v - δ x) (q := -q') <| by
      refine (congrArg₂ (· + ·) (map_sub φ v (δ x))
        ((congrArg δ' (map_neg (pairChains R e) q')).trans (map_neg δ' _))).trans ?_
      rw [← (hδ x q q').symm.trans e₁]
      abel
    exact ⟨x, hx, (sub_eq_zero.1 hx0).symm⟩
  · obtain ⟨x, hx, q, hq, q', rfl⟩ := exists_decomposition h (hk i) hw.1
    obtain ⟨hx0, rfl⟩ := eq_zero_of_add_eq_zero h (x := δ x) (q := q') ((hδ x q q').symm.trans hw.2)
    refine ⟨x, ⟨hx, hx0⟩, pairChains R e q, ?_, ?_⟩
    · exact Finsupp.supported_comap_lmapDomain R R _ {p : G' × Flavour.hat.levels | p.1 ∈ T' i} hq
    · show δ' _ = _ - φ x
      rw [map_zero]
      abel

omit [Finite G] in
/-- **Triangular maps.**  An isomorphism induced by a map with units between partners that lowers a
weight elsewhere restricts to the subcomplexes on sets of generators that it does not leave and that
contain the partners of their generators only. -/
theorem restrictsTo_of_triangular [Finite G']
    {F : levelHomology c Flavour.hat.levels ≃ₗ[R[X]] levelHomology c' Flavour.hat.levels}
    (hF : InducesOnHomology (levelMap f Flavour.hat.levels) F.toLinearMap) {e : G ≃ G'}
    (hneg : ∀ x y n, n < 0 → f x y n = 0) (hu : ∀ x, IsUnit (f x (e x) 0)) {α : Type*} [Preorder α]
    {wt : G' → α} (hwt : ∀ x y, f x y 0 ≠ 0 → y = e x ∨ wt y < wt (e x))
    {ι : Type*} [Preorder ι] {T : ι → Set G} {T' : ι → Set G'} (hT : Monotone T) (hT' : Monotone T')
    (hf : ∀ i, ∀ x ∈ T i, ∀ y ∉ T' i, f x y 0 = 0) (he : ∀ i x, e x ∈ T' i → x ∈ T i) :
    RestrictsTo T T' F := by
  have hbij := bijective_levelMap_of_triangular_zero hneg hu hwt
    (L := Flavour.hat.levels) (Set.finite_singleton (0 : ℤ)).bddBelow
  set φ := levelMap f Flavour.hat.levels
  have hd : ∀ v, φ (levelDifferential c Flavour.hat.levels v) =
      levelDifferential c' Flavour.hat.levels (φ v) := LinearMap.congr_fun hF.1
  have hsurj : ∀ i, ∀ w ∈ chainsOn R (T' i), ∃ v ∈ chainsOn R (T i), φ v = w := fun i w hw => by
    refine (Submodule.span_le.2 ?_ : _ ≤ (chainsOn R (T i)).map φ)
      ((Finsupp.supported_eq_span_single R _).le hw)
    rintro _ ⟨⟨y, j⟩, hy, rfl⟩
    have hwf : WellFounded fun y y' : G' => wt y < wt y' :=
      have : IsTrans G' fun y y' => wt y < wt y' := ⟨fun _ _ _ => lt_trans⟩
      have : Std.Irrefl fun y y' : G' => wt y < wt y' := ⟨fun _ => lt_irrefl _⟩
      Finite.wellFounded_of_trans_of_irrefl _
    induction y using hwf.induction with
    | _ y ih =>
    obtain ⟨x, rfl⟩ := e.surjective y
    have hv : φ (Finsupp.single (x, j) 1) ∈ (chainsOn R (T i)).map φ :=
      ⟨_, Finsupp.single_mem_supported R 1 (he i x hy), rfl⟩
    refine single_mem_of_isUnit hv ((levelMap_hat_single f x j _).symm ▸ hu x :
      IsUnit (φ (Finsupp.single (x, j) 1) (e x, j))) fun ⟨y', j'⟩ hq h0 => ?_
    obtain rfl : j' = j := Subtype.ext (j'.2.trans j.2.symm)
    rw [levelMap_hat_single] at h0
    exact ih y' ((hwt x y' h0).resolve_left fun h1 => hq (by rw [h1]))
      (by_contra fun h1 => h0 (hf i x (he i x hy) y' h1))
  refine restrictsTo_of_inducesOnHomology hF hT hT' (fun i v hv => levelMap_mem_chainsOn (hf i) hv)
    (fun i v hv ⟨w, hw, h1⟩ => ?_) fun i w hw => ?_
  · obtain ⟨b, hb, rfl⟩ := hsurj i w hw
    exact ⟨b, hb, hbij.1 ((hd b).trans h1)⟩
  · obtain ⟨v, hv, rfl⟩ := hsurj i w hw.1
    exact ⟨v, ⟨hv, hbij.1 ((hd v).trans (hw.2.trans (map_zero φ).symm))⟩, by simp⟩

end FurtherProofs.ContactClass

end
