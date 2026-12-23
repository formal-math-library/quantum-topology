import Canon.Lemmas.Links2.Proofs.SingularHomology.Quotient
import Canon.Lemmas.SingularHomology.CoefficientChange
import Canon.Lemmas.SingularHomology.PairIsoNaturality

/-!
# The official relative homology classes of integral singular chains

A chain of `X` whose boundary lies in a subset `A` has a class in the official relative homology
`TopCat.relativeSingularHomologyFunctor ℤ n` of the pair `(X, A)`, which is built from normalized
chains in degrees `ℤ`.

## Main results

* `Published2.Links.SingularChains.relClass`: the class of a chain.
* `Published2.Links.SingularChains.exists_relClass`, `relClass_eq_zero_iff`: every class comes from
  a chain with boundary in `A`, and the class vanishes exactly if the chain is a boundary up to a
  chain in `A`.
* `Published2.Links.SingularChains.map_pairRestrict_relClass`: the classes of a chain for two
  subsets `A ⊆ B` correspond.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Limits

namespace Published2.Links.SingularChains

variable {X : Type} [TopologicalSpace X] {A B : Set X} {n : ℕ}

/-- The comparison of the two official relative homologies of a pair, of all singular chains in
degrees `ℕ` and of the normalized ones in degrees `ℤ`. -/
def comparison (A : Set X) (n : ℕ) : TopPair.singularHomology ℤ (subsetPair A) n ≅
    (TopCat.relativeSingularHomologyFunctor ℤ (n : ℤ)).obj (TopCat.pair (TopCat.of X) A) :=
  (TopCat.relativeSingularHomologyIso ℤ (TopCat.pair (TopCat.of X) A).hom n).symm

/-- The chains whose boundary lies in `A`. -/
def IsRelativeCycle (A : Set X) (c : Canon.singularChains X n) : Prop :=
  IsCycle ℤ (TopPair.singularChainComplex ℤ (subsetPair A)) n (modSubset A n c)

/-- In positive degree the boundary of a relative cycle lies in the subset. -/
theorem isRelativeCycle_succ {c : Canon.singularChains X (n + 1)} :
    IsRelativeCycle A c ↔ Canon.singularBoundary X n c ∈ Canon.chainsWithin A n := by
  rw [IsRelativeCycle, isCycle_succ_iff, ← modSubset_singularBoundary, modSubset_eq_zero_iff]

/-- Every chain of degree zero is a relative cycle. -/
theorem isRelativeCycle_zero (c : Canon.singularChains X 0) : IsRelativeCycle A c :=
  isCycle_zero ℤ _

/-- The class of a chain in the official relative homology; `0` if the boundary of the chain does
not lie in the subset. -/
def relClass (A : Set X) (n : ℕ) (c : Canon.singularChains X n) :
    (TopCat.relativeSingularHomologyFunctor ℤ (n : ℤ)).obj (TopCat.pair (TopCat.of X) A) :=
  (comparison A n).hom.hom
    (cycleClass ℤ (TopPair.singularChainComplex ℤ (subsetPair A)) n (modSubset A n c))

/-- Every class of the official relative homology is the class of a relative cycle. -/
theorem exists_relClass (z : (TopCat.relativeSingularHomologyFunctor ℤ (n : ℤ)).obj
    (TopCat.pair (TopCat.of X) A)) :
    ∃ c : Canon.singularChains X n, IsRelativeCycle A c ∧ relClass A n c = z := by
  obtain ⟨x, hx, hxz⟩ := exists_cycleClass ℤ
    (K := TopPair.singularChainComplex ℤ (subsetPair A)) n ((comparison A n).inv.hom z)
  obtain ⟨c, rfl⟩ := modSubset_surjective A n x
  exact ⟨c, hx, (congrArg (comparison A n).hom.hom hxz).trans
    (ConcreteCategory.congr_hom (comparison A n).inv_hom_id z)⟩

/-- The class is additive on relative cycles. -/
theorem relClass_add {c c' : Canon.singularChains X n} (hc : IsRelativeCycle A c)
    (hc' : IsRelativeCycle A c') : relClass A n (c + c') = relClass A n c + relClass A n c' := by
  rw [relClass, map_add, cycleClass_add ℤ n _ _ hc hc', map_add]
  rfl

/-- The relative cycles, as a group. -/
def relativeCycles (A : Set X) (n : ℕ) : AddSubgroup (Canon.singularChains X n) where
  carrier := {c | IsRelativeCycle A c}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, IsRelativeCycle, map_zero]
    exact IsCycle.zero ℤ n
  add_mem' {c c'} hc hc' := by
    rw [Set.mem_ofPred_eq, IsRelativeCycle, map_add]
    exact IsCycle.add ℤ n hc hc'
  neg_mem' {c} hc := by
    rw [Set.mem_ofPred_eq, IsRelativeCycle, map_neg]
    exact IsCycle.neg ℤ n hc

/-- The class of a multiple of a relative cycle. -/
theorem relClass_zsmul {c : Canon.singularChains X n} (hc : IsRelativeCycle A c) (k : ℤ) :
    relClass A n (k • c) = k • relClass A n c := by
  have h := map_zsmul (AddMonoidHom.mk' (fun c : relativeCycles A n => relClass A n c)
    fun c c' => relClass_add c.2 c'.2) k ⟨c, hc⟩
  simp only [AddMonoidHom.mk'_apply] at h
  rwa [AddSubgroupClass.coe_zsmul] at h

/-- The class vanishes exactly if the chain is a boundary up to a chain in the subset. -/
theorem relClass_eq_zero_iff {c : Canon.singularChains X n} (hc : IsRelativeCycle A c) :
    relClass A n c = 0 ↔
      ∃ b, c - Canon.singularBoundary X n b ∈ Canon.chainsWithin A n := by
  rw [relClass, map_eq_zero_iff _ ((ModuleCat.mono_iff_injective (comparison A n).hom).1
    inferInstance)]
  constructor
  · intro h0
    obtain ⟨y, hy⟩ := exists_d_eq_of_cycleClass_eq_zero ℤ n _ hc h0
    obtain ⟨b, rfl⟩ := modSubset_surjective A (n + 1) y
    exact ⟨b, (modSubset_eq_iff A n).1 (hy.symm.trans (modSubset_singularBoundary A n b).symm)⟩
  · rintro ⟨b, hb⟩
    rw [(modSubset_eq_iff A n).2 hb, modSubset_singularBoundary]
    exact cycleClass_d ℤ n _

/-- The chain map from the chains modulo `A` to those modulo a larger subset `B`. -/
def restrictChains (h : A ⊆ B) : TopPair.singularChainComplex ℤ (subsetPair A) ⟶
    TopPair.singularChainComplex ℤ (subsetPair B) :=
  cokernel.map ((TopCat.singularChainFunctor ℤ).map (TopCat.pair (TopCat.of X) A).hom)
    ((TopCat.singularChainFunctor ℤ).map (TopCat.pair (TopCat.of X) B).hom)
    ((TopCat.singularChainFunctor ℤ).map (TopCat.pairRestrict (TopCat.of X) h).left)
    ((TopCat.singularChainFunctor ℤ).map (TopCat.pairRestrict (TopCat.of X) h).right)
    (by rw [← Functor.map_comp, ← Functor.map_comp]; rfl)

/-- The chain map takes the class of a chain modulo `A` to its class modulo `B`. -/
theorem restrictChains_modSubset (h : A ⊆ B) (c : Canon.singularChains X n) :
    ((restrictChains h).f n).hom (modSubset A n c) = modSubset B n c := by
  have e : cokernel.π ((TopCat.singularChainComplex ℤ).map (subsetPair A).map) ≫
      restrictChains h = cokernel.π ((TopCat.singularChainComplex ℤ).map (subsetPair B).map) :=
    (cokernel.π_desc _ _ _).trans ((congrArg (· ≫ cokernel.π ((TopCat.singularChainFunctor ℤ).map
      (TopCat.pair (TopCat.of X) B).hom)) (CategoryTheory.Functor.map_id _ _)).trans
        (Category.id_comp _))
  exact congrArg (fun f => (f.f n).hom c) e

/-- Two commuting squares with isomorphisms into the same row compose. -/
theorem comp_eq_comp_of_squares {C : Type*} [Category* C] {P P' N N' S S' : C} (i : P ≅ N)
    (i' : P' ≅ N') (j : S ≅ N) (j' : S' ≅ N') {m : P ⟶ P'} {q : N ⟶ N'} {r : S ⟶ S'}
    (h : m ≫ i'.hom = i.hom ≫ q) (h' : r ≫ j'.hom = j.hom ≫ q) :
    (i ≪≫ j.symm).symm.hom ≫ m = r ≫ (i' ≪≫ j'.symm).symm.hom := by
  have e : i.inv ≫ m = q ≫ i'.inv := by rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, h]
  simp only [Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Category.assoc]
  rw [e, ← Category.assoc, ← h', Category.assoc]

/-- The comparison of the two official relative homologies is natural in the subset. -/
theorem comparison_hom_naturality (h : A ⊆ B) :
    (comparison A n).hom ≫ (TopCat.relativeSingularHomologyFunctor ℤ (n : ℤ)).map
        (TopCat.pairRestrict (TopCat.of X) h) =
      HomologicalComplex.homologyMap (restrictChains h) n ≫ (comparison B n).hom := by
  have w : (TopCat.pair (TopCat.of X) A).hom ≫ (TopCat.pairRestrict (TopCat.of X) h).right =
      (TopCat.pairRestrict (TopCat.of X) h).left ≫ (TopCat.pair (TopCat.of X) B).hom := rfl
  have e1 := TopCat.relativeSingularHomologyIsoNormalizedNat_hom_naturality ℤ
    (TopCat.pair (TopCat.of X) A).hom (TopCat.pair (TopCat.of X) B).hom
    (TopCat.pairRestrict (TopCat.of X) h).left (TopCat.pairRestrict (TopCat.of X) h).right w n
  have e2 := TopCat.homologyCokernelSingularIsoNormalized_hom_naturality ℤ
    (TopCat.pair (TopCat.of X) A).hom (TopCat.pair (TopCat.of X) B).hom
    (TopCat.pairRestrict (TopCat.of X) h).left (TopCat.pairRestrict (TopCat.of X) h).right w n
  exact comp_eq_comp_of_squares _ _ _ _ e1 e2

/-- The classes of a relative cycle for two subsets correspond. -/
theorem map_pairRestrict_relClass (h : A ⊆ B) {c : Canon.singularChains X n}
    (hc : IsRelativeCycle A c) :
    ((TopCat.relativeSingularHomologyFunctor ℤ (n : ℤ)).map
      (TopCat.pairRestrict (TopCat.of X) h)).hom (relClass A n c) = relClass B n c := by
  refine (ConcreteCategory.congr_hom (comparison_hom_naturality h) _).trans ?_
  refine congrArg (comparison B n).hom.hom ?_
  refine (homologyMap_cycleClass ℤ (restrictChains h) n _ hc).trans ?_
  rw [restrictChains_modSubset]

end Published2.Links.SingularChains

end
