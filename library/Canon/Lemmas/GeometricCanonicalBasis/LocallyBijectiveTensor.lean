import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.CategoryTheory.Localization.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.LinearAlgebra.TensorProduct.Vanishing

/-!
# Tensor products and locally bijective morphisms

For presheaves of modules over a presheaf of commutative rings on a site, the tensor product of a
presheaf with a locally bijective morphism is locally bijective. So the sheaf associated with a
tensor product of presheaves of modules depends only on the sheaves associated with the factors.

## Main results

* `isMonoidal_inverseImage_W_toPresheaf`: the morphisms of presheaves of modules that become
  isomorphisms after sheafification are stable under tensor products.
-/

universe u v₁ u₁

open CategoryTheory MonoidalCategory Opposite TensorProduct

namespace ComparisonTheorems.GeometricCanonicalBasis

section Relations

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {ι : Type*} [Fintype ι] [DecidableEq M]

/-- If `∑ i, x i ⊗ₜ n i = 0` in `M ⊗ N`, then in the tensor product of `N` with the free module on
`M` the element `∑ i, [x i] ⊗ₜ n i` is a finite sum of elements `r ⊗ₜ y` with `r` a relation
between elements of `M`. -/
theorem exists_relations_of_sum_tmul_eq_zero (x : ι → M) (n : ι → N)
    (h : ∑ i, x i ⊗ₜ[R] n i = 0) :
    ∃ s : Finset ((M →₀ R) × N), (∀ p ∈ s, Finsupp.linearCombination R id p.1 = 0) ∧
      ∀ m, (∑ i, if x i = m then n i else 0) = ∑ p ∈ s, p.1 m • p.2 := by
  let G : (M →₀ R) →ₗ[R] M := Finsupp.linearCombination R id
  have hG : Function.Surjective G := Finsupp.linearCombination_id_surjective R M
  have hex := rTensor_exact (M := ↥(LinearMap.ker G)) N G.exact_subtype_ker_map hG
  obtain ⟨t, ht⟩ := (hex (∑ i, Finsupp.single (x i) 1 ⊗ₜ n i)).1 (by simp [G, h])
  obtain ⟨s, rfl⟩ := exists_finset t
  refine ⟨s.map ((Function.Embedding.subtype _).prodMap (.refl N)), fun p hp => ?_, fun m => ?_⟩
  · obtain ⟨p, -, rfl⟩ := Finset.mem_map.1 hp
    exact p.1.2
  · apply_fun fun e => finsuppScalarLeft R N M e m at ht
    simp only [map_sum, LinearMap.rTensor_tmul, finsuppScalarLeft_apply_tmul_apply,
      Finsupp.finsetSum_apply, Finsupp.single_apply, ite_smul, one_smul, zero_smul,
      Submodule.subtype_apply] at ht
    rw [← ht, Finset.sum_map]
    rfl

/-- Relations as in `exists_relations_of_sum_tmul_eq_zero`, which may hold only after a
restriction along a ring homomorphism, make the restricted sum of tensors vanish. -/
theorem sum_tmul_eq_zero_of_relations {S M' N' κ : Type*} [CommRing S] [AddCommGroup M']
    [Module S M'] [AddCommGroup N'] [Module S N'] {φ : R →+* S} (f : M →ₛₗ[φ] M') (x : ι → M)
    (n : ι → N') (s : Finset κ) (k : κ → M →₀ R) (y : κ → N')
    (hk : ∀ j ∈ s, Finsupp.linearCombination R id (k j) = 0)
    (h : ∀ m, (∑ i, if x i = m then n i else 0) = ∑ j ∈ s, φ (k j m) • y j) :
    ∑ i, f (x i) ⊗ₜ[S] n i = 0 := by
  let T : Finset M := Finset.univ.image x ∪ s.biUnion fun j => (k j).support
  have h₁ : ∑ i, f (x i) ⊗ₜ[S] n i =
      ∑ m ∈ T, f m ⊗ₜ[S] (∑ i, if x i = m then n i else 0) := by
    simp_rw [tmul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (x i), if_pos rfl]
    · exact fun m _ hm => by rw [if_neg hm.symm, tmul_zero]
    · exact fun hx => absurd (Finset.mem_union_left _
        (Finset.mem_image_of_mem x (Finset.mem_univ i))) hx
  rw [h₁]
  simp_rw [h, tmul_sum, tmul_smul, smul_tmul']
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj => ?_
  have h₂ : ∑ m ∈ T, φ (k j m) • f m = f (Finsupp.linearCombination R id (k j)) := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset (s := T), map_sum]
    · simp
    · exact (Finset.subset_biUnion_of_mem (fun j => (k j).support) hj).trans
        Finset.subset_union_right
    · simp
  rw [← sum_tmul, h₂, hk j hj, map_zero, zero_tmul]

end Relations

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}

/-- A finite intersection of covering sieves is covering. -/
theorem finset_inf_mem {U : C} {κ : Type*} (s : Finset κ) {S : κ → Sieve U}
    (h : ∀ j ∈ s, S j ∈ J U) : s.inf S ∈ J U :=
  Finset.inf_induction (J.top_mem U) (fun _ h₁ _ h₂ => J.intersection_covering h₁ h₂) h

/-- A morphism in a finite intersection of sieves lies in each of them. -/
theorem arrows_of_finset_inf {U V : C} {i : V ⟶ U} {κ : Type*} {s : Finset κ} {S : κ → Sieve U}
    (h : (s.inf S).arrows i) {j : κ} (hj : j ∈ s) : (S j).arrows i :=
  (Finset.inf_le hj : s.inf S ≤ S j) _ h

variable {R : Cᵒᵖ ⥤ CommRingCat.{u}}

variable (R) in
/-- The tensor product of presheaves of modules is additive in both factors. -/
theorem monoidalPreadditive_presheafOfModules :
    MonoidalPreadditive (PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)) where
  whiskerLeft_zero {_ _ _} := by
    ext U : 1
    exact MonoidalPreadditive.whiskerLeft_zero (C := ModuleCat (R.obj U))
  zero_whiskerRight {_ _ _} := by
    ext U : 1
    exact MonoidalPreadditive.zero_whiskerRight (C := ModuleCat (R.obj U))
  whiskerLeft_add {_ _ _} _ _ := by
    ext U : 1
    exact MonoidalPreadditive.whiskerLeft_add (C := ModuleCat (R.obj U)) _ _
  add_whiskerRight {_ _ _} _ _ := by
    ext U : 1
    exact MonoidalPreadditive.add_whiskerRight (C := ModuleCat (R.obj U)) _ _

variable
  (F : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat))
  {G₁ G₂ : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)} (g : G₁ ⟶ G₂)

/-- The tensor product with a presheaf of modules preserves locally surjective morphisms. -/
theorem isLocallySurjective_whiskerLeft
    (hs : Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf _).map g)) :
    Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf _).map (F ◁ g)) where
  imageSieve_mem {U} t := by
    change (F.obj (op U) : Type u) ⊗[R.obj (op U)] (G₂.obj (op U) : Type u) at t
    induction t using TensorProduct.induction_on with
    | zero =>
      refine J.superset_covering (fun V i _ => ⟨0, ?_⟩) (J.top_mem U)
      rw [map_zero]
      exact (map_zero _).symm
    | tmul x y =>
      refine J.superset_covering (fun V i hi => ?_) (hs.imageSieve_mem y)
      obtain ⟨z, hz⟩ := hi
      exact ⟨(show (F.obj (op V) : Type u) from F.map i.op x) ⊗ₜ[R.obj (op V)]
        (show (G₁.obj (op V) : Type u) from z), congrArg (fun w : (G₂.obj (op V) : Type u) =>
          (show (F.obj (op V) : Type u) from F.map i.op x) ⊗ₜ[R.obj (op V)] w) hz⟩
    | add t t' ht ht' =>
      refine J.superset_covering (fun V i hi => ?_) (J.intersection_covering ht ht')
      obtain ⟨⟨z, hz⟩, ⟨z', hz'⟩⟩ := hi
      refine ⟨z + z', ?_⟩
      rw [map_add, hz, hz']
      exact (map_add _ _ _).symm

/-- A section of `F ⊗ G₁` that a locally bijective morphism `G₁ ⟶ G₂` sends to zero in `F ⊗ G₂` is
locally zero. -/
theorem equalizerSieve_zero_mem_of_whiskerLeft_eq_zero
    (hi : Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf _).map g))
    (hs : Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf _).map g)) {U : C}
    (t : (F ⊗ G₁).obj (op U)) (ht : (F ◁ g).app (op U) t = 0) :
    Presheaf.equalizerSieve (F := (F ⊗ G₁).presheaf) (X := op U) t 0 ∈ J U := by
  classical
  obtain ⟨l, x, n, rfl⟩ := TensorProduct.exists_sum_tmul_eq
    (show (F.obj (op U) : Type u) ⊗[R.obj (op U)] (G₁.obj (op U) : Type u) from t)
  obtain ⟨s, hs₀, hs₁⟩ := exists_relations_of_sum_tmul_eq_zero (R := R.obj (op U)) x
    (fun j => (g.app (op U) (n j) : (G₂.obj (op U) : Type u))) ((map_sum
      ((g.app (op U)).hom.lTensor (F.obj (op U) : Type u)) _ _).symm.trans ht)
  -- it suffices to restrict to `V ⟶ U` on which the second factors of the relations lift to `G₁`
  refine J.transitive (finset_inf_mem s fun p _ => hs.imageSieve_mem p.2) _ fun V i hV => ?_
  have hz (p : s) : ∃ z : (G₁.obj (op V) : Type u), g.app (op V) z = G₂.map i.op p.1.2 :=
    arrows_of_finset_inf hV p.2
  choose z hz using hz
  let e (m : (F.obj (op U) : Type u)) : (G₁.obj (op V) : Type u) :=
    ∑ j, if x j = m then G₁.restrictₛₗ i.op (n j) else 0
  let e' (m : (F.obj (op U) : Type u)) : (G₁.obj (op V) : Type u) :=
    ∑ p : s, (R.map i.op).hom (p.1.1 m) • z p
  have he (m) : g.app (op V) (e m) = g.app (op V) (e' m) := by
    have h := congrArg (G₂.restrictₛₗ i.op) (hs₁ m)
    rw [map_sum, map_sum] at h
    have h₁ : g.app (op V) (e m) =
        ∑ j, G₂.restrictₛₗ i.op (if x j = m then g.app (op U) (n j) else 0) := by
      refine (map_sum (g.app (op V)).hom _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
      split_ifs
      · exact PresheafOfModules.naturality_apply g i.op (n j)
      · rw [map_zero, map_zero]
    have h₂ : g.app (op V) (e' m) = ∑ p ∈ s, G₂.restrictₛₗ i.op (p.1 m • p.2) := by
      rw [← Finset.sum_coe_sort]
      refine (map_sum (g.app (op V)).hom _ _).trans (Finset.sum_congr rfl fun p _ => ?_)
      exact (((g.app (op V)).hom.map_smul _ _).trans (congrArg _ (hz p))).trans
        ((G₂.restrictₛₗ i.op).map_smulₛₗ _ _).symm
    exact h₁.trans (h.trans h₂.symm)
  -- over a covering of `V` the relations hold in `G₁`
  let T : Finset (F.obj (op U) : Type u) :=
    Finset.univ.image x ∪ s.biUnion fun p => p.1.support
  refine J.superset_covering (fun W k hk => ?_) (finset_inf_mem (J := J) T fun m _ =>
    hi.equalizerSieve_mem (X := op V) (e m) (e' m) (he m))
  have hk' (m) : G₁.map k.op (e m) = G₁.map k.op (e' m) := by
    by_cases hm : m ∈ T
    · exact arrows_of_finset_inf hk hm
    · have h₁ : e m = 0 := Finset.sum_eq_zero fun j _ => if_neg fun h => hm
        (Finset.mem_union_left _ (Finset.mem_image.2 ⟨j, Finset.mem_univ _, h⟩))
      have h₂ : e' m = 0 := Finset.sum_eq_zero fun p _ => by
        have : p.1.1 m = 0 := Finsupp.notMem_support_iff.1 fun h => hm
          (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨p.1, p.2, h⟩))
        rw [this, map_zero, zero_smul]
      rw [h₁, h₂]
  have hk'' (m) : (∑ j, if x j = m then G₁.restrictₛₗ (k ≫ i).op (n j) else 0) =
      ∑ p : s, (R.map (k ≫ i).op).hom (p.1.1 m) • G₁.restrictₛₗ k.op (z p) := by
    have h₁ : G₁.restrictₛₗ k.op (e m) =
        ∑ j, if x j = m then G₁.restrictₛₗ (k ≫ i).op (n j) else 0 := by
      refine (map_sum (G₁.restrictₛₗ k.op) _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
      split_ifs
      · exact (G₁.map_comp_apply i.op k.op (n j)).symm
      · exact map_zero _
    have h₂ : G₁.restrictₛₗ k.op (e' m) =
        ∑ p : s, (R.map (k ≫ i).op).hom (p.1.1 m) • G₁.restrictₛₗ k.op (z p) := by
      refine (map_sum (G₁.restrictₛₗ k.op) _ _).trans (Finset.sum_congr rfl fun p _ => ?_)
      refine ((G₁.restrictₛₗ k.op).map_smulₛₗ _ _).trans ?_
      congr 1
      exact (ConcreteCategory.congr_hom (R.map_comp i.op k.op) (p.1.1 m)).symm
    exact h₁.symm.trans ((hk' m).trans h₂)
  have h := sum_tmul_eq_zero_of_relations (F.restrictₛₗ (k ≫ i).op) x
    (fun j => G₁.restrictₛₗ (k ≫ i).op (n j)) Finset.univ (fun p : s => p.1.1)
    (fun p => G₁.restrictₛₗ k.op (z p)) (fun p _ => hs₀ p.1 p.2) hk''
  change (F ⊗ G₁).restrictₛₗ (k ≫ i).op _ = (F ⊗ G₁).restrictₛₗ (k ≫ i).op 0
  rw [map_zero]
  exact (map_sum ((F ⊗ G₁).restrictₛₗ (k ≫ i).op) _ _).trans h

/-- The tensor product with a presheaf of modules preserves locally bijective morphisms. -/
theorem isLocallyInjective_whiskerLeft
    (hi : Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf _).map g))
    (hs : Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf _).map g)) :
    Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf _).map (F ◁ g)) where
  equalizerSieve_mem {U} (t t' : (F ⊗ G₁).obj U) (h : (F ◁ g).app U t = (F ◁ g).app U t') := by
    have h₀ : (F ◁ g).app U (t - t') = 0 := by rw [map_sub, h, sub_self]
    refine J.superset_covering (fun V i hV => ?_)
      (equalizerSieve_zero_mem_of_whiskerLeft_eq_zero F g hi hs (t - t') h₀)
    have hV' : (F ⊗ G₁).restrictₛₗ i.op (t - t') = (F ⊗ G₁).restrictₛₗ i.op 0 := hV
    rw [map_sub, map_zero, sub_eq_zero] at hV'
    exact hV'

variable (J R) in
/-- The morphisms of presheaves of modules that become isomorphisms after sheafification are stable
under tensor products. -/
theorem isMonoidal_inverseImage_W_toPresheaf [J.WEqualsLocallyBijective AddCommGrpCat.{u}] :
    (J.W.inverseImage
      (PresheafOfModules.toPresheaf.{u} (R ⋙ forget₂ CommRingCat RingCat))).IsMonoidal := by
  have h (F : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat))
      {G₁ G₂ : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)} (g : G₁ ⟶ G₂)
      (hg : J.W.inverseImage (PresheafOfModules.toPresheaf.{u} _) g) :
      J.W.inverseImage (PresheafOfModules.toPresheaf.{u} _) (F ◁ g) := by
    obtain ⟨h₁, h₂⟩ := (J.W_iff_isLocallyBijective _).1 hg
    exact (J.W_iff_isLocallyBijective _).2
      ⟨isLocallyInjective_whiskerLeft F g h₁ h₂, isLocallySurjective_whiskerLeft F g h₂⟩
  exact
    { whiskerLeft := fun F _ _ g hg => h F g hg
      whiskerRight := fun f hf F =>
        ((J.W.inverseImage (PresheafOfModules.toPresheaf.{u} _)).arrow_mk_iso_iff
          (Arrow.isoMk (β_ _ F) (β_ _ F))).2 (h F f hf) }

end ComparisonTheorems.GeometricCanonicalBasis
