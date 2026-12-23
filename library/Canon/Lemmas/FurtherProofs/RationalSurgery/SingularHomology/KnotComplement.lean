/-
Complements of arcs, knots and spheres in a sphere.
-/
import Canon.Lemmas.SingularHomology.CellComplement
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.SingularHomology.SphereHomology

/-!
# Complements of arcs, knots and spheres in a sphere

Let `S` be a topological `n`-sphere: a space with a homeomorphism `e` onto the unit sphere of
`ℝ^(n+1)`.  This file applies the results on complements of embedded cells and spheres to `S`.
Embedded means: the image of an injective continuous map; no tameness is assumed, so wild arcs
and wild knots are included.  Coefficients are in a non-zero module `M` over a ring.

* `SingularHomology.isPathConnected_compl_range_circle_of_homeomorph_sphere`: for `n ≥ 3` the
  complement of a knot is path-connected.
* `SingularHomology.nonempty_singularHomology_compl_range_circle_linearEquiv`,
  `SingularHomology.subsingleton_singularHomology_compl_range_circle`: in positive degrees `i` the
  homology of the complement of a knot is `M` for `i + 2 = n` and zero otherwise.
* `Function.Periodic.exists_circle_map`: a knot given by a periodic parametrisation is the image
  of an injective continuous map from the circle.

## Links

For finitely many pairwise disjoint closed subsets `K j` of a space `X` without homology in
degrees `i` and `i + 1`, the Mayer-Vietoris sequence shows that the homology in degree `i` of the
complement of the union is the product of the homologies of the complements of the `K j`
(`SingularHomology.bijective_map_subspaceInclusion_compl_iUnion`), and the complement of the
union is path-connected if the complements of the `K j` are and `X` has no first homology
(`SingularHomology.isPathConnected_compl_iUnion`).  For a link of `μ` components in a topological
sphere, given by pairwise disjoint embedded circles:

* `SingularHomology.isPathConnected_compl_iUnion_range_circle`: the complement is path-connected
  for `n ≥ 3`.
* `SingularHomology.nonempty_singularHomology_compl_iUnion_range_circle_linearEquiv`: the
  homology of the complement in degree `n - 2` is `M^μ`.
* `SingularHomology.nonempty_abelianization_fundamentalGroup_compl_iUnion_range_circle_addEquiv`:
  the abelianisation of the group of a link of `μ` components in a three-sphere is `ℤ^μ`.
-/

universe w v u t

open CategoryTheory Limits AlgebraicTopology Set
open scoped unitInterval

namespace FurtherProofs.RationalSurgery

/-- A continuous curve of period `2π` which takes equal values only at parameters that differ by
a multiple of `2π` traces out the image of an injective continuous map from the circle. -/
theorem Function.Periodic.exists_circle_map {S : Type*} [TopologicalSpace S] {f : ℝ → S}
    (hp : Function.Periodic f (2 * Real.pi)) (hf : Continuous f)
    (hinj : ∀ s t, f s = f t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    ∃ γ : C(Circle, S), Function.Injective γ ∧ range γ = range f := by
  have hc : Continuous (hp.lift : AddCircle (2 * Real.pi) → S) :=
    continuous_quot_lift _ hf
  have hl : Function.Injective (hp.lift : AddCircle (2 * Real.pi) → S) := by
    intro a b hab
    induction a using QuotientAddGroup.induction_on with
    | H s =>
      induction b using QuotientAddGroup.induction_on with
      | H t =>
        obtain ⟨k, hk⟩ := hinj s t hab
        rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
        exact ⟨k, by rw [hk, zsmul_eq_mul]⟩
  refine ⟨⟨hp.lift ∘ AddCircle.homeomorphCircle'.symm,
    hc.comp AddCircle.homeomorphCircle'.symm.continuous⟩,
    hl.comp AddCircle.homeomorphCircle'.symm.injective, ?_⟩
  change range (hp.lift ∘ AddCircle.homeomorphCircle'.symm) = range f
  rw [range_comp, AddCircle.homeomorphCircle'.symm.surjective.range_eq, image_univ]
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    induction a using QuotientAddGroup.induction_on with
    | H s => exact ⟨s, rfl⟩
  · rintro ⟨s, rfl⟩
    exact ⟨(s : AddCircle (2 * Real.pi)), rfl⟩

end FurtherProofs.RationalSurgery

namespace FurtherProofs.RationalSurgery.SingularHomology

open _root_.SingularHomology
open FurtherProofs.RationalSurgery

section Sphere

variable {R : Type v} [Ring R] (M : ModuleCat.{t} R)

variable {S : Type} [TopologicalSpace S] {n : ℕ}
  (e : S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

include e in
/-- The complement of a point of a topological sphere is acyclic. -/
theorem isAcyclic_compl_singleton_of_homeomorph_sphere (x : S) :
    IsAcyclic M ({x}ᶜ : Set S) := by
  have := Metric.contractibleSpace_sphere_compl_singleton (e x)
  have : ContractibleSpace ↥({x}ᶜ : Set S) :=
    (e.subtype (p := fun y => y ∈ ({x}ᶜ : Set S))
      (q := fun z => z ∈ ({e x}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)))
      fun y => by simp).contractibleSpace
  exact isAcyclic_of_contractibleSpace M _

include e in
variable {M} in
/-- In positive degrees `i`, the homology of the complement in a topological `n`-sphere of a set
obtained from the empty set by `j` suspensions is the coefficient module when `i + j = n`. -/
theorem IsSphereLike.nonempty_linearEquiv_of_homeomorph_sphere {j : ℕ} {K : Set S}
    (h : IsSphereLike M j K) {i : ℕ} (hi : i ≠ 0) (hin : i + j = n) :
    Nonempty ((((singularHomologyFunctor (ModuleCat.{t} R) i).obj M).obj
      (TopCat.of ↥Kᶜ)) ≃ₗ[R] M) := by
  obtain ⟨a⟩ := h.nonempty_iso hi
  obtain ⟨b⟩ := nonempty_singularHomologyFunctor_sphere_iso M (d := n) (by omega)
  subst hin
  exact ⟨(a ≪≫ singularHomologyIsoOfHomeomorph M (i + j) e ≪≫ b).toLinearEquiv⟩

variable [Nontrivial M]

include e in
variable {M} in
/-- The complement in a topological `n`-sphere of a set obtained from the empty set by `j + 2`
suspensions is path-connected, unless `n` is `j + 1` or `j + 2`. -/
theorem IsSphereLike.isPathConnected_compl_of_homeomorph_sphere {j : ℕ} {K : Set S}
    (h : IsSphereLike M (j + 2) K) (h₁ : j + 1 ≠ n) (h₂ : j + 2 ≠ n) : IsPathConnected Kᶜ := by
  have hM : ¬ IsZero M := by
    rw [ModuleCat.isZero_iff_subsingleton, not_subsingleton_iff_nontrivial]
    infer_instance
  exact h.isPathConnected_compl hM
    ((isZero_singularHomologyFunctor_sphere (Nat.succ_ne_zero j) h₁).of_iso
      (singularHomologyIsoOfHomeomorph M (j + 1) e))
    ((isZero_singularHomologyFunctor_sphere (Nat.succ_ne_zero (j + 1)) h₂).of_iso
      (singularHomologyIsoOfHomeomorph M (j + 2) e))

include e in
/-- The image of an injective continuous map from the circle to a topological sphere is obtained
from the empty set by two suspensions. -/
theorem isSphereLike_range_circle_of_homeomorph_sphere (γ : C(Circle, S))
    (hγ : Function.Injective γ) : IsSphereLike M 2 (range γ) := by
  have : T2Space S := e.symm.t2Space
  exact isSphereLike_range_circle M (isAcyclic_compl_singleton_of_homeomorph_sphere M e) γ hγ

end Sphere

section Knot

variable {R : Type v} [Ring R] (M : ModuleCat.{t} R) [Nontrivial M]

variable {S : Type} [TopologicalSpace S] {n : ℕ}
  (e : S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

include e in
/-- **Knot complements are connected.**  For `n ≥ 3` the complement in a topological `n`-sphere
of the image of an injective continuous map from the circle is path-connected. -/
theorem isPathConnected_compl_range_circle_of_homeomorph_sphere (hn : 3 ≤ n) (γ : C(Circle, S))
    (hγ : Function.Injective γ) : IsPathConnected (range γ)ᶜ :=
  (isSphereLike_range_circle_of_homeomorph_sphere (ModuleCat.of ℤ ℤ) e γ
    hγ).isPathConnected_compl_of_homeomorph_sphere e (by omega) (by omega)

include e in
/-- **Homology of knot complements.**  In positive degrees `i`, the homology of the complement in
a topological `n`-sphere of the image of an injective continuous map from the circle is the
coefficient module when `i + 2 = n`. -/
theorem nonempty_singularHomology_compl_range_circle_linearEquiv (γ : C(Circle, S))
    (hγ : Function.Injective γ) {i : ℕ} (hi : i ≠ 0) (hin : i + 2 = n) :
    Nonempty ((((singularHomologyFunctor (ModuleCat.{t} R) i).obj M).obj
      (TopCat.of ↥(range γ)ᶜ)) ≃ₗ[R] M) :=
  (isSphereLike_range_circle_of_homeomorph_sphere M e γ
    hγ).nonempty_linearEquiv_of_homeomorph_sphere e hi hin

end Knot

section Cover

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)

variable {S : Type w} [TopologicalSpace S]

/-- Let two path-connected open sets cover a connected space without first homology.  Then their
intersection is path-connected, for a non-zero coefficient object. -/
theorem isPathConnected_inter_of_union_eq_univ [PreconnectedSpace S] (hR : ¬ IsZero R)
    {U V : Set S} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (hU' : IsPathConnected U) (hV' : IsPathConnected V)
    (h₁ : IsZero (((singularHomologyFunctor C 1).obj R).obj (TopCat.of S))) :
    IsPathConnected (U ∩ V) := by
  have := isPathConnected_iff_pathConnectedSpace.1 hU'
  have := isPathConnected_iff_pathConnectedSpace.1 hV'
  have hint : interior U ∪ interior V = univ := by rw [hU.interior_eq, hV.interior_eq, hUV]
  obtain ⟨x, -, hx⟩ := isPreconnected_univ U V hU hV hUV.ge
    (by rw [univ_inter]; exact hU'.nonempty) (by rw [univ_inter]; exact hV'.nonempty)
  have : Nonempty ↥(U ∩ V) := ⟨⟨x, hx⟩⟩
  have hm : Mono (biprod.lift
      (((singularHomologyFunctor C 0).obj R).map
        (subspaceInclusion (inter_subset_left : U ∩ V ⊆ U)))
      (((singularHomologyFunctor C 0).obj R).map
        (subspaceInclusion (inter_subset_right : U ∩ V ⊆ V)))) :=
    (mayerVietoris_exact₁ R U V hint 0).mono_g (h₁.eq_of_src _ _)
  rw [lift_map_subspaceInclusion_eq] at hm
  have := mono_of_mono ((TopCat.of ↥(U ∩ V)).singularHomology₀ε R)
    (biprod.lift (inv ((TopCat.of U).singularHomology₀ε R))
      (inv ((TopCat.of V).singularHomology₀ε R)))
  exact isPathConnected_iff_pathConnectedSpace.2
    (pathConnectedSpace_of_mono_singularHomology₀ε (TopCat.of ↥(U ∩ V)) hR)

/-- Let two open sets cover a space without homology in degrees `i` and `i + 1`.  Then the
homology of their intersection in degree `i` is the sum of the homologies of the two sets. -/
theorem isIso_lift_map_subspaceInclusion_of_union_eq_univ {U V : Set S} (hU : IsOpen U)
    (hV : IsOpen V) (hUV : U ∪ V = univ) (i : ℕ)
    (h₁ : IsZero (((singularHomologyFunctor C i).obj R).obj (TopCat.of S)))
    (h₂ : IsZero (((singularHomologyFunctor C (i + 1)).obj R).obj (TopCat.of S))) :
    IsIso (biprod.lift
      (((singularHomologyFunctor C i).obj R).map
        (subspaceInclusion (inter_subset_left : U ∩ V ⊆ U)))
      (((singularHomologyFunctor C i).obj R).map
        (subspaceInclusion (inter_subset_right : U ∩ V ⊆ V)))) := by
  have hint : interior U ∪ interior V = univ := by rw [hU.interior_eq, hV.interior_eq, hUV]
  have := (mayerVietoris_exact₁ R U V hint i).mono_g (h₂.eq_of_src _ _)
  have := (mayerVietoris_exact₂ R U V hint i).epi_f (h₁.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

end Cover

section Family

variable {R : Type v} [Ring R] (M : ModuleCat.{max w t} R)

variable {S : Type w} [TopologicalSpace S]

/-- Let two open sets `U`, `V` cover a space without homology in degrees `i` and `i + 1`.  Then
a homology class of `U ∩ V` in degree `i` is the same thing as a pair of classes of `U` and of
`V`. -/
theorem bijective_map_subspaceInclusion_prod {U V W : Set S} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = univ) (hWU : W ⊆ U) (hWV : W ⊆ V) (hW : U ∩ V ⊆ W) (i : ℕ)
    (h₁ : IsZero (((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj M).obj (TopCat.of S)))
    (h₂ : IsZero (((singularHomologyFunctor (ModuleCat.{max w t} R) (i + 1)).obj M).obj
      (TopCat.of S))) :
    Function.Bijective fun x : ((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj M).obj
        (TopCat.of ↥W) =>
      ((((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj M).map
          (subspaceInclusion hWU)).hom x,
        (((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj M).map
          (subspaceInclusion hWV)).hom x) := by
  obtain rfl : W = U ∩ V := subset_antisymm (subset_inter hWU hWV) hW
  have := isIso_lift_map_subspaceInclusion_of_union_eq_univ M hU hV hUV i h₁ h₂
  have hb := ConcreteCategory.bijective_of_isIso (biprod.lift
      (((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj M).map
        (subspaceInclusion (inter_subset_left : U ∩ V ⊆ U)))
      (((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj M).map
        (subspaceInclusion (inter_subset_right : U ∩ V ⊆ V)))
    ≫ (ModuleCat.biprodIsoProd _ _).hom)
  have hfst : ∀ x, ((biprod.lift
        (((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj M).map
          (subspaceInclusion (inter_subset_left : U ∩ V ⊆ U)))
        (((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj M).map
          (subspaceInclusion (inter_subset_right : U ∩ V ⊆ V)))
      ≫ (ModuleCat.biprodIsoProd _ _).hom).hom x).1
        = (((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj M).map
          (subspaceInclusion (inter_subset_left : U ∩ V ⊆ U))).hom x := fun x =>
    congrArg (fun φ => φ.hom x) (show biprod.lift
        (((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj M).map
          (subspaceInclusion (inter_subset_left : U ∩ V ⊆ U)))
        (((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj M).map
          (subspaceInclusion (inter_subset_right : U ∩ V ⊆ V)))
      ≫ (ModuleCat.biprodIsoProd _ _).hom ≫ ModuleCat.ofHom (LinearMap.fst R _ _) = _ by
        rw [← ModuleCat.biprodIsoProd_inv_comp_fst, Iso.hom_inv_id_assoc, biprod.lift_fst])
  have hsnd : ∀ x, ((biprod.lift
        (((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj M).map
          (subspaceInclusion (inter_subset_left : U ∩ V ⊆ U)))
        (((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj M).map
          (subspaceInclusion (inter_subset_right : U ∩ V ⊆ V)))
      ≫ (ModuleCat.biprodIsoProd _ _).hom).hom x).2
        = (((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj M).map
          (subspaceInclusion (inter_subset_right : U ∩ V ⊆ V))).hom x := fun x =>
    congrArg (fun φ => φ.hom x) (show biprod.lift
        (((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj M).map
          (subspaceInclusion (inter_subset_left : U ∩ V ⊆ U)))
        (((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj M).map
          (subspaceInclusion (inter_subset_right : U ∩ V ⊆ V)))
      ≫ (ModuleCat.biprodIsoProd _ _).hom ≫ ModuleCat.ofHom (LinearMap.snd R _ _) = _ by
        rw [← ModuleCat.biprodIsoProd_inv_comp_snd, Iso.hom_inv_id_assoc, biprod.lift_snd])
  constructor
  · intro x y hxy
    apply hb.1
    exact Prod.ext ((hfst x).trans ((congrArg Prod.fst hxy).trans (hfst y).symm))
      ((hsnd x).trans ((congrArg Prod.snd hxy).trans (hsnd y).symm))
  · intro p
    obtain ⟨x, hx⟩ := hb.2 p
    exact ⟨x, Prod.ext ((hfst x).symm.trans (congrArg Prod.fst hx))
      ((hsnd x).symm.trans (congrArg Prod.snd hx))⟩

/-- Pushing a class forward along two successive inclusions of subspaces is pushing it forward
along the composite inclusion. -/
theorem map_subspaceInclusion_map_subspaceInclusion {W A B : Set S} (hWA : W ⊆ A) (hAB : A ⊆ B)
    (i : ℕ) (x : ((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj M).obj (TopCat.of ↥W)) :
    (((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj M).map (subspaceInclusion hAB)).hom
        ((((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj M).map
          (subspaceInclusion hWA)).hom x)
      = (((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj M).map
          (subspaceInclusion (hWA.trans hAB))).hom x := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp]
  rfl

omit [TopologicalSpace S] in
/-- A union indexed by `Fin (μ + 1)` is the union of the first `μ` sets and the last one. -/
theorem iUnion_fin_eq_castSucc_union_last {μ : ℕ} (K : Fin (μ + 1) → Set S) :
    (⋃ j, K j) = (⋃ j : Fin μ, K j.castSucc) ∪ K (Fin.last μ) := by
  ext x
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ⟨j, hj⟩
    induction j using Fin.lastCases with
    | last => exact Or.inr hj
    | cast j => exact Or.inl ⟨j, hj⟩
  · rintro (⟨j, hj⟩ | hj)
    exacts [⟨_, hj⟩, ⟨_, hj⟩]

omit [TopologicalSpace S] in
/-- The complements of the union of the first `μ` sets of a pairwise disjoint family and of the
last set cover the space. -/
theorem compl_iUnion_castSucc_union_compl_last {μ : ℕ} {K : Fin (μ + 1) → Set S}
    (hd : Pairwise (Function.onFun Disjoint K)) :
    (⋃ j : Fin μ, K j.castSucc)ᶜ ∪ (K (Fin.last μ))ᶜ = univ := by
  rw [← compl_inter, compl_univ_iff, ← disjoint_iff_inter_eq_empty, disjoint_iUnion_left]
  exact fun j => hd (Fin.castSucc_lt_last j).ne

/-- **Complements of disjoint unions are connected.**  In a path-connected space without first
homology, for coefficients in a non-zero module, the complement of the union of finitely many
pairwise disjoint closed sets with path-connected complements is path-connected. -/
theorem isPathConnected_compl_iUnion [PathConnectedSpace S] [Nontrivial M]
    (h₁ : IsZero (((singularHomologyFunctor (ModuleCat.{max w t} R) 1).obj M).obj (TopCat.of S))) :
    ∀ (μ : ℕ) (K : Fin μ → Set S), (∀ j, IsClosed (K j)) →
      Pairwise (Function.onFun Disjoint K) → (∀ j, IsPathConnected (K j)ᶜ) →
        IsPathConnected (⋃ j, K j)ᶜ
  | 0, K, _, _, _ => by
    rw [iUnion_of_empty, compl_empty]
    exact isPathConnected_univ
  | μ + 1, K, hc, hd, hK => by
    have hM : ¬ IsZero M := by
      rw [ModuleCat.isZero_iff_subsingleton, not_subsingleton_iff_nontrivial]
      infer_instance
    have ih := isPathConnected_compl_iUnion h₁ μ (fun j => K j.castSucc) (fun j => hc _)
      (hd.comp_of_injective (Fin.castSucc_injective μ)) (fun j => hK _)
    rw [iUnion_fin_eq_castSucc_union_last, compl_union]
    exact isPathConnected_inter_of_union_eq_univ M hM
      (isClosed_iUnion_of_finite fun j => hc _).isOpen_compl (hc _).isOpen_compl
      (compl_iUnion_castSucc_union_compl_last hd) ih (hK _) h₁

/-- **Homology of complements of disjoint unions.**  In a space without homology in degrees `i`
and `i + 1`, a homology class in degree `i` of the complement of the union of finitely many
pairwise disjoint closed sets is the same thing as a family of classes of the complements of
the individual sets: the maps induced by the inclusions give a bijection. -/
theorem bijective_map_subspaceInclusion_compl_iUnion (i : ℕ)
    (h₁ : IsZero (((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj M).obj (TopCat.of S)))
    (h₂ : IsZero (((singularHomologyFunctor (ModuleCat.{max w t} R) (i + 1)).obj M).obj
      (TopCat.of S))) :
    ∀ (μ : ℕ) (K : Fin μ → Set S), (∀ j, IsClosed (K j)) →
      Pairwise (Function.onFun Disjoint K) →
        Function.Bijective fun (x : ((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj M).obj
            (TopCat.of ↥(⋃ j, K j)ᶜ)) (j : Fin μ) =>
          (((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj M).map
            (subspaceInclusion (compl_subset_compl.2 (subset_iUnion K j)))).hom x
  | 0, K, _, _ => by
    have hempty : (⋃ j, K j)ᶜ = univ := by rw [iUnion_of_empty, compl_empty]
    have hsub : Subsingleton (((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj M).obj
        (TopCat.of ↥(⋃ j, K j)ᶜ)) := by
      rw [hempty]
      exact ModuleCat.isZero_iff_subsingleton.1
        (h₁.of_iso (singularHomologyIsoOfHomeomorph M i (Homeomorph.Set.univ S)))
    exact ⟨fun x y _ => Subsingleton.elim x y, fun g => ⟨0, funext fun j => j.elim0⟩⟩
  | μ + 1, K, hc, hd => by
    have ih := bijective_map_subspaceInclusion_compl_iUnion i h₁ h₂ μ (fun j => K j.castSucc)
      (fun j => hc _) (hd.comp_of_injective (Fin.castSucc_injective μ))
    have hWU : (⋃ j, K j)ᶜ ⊆ (⋃ j : Fin μ, K j.castSucc)ᶜ :=
      compl_subset_compl.2 (iUnion_subset fun j => subset_iUnion K j.castSucc)
    have hWV : (⋃ j, K j)ᶜ ⊆ (K (Fin.last μ))ᶜ := compl_subset_compl.2 (subset_iUnion K _)
    have hW : (⋃ j : Fin μ, K j.castSucc)ᶜ ∩ (K (Fin.last μ))ᶜ ⊆ (⋃ j, K j)ᶜ := by
      rw [iUnion_fin_eq_castSucc_union_last, compl_union]
    have hΨ := bijective_map_subspaceInclusion_prod M
      (isClosed_iUnion_of_finite fun j => hc _).isOpen_compl (hc _).isOpen_compl
      (compl_iUnion_castSucc_union_compl_last hd) hWU hWV hW i h₁ h₂
    constructor
    · intro x y hxy
      apply hΨ.1
      refine Prod.ext (ih.1 (funext fun j => ?_)) (congrFun hxy (Fin.last μ))
      change (((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj M).map
          (subspaceInclusion _)).hom ((((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj
            M).map (subspaceInclusion hWU)).hom x)
        = (((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj M).map
          (subspaceInclusion _)).hom ((((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj
            M).map (subspaceInclusion hWU)).hom y)
      rw [map_subspaceInclusion_map_subspaceInclusion,
        map_subspaceInclusion_map_subspaceInclusion]
      exact congrFun hxy j.castSucc
    · intro g
      obtain ⟨u, hu⟩ := ih.2 fun j => g j.castSucc
      obtain ⟨x, hx⟩ := hΨ.2 (u, g (Fin.last μ))
      refine ⟨x, funext fun j => ?_⟩
      induction j using Fin.lastCases with
      | last => exact congrArg Prod.snd hx
      | cast j =>
        have hx₁ : (((singularHomologyFunctor (ModuleCat.{max w t} R) i).obj M).map
            (subspaceInclusion hWU)).hom x = u := congrArg Prod.fst hx
        rw [← congrFun hu j, ← hx₁]
        exact (map_subspaceInclusion_map_subspaceInclusion M hWU _ i x).symm

end Family

section Link

variable {R : Type v} [Ring R] (M : ModuleCat.{t} R)

variable {S : Type} [TopologicalSpace S] {n : ℕ}
  (e : S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

include e in
/-- **Homology of link complements.**  For pairwise disjoint embedded circles in a topological
`n`-sphere and a degree `i` other than `0`, `n - 1` and `n`, a homology class of the complement of
their union is the same thing as a family of classes of the complements of the individual
circles: the maps induced by the inclusions give a bijection. -/
theorem bijective_map_subspaceInclusion_compl_iUnion_range_circle {μ : ℕ}
    (γ : Fin μ → C(Circle, S))
    (hd : Pairwise (Function.onFun Disjoint fun j => range (γ j))) {i : ℕ} (hi : i ≠ 0)
    (hin : i ≠ n) (hin' : i + 1 ≠ n) :
    Function.Bijective fun (x : ((singularHomologyFunctor (ModuleCat.{t} R) i).obj M).obj
        (TopCat.of ↥(⋃ j, range (γ j))ᶜ)) (j : Fin μ) =>
      (((singularHomologyFunctor (ModuleCat.{t} R) i).obj M).map (subspaceInclusion
        (compl_subset_compl.2 (subset_iUnion (fun j => range (γ j)) j)))).hom x := by
  have : T2Space S := e.symm.t2Space
  exact bijective_map_subspaceInclusion_compl_iUnion M i
    ((isZero_singularHomologyFunctor_sphere hi hin).of_iso
      (singularHomologyIsoOfHomeomorph M i e))
    ((isZero_singularHomologyFunctor_sphere (Nat.succ_ne_zero i) hin').of_iso
      (singularHomologyIsoOfHomeomorph M (i + 1) e))
    μ (fun j => range (γ j)) (fun j => (isCompact_range (γ j).continuous).isClosed) hd

include e in
/-- **Link complements are connected.**  For `n ≥ 3` the complement in a topological `n`-sphere
of the union of finitely many pairwise disjoint embedded circles is path-connected. -/
theorem isPathConnected_compl_iUnion_range_circle (hn : 3 ≤ n) {μ : ℕ}
    (γ : Fin μ → C(Circle, S)) (hγ : ∀ j, Function.Injective (γ j))
    (hd : Pairwise (Function.onFun Disjoint fun j => range (γ j))) :
    IsPathConnected (⋃ j, range (γ j))ᶜ := by
  have : T2Space S := e.symm.t2Space
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  have := EuclideanSpace.pathConnectedSpace_sphere d
  have : PathConnectedSpace S := e.symm.surjective.pathConnectedSpace e.symm.continuous
  exact isPathConnected_compl_iUnion (ModuleCat.of ℤ ℤ)
    ((isZero_singularHomologyFunctor_sphere one_ne_zero (by omega)).of_iso
      (singularHomologyIsoOfHomeomorph _ 1 e))
    μ (fun j => range (γ j)) (fun j => (isCompact_range (γ j).continuous).isClosed) hd
    fun j => isPathConnected_compl_range_circle_of_homeomorph_sphere e hn (γ j) (hγ j)

variable [Nontrivial M]

include e in
/-- **Homology of link complements.**  In positive degrees `i` with `i + 2 = n`, the homology of
the complement in a topological `n`-sphere of the union of `μ` pairwise disjoint embedded circles
is the sum of `μ` copies of the coefficient module. -/
theorem nonempty_singularHomology_compl_iUnion_range_circle_linearEquiv {μ : ℕ}
    (γ : Fin μ → C(Circle, S)) (hγ : ∀ j, Function.Injective (γ j))
    (hd : Pairwise (Function.onFun Disjoint fun j => range (γ j))) {i : ℕ} (hi : i ≠ 0)
    (hin : i + 2 = n) :
    Nonempty ((((singularHomologyFunctor (ModuleCat.{t} R) i).obj M).obj
      (TopCat.of ↥(⋃ j, range (γ j))ᶜ)) ≃ₗ[R] (Fin μ → M)) := by
  have hb := bijective_map_subspaceInclusion_compl_iUnion_range_circle M e γ hd hi
    (by omega) (by omega)
  choose l _ using fun j => exists_true_iff_nonempty.2
    (nonempty_singularHomology_compl_range_circle_linearEquiv M e (γ j) (hγ j) hi hin)
  exact ⟨(LinearEquiv.ofBijective (LinearMap.pi fun j =>
    (((singularHomologyFunctor (ModuleCat.{t} R) i).obj M).map (subspaceInclusion
      (compl_subset_compl.2 (subset_iUnion (fun j => range (γ j)) j)))).hom) hb).trans
    (LinearEquiv.piCongrRight l)⟩

end Link

section LinkGroup

variable {S : Type} [TopologicalSpace S]
  (e : S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

include e in
/-- **The abelianised link group is free abelian on the components.**  For every link of `μ`
components in a topological three-sphere, given as pairwise disjoint images of injective
continuous maps from the circle, the abelianisation of the fundamental group of the complement
is free abelian of rank `μ`. -/
theorem nonempty_abelianization_fundamentalGroup_compl_iUnion_range_circle_addEquiv {μ : ℕ}
    (γ : Fin μ → C(Circle, S)) (hγ : ∀ j, Function.Injective (γ j))
    (hd : Pairwise (Function.onFun Disjoint fun j => range (γ j)))
    (x : ↥(⋃ j, range (γ j))ᶜ) :
    Nonempty (Additive (Abelianization (FundamentalGroup ↥(⋃ j, range (γ j))ᶜ x)) ≃+
      (Fin μ → ℤ)) := by
  have := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_compl_iUnion_range_circle (n := 3) e le_rfl γ hγ hd)
  obtain ⟨l⟩ := nonempty_singularHomology_compl_iUnion_range_circle_linearEquiv (n := 3)
    (ModuleCat.of ℤ ℤ) e γ hγ hd one_ne_zero rfl
  exact ⟨(Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ) x).trans
    l.toAddEquiv⟩

end LinkGroup

end FurtherProofs.RationalSurgery.SingularHomology
