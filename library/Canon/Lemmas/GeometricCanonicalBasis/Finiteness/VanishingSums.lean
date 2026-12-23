import Canon.Lemmas.GeometricCanonicalBasis.AbelianCohomology
import Canon.Lemmas.GeometricCanonicalBasis.AdicFiniteness.Family
import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.VanishingFunctions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedAdditive
import Mathlib.Topology.Instances.ZMod

/-!
# Functions with values in a finite group killed by a prime number

A finite abelian group that is killed by a prime number `ℓ` is a sum of groups of order `ℓ`. So the
sheaf of the functions with values in this group that vanish over a closed subset is a sum of
sheaves of functions with values in `ℤ / ℓ`, and the same is true for cohomology.

## Main definitions

* `vanishingMap`: the map of the sheaves of functions for a homomorphism of groups.

## Main results

* `IsLocallyConstantPresheaf.of_bijective`: locally constant presheaves and finite sums.
* `isLocallyConstantPresheaf_vanishingSheaf`: the cohomology of the sheaf of functions is locally
  constant if it is so for the functions with values in `ℤ / ℓ`.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedCategory

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

section Sum

variable {S : Scheme.{u}} {Ω : S.ProEt} {ι : Type*} {N : S.ProEtᵒᵖ ⥤ AddCommGrpCat.{u + 1}}
  {N' : ι → S.ProEtᵒᵖ ⥤ AddCommGrpCat.{u + 1}} {p : ∀ i, N ⟶ N' i}
  (hp : ∀ U, Function.Bijective fun (t : N.obj U) i ↦ (p i).app U t)

include hp

/-- Finite sums of locally constant presheaves are locally constant. -/
theorem IsLocallyConstantPresheaf.of_bijective [Finite ι]
    (h : ∀ i, IsLocallyConstantPresheaf Ω (N' i)) : IsLocallyConstantPresheaf Ω N where
  finite :=
    have h' (i : ι) : Finite ((N' i).obj (op Ω)) := (h i).finite
    .of_injective _ (hp (op Ω)).1
  surjective {U} hU ψ t := by
    choose s hs using fun i ↦ (h i).surjective hU ψ ((p i).app _ t)
    obtain ⟨s, rfl⟩ := (hp (op U)).2 s
    exact ⟨s, (hp (op Ω)).1 (funext fun i ↦ (NatTrans.naturality_apply (p i) ψ.op s).trans (hs i))⟩
  exists_map_eq_zero {U} hU ψ t ht := by
    choose W hW hψ ht using fun i ↦ (h i).exists_map_eq_zero hU (ψ := ψ) (t := (p i).app _ t) (by
      rw [← NatTrans.naturality_apply, ht, map_zero])
    refine ⟨⟨⋂ i, W i, isOpen_iInter_of_finite fun i ↦ (W i).isOpen⟩, isClosed_iInter hW,
      Set.subset_iInter hψ, (hp _).1 (funext fun i ↦ ?_)⟩
    obtain ⟨g, hg⟩ := exists_comp_proEtOpenι (W := W i) (proEtOpenι U ⟨⋂ i, W i, _⟩) (by
      rintro _ ⟨x, rfl⟩
      exact Set.mem_iInter.1 x.2 i)
    refine (NatTrans.naturality_apply (p i) _ t).trans (Eq.trans ?_ (map_zero _).symm)
    rw [← hg, op_comp, Functor.map_comp]
    exact (congr_arg ((N' i).map g.op) (ht i)).trans (map_zero ((N' i).map g.op).hom)
  exists_map_ne_zero {U} hU ψ t ht := by
    obtain ⟨i, hi⟩ : ∃ i, (p i).app _ (N.map ψ.op t) ≠ 0 := by
      by_contra! h₀
      exact ht ((hp _).1 (funext fun i ↦ (h₀ i).trans (map_zero _).symm))
    rw [NatTrans.naturality_apply] at hi
    obtain ⟨W, hW, hψ, h⟩ := (h i).exists_map_ne_zero hU hi
    refine ⟨W, hW, hψ, fun ψ' hψ' h₀ ↦ h ψ' hψ' ?_⟩
    rw [← NatTrans.naturality_apply, h₀, map_zero]

end Sum

/-- Additive functors to functor categories take finite sums to products. -/
theorem bijective_app_of_sum {C D ι : Type*} [Category* C] [Preadditive C] [Category* D] [Fintype ι]
    (F : C ⥤ D ⥤ AddCommGrpCat.{u}) [F.Additive] {G : C} {G' : ι → C} {p : ∀ i, G ⟶ G' i}
    {s : ∀ i, G' i ⟶ G} (h : ∑ i, p i ≫ s i = 𝟙 G) (h₁ : ∀ i, s i ≫ p i = 𝟙 _)
    (h₀ : ∀ i j, i ≠ j → s i ≫ p j = 0) (U : D) :
    Function.Bijective fun (t : (F.obj G).obj U) i ↦ (F.map (p i)).app U t := by
  let ev {G G' : C} (t : (F.obj G).obj U) : (G ⟶ G') →+ (F.obj G').obj U :=
    .mk' (fun f ↦ (F.map f).app U t) fun f g ↦ by
      rw [F.map_add]
      rfl
  have ev_comp {G G' G'' : C} (t : (F.obj G).obj U) (f : G ⟶ G') (g : G' ⟶ G'') :
      (F.map g).app U ((F.map f).app U t) = ev t (f ≫ g) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp f g) U) t).symm
  have ev_id {G : C} (t : (F.obj G).obj U) : ev t (𝟙 G) = t :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id G) U) t
  have h' (t : (F.obj G).obj U) : ∑ i, (F.map (s i)).app U ((F.map (p i)).app U t) = t := by
    simp only [ev_comp]
    rw [← map_sum, h, ev_id]
  refine ⟨fun t t' htt' ↦ ?_, fun t ↦ ⟨∑ i, (F.map (s i)).app U (t i), funext fun j ↦ ?_⟩⟩
  · rw [← h' t, ← h' t']
    exact Finset.sum_congr rfl fun i _ ↦ congr_arg _ (congr_fun htt' i)
  · refine (map_sum ((F.map (p j)).app U).hom _ _).trans
      ((Finset.sum_eq_single j (fun i _ hij ↦ ?_) (by simp)).trans ?_)
    · refine (ev_comp _ _ _).trans ?_
      rw [h₀ i j hij, map_zero]
    · refine (ev_comp _ _ _).trans ?_
      rw [h₁ j, ev_id]

variable {X : Scheme.{u}} (Z : Set X)

section Map

variable {M M' : Type} [TopologicalSpace M] [AddCommGroup M] [IsTopologicalAddGroup M]
  [DiscreteTopology M] [TopologicalSpace M'] [AddCommGroup M'] [IsTopologicalAddGroup M']

/-- The map of the sheaves of functions for a homomorphism of groups. -/
def vanishingMap : (M →+ M') →+ (vanishingSheaf Z M ⟶ vanishingSheaf Z M') :=
  .mk' (fun φ ↦
    { hom :=
        { app U := AddCommGrpCat.ofHom
            { toFun f := ULift.up ⟨.comp ⟨φ, continuous_of_discreteTopology⟩ f.down.1, fun x hx ↦
                (congr_arg φ (f.down.2 x hx)).trans (map_zero φ)⟩
              map_zero' := ULift.down_injective <| Subtype.ext <| ContinuousMap.ext fun _ ↦
                map_zero φ
              map_add' _ _ := ULift.down_injective <| Subtype.ext <| ContinuousMap.ext fun _ ↦
                map_add φ _ _ } } }) fun _ _ ↦ rfl

end Map

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {M : Type} [TopologicalSpace M] [AddCommGroup M]
  [IsTopologicalAddGroup M] [DiscreteTopology M] [Finite M] (hM : ∀ x : M, ℓ • x = 0)

include hM in
/-- The functions with values in a finite group killed by `ℓ` are a finite sum of functions with
values in `ℤ / ℓ`. -/
theorem exists_bijective_vanishingMap {S : Scheme.{u}}
    (F : Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1} ⥤ S.ProEtᵒᵖ ⥤ AddCommGrpCat.{u + 1})
    [F.Additive] : ∃ (d : ℕ) (p : Fin d → (M →+ ZMod ℓ)), ∀ U : S.ProEtᵒᵖ, Function.Bijective
      fun (t : (F.obj (vanishingSheaf Z M)).obj U) i ↦ (F.map (vanishingMap Z (p i))).app U t := by
  obtain ⟨_⟩ : Nonempty (Module (ZMod ℓ) M) := ⟨AddCommGroup.zmodModule hM⟩
  let e := (Module.finBasis (ZMod ℓ) M).equivFun
  let p i : M →+ ZMod ℓ := (LinearMap.proj i ∘ₗ e.toLinearMap).toAddMonoidHom
  let s i : ZMod ℓ →+ M := (e.symm.toLinearMap ∘ₗ LinearMap.single (ZMod ℓ) _ i).toAddMonoidHom
  refine ⟨_, p, bijective_app_of_sum F (s := fun i ↦ vanishingMap Z (s i)) ?_ (fun i ↦ ?_)
    fun i j hij ↦ ?_⟩
  · have h : ∑ i, (s i).comp (p i) = .id M := AddMonoidHom.ext fun x ↦ by
      simp [s, p, ← map_sum, Finset.univ_sum_single]
    exact (map_sum (vanishingMap Z) _ _).symm.trans (congr_arg (vanishingMap Z) h)
  · have h : (p i).comp (s i) = .id _ := AddMonoidHom.ext fun x ↦ by simp [s, p]
    exact congr_arg (vanishingMap Z) h
  · have h : (p j).comp (s i) = 0 := AddMonoidHom.ext fun x ↦ by simp [s, p, hij.symm]
    exact (congr_arg (vanishingMap Z) h).trans (map_zero _)

section Cohomology

variable {Z} {S : Scheme.{u}} {b : S.ProEt ⥤ X.ProEt} {n : ℤ}

instance : (abelianCohomology X n).Additive := by
  unfold abelianCohomology
  infer_instance

include hM

/-- The cohomology of the functions with values in a finite group killed by `ℓ` is locally constant
if it is so for the functions with values in `ℤ / ℓ`. -/
theorem isLocallyConstantPresheaf_vanishingSheaf {Ω : S.ProEt}
    (h : IsLocallyConstantPresheaf Ω (b.op ⋙ (abelianCohomology X n).obj
      ((Plus.singleFunctor _ 0).obj (vanishingSheaf Z (ZMod ℓ))))) :
    IsLocallyConstantPresheaf Ω (b.op ⋙ (abelianCohomology X n).obj
      ((Plus.singleFunctor _ 0).obj (vanishingSheaf Z M))) := by
  obtain ⟨d, p, hp⟩ := exists_bijective_vanishingMap Z hM (Plus.singleFunctor _ 0 ⋙
    abelianCohomology X n ⋙ (Functor.whiskeringLeft _ _ _).obj b.op)
  exact .of_bijective hp fun _ ↦ h

/-- The cohomology of the functions with values in a finite group killed by `ℓ` vanishes if it does
so for the functions with values in `ℤ / ℓ`. -/
theorem subsingleton_vanishingSheaf {U : X.ProEtᵒᵖ}
    (h : Subsingleton (((abelianCohomology X n).obj
      ((Plus.singleFunctor _ 0).obj (vanishingSheaf Z (ZMod ℓ)))).obj U)) :
    Subsingleton (((abelianCohomology X n).obj
      ((Plus.singleFunctor _ 0).obj (vanishingSheaf Z M))).obj U) := by
  obtain ⟨d, p, hp⟩ := exists_bijective_vanishingMap Z hM (Plus.singleFunctor _ 0 ⋙
    abelianCohomology X n)
  have (_ : Fin d) : Subsingleton (((Plus.singleFunctor _ 0 ⋙ abelianCohomology X n).obj
      (vanishingSheaf Z (ZMod ℓ))).obj U) := h
  exact (hp U).1.subsingleton

end Cohomology

end ComparisonTheorems.GeometricCanonicalBasis
