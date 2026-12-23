import Canon.HigherFusion.FusionTwo.EmergentFermions.PointParticles
import Canon.Lemmas.Checks.TannakianPart
import Canon.Lemmas.HigherFusion.FusionTwo.HomomorphismEndSwap
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.SmallBraided
import Canon.Lemmas.HigherFusion.FusionTwo.UnitBraidedFusion
import Canon.Lemmas.FurtherProofs.EmergentFermions.Deligne.SuperTannakian
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.LinearHomomorphism
import Canon.Lemmas.FurtherProofs.EmergentFermions.Supergroup.Fermionic
import Canon.Lemmas.TensorCat.EssSurjFPdim

/-!
# Small fusion 2-categories with a fermion

A braided fusion category of dimension at most two that receives a braided functor from the
representations of a finite group with a nontrivial sign is the category of super vector spaces. So
a fusion 2-category that receives a homomorphism from a monoidal 2-category with fermionic point
particles has these point particles, if the endomorphisms of its unit have dimension at most two.

## Main results

* `FurtherProofs.EmergentFermions.two_le_FPdimCat_retract_obj`
* `FurtherProofs.EmergentFermions.exists_supergroup_of_FPdimCat_le_two`
* `FurtherProofs.EmergentFermions.exists_hasPointParticles_of_FPdimCat_le_two`
-/

open CategoryTheory Bicategory MonoidalCategory TensorCat HigherFusion
open Functor.LaxMonoidal

universe w w₁ w₂ v v' v₁ v₂ u u' u₁ u₂

namespace FurtherProofs.EmergentFermions

section

variable {k : Type w} [Field k] [CharZero k]

/-- A monoidal functor between categories of representations takes the exchange signed by `u` to the
plain exchange only for `u = 1`. -/
theorem eq_one_of_functor {G H : Type w} [Group G] [Finite G] [Group H] {u : G}
    {hu : u ∈ Subgroup.center G} (hu2 : u * u = 1) {hv : (1 : H) ∈ Subgroup.center H}
    (F : FDRep k G ⥤ FDRep k H) [F.Monoidal] [F.Linear k]
    (hF : ∀ X Y, μ F X Y ≫ F.map (FDRep.superBraiding u hu X Y) =
      FDRep.superBraiding 1 hv (F.obj X) (F.obj Y) ≫ μ F Y X) : u = 1 := by
  refine eq_one_of_forall_rho (k := k) u fun X ↦ ?_
  have h₁ : LinearMap.trace k X (X.ρ u) = Module.finrank k (F.obj X) := by
    have h := trace_map hu2 (one_mul 1) F hF (𝟙 X)
    rw [F.map_id, map_one] at h
    exact h.symm.trans (LinearMap.trace_id k _)
  have h₂ : X.ρ u ∘ₗ X.ρ u = LinearMap.id := by
    have h : X.ρ u * X.ρ u = 1 := by rw [← map_mul, hu2, map_one]
    exact h
  obtain ⟨h₃, h₄⟩ := eq_id_of_trace h₂ h₁
  exact h₄ (le_antisymm (map_parity hu2 (one_mul 1) F hF X).1 h₃)

end

variable {k : Type v} [Field k] [CharZero k] [IsAlgClosed k]

/-- A symmetric fusion category that receives a braided functor from the representations of a group
with a nontrivial sign is such a category itself. -/
theorem exists_supergroup {G : Type v} [Group G] [Finite G] {u : G}
    [hu : Fact (u ∈ Subgroup.center G)] [hu2 : Fact (u ^ 2 = 1)] (hne : u ≠ 1) {D : Type u}
    [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D] [BraidedCategory D]
    [IsFusion k D] (hD : ∀ X Y : D, Centralize X Y) (F : FDRep.Super k G u ⥤ D) [F.Braided]
    [F.Linear k] : ∃ S : FiniteSupergroup.{v}, S.IsFermionic ∧ FPdimCat k D = Nat.card S.carrier ∧
      ∃ (e : D ≌ FDRep k S.carrier) (_ : e.functor.Monoidal), e.functor.Linear k ∧ ∀ X Y : D,
        μ e.functor X Y ≫ e.functor.map (β_ X Y).hom =
          FDRep.superBraiding S.parity S.parity_mem_center (e.functor.obj X) (e.functor.obj Y) ≫
            μ e.functor Y X := by
  obtain ⟨H, _, _, v, hv, hv2, e, _, hl, he⟩ := isSupergroupRep_of_symmetric k hD
  refine ⟨⟨H, v, hv, (pow_two v).symm.trans hv2⟩, ?_, ?_, e, inferInstance, hl, he⟩
  · rintro (rfl : v = 1)
    have : Fact ((1 : H) ∈ Subgroup.center H) := ⟨hv⟩
    have : Fact ((1 : H) ^ 2 = 1) := ⟨hv2⟩
    let E : D ⥤ FDRep.Super k H (1 : H) := e.functor
    let _ : E.Braided := { toMonoidal := ‹_›, braided := he }
    have : E.Linear k := hl
    have h := fun X Y ↦ Functor.LaxBraided.braided (F := F ⋙ E) X Y
    let i : (F ⋙ E).Monoidal := inferInstance
    have hi : (F ⋙ E).Linear k := inferInstance
    exact hne (@eq_one_of_functor k _ _ G H _ _ _ u hu.out ((pow_two u).symm.trans hu2.out) hv
      (F ⋙ E) i hi h)
  · have : e.symm.functor.Additive := Functor.additive_of_preserves_binary_products _
    have : e.functor.Additive := inferInstanceAs e.symm.inverse.Additive
    have := fdRep_isFusion k H
    rw [← Checks.TannakianPart.FPdimCat_fdRep k H]
    exact FPdimCat_eq_of_isTensorEquivalent k
      ⟨e.functor, inferInstance, IsTensorFunctor.of_isEquivalence _, inferInstance⟩

/-- A fermionic supergroup has more than one element. -/
theorem two_le_natCard {S : FiniteSupergroup.{v}} (hS : S.IsFermionic) : 2 ≤ Nat.card S.carrier :=
  Finite.one_lt_card_iff_nontrivial.2 ⟨_, _, hS⟩

/-- The retracts of the images of a braided functor from the representations of a group with a
nontrivial sign form a symmetric fusion category of dimension at least two. -/
theorem two_le_FPdimCat_retract_obj {G : Type v} [Group G] [Finite G] {u : G}
    [Fact (u ∈ Subgroup.center G)] [Fact (u ^ 2 = 1)] (hne : u ≠ 1) {D : Type u}
    [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D] [BraidedCategory D]
    [IsFusion k D] (F : FDRep.Super k G u ⥤ D) [F.Braided] [F.Additive] [F.Linear k] :
    let P : ObjectProperty D := fun Y ↦ ∃ X, Nonempty (Retract Y (F.obj X))
    (∀ X Y, P X → P Y → Centralize X Y) ∧ ∃ (_ : IsThickMonoidal P)
      (_ : IsFusion k P.FullSubcategory), 2 ≤ FPdimCat k P.FullSubcategory := by
  intro P
  have : Limits.HasBinaryBiproducts (FDRep.Super k G u) :=
    inferInstanceAs (Limits.HasBinaryBiproducts (FDRep k G))
  have : IsThickMonoidal P := isThickMonoidal_retract_obj F
  have : IsFusion k P.FullSubcategory := IsThickMonoidal.isFusion_fullSubcategory k P
  have hP : ∀ X Y, P X → P Y → Centralize X Y := by
    rintro X Y ⟨X', ⟨r⟩⟩ ⟨Y', ⟨s⟩⟩
    have h : Centralize X' Y' := SymmetricCategory.symmetry X' Y'
    exact (((h.map F).of_retract r).symm.of_retract s).symm
  have hF (X) : P (F.obj X) := ⟨X, ⟨Retract.refl _⟩⟩
  let _ : (P.lift F hF).Braided := Checks.TannakianPart.braidedLift P F hF
  have := SubcategoryLift.linear (k := k) P F hF
  obtain ⟨S, hS, hS', -⟩ := exists_supergroup hne (D := P.FullSubcategory)
    (fun X Y ↦ ObjectProperty.hom_ext _ (hP _ _ X.2 Y.2)) (P.lift F hF)
  refine ⟨hP, ‹_›, ‹_›, ?_⟩
  rw [hS']
  exact_mod_cast two_le_natCard hS

/-- A braided fusion category of dimension at most two that receives a braided functor from the
representations of a group with a nontrivial sign is the category of super vector spaces. -/
theorem exists_supergroup_of_FPdimCat_le_two {G : Type v} [Group G] [Finite G] {u : G}
    [Fact (u ∈ Subgroup.center G)] [Fact (u ^ 2 = 1)] (hne : u ≠ 1) {D : Type u}
    [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D] [BraidedCategory D]
    [IsFusion k D] (h2 : FPdimCat k D ≤ 2) (F : FDRep.Super k G u ⥤ D) [F.Braided] [F.Additive]
    [F.Linear k] : ∃ S : FiniteSupergroup.{v}, S.IsFermionic ∧ Nat.card S.carrier = 2 ∧
      ∃ (e : D ≌ FDRep k S.carrier) (_ : e.functor.Monoidal), e.functor.Linear k ∧ ∀ X Y : D,
        μ e.functor X Y ≫ e.functor.map (β_ X Y).hom =
          FDRep.superBraiding S.parity S.parity_mem_center (e.functor.obj X) (e.functor.obj Y) ≫
            μ e.functor Y X := by
  obtain ⟨hP, _, _, h⟩ := two_le_FPdimCat_retract_obj hne F
  let P : ObjectProperty D := fun Y ↦ ∃ X, Nonempty (Retract Y (F.obj X))
  have : P.ι.EssSurj := essSurj_of_FPdimCat_le k P.ι (h2.trans h)
  have hD (X : D) : P X := P.prop_of_iso (P.ι.objObjPreimageIso X) (P.ι.objPreimage X).2
  obtain ⟨S, hS, hS', e⟩ := exists_supergroup hne (fun X Y : D ↦ hP _ _ (hD X) (hD Y)) F
  refine ⟨S, hS, le_antisymm ?_ (two_le_natCard hS), e⟩
  rw [hS'] at h2
  exact_mod_cast h2

/-- The same in any universes: a small model of the category is compared to the representations. -/
theorem exists_supergroup_of_FPdimCat_le_two' {G : Type v} [Group G] [Finite G] {u : G}
    [Fact (u ∈ Subgroup.center G)] [Fact (u ^ 2 = 1)] (hne : u ≠ 1) {D : Type u'}
    [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D] [BraidedCategory D]
    [IsFusion k D] (h2 : FPdimCat k D ≤ 2) (F : FDRep.Super k G u ⥤ D) [F.Braided] [F.Additive]
    [F.Linear k] : ∃ S : FiniteSupergroup.{v}, S.IsFermionic ∧ Nat.card S.carrier = 2 ∧
      ∃ (e : D ≌ FDRep k S.carrier) (_ : e.functor.Monoidal), e.functor.Linear k ∧ ∀ X Y : D,
        μ e.functor X Y ≫ e.functor.map (β_ X Y).hom =
          FDRep.superBraiding S.parity S.parity_mem_center (e.functor.obj X) (e.functor.obj Y) ≫
            μ e.functor Y X := by
  obtain ⟨B, _, _, _, _, _, _, Q, iQ, hQ, _⟩ := exists_isBraidedEquivalent_small k D
  have := hQ.1
  have := hQ.2.1
  let E := Q.asEquivalence
  let _ : E.functor.Braided := iQ
  let _ := inverseBraided E
  have : E.functor.Additive := inferInstanceAs Q.Additive
  have : E.functor.Linear k := inferInstanceAs (Q.Linear k)
  have : E.inverse.Additive := E.inverse_additive
  have : E.inverse.Linear k := E.inverseLinear k
  obtain ⟨S, hS, hS', f, _, hf, hf'⟩ := exists_supergroup_of_FPdimCat_le_two hne (D := B)
    ((FPdimCat_eq_of_isTensorEquivalent k ⟨Q, inferInstance, hQ, inferInstance⟩).trans_le h2)
    (F ⋙ E.inverse)
  refine ⟨S, hS, hS', E.symm.trans f, inferInstanceAs (E.inverse ⋙ f.functor).Monoidal,
    inferInstanceAs ((E.inverse ⋙ f.functor).Linear k), fun X Y ↦ ?_⟩
  have h₁ := Functor.LaxBraided.braided (F := E.inverse) X Y
  have h₂ := hf' (E.inverse.obj X) (E.inverse.obj Y)
  change (μ f.functor _ _ ≫ f.functor.map (μ E.inverse X Y)) ≫ f.functor.map (E.inverse.map _) =
    FDRep.superBraiding S.parity S.parity_mem_center (f.functor.obj (E.inverse.obj X))
      (f.functor.obj (E.inverse.obj Y)) ≫ μ f.functor _ _ ≫ f.functor.map (μ E.inverse Y X)
  rw [Category.assoc, ← f.functor.map_comp, h₁, f.functor.map_comp, reassoc_of% h₂]

/-- A fusion 2-category whose category of endomorphisms of the unit has dimension at most two, and
that receives a linear monoidal homomorphism from a monoidal 2-category with fermionic point
particles, has point particles `sVec`. -/
theorem exists_hasPointParticles_of_FPdimCat_le_two {Z : Type u₁} [Bicategory.{w₁, v₁} Z]
    [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear k (a ⟶ b)] {MZ : MonoidalBicategory Z}
    (hZ : HasFermionicPointParticles k MZ) {D : Type u₂} [Bicategory.{w₂, v₂} D]
    [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D]
    {MD : MonoidalBicategory D} (hD : IsFusionTwoCategory k MD)
    (h2 : haveI := isFusion_endUnit hD; FPdimCat k (EndMonoidal MD.tensorUnit.unit) ≤ 2)
    (U : MonoidalHomomorphism MZ MD) (hU : U.toPseudofunctor.IsLinear k) :
    ∃ S : FiniteSupergroup.{v}, S.IsFermionic ∧ Nat.card S.carrier = 2 ∧
      HasPointParticles k MD S := by
  obtain ⟨θ, b, hb, ⟨G, _, _, u, hu, hord, e, _, hl, he⟩, -⟩ := hZ
  obtain ⟨θ'⟩ := nonempty_unitorsIso MD
  let _ := UnitBraiding.endSwapBraided MD.tensorUnit θ'
  have := isFusion_endUnit hD
  have : Fact (u ∈ Subgroup.center G) := ⟨hu⟩
  have : Fact (u ^ 2 = 1) := ⟨hord ▸ pow_orderOf_eq_one u⟩
  have hne : u ≠ 1 := fun h ↦ by simp [h] at hord
  let Φ : EndMonoidal MZ.tensorUnit.unit ⥤ EndMonoidal MD.tensorUnit.unit :=
    U.endFunctor MZ.tensorUnit.unit ⋙ U.ι.endFunctor
  let _ : Φ.Monoidal := inferInstanceAs (U.endFunctor MZ.tensorUnit.unit ⋙ U.ι.endFunctor).Monoidal
  let _ : Φ.Braided :=
    { braided X Y := by
        rw [hb]
        exact UnitBraiding.map_endSwap U θ' X Y }
  let E : (mugerCenter (EndMonoidal MZ.tensorUnit.unit)).FullSubcategory ≌ FDRep.Super k G u := e
  let _ : E.functor.Braided := { toMonoidal := ‹_›, braided := he }
  let _ := inverseBraided E
  have := (additive_and_linear_endFunctor U hU).1
  have := (additive_and_linear_endFunctor U hU).2
  have : E.inverse.Additive := Functor.additive_of_preserves_binary_products e.inverse
  have : E.symm.functor.Additive := this
  have : E.functor.Additive := inferInstanceAs E.symm.inverse.Additive
  have : E.functor.Linear k := hl
  have : E.inverse.Linear k := E.inverseLinear k
  obtain ⟨S, hS, hS', f, i, hf, hf'⟩ := exists_supergroup_of_FPdimCat_le_two' hne h2
    (E.inverse ⋙ (mugerCenter _).ι ⋙ Φ)
  exact ⟨S, hS, hS', θ', f, i, hf, hf'⟩

end FurtherProofs.EmergentFermions
