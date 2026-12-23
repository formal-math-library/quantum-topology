/-
Point particles of a finite supergroup are fermionic when the supergroup is.
-/
import Canon.Lemmas.FurtherTheory.FusionTwo.DeloopingPoints
import Canon.Lemmas.FurtherProofs.EmergentFermions.Supergroup.Unique

/-!
# Fermionic point particles and fermionic supergroups

Point particles `Rep(G, ε)` of a monoidal 2-category are fermionic exactly when `ε` is not the unit
of `G`.

* `FurtherProofs.EmergentFermions.eq_one_iff_isTannakian`: `Rep(G, u)` is Tannakian only for
  `u = 1`.
* `FurtherProofs.EmergentFermions.hasFermionicPointParticles_iff_isFermionic`: the criterion.
-/

open CategoryTheory MonoidalCategory Bicategory TensorCat HigherFusion
open Functor.LaxMonoidal

universe w' w v' u'

namespace FurtherProofs.EmergentFermions

variable {k : Type w} [Field k] [CharZero k]

section Braided

variable {C : Type u'} [Category.{v'} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] {G : Type w} [Group G] {u : G} {hu : u ∈ Subgroup.center G}
  (hu2 : u ^ 2 = 1) (e : C ≌ FDRep k G) [e.functor.Monoidal]
  (he : ∀ X Y, μ e.functor X Y ≫ e.functor.map (β_ X Y).hom =
    FDRep.superBraiding u hu (e.functor.obj X) (e.functor.obj Y) ≫ μ e.functor Y X)
include hu2 he

omit [Preadditive C] [Linear k C] in
/-- A braided category that is `Rep(G, u)` is symmetric. -/
theorem braiding_braiding (X Y : C) : (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _ := by
  have : Fact (u ∈ Subgroup.center G) := ⟨hu⟩
  have : Fact (u ^ 2 = 1) := ⟨hu2⟩
  have h : FDRep.superBraiding u hu (e.functor.obj X) (e.functor.obj Y) ≫
      FDRep.superBraiding u hu (e.functor.obj Y) (e.functor.obj X) = 𝟙 _ :=
    SymmetricCategory.symmetry (C := FDRep.Super k G u) (e.functor.obj X) (e.functor.obj Y)
  refine e.functor.map_injective ?_
  rw [← cancel_epi (μ e.functor X Y), Functor.map_comp, ← Category.assoc, he, Category.assoc, he,
    ← Category.assoc, h, Category.id_comp, e.functor.map_id, Category.comp_id]

/-- A braided linear category that is `Rep(G, u)` is Tannakian exactly when `u = 1`. -/
theorem eq_one_iff_isTannakian [IsAlgClosed k] [Finite G] [e.functor.Linear k] :
    u = 1 ↔ IsTannakian k C := by
  constructor
  · rintro rfl
    refine ⟨G, ‹_›, ‹_›, e, { toMonoidal := ‹_›, braided := fun X Y => ?_ }, ‹_›⟩
    rw [he, FurtherTheory.superBraiding_one]
  · rintro ⟨H, _, _, d, i, hd⟩
    have : Fact (u ∈ Subgroup.center G) := ⟨hu⟩
    have : Fact (u ^ 2 = 1) := ⟨hu2⟩
    have : Fact ((1 : H) ∈ Subgroup.center H) := ⟨Subgroup.one_mem _⟩
    have : Fact ((1 : H) ^ 2 = 1) := ⟨one_pow 2⟩
    obtain ⟨φ, hφ⟩ := @exists_mulEquiv_of_equivalence k _ _ G H _ _ u 1 _ _ _ _ _ _ _ C _ _ _ _ _
      e ‹_› ‹_› d i.toMonoidal hd he fun X Y =>
        (Functor.LaxBraided.braided (F := d.functor) X Y).trans
          (congrArg (· ≫ μ d.functor Y X) (FurtherTheory.superBraiding_one k _ _).symm)
    exact φ.injective (hφ.trans (map_one φ).symm)

end Braided

/-- Point particles that are those of a finite supergroup are fermionic exactly when the supergroup
is. -/
theorem hasFermionicPointParticles_iff_isFermionic [IsAlgClosed k] {B : Type u'}
    [Bicategory.{w', v'} B] [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
    {MB : MonoidalBicategory B} {S : FiniteSupergroup.{w}} (h : HasPointParticles k MB S) :
    HasFermionicPointParticles k MB ↔ S.IsFermionic := by
  obtain ⟨θ, e, i, hl, he⟩ := h
  let _ : Preadditive (EndMonoidal MB.tensorUnit.unit) :=
    inferInstanceAs (Preadditive (MB.tensorUnit.unit ⟶ MB.tensorUnit.unit))
  let _ : Linear k (EndMonoidal MB.tensorUnit.unit) :=
    inferInstanceAs (Linear k (MB.tensorUnit.unit ⟶ MB.tensorUnit.unit))
  let _ := UnitBraiding.endSwapBraided MB.tensorUnit θ
  have hu2 : S.parity ^ 2 = 1 := (pow_two _).trans S.parity_mul_self
  have ht : ∀ X : EndMonoidal MB.tensorUnit.unit, mugerCenter _ X := fun X Y _ =>
    braiding_braiding hu2 e he X Y
  have hc := (FurtherTheory.isTannakian_mugerCenter_iff k ht).trans
    (eq_one_iff_isTannakian hu2 e he).symm
  constructor
  · rintro ⟨θ', b, hb, -, hn⟩
    obtain rfl := FurtherTheory.eq_endSwapBraided MB.tensorUnit θ' θ b hb
    exact fun h1 => hn (hc.2 h1)
  · exact fun h1 => ⟨θ, UnitBraiding.endSwapBraided MB.tensorUnit θ, fun _ _ => rfl,
      (FurtherTheory.isSuperTannakian_mugerCenter_iff k ht).2 ⟨S.carrier, S.group, S.finite,
        S.parity, S.parity_mem_center, orderOf_eq_prime hu2 h1, e, i, hl, he⟩,
      fun h2 => h1 (hc.1 h2)⟩

end FurtherProofs.EmergentFermions
