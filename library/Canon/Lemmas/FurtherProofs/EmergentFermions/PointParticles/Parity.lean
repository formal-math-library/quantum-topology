import Canon.CategoryTheory.Monoidal.Fusion.Tannakian.Symmetric
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.Equivariantization
import Canon.Lemmas.TensorCat.FDRep
import Canon.Lemmas.TensorCat.SplitSimple

/-!
# The parity

An endomorphism of the identity functor that is the identity on the unit and `-1` on the other
simple objects is preserved by monoidal equivalences. For the representations of a group of order
two it is the action of the generator.

## Main results

* `FurtherProofs.EmergentFermions.isParity_parity`
* `FurtherProofs.EmergentFermions.IsParity.map_eq`
-/

universe w v v' u u'

open CategoryTheory MonoidalCategory TensorCat

namespace FurtherProofs.EmergentFermions

/-- In the representations of a group of order two the generator acts as the parity. -/
theorem isParity_parity {k : Type w} [Field k] {H : Type w} [Group H] [Finite H]
    [NeZero (Nat.card H : k)] {u : H} (hu : u ∈ Subgroup.center H) (hH : ∀ h : H, h = 1 ∨ h = u) :
    IsParity fun V : FDRep k H => FDRep.parity u hu V := by
  have hF := fdRep_isFusion k H
  have hs : Simple (𝟙_ (FDRep k H)) := simple_unit_of_isSemisimple k
  have hu2 : u * u = 1 := by
    rcases hH (u * u) with h | h
    · exact h
    · rw [mul_eq_left.1 h, one_mul]
  refine ⟨fun f => Action.Hom.ext (f.comm u).symm, Action.Hom.ext rfl, fun V hV hV1 => ?_⟩
  by_cases h : FDRep.parity u hu V = 𝟙 V
  · exfalso
    have h1 (g : H) : Action.ρ V g = 𝟙 V.V := by
      rcases hH g with rfl | rfl
      · exact map_one _
      · exact congrArg Action.Hom.hom h
    obtain ⟨x, hx⟩ : ∃ x : V, x ≠ 0 := by
      by_contra! h2
      exact id_nonzero V (fdRepLin_injective (LinearMap.ext fun x => h2 x))
    let f : 𝟙_ (FDRep k H) ⟶ V :=
      { hom := fgModuleCatHomOfLinearMap (LinearMap.toSpanSingleton k V x)
        comm := fun g => by
          rw [h1, Category.comp_id]
          exact Category.id_comp _ }
    have hf : f ≠ 0 := fun h2 => hx (by
      have h3 := congrArg (fun l => l (1 : k)) (congrArg fdRepLin h2)
      exact (one_smul k x).symm.trans h3)
    have := isIso_of_hom_simple hf
    exact hV1.elim (asIso f).symm
  · have h1 : FDRep.parity u hu V - 𝟙 V ≠ 0 := sub_ne_zero.2 h
    have := isIso_of_hom_simple h1
    have h2 : FDRep.parity u hu V ≫ FDRep.parity u hu V = 𝟙 V := Action.Hom.ext (by
      change Action.ρ V u * Action.ρ V u = 1
      rw [← map_mul, hu2, map_one])
    refine eq_neg_of_add_eq_zero_left ((cancel_epi (FDRep.parity u hu V - 𝟙 V)).1 ?_)
    rw [Limits.comp_zero, Preadditive.sub_comp, Preadditive.comp_add, Preadditive.comp_add, h2,
      Category.comp_id, Category.id_comp, Category.id_comp, add_comm, sub_self]

/-- A monoidal equivalence carries the parity to the parity. -/
theorem IsParity.map_eq {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
    {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [MonoidalCategory C'] {p : ∀ V : C, V ⟶ V}
    {p' : ∀ V : C', V ⟶ V} (hp : IsParity p) (hp' : IsParity p') (k : Type w) [Field k]
    [Linear k C'] [IsLocallyFinite k C'] [IsSemisimple C'] (Q : C ⥤ C') [Q.Monoidal]
    [Q.IsEquivalence] [Q.Additive] (V : C) : Q.map (p V) = p' (Q.obj V) := by
  have key (W : C) (hW : Simple W) : Q.map (p W) = p' (Q.obj W) := by
    have hQ := (simple_obj_iff Q W).2 hW
    by_cases h : Nonempty (W ≅ 𝟙_ C)
    · obtain ⟨i⟩ := h
      have h1 : p W = 𝟙 W := by
        rw [← cancel_mono i.hom, ← hp.natural, hp.unit, Category.comp_id, Category.id_comp]
      have i' : Q.obj W ≅ 𝟙_ C' := Q.mapIso i ≪≫ (Functor.Monoidal.εIso Q).symm
      rw [h1, Q.map_id, ← cancel_mono i'.hom, ← hp'.natural, hp'.unit, Category.comp_id,
        Category.id_comp]
    · have h1 : IsEmpty (Q.obj W ≅ 𝟙_ C') :=
        ⟨fun i => h ⟨Q.preimageIso (i ≪≫ Functor.Monoidal.εIso Q)⟩⟩
      rw [hp.simple W hW (not_nonempty_iff.1 h), hp'.simple _ hQ h1, Q.map_neg, Q.map_id]
  obtain ⟨D⟩ := nonempty_decomposition_out k (Q.obj V)
  rw [← D.total_comp (Q.map (p V)), ← D.total_comp (p' (Q.obj V))]
  refine Finset.sum_congr rfl fun j _ => congrArg (D.π j ≫ ·) ?_
  let i := Q.objObjPreimageIso (D.idx j).out
  obtain ⟨f, hf⟩ := Q.map_surjective (i.hom ≫ D.ι j)
  rw [← cancel_epi i.hom, ← Category.assoc, ← hf, ← Q.map_comp, hp.natural, Q.map_comp,
    key _ ((simple_obj_iff Q _).1 (Simple.of_iso i)), ← hp'.natural, hf, Category.assoc]

end FurtherProofs.EmergentFermions
