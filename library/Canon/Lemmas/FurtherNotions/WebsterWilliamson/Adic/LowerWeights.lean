import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.WeilConditions
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SmoothStacks
import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.IntegralSummands
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.DualHomology

/-!
# The lower bounds for the weights of a complex on a smooth stack

A complex of `ℓ`-adic systems has weights at least `v`, if the complex of Weil systems has. Both
bounds are upper bounds for the weights of the dual complex, which are read off a lattice.

## Main results

* `FurtherNotions.WebsterWilliamson.hasWeightGE_of_toWeilRational`
-/

open CategoryTheory DerivedCategory Idempotents Limits Opposite WebsterWilliamson QuotientStack
open ScalarExtension StatementNotions.WebsterWilliamson

/-- The values of a contravariant functor on a direct summand. -/
theorem WebsterWilliamson.IsSummandUpTo.map_op {C D : Type*} [Category* C] [Preadditive C]
    [Category* D] [Preadditive D] {ℓ : ℕ} {X Y : C} (h : IsSummandUpTo ℓ X Y) (G : Cᵒᵖ ⥤ D)
    [G.Additive] : IsSummandUpTo ℓ (G.obj (op X)) (G.obj (op Y)) := fun N hN ↦
  h.map G.rightOp (N.comap (unopHom _ _)) fun f g ↦ hN g.unop f.unop

namespace FurtherNotions.WebsterWilliamson

/-- The value of a contravariant functor on a sum is a part of the sum of the values. -/
theorem exists_mono_map_biprod {C D : Type*} [Category* C] [Preadditive C] [Category* D]
    [Preadditive D] [HasBinaryBiproducts D] (G : Cᵒᵖ ⥤ D) [G.Additive] (V W : C)
    [HasBinaryBiproduct V W] :
    ∃ g : G.obj (op (V ⊞ W)) ⟶ G.obj (op V) ⊞ G.obj (op W), Mono g := by
  refine ⟨biprod.lift (G.map biprod.inl.op) (G.map biprod.inr.op), (SplitMono.mk
    (biprod.desc (G.map biprod.fst.op) (G.map biprod.snd.op)) ?_).mono⟩
  rw [biprod.lift_desc, ← G.map_comp, ← G.map_comp, ← G.map_add, ← op_comp, ← op_comp, ← op_add,
    biprod.total, op_id, G.map_id]

/-- A direct summand of a value of a composition of functors, if the second one is fully faithful
after the extension of scalars. -/
theorem nonempty_retract_mapKaroubi {R A C D D' : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Category* C] [Preadditive C] [Linear R C] [Category* D] [Preadditive D] [Linear R D]
    [Category* D'] [Preadditive D'] [Linear R D'] (T : C ⥤ D) [T.Additive] [T.Linear R]
    (T' : D ⥤ D') [T'.Additive] [T'.Linear R] [(mapKaroubi R A T').Full]
    [(mapKaroubi R A T').Faithful] {K : Karoubi (ScalarExtension R A C)} {X : D}
    (r : Retract ((mapKaroubi R A (T ⋙ T')).obj K) ((of R A D' ⋙ toKaroubi _).obj (T'.obj X))) :
    Nonempty (Retract ((mapKaroubi R A T).obj K) ((of R A D ⋙ toKaroubi _).obj X)) := by
  let H := mapKaroubi R A T'
  let e : mapKaroubi R A (T ⋙ T') ≅ mapKaroubi R A T ⋙ H :=
    karoubiNatIso (ofKaroubiIso _ _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft T (ofKaroubiIso _ T').symm ≪≫ (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (ofKaroubiIso _ T).symm _ ≪≫ Functor.associator _ _ _)
  let s := (Retract.ofIso (e.symm.app K)).trans (r.trans (.ofIso ((ofKaroubiIso A T').symm.app X)))
  exact ⟨⟨H.preimage s.i, H.preimage s.r, H.map_injective (by simp)⟩⟩

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic]
  [Fact S.HasSmoothSpace] {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ}
  [Fact ℓ.Prime] [NeZero (ℓ : k)] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E] {K : Adic.RationalComplex S F E} {v : ℤ}

/-- A complex of `ℓ`-adic systems has weights at least `v`, if the complex of Weil systems has. -/
theorem hasWeightGE_of_toWeilRational (h : Weil.HasWeightGE v ((toWeilRational S F E).obj K)) :
    Adic.HasWeightGE v K := by
  let H := Weil.dualHomology S F (IntegerRing E) ℓ
  obtain ⟨X, hX, ⟨r⟩⟩ := Weil.hasLattice_iff.1 h
  obtain ⟨r⟩ :=
    nonempty_retract_mapKaroubi (toWeilLattice S F E) (Weil.constructibleOfLattice S F E) r
  obtain ⟨L, W, hW, ⟨s⟩, ⟨t⟩⟩ := exists_lattice_of_commShift (toWeilLattice S F E)
    (P := fun V ↦ ∀ j, HasPointwiseWeights ((H j).obj (op V.obj)) (Set.Iic (-v + j)))
    (fun V W hV hW j ↦ by
      obtain ⟨g, _⟩ := exists_mono_map_biprod ((Weil.latticeComplex S F E).ι.op ⋙ H j) V W
      exact HasPointwiseWeights.of_mono ((HasFiniteFiltration
        (hasPureWeight S F (IntegerRing E) _)).prop_biprod (hV j) (hW j)) g)
    (fun V hV j ↦ by
      obtain ⟨i⟩ := Weil.nonempty_shift_dualHomology_iso (S := S) (F := F) (R := IntegerRing E)
        (ℓ := ℓ) (sub_add_cancel j 1)
      exact ((hV (j - 1)).of_iso ((H j).mapIso (((Weil.latticeComplex S F E).ι.commShiftIso
        (1 : ℤ)).symm.app V).op ≪≫ i.app (op V.obj))).mono
          (Set.Iic_subset_Iic.2 (by lia : -v + (j - 1) ≤ -v + j))) hX r
  exact Adic.hasWeightGE_iff.2 ⟨_, ⟨L, (Adic.hasChartWeights_iff L.property).1 (Adic.hasChartWeights_of_dualHomology
    L.property fun j ↦ (hW j).of_isSummandUpTo (Fact.out : ℓ.Prime).ne_zero
      (((isSummandUpTo_of_retract t).map (Weil.latticeComplex S F E).ι).map_op (H j))
        Set.nonempty_Iic), ⟨.refl _⟩⟩, ⟨s⟩⟩

end FurtherNotions.WebsterWilliamson
