import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.IntegralSummands
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.LargeDual

/-!
# Contravariant functors and extensions of scalars

A contravariant linear functor gives a contravariant functor between the idempotent completions of
the extensions of scalars. An object of such a completion is a direct summand of an object of the
original category on which all functors have similar values.

## Main definitions

* `WebsterWilliamson.ScalarExtension.mapKaroubiOp R A H`: the extension of the contravariant
  functor `H`.

## Main results

* `WebsterWilliamson.ScalarExtension.exists_common_lattice`: if the values of a functor on an object
  `K` and on a shift of `K` are direct summands of objects with a property, then so is its value on
  `L`, where `K` is a direct summand of the object `L` of the original category. The object `L` does
  not depend on the functor.
-/

open CategoryTheory Idempotents Limits Opposite

noncomputable section

universe v' u'

namespace WebsterWilliamson.ScalarExtension

/-- Two functors on opposite categories. -/
def leftOpIso {C D E : Type*} [Category* C] [Category* D] [Category* E] {P : C ⥤ D} {M : D ⥤ Eᵒᵖ}
    {Q : Cᵒᵖ ⥤ E} (e : P ⋙ M ≅ opOp C ⋙ Q.op) : P.op ⋙ M.leftOp ≅ Q :=
  NatIso.ofComponents (fun X ↦ (e.app X.unop).unop.symm) fun f ↦
    congrArg Quiver.Hom.unop (e.inv.naturality f.unop).symm

attribute [local instance] linearOpposite

section

variable {R A C D : Type*} [CommRing R] [CommRing A] [Algebra R A] [Category* C] [Preadditive C]
  [Linear R C] [Category* D] [Preadditive D] [Linear R D] (H : C ⥤ Dᵒᵖ) [H.Linear R]

theorem comp_op_map_smul ⦃X Y : C⦄ (r : R) (f : X ⟶ Y) :
    (H ⋙ (of R A D ⋙ toKaroubi _).op).map (r • f) =
      algebraMap R A r • (H ⋙ (of R A D ⋙ toKaroubi _).op).map f := by
  refine congrArg Quiver.Hom.op (Karoubi.hom_ext _ _ ?_)
  change (of R A D).map (H.map (r • f)).unop = _
  rw [H.map_smul]
  exact of_map_smul r (H.map f).unop

variable [H.Additive]

variable (R A) in
/-- The extension of a contravariant linear functor to the idempotent completions of extensions of
scalars. -/
def mapKaroubiOp : Karoubi (ScalarExtension R A C) ⥤ (Karoubi (ScalarExtension R A D))ᵒᵖ :=
  (functorExtension _ _).obj (lift (H ⋙ (of R A D ⋙ toKaroubi _).op) (comp_op_map_smul H))

instance : (mapKaroubiOp R A H).Additive :=
  inferInstanceAs ((functorExtension _ _).obj (lift _ (comp_op_map_smul H))).Additive

instance : (mapKaroubiOp R A H).Linear A :=
  inferInstanceAs (((functorExtension _ _).obj (lift _ (comp_op_map_smul H))).Linear _)

variable (R A) in
/-- The extension of a contravariant functor agrees with the functor on the original category. -/
def ofKaroubiOpIso : (of R A C ⋙ toKaroubi _) ⋙ mapKaroubiOp R A H ≅
    H ⋙ (of R A D ⋙ toKaroubi _).op :=
  extensionIso _ _

instance : (opOp D).Linear R where

instance : (opOp D).Additive where

instance : (mapKaroubiOp R A (opOp D)).leftOp.Linear A where
  map_smul f a := congrArg Quiver.Hom.unop ((mapKaroubiOp R A (opOp D)).map_smul a f.unop)

variable (R A) in
/-- The extension of a contravariant functor is that of the functor to the opposite category. -/
def mapKaroubiOpIso : mapKaroubiOp R A H ⋙ (mapKaroubiOp R A (opOp D)).leftOp ≅ mapKaroubi R A H :=
  karoubiNatIso ((Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (ofKaroubiOpIso R A H) _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft H (leftOpIso (ofKaroubiOpIso R A (opOp D))) ≪≫
        (ofKaroubiIso A H).symm)

variable {H} in
/-- Direct summands of the values of the two extensions of a contravariant functor. -/
theorem nonempty_retract_mapKaroubi {K : Karoubi (ScalarExtension R A C)} {V : D}
    (r : Retract ((mapKaroubiOp R A H).obj K).unop ((of R A D ⋙ toKaroubi _).obj V)) :
    Nonempty (Retract ((mapKaroubi R A H).obj K) ((of R A Dᵒᵖ ⋙ toKaroubi _).obj (op V))) :=
  ⟨((Retract.ofIso ((mapKaroubiOpIso R A H).symm.app K)).trans
    (r.op.map (mapKaroubiOp R A (opOp D)).leftOp)).trans
      (.ofIso ((leftOpIso (ofKaroubiOpIso R A (opOp D))).app (op V)))⟩

end

section

variable {R A C : Type*} [CommRing R] [Field A] [CharZero A] [Algebra R A] [FaithfulSMul R A]
  [Algebra.IsAlgebraic R A] [Category* C] [Preadditive C] [Linear R C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor C n).Linear R]
  [Pretriangulated C]

/-- An object `K` of the idempotent completion of an extension of scalars is a direct summand of an
object `L` of the original category, such that for every functor the value on `L` is a direct summand
of an object with a given property, if the values on `K` and on a shift of `K` are. -/
theorem exists_common_lattice (K : Karoubi (ScalarExtension R A C)) :
    ∃ L : C, Nonempty (Retract K ((of R A C ⋙ toKaroubi _).obj L)) ∧
      ∀ {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear R D] [HasBinaryBiproducts D]
        (G H : C ⥤ D) [G.Additive] [G.Linear R] [H.Additive] [H.Linear R]
        (_ : shiftFunctor C (1 : ℤ) ⋙ G ≅ H) {P : ObjectProperty D}
        (_ : ∀ V W, P V → P W → P (V ⊞ W)) {V W : D}, P V → P W →
          Nonempty (Retract ((mapKaroubi R A G).obj K) ((of R A D ⋙ toKaroubi _).obj V)) →
          Nonempty (Retract ((mapKaroubi R A H).obj K) ((of R A D ⋙ toKaroubi _).obj W)) →
            ∃ U, P U ∧ Nonempty (Retract ((of R A D ⋙ toKaroubi _).obj (G.obj L))
              ((of R A D ⋙ toKaroubi _).obj U)) := by
  have : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteProducts
  obtain ⟨_, _, _, K', _, _, hN, huv, hg, ⟨r⟩, h⟩ := exists_integral_summand.{u', v'} K
  obtain ⟨L, -, ⟨r₁⟩, ⟨r₂⟩⟩ := exists_retract_shift hN huv hg
  refine ⟨L⟦(1 : ℤ)⟧, ⟨r.trans r₁⟩, fun G H _ _ _ _ i P hP V W hV hW hG hH ↦ ?_⟩
  obtain ⟨V', hV', ⟨s⟩⟩ := h G hP V hV hG
  obtain ⟨W', hW', ⟨t⟩⟩ := h H hP W hW hH
  have e := karoubiShiftIso (ofKaroubiIso (R := R) A G) (ofKaroubiIso (R := R) A H) (n := 1)
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i _)
  let G₁ := shiftFunctor _ (1 : ℤ) ⋙ mapKaroubi R A G
  obtain ⟨r₃⟩ := nonempty_retract_biprod G₁ (of R A _ ⋙ toKaroubi _) (X := K') (Y := K'⟦(-1 : ℤ)⟧)
    ((Retract.ofIso (e.app K')).trans t)
    ((Retract.ofIso ((mapKaroubi R A G).mapIso (shiftNegShift K' 1))).trans s)
  exact ⟨_, hP _ _ hW' hV', ⟨(Retract.ofIso ((ofKaroubiIso (R := R) A G).symm.app _ ≪≫
    (mapKaroubi R A G).mapIso (((of R A C ⋙ toKaroubi _).commShiftIso (1 : ℤ)).app L))).trans
      ((r₂.map G₁).trans r₃)⟩⟩

end

variable {R A C : Type*} [CommRing R] [CommRing A] [Fact (IsField A)] [CharZero A] [Algebra R A]
  [FaithfulSMul R A] [Algebra.IsAlgebraic R A] [Category* C] [Preadditive C] [Linear R C]
  [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor C n).Linear R] [Pretriangulated C]

/-- The same for contravariant functors. -/
theorem exists_common_lattice_op (K : Karoubi (ScalarExtension R A C)) :
    ∃ L : C, Nonempty (Retract K ((of R A C ⋙ toKaroubi _).obj L)) ∧
      ∀ {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear R D] [HasBinaryBiproducts D]
        (G H : C ⥤ Dᵒᵖ) [G.Additive] [G.Linear R] [H.Additive] [H.Linear R]
        (_ : shiftFunctor C (1 : ℤ) ⋙ G ≅ H) {P : ObjectProperty D} [P.IsClosedUnderIsomorphisms]
        (_ : ∀ V W, P V → P W → P (V ⊞ W)) {V W : D}, P V → P W →
          Nonempty (Retract ((mapKaroubiOp R A G).obj K).unop ((of R A D ⋙ toKaroubi _).obj V)) →
          Nonempty (Retract ((mapKaroubiOp R A H).obj K).unop ((of R A D ⋙ toKaroubi _).obj W)) →
            ∃ U, P U ∧ Nonempty (Retract ((of R A Dᵒᵖ ⋙ toKaroubi _).obj (G.obj L))
              ((of R A Dᵒᵖ ⋙ toKaroubi _).obj (op U))) := by
  let : Field A := (Fact.out : IsField A).toField
  obtain ⟨L, r, h⟩ := exists_common_lattice.{v', u'} K
  refine ⟨L, r, fun G H _ _ _ _ i P _ hP V W hV hW ⟨hG⟩ ⟨hH⟩ ↦ ?_⟩
  obtain ⟨U, hU, hU'⟩ := h G H i (P := P.op) (V := op V) (W := op W) (fun V W hV hW ↦
    P.prop_of_iso (biprod.opIso V.unop W.unop).symm.unop (hP _ _ hV hW)) hV hW
      (nonempty_retract_mapKaroubi hG) (nonempty_retract_mapKaroubi hH)
  exact ⟨U.unop, hU, hU'⟩

end WebsterWilliamson.ScalarExtension
