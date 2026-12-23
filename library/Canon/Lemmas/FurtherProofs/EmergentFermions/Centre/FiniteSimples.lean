/-
Finitely many simple objects in the centre of a connected fusion 2-category.
-/
import Canon.Lemmas.Bicategory.SimpleClassCount
import Canon.Lemmas.CategoryTheory.Monoidal.OfTensor
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Anisotropy.UnitAction
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Simples
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Obstruction.Invertible
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.LocallyLinear
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.SemisimpleHom
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.BraidingIsoHom
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.Extension
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.UnitTransport
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.FiniteTransformations

/-!
# Finitely many simple objects in the centre

Over a connected fusion 2-category a half-braiding of a simple object is known from its squares at
the endomorphisms of the unit. They are a monoidal natural isomorphism between two actions of the
endomorphisms of the unit, and there are only finitely many of these. So the Drinfeld centre has
finitely many simple objects up to equivalence.

* `HigherFusion.Reduction.Intertwiner.finite`: finitely many intertwiners along an equivalence.
* `FurtherProofs.EmergentFermions.finite_simple_centre`: finitely many simple objects.
-/

universe w₀ w v u

open CategoryTheory Bicategory HigherFusion HigherFusion.Reduction FarTopology.Fusion Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.Reduction.Intertwiner

variable (k : Type*) [Field k] [IsAlgClosed k] {P : Type*} [Category P] [MonoidalCategory P]
  [Preadditive P] [Linear k P] [TensorCat.IsMultifusion k P] {B : Type u} [Bicategory.{w, v} B]
  {a b : B} [Preadditive (EndMonoidal a)] [Linear k (EndMonoidal a)]
  [TensorCat.IsFusion k (EndMonoidal a)] (X : P ⥤ EndMonoidal a) (Y : P ⥤ EndMonoidal b)
  [X.Monoidal] [Y.Monoidal] [X.Additive]

include k in
/-- **There are finitely many intertwiners along an equivalence.** -/
protected theorem finite (e : Bicategory.Equivalence a b) : Finite (Intertwiner X Y e.hom) := by
  let τ (s : Intertwiner X Y e.hom) : X ≅ Y ⋙ e.endFunctor :=
    NatIso.ofComponents (fun p => compare e s (conjugated e Y) p) fun f => compare_natural e s _ f
  have hτ (s : Intertwiner X Y e.hom) : NatTrans.IsMonoidal (τ s).hom :=
    TensorCat.isMonoidal_of_tensor (τ s) fun p q => by
      rw [MonoidalCategory.tensorHom_def]
      exact compare_comp e s _ p q
  have := FurtherProofs.MultifusionClassification.finite_natTrans_isMonoidal k X
    (Y ⋙ e.endFunctor)
  refine Finite.of_injective (fun s => (⟨(τ s).hom, hτ s⟩ :
    {α : X ⟶ Y ⋙ e.endFunctor // NatTrans.IsMonoidal α})) fun s s' h => ?_
  have hs : s.sq = s'.sq := funext fun p => Iso.ext <| by
    rw [← compare_whiskerRight e s (conjugated e Y), ← compare_whiskerRight e s' (conjugated e Y)]
    exact congrArg (· ▷ e.hom ≫ _) (congrArg (fun α => α.1.app p) h)
  cases s
  cases s'
  cases hs
  rfl

end HigherFusion.Reduction.Intertwiner

namespace FurtherProofs.EmergentFermions

variable {C : Type u} [Bicategory.{w, v} C] {MC : MonoidalBicategory C}

/-- Half-braidings with isomorphic squares at the endomorphisms of the unit commute with them. -/
theorem commutesWith_id_of_squares {a : C} {h h' : TwoHalfBraiding MC a}
    (r : h.app MC.tensorUnit.unit ≅ h'.app MC.tensorUnit.unit)
    (hr : ∀ p : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit,
      SquareComm (h.squares p) (h'.squares p) r.hom r.hom) :
    CommutesWith ⊤ h.squares h'.squares (𝟙 a) :=
  ⟨whiskerLeftIso _ r.symm ≪≫ idCell h.app _, fun p _ =>
    (SquareComm.whiskerLeft (MC.tensorInterchange (𝟙 a) p).symm
      (SquareComm.inv r r (hr p))).comp (cellNatural_idCell h.squares p)⟩

/-- The squares of a half-braiding at the endomorphisms of the unit, over the unit constraints. -/
noncomputable def endSquares {a : C} (h : TwoHalfBraiding MC a)
    (φ : h.app MC.tensorUnit.unit ≅ (passUnit MC).app a) :
    Intertwiner ((tensorLeftBy MC.toTensorAssociator a).endFunctor MC.tensorUnit.unit)
      ((tensorRightBy MC.toTensorAssociator a).endFunctor MC.tensorUnit.unit)
      ((passUnit MC).app a) :=
  (Intertwiner.ofTransformation h.braid MC.tensorUnit.unit).reindex φ

variable {k : Type w₀} [Field k] [IsAlgClosed k] [∀ a b : C, Preadditive (a ⟶ b)]
  [∀ a b : C, Linear k (a ⟶ b)] (hC : IsFusionTwoCategory k MC)
  (hconn : ∀ c : C, ¬ IsZero (𝟙 c) → ∃ f : MC.tensorUnit.unit ⟶ c, ¬ IsZero f)
include hC hconn

/-- Half-braidings with equal squares at the endomorphisms of the unit are equivalent. -/
theorem nonempty_equivalence_of_endSquares_eq {a : C} {h h' : TwoHalfBraiding MC a}
    {φ : h.app MC.tensorUnit.unit ≅ (passUnit MC).app a}
    {φ' : h'.app MC.tensorUnit.unit ≅ (passUnit MC).app a}
    (H : endSquares h φ = endSquares h' φ') :
    Nonempty (Bicategory.Equivalence (⟨a, h⟩ : HalfBraided MC) ⟨a, h'⟩) := by
  have := hC.isLinear.toLocallyLinear
  choose r _ _ using exists_pointRetraction_of_connected hC.isFiniteSemisimpleTwoCategory
    MC.tensorUnit.unit hconn
  obtain ⟨f, hf⟩ := (exists_hom_iff_commutesWith r (X := ⟨a, h⟩) (Y := ⟨a, h'⟩)).2
    (commutesWith_id_of_squares (φ ≪≫ φ'.symm) fun p => by
      have h₁ := conjSquare_squareComm (h.squares p) φ φ
      have h₂ := (conjSquare_squareComm (h'.squares p) φ' φ').inv φ' φ'
      have e : conjSquare (h.squares p) φ φ = conjSquare (h'.squares p) φ' φ' :=
        congrArg (fun t => t.sq p) H
      exact h₁.comp (e ▸ h₂))
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := isEquivalence_of_below f (hf ▸ .id a)
  exact ⟨.mkOfAdjointifyCounit η ε⟩

/-- **The centre of a connected fusion 2-category has finitely many simple objects.** -/
theorem finite_simple_centre :
    letI := preadditiveHalfBraided hC.isLinear
    letI := linearHalfBraided hC.isLinear
    Finite (Quot fun X Y : {X : HalfBraided MC // Simple (𝟙 X)} =>
      Nonempty (Bicategory.Equivalence X.1 Y.1)) := by
  let _ := preadditiveHalfBraided hC.isLinear
  let _ := linearHalfBraided hC.isLinear
  have := hC.isLinear.toLocallyLinear
  have := locallyLinear_halfBraided hC.isLinear
  have hM := hC.isFiniteSemisimpleTwoCategory
  have := hM.finite_equivalenceClasses
  have := isFusion_endUnit hC
  choose r _ _ using exists_pointRetraction_of_connected hM MC.tensorUnit.unit hconn
  have hid (a b : C) : IsIdempotentComplete (a ⟶ b) :=
    have := (hM.isFiniteSemisimple a b).1
    inferInstance
  have hsimple (X : HalfBraided MC) (hX : Simple (𝟙 X)) : Simple (𝟙 X.obj) := by
    have := (hM.isFiniteSemisimple X.obj X.obj).1
    refine simple_of_scalar_end (k := k) (fun h => Simple.not_isZero (𝟙 X) ?_) fun η => ?_
    · exact (IsZero.iff_id_eq_zero _).2 (Subtype.ext ((IsZero.iff_id_eq_zero _).1 h))
    · obtain ⟨c, hc⟩ := exists_smul_id_of_simple
        (fun _ _ => isFiniteSemisimple_halfBraided hC hconn)
        (⟨η, cellCompatible_of_retraction (F := 𝟙 X) (H := 𝟙 X) r η⟩ : 𝟙 X ⟶ 𝟙 X)
      exact ⟨c, congrArg Subtype.val hc⟩
  let R := fun X Y : {X : C // Simple (𝟙 X)} => Nonempty (Bicategory.Equivalence X.1 Y.1)
  let F (q : Quot R) := (tensorLeftBy MC.toTensorAssociator q.out.1).endFunctor MC.tensorUnit.unit
  let G (q : Quot R) := (tensorRightBy MC.toTensorAssociator q.out.1).endFunctor MC.tensorUnit.unit
  have hfin (q : Quot R) : Finite (Intertwiner (F q) (G q) ((passUnit MC).app q.out.1)) := by
    obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := (TensorComparison.isEquivalence_app MC.tensorUnit.rightUnitor
      q.out.1).1.comp (TensorComparison.isEquivalence_app MC.tensorUnit.leftUnitor q.out.1).2
    have := q.out.2
    have : Simple (𝟙 (MC.tensorObj q.out.1 MC.tensorUnit.unit)) := simple_id_of_equivalent
      (y := q.out.1) ⟨_, (TensorComparison.isEquivalence_app MC.tensorUnit.rightUnitor q.out.1).1⟩
    have : TensorCat.IsFusion k (EndMonoidal ((tensorLeftBy MC.toTensorAssociator q.out.1).obj
      MC.tensorUnit.unit)) := isFusion_end hM (MC.tensorObj q.out.1 MC.tensorUnit.unit)
    have : (F q).Additive := (isLinear_tensorLeftBy hC.isLinear q.out.1).additive _ _
    exact Intertwiner.finite k (F q) (G q) (.mkOfAdjointifyCounit η ε)
  have hcode (X : {X : HalfBraided MC // Simple (𝟙 X)}) :
      ∃ (z : Σ q : Quot R, Intertwiner (F q) (G q) ((passUnit MC).app q.out.1))
        (h : TwoHalfBraiding MC z.1.out.1)
        (φ : h.app MC.tensorUnit.unit ≅ (passUnit MC).app z.1.out.1), endSquares h φ = z.2 ∧
          Nonempty (Bicategory.Equivalence X.1 (⟨_, h⟩ : HalfBraided MC)) := by
    let q : Quot R := Quot.mk R ⟨X.1.obj, hsimple X.1 X.2⟩
    obtain ⟨i⟩ : R q.out ⟨X.1.obj, hsimple X.1 X.2⟩ :=
      (equivalence_nonempty_equivalence _).eqvGen_iff.1 (Quot.eqvGen_exact (Quot.out_eq q))
    obtain ⟨u, hu⟩ := exists_braiding_of_equivalence r hid i X.1.braiding
    obtain ⟨φ⟩ := nonempty_iso_passUnit (nonempty_app_lApp_iso u)
    obtain ⟨f, hf⟩ := (exists_hom_iff_commutesWith r (X := ⟨_, u⟩) (Y := X.1)).2 hu
    obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := isEquivalence_of_below f (hf ▸ ⟨i.inv, ⟨i.unit⟩, ⟨i.counit⟩⟩)
    exact ⟨⟨q, endSquares u φ⟩, u, φ, rfl, ⟨.mkOfAdjointifyCounit ε.symm η.symm⟩⟩
  choose z hz using hcode
  refine Finite.of_injective (fun q => z q.out) fun q q' H => ?_
  obtain ⟨h, φ, hφ, e⟩ := hz q.out
  obtain ⟨h', φ', hφ', e'⟩ : ∃ (h : TwoHalfBraiding MC (z q.out).1.out.1)
      (φ : h.app MC.tensorUnit.unit ≅ (passUnit MC).app (z q.out).1.out.1),
        endSquares h φ = (z q.out).2 ∧
          Nonempty (Bicategory.Equivalence q'.out.1 (⟨_, h⟩ : HalfBraided MC)) := by
    have := hz q'.out
    rwa [← show z q.out = z q'.out from H] at this
  rw [← Quot.out_eq q, ← Quot.out_eq q']
  exact Quot.sound (nonempty_equivalence_trans e (nonempty_equivalence_trans
    (nonempty_equivalence_of_endSquares_eq hC hconn (hφ.trans hφ'.symm))
    (nonempty_equivalence_symm e')))

end FurtherProofs.EmergentFermions
