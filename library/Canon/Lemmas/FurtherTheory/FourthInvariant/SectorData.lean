/-
Flux sectors through the transport data of their module categories.
-/
import Canon.Lemmas.FurtherTheory.FourthInvariant.PicardOfEquivalence
import Canon.Lemmas.TensorCat.GCentre.Modular
import Canon.Lemmas.TensorCat.Picard.AlphaTwist

/-!
# Transport data of flux sectors

* `FurtherTheory.SectorFamily L`: invertible module categories that alpha-induction sends to the
  braided autoequivalences of a family `L`, its flux sectors.
* `FurtherTheory.SectorFamily.nonempty`: over a non-degenerate braided fusion category every family
  of braided autoequivalences has flux sectors.
* `FurtherTheory.SectorFamily.RevData S`: transport data for the reversed braiding whose components
  are the isomorphisms `b ⊙ m ≅ F(b) ⊙ m` of the flux sectors `S`.
* `FurtherTheory.SectorFamily.isEquivalent_module_iff`: two sectors are equivalent exactly when
  their autoequivalences are isomorphic.
* `FurtherTheory.SectorFamily.exists_equivalence`: any two choices of flux sectors are joined by
  equivalences that carry the isomorphisms to each other.
-/

noncomputable section

namespace FurtherTheory

open TensorCat CategoryTheory MonoidalCategory FourthInvariant

open Functor.OplaxLeftLinear

open scoped MonoidalLeftAction

open SemisimpleModuleCat (TransportData)

universe w v u t t'

section Family

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]
  [IsSemisimple C.carrier] {ι : Type t}

/-- **Flux sectors** of a family of braided autoequivalences of a non-degenerate braided fusion
category: invertible module categories that alpha-induction sends to them. -/
structure SectorFamily (L : Discrete ι ⥤ BraidedAutGroupoid k C.carrier) where
  /-- The category is a fusion category with trivial Müger centre. -/
  isNondegenerate : IsFusion k C.carrier ∧ HasTrivialMugerCenter C.carrier
  /-- The sectors. -/
  module : ι → SemisimpleModuleCat k C
  /-- The isomorphisms `b ⊙ m ≅ F(b) ⊙ m` of alpha-induction. -/
  alpha (i : ι) : InducedAut (module i) (L.obj ⟨i⟩)

namespace SectorFamily

variable {L : Discrete ι ⥤ BraidedAutGroupoid k C.carrier} (S : SectorFamily L) (i : ι)

theorem isInvertible :
    @SemisimpleModuleCat.IsInvertible k _ C (reverseBraiding C.carrier) _ (S.module i) :=
  (S.alpha i).isInvertible

/-- The isomorphisms `b ⊙ m ≅ F(b) ⊙ m`. -/
abbrev twist (b : C.carrier) (m : (S.module i).carrier) :
    b ⊙ₗ m ≅ (L.obj ⟨i⟩).of.obj.toFunctor.obj b ⊙ₗ m :=
  (S.alpha i).twist b m

end SectorFamily

end Family

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [inst : BraidedCategory C.carrier] [IsFusion k C.carrier] {ι : Type t}
  {L : Discrete ι ⥤ BraidedAutGroupoid k C.carrier}

namespace SectorFamily

/-- Transport data for the reversed braiding whose components are the isomorphisms
`b ⊙ m ≅ F(b) ⊙ m` of flux sectors. -/
structure RevData (S : SectorFamily L) where
  /-- The transport data. -/
  data (i : ι) : @TransportData k _ C (reverseBraiding C.carrier) (S.module i)
  /-- Their autoequivalences are the given ones. -/
  hom (i : ι) : @TransportData.aut k _ C (reverseBraiding C.carrier) _ (data i) ⟶ revAut (L.obj ⟨i⟩)
  /-- The components are the isomorphisms of the sectors. -/
  component_eq (i : ι) (b : C.carrier) (m : (S.module i).carrier) :
    (@TransportData.component k _ C (reverseBraiding C.carrier) _ (data i) _ (hom i) b m).hom =
      (S.twist i b m).hom

/-- Flux sectors are given by transport data. -/
theorem nonempty_revData (S : SectorFamily L) : Nonempty (RevData S) := by
  have hC' := hasTrivialMugerCenter_reverseBraiding S.isNondegenerate.2
  have hR := S.isInvertible
  have h₁ i := @(S.alpha i).twist_naturality
  have h₂ i := (S.alpha i).twist_action
  have h₃ i := (S.alpha i).twist_tensor
  choose d f hf using fun i => @TransportData.exists_component_eq k _ C
    (reverseBraiding C.carrier) (S.module i) (revAut (L.obj ⟨i⟩)) _ _ _ hC' (hR i) (S.twist i)
    (fun u v => h₁ i u v) (fun x a m => h₂ i x a m) (fun x y m => h₃ i x y m)
  exact ⟨⟨d, f, hf⟩⟩

variable (L) in
/-- **Flux sectors exist** over a non-degenerate braided fusion category. -/
theorem nonempty (hC : HasTrivialMugerCenter C.carrier) : Nonempty (SectorFamily L) := by
  have hC' := hasTrivialMugerCenter_reverseBraiding hC
  let F (i : ι) := revAut (L.obj ⟨i⟩)
  let := reverseBraiding C.carrier
  choose M e using fun i => exists_picardAut_iso hC' (F i)
  let f (i : ι) : (picardData hC' (M i)).aut ⟶ F i := (e i).some.hom
  let tw (i) (b : C.carrier) (m : (M i).1.carrier) := TransportData.component (f i) b m
  have h₁ (i) {b b' : C.carrier} {m m' : (M i).1.carrier} (u : b ⟶ b') (v : m ⟶ m') :=
    TransportData.component_naturality (f i) u v
  have h₂ (i) := TransportData.component_action (f i)
  have h₃ (i) := TransportData.component_tensor (f i)
  let := inst
  exact ⟨⟨⟨inferInstance, hC⟩, fun i => (M i).1, fun i => InducedAut.ofTwist
    ⟨inferInstance, hC⟩ (M i).2 (tw i) (fun {_ _ _ _} u v => h₁ i u v) (fun b a m => h₂ i b a m)
      fun b b' m => h₃ i b b' m⟩⟩

variable (S : SectorFamily L)

/-- **Two sectors are equivalent exactly when their autoequivalences are isomorphic.** -/
theorem isEquivalent_module_iff {ι' : Type t'} {L' : Discrete ι' ⥤ BraidedAutGroupoid k C.carrier}
    (S' : SectorFamily L') (i : ι) (j : ι') :
    @SemisimpleModuleCat.IsEquivalent k _ C (reverseBraiding C.carrier) (S.module i)
        (S'.module j) ↔ Nonempty (L.obj ⟨i⟩ ≅ L'.obj ⟨j⟩) := by
  obtain ⟨D⟩ := S.nonempty_revData
  obtain ⟨D'⟩ := S'.nonempty_revData
  have hC' := hasTrivialMugerCenter_reverseBraiding S.isNondegenerate.2
  constructor
  · rintro ⟨H, hH, hH'⟩
    obtain ⟨u, -⟩ := @TransportData.exists_names k _ C (reverseBraiding C.carrier) _ _ (D.data i)
      (D'.data j) H hH'
    let v := inv (D.hom i) ≫ u ≫ D'.hom j
    exact ⟨(Groupoid.isoEquivHom _ _).symm ((reverseFunctor C).preimage v)⟩
  · rintro ⟨e⟩
    let v := D.hom i ≫ revAutMap e.hom ≫ inv (D'.hom j)
    exact @TransportData.isEquivalent_of_hom k _ _ _ C (reverseBraiding C.carrier) _ hC' _ _
      (S.isInvertible i) (S'.isInvertible j) (D.data i) (D'.data j) v

/-- **Any two choices of flux sectors are joined by equivalences** that carry the isomorphisms
`b ⊙ m ≅ F(b) ⊙ m` to each other. -/
theorem exists_equivalence (S' : SectorFamily L) (i : ι) :
    ∃ Φ : (S.module i).revBimod ⟶ (S'.module i).revBimod, Φ.toFunctor.IsEquivalence ∧
      @SemisimpleModuleCat.IsModuleFunctor k _ C (reverseBraiding C.carrier) _ _ Φ ∧
        ∀ (b : C.carrier) (m : (S.module i).revBimod.carrier),
          δₗ Φ.toFunctor b m ≫ (S'.twist i b (Φ.toFunctor.obj m)).hom =
            Φ.toFunctor.map (S.twist i b m).hom ≫
              δₗ Φ.toFunctor ((L.obj ⟨i⟩).of.obj.toFunctor.obj b) m := by
  obtain ⟨D⟩ := S.nonempty_revData
  obtain ⟨D'⟩ := S'.nonempty_revData
  have hC' := hasTrivialMugerCenter_reverseBraiding S.isNondegenerate.2
  let χ := D.hom i ≫ inv (D'.hom i)
  obtain ⟨Φ, hΦ, hΦ', hn⟩ := @TransportData.exists_equivalence_names k _ C
    (reverseBraiding C.carrier) _ _ (D.data i) (D'.data i) _ _ _ hC'
    (@TransportData.isEquivalent_of_hom k _ _ _ C (reverseBraiding C.carrier) _ hC' _ _
      (S.isInvertible i) (S'.isInvertible i) (D.data i) (D'.data i) χ) χ
  refine ⟨Φ, hΦ', hΦ, fun b m => ?_⟩
  have h := (@TransportData.component_carries k _ C (reverseBraiding C.carrier) _ _ (D.data i)
    (D'.data i) _ (D.hom i) (D'.hom i) Φ).2 hn b m
  rw [D'.component_eq] at h
  refine h.trans (congrArg (fun f => Φ.toFunctor.map f ≫ _) (D.component_eq i b m))

end SectorFamily

end FurtherTheory

end
