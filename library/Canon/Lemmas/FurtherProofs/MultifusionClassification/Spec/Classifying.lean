import Canon.Lemmas.ComplementaryLemmas.SuperSpectrum
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.TheoremA

/-!
# The spectrum of a symmetric fusion category is a classifying space

## Main results

* `FurtherProofs.MultifusionClassification.isFusion_iff_exists_spec`: a symmetric multifusion
  category is fusion if and only if its spectrum is the classifying space of a finite group.
-/

open CategoryTheory HigherFusion TensorCat HigherCat Simplicial

universe u

namespace FurtherProofs.MultifusionClassification

/-- The slices of an equivalence are contractible. -/
private theorem contracts_of_isEquivalence {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    [F.IsEquivalence] (y : D) : Contracts (CostructuredArrow F y) := by
  let e := F.objObjPreimageIso y
  let p (A : CostructuredArrow F y) : A.left ⟶ F.objPreimage y := F.preimage (A.hom ≫ e.inv)
  exact ⟨.mk e.hom, Zigzag.of_hom
    { app := fun A => CostructuredArrow.homMk (p A) (by simp [p, e])
      naturality := fun A B f => CostructuredArrow.hom_ext _ _ (F.map_injective (by simp [p])) }⟩

/-- Objects in one component of the nerve of a groupoid are isomorphic. -/
private theorem nonempty_hom_of_π₀_eq {D : Type u} [Groupoid.{u} D] {a b : (nerve D) _⦋0⦌}
    (h : SSet.π₀.mk a = SSet.π₀.mk b) : Nonempty (nerveEquiv a ⟶ nerveEquiv b) := by
  rw [SSet.π₀.mk_eq_mk_iff] at h
  induction h with
  | rel _ _ h => exact h.map fun e => nerve.homEquiv e
  | refl x => exact ⟨𝟙 _⟩
  | symm _ _ _ h => exact h.map Groupoid.inv
  | trans _ _ _ _ _ h h' => exact ⟨h.some ≫ h'.some⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {E : Type (u + 1)} [Category.{u} E]
  [MonoidalCategory E] [SymmetricCategory E] [Preadditive E] [Linear k E] [IsMultifusion k E]

/-- **The spectrum of a symmetric fusion category is the classifying space of a finite group**, on
which `Bℤ/2` acts through a central element of order at most two; a symmetric multifusion category
with such a spectrum is fusion. -/
theorem isFusion_iff_exists_spec :
    IsFusion k E ↔ ∃ (G : Type (u + 1)) (_ : Group G) (_ : Finite G)
      (ε : IdInvolution (AsSmall.{u + 1} (SingleObj G))) (f : ε.superspace ⟶ spec k E),
        IsEquivariantWeakEquivalence f := by
  constructor
  · intro hE
    obtain ⟨s, hs⟩ := ComplementaryLemmas.SuperSpectrum.isFusion_iff.1 hE
    let F : AsSmall.{u + 1} (SingleObj (Aut s)) ⥤ SuperFiberFunctor k E :=
      AsSmall.down ⋙ SingleObj.functor (X := s)
        { toFun := fun a => a.hom, map_one' := rfl, map_mul' := fun _ _ => rfl }
    have : F.Full := ⟨fun g => ⟨⟨(Groupoid.isoEquivHom s s).symm g⟩, rfl⟩⟩
    have : F.Faithful := ⟨fun h => ULift.ext _ _ (Iso.ext h)⟩
    have : F.EssSurj := ⟨fun t => ⟨⟨SingleObj.star _⟩,
      (hs t).map (Groupoid.isoEquivHom s t).symm⟩⟩
    have : F.IsEquivalence := { }
    let η : IdInvolution (SuperFiberFunctor k E) := SuperFiberFunctor.parityAction
    refine ⟨Aut s, inferInstance, ComplementaryLemmas.SuperSpectrum.finite_aut hE s,
      { app := fun X => F.preimage (η.app (F.obj X))
        naturality := fun f => F.map_injective (by simpa using η.naturality (F.map f))
        square := fun X => F.map_injective (by simpa using η.square (F.obj X)) },
      superspaceMap.{0, u + 1} F fun X => F.map_preimage _,
      isEquivariantWeakEquivalence_superspaceMap.{0, u + 1} F _ fun y =>
        contracts_of_isEquivalence F y⟩
  · rintro ⟨G, _, _, ε, f, hf⟩
    let a : (nerve (AsSmall.{u + 1} (SingleObj G))) _⦋0⦌ := nerveEquiv.symm ⟨SingleObj.star G⟩
    refine ComplementaryLemmas.SuperSpectrum.isFusion_iff.2 ⟨nerveEquiv (f.hom.app _ a), fun t => ?_⟩
    obtain ⟨b, hb⟩ := (IsWeakEquivalence.bijective_mapπ₀ hf).surjective
      (SSet.π₀.mk (nerveEquiv.symm t))
    obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b
    obtain rfl : b = a := nerveEquiv.injective rfl
    exact nonempty_hom_of_π₀_eq ((SSet.mapπ₀_mk _ _).symm.trans hb)

end FurtherProofs.MultifusionClassification
