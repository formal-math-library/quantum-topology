import Canon.Lemmas.ClassicalLanglands.Connection.AbelianCommutative
import Canon.Lemmas.ClassicalLanglands.Connection.AbelianGeometry
import Canon.Lemmas.ClassicalLanglands.Connection.RigidifiedFamily
import Canon.Lemmas.ClassicalLanglands.Connection.UnitFamily

/-!
# The group of line bundles with connection

For the tensor product the families over a fixed base form a commutative group up to isomorphism,
so a universal family gives an operation on the points of its base, for which a factor can be
cancelled.

## Main results

* `FurtherNotions.ConnectionFamily.nonempty_hom_of_isTensor`: cancelling a factor.
* `FurtherNotions.ConnectionFamily.nonempty_iso_iff_exists_isTensor`: families on one line bundle.
* `FurtherNotions.ConnectionFamily.exists_tensorPoint`: the operation on the points.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
  ClassicalLanglands

open ClassicalLanglands.ConnectionLineBundle

namespace FurtherNotions.ConnectionFamily

section Tensor

variable {k : Type u} [CommRing k] {A T : Over (Spec (CommRingCat.of k))} [GrpObj A]
  {X Y Y' Z Z' : ConnectionLineBundle A T}

/-- A common factor of isomorphic tensor products can be cancelled. -/
theorem nonempty_hom_of_isTensor (h : IsTensor X Y Z) (h' : IsTensor X Y' Z')
    (f : Hom (𝟙 T) Z Z') : Nonempty (Hom (𝟙 T) Y Y') := by
  obtain ⟨N, O, hN, hO⟩ := exists_inverse X
  exact (hN.comm.assoc (hO Y) h).nonempty_hom (hN.comm.assoc (hO Y') h')
    (nonempty_hom_self N).some f

/-- A map over the identity of the base is an isomorphism of the line bundles. -/
theorem nonempty_iso_of_hom (f : Hom (𝟙 T) X Y) : Nonempty (X.obj ≅ Y.obj) := by
  have := f.isIso_map
  have h := congrArg CommaMorphism.left (MonoidalCategory.whiskerLeft_id A T)
  exact ⟨((Scheme.Modules.pullbackCongr h).app X.obj ≪≫
    (Scheme.Modules.pullbackId _).app X.obj).symm ≪≫ asIso
      (((Scheme.Modules.pullbackPushforwardAdjunction (A ◁ 𝟙 T).left).homEquiv _ _).symm f.map)⟩

/-- Two families have isomorphic line bundles exactly when they differ by a family with trivial
line bundle. -/
theorem nonempty_iso_iff_exists_isTensor (X Y : ConnectionLineBundle A T) :
    Nonempty (X.obj ≅ Y.obj) ↔ ∃ M : ConnectionLineBundle A T,
      Nonempty (M.obj ≅ SheafOfModules.unit (A ⊗ T).left.ringCatSheaf) ∧ IsTensor X M Y := by
  obtain ⟨U, hU, hU'⟩ := exists_unit (A := A) (T := T)
  refine ⟨fun ⟨e⟩ => ?_, fun ⟨M, ⟨i⟩, h⟩ => ?_⟩
  · obtain ⟨N, O, hN, hO⟩ := exists_inverse X
    obtain ⟨M, hM, h⟩ := exists_isTensor N Y
    obtain ⟨i⟩ := nonempty_iso_of_hom ((hU' O).comm.nonempty_hom_id (hO U)).some
    obtain ⟨j⟩ := hN.comm.nonempty_tensorObj_iso
    exact ⟨M, ⟨eqToIso hM ≪≫ Scheme.Modules.tensorMapIso (Iso.refl _) e.symm ≪≫ j ≪≫ i ≪≫
      eqToIso hU⟩, hN.assoc (hO Y) h⟩
  · obtain ⟨j⟩ := h.nonempty_tensorObj_iso
    obtain ⟨u⟩ := (hU' X).comm.nonempty_tensorObj_iso
    exact ⟨u.symm ≪≫ Scheme.Modules.tensorMapIso (Iso.refl _) (eqToIso hU ≪≫ i.symm) ≪≫ j⟩

end Tensor

section Universal

variable {k : Type u} [Field k] [IsAlgClosed k] {A S : Over (Spec (CommRingCat.of k))} [GrpObj A]
  [IsAbelianVariety A] {P : ConnectionLineBundle A S}

/-- On an abelian variety, two points of the base of a universal family have one further point
whose family is the tensor product of theirs. -/
theorem exists_tensorPoint (hP : P.IsUniversal) (T : Over (Spec (CommRingCat.of k))) :
    ∃ m : (T ⟶ S) → (T ⟶ S) → (T ⟶ S),
      (∀ {a b c : T ⟶ S} {L₁ L₂ L : ConnectionLineBundle A T}, Nonempty (Hom a P L₁) →
        Nonempty (Hom b P L₂) → IsTensor L₁ L₂ L → (Nonempty (Hom c P L) ↔ c = m a b)) ∧
      (∀ a b, m a b = m b a) ∧ ∀ a b c, m a b = m a c → b = c := by
  have := IsAbelianVariety.isCommMonObj A
  have := IsAbelianVariety.smooth A
  obtain ⟨F⟩ := exists_invariantFrame (G := A)
  choose L hL using fun a : T ⟶ S => exists_hom F a P
  choose M _ hM using fun a b : T ⟶ S => exists_isTensor (L a) (L b)
  choose m hm hm' using fun a b : T ⟶ S => hP T (M a b)
  have trans : ∀ {c : T ⟶ S} {X Y : ConnectionLineBundle A T}, Nonempty (Hom c P X) →
      Nonempty (Hom (𝟙 T) X Y) → Nonempty (Hom c P Y) := fun ⟨f⟩ ⟨g⟩ => by
    simpa using nonempty_hom_comp f g
  have key : ∀ {a b c : T ⟶ S} {L₁ L₂ L : ConnectionLineBundle A T}, Nonempty (Hom a P L₁) →
      Nonempty (Hom b P L₂) → IsTensor L₁ L₂ L → (Nonempty (Hom c P L) ↔ c = m a b) :=
    fun {a b c L₁ L₂ N} h₁ h₂ h => by
      have f := h.nonempty_hom (hM a b) (Hom.nonempty_hom_id F h₁.some (hL a).some).some
        (Hom.nonempty_hom_id F h₂.some (hL b).some).some
      have g := (hM a b).nonempty_hom h (Hom.nonempty_hom_id F (hL a).some h₁.some).some
        (Hom.nonempty_hom_id F (hL b).some h₂.some).some
      exact ⟨fun hc => hm' a b c (trans hc f), fun hc => hc ▸ trans (hm a b) g⟩
  refine ⟨m, key, fun a b => (key (hL b) (hL a) (hM a b).comm).1 (hm a b), fun a b c h => ?_⟩
  have f := Hom.nonempty_hom_id F (hm a b).some (h ▸ (hm a c).some)
  exact (hP T (L c)).unique
    (trans (hL b) (nonempty_hom_of_isTensor (hM a b) (hM a c) f.some)) (hL c)

end Universal

end FurtherNotions.ConnectionFamily

end
