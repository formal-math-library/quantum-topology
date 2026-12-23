import Canon.Lemmas.FurtherProofs.EmergentFermions.Delooping.Points
import Canon.Lemmas.FurtherProofs.EmergentFermions.Recognition.SoleFermion

/-!
# Endomorphisms of an object of the delooping of an Ising category

The endomorphisms of an object of the delooping of a fermion are a braided fusion category with the
braiding of the fusion category. When the fusion category is an Ising category, the fermion is the
only simple endomorphism beside the identity.

## Main results

* `FurtherProofs.EmergentFermions.FermionDelooping.endBraided`: the braiding.
* `FurtherProofs.EmergentFermions.FermionDelooping.isFusion_end`
* `FurtherProofs.EmergentFermions.FermionDelooping.isSoleFermion_loop`
-/

universe w v u

open CategoryTheory MonoidalCategory Limits Bicategory

namespace FurtherProofs.EmergentFermions.FermionDelooping

open StepDelooping

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}
  {K : Type w} [Group K] {c : CentralInvolution K}

/-- The braiding of the endomorphisms of an object. -/
abbrev endBraided (x : FermionDelooping F c) : BraidedCategory (EndMonoidal x) where
  braiding f g := homIso (β_ (Hom.obj f) (Hom.obj g))
  braiding_naturality_right f _ _ η := BraidedCategory.braiding_naturality_right (Hom.obj f) η
  braiding_naturality_left η h := BraidedCategory.braiding_naturality_left (C := M) η (Hom.obj h)
  hexagon_forward f g h := BraidedCategory.hexagon_forward (Hom.obj f) (Hom.obj g) (Hom.obj h)
  hexagon_reverse f g h := BraidedCategory.hexagon_reverse (Hom.obj f) (Hom.obj g) (Hom.obj h)

omit [MonoidalPreadditive M] [MonoidalLinear ℂ M] in
/-- The fermion braids with itself by the sign. -/
theorem _root_.FurtherProofs.EmergentFermions.FermionLines.braiding_one :
    (β_ (F.line 1) (F.line 1)).hom = -𝟙 (F.line 1 ⊗ F.line 1) := by
  rw [← cancel_mono (F.mul (CharTwo.add_self_eq_zero 1)).hom,
    F.braiding (CharTwo.add_self_eq_zero 1) (CharTwo.add_self_eq_zero 1)]
  simp

variable [TensorCat.IsFusion ℂ M]

/-- The endomorphisms of an object are a rigid category. -/
theorem nonempty_rigidCategory (hc : c.elt ≠ 1) (x : FermionDelooping F c) :
    Nonempty (RigidCategory (EndMonoidal x)) := by
  let _ := TensorCat.IsMultitensor.rigidCategory ℂ M
  let _ := endBraided x
  have h (f : EndMonoidal x) : F.HasCharge 0 (Hom.obj f) := by
    obtain h | ⟨e, he, h⟩ := Hom.isStep f
    · exact .of_isZero h
    · rwa [← c.eq_of_shift_eq hc (h.symm.trans (c.shift_zero _).symm)]
  let _ : RightRigidCategory (EndMonoidal x) :=
    { rightDual := fun f =>
        let g : x ⟶ x := ⟨(Hom.obj f)ᘁ, .inr ⟨0, (h f).of_exactPairing, (c.shift_zero _).symm⟩⟩
        let _ : ExactPairing (Hom.obj f) (Hom.obj g) :=
          inferInstanceAs (ExactPairing (Hom.obj f) (Hom.obj f)ᘁ)
        @HasRightDual.mk _ _ _ f g (HigherFusion.exactPairingEnd (adjunctionOfExactPairing f g)) }
  exact ⟨BraidedCategory.rigidCategoryOfRightRigidCategory⟩

/-- The endomorphisms of an object are a fusion category. -/
theorem isFusion_end (hc : c.elt ≠ 1) (x : FermionDelooping F c) :
    TensorCat.IsFusion ℂ (EndMonoidal x) := by
  have h := isFiniteSemisimple_hom hc x x
  have := h.1
  have : Linear.HomFinite ℂ M := ⟨TensorCat.IsLocallyFinite.finite_hom⟩
  have : Simple (𝟙 x) := (simple_iff _).2 (TensorCat.simple_unit_of_isSemisimple ℂ (C := M))
  obtain ⟨s, hs⟩ := h.2.2
  refine SemisimpleAbelian.isFusion_of_schur ℂ (fun f : x ⟶ x => Simple f)
    (fun hS hT t ht => ?_) (fun S T _ _ => h.2.1 S T) (fun f => ?_)
    (fun j => (s.equivFin.symm j).1) (fun A hA => Or.inr ?_) (nonempty_rigidCategory hc x)
    (HigherFusion.monoidalPreadditive_end ℂ x) (HigherFusion.monoidalLinear_end ℂ x) ?_
  · have := hS
    have := hT
    exact h.isIso_of_ne_zero ht
  · obtain ⟨n, S, b, hS, hb, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject f
    exact ⟨n, S, b, hS, hb, ⟨e.symm⟩⟩
  · obtain ⟨S, hS, ⟨e⟩⟩ := hs A hA
    exact ⟨s.equivFin ⟨S, hS⟩, ⟨e ≪≫ eqToIso (by rw [Equiv.symm_apply_apply])⟩⟩
  · exact TensorCat.IsFusion.unit_end (k := ℂ) (C := M)

/-- **The fermion is the only simple endomorphism beside the identity.** -/
theorem isSoleFermion_loop (hF : F.IsIsing) (hc : c.elt ≠ 1) (x : FermionDelooping F c) :
    letI := endBraided x
    IsSoleFermion (C := EndMonoidal x) (loop F x) := by
  have h := isFermion_loop hF hc x
  let _ := endBraided x
  exact ⟨h.simple, h.isEmpty_iso, h.square, F.braiding_one, h.iso_of_simple⟩

end FurtherProofs.EmergentFermions.FermionDelooping
