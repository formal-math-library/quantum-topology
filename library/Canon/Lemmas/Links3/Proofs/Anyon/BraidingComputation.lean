import Canon.Lemmas.Links3.Proofs.Category.HomTensorPowRep
import Canon.Lemmas.Links3.Proofs.Category.UnitaryFusion
import Canon.Other.Proofs.Category.Unitary.BraidingUniversal
import Canon.Published3.Anyon.BraidingComputation

/-!
# Quantum computation by braiding anyons

The proofs on universal anyons speak of an object of a braided category with a unitary structure,
the official definitions of one with a dagger. They say the same, when the braid groups are
identified by the isomorphism that keeps Artin's generators. The qubits of the proofs are the
coordinates of `ℂ^(2^m)`, the official ones are indexed by the bit strings.

## Main results

* `Published3.Links.BraidingComputation.isNonAbelianAnyon_iff`: non-abelian anyons.
* `Published3.Links.BraidingComputation.isUnitaryHomRep_iff`: the spaces of states of anyons.
* `Published3.Links.BraidingComputation.simulatesQubits_iff`: simulation of qubits.
* `Published3.Links.BraidingComputation.isComputationallyUniversalAnyon_iff`: universality.
-/

open CategoryTheory MonoidalCategory

namespace Published3.Links.BraidingComputation

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C]

/-- The morphisms out of the two tensor powers, which are the same object. -/
def powEquiv (X Y : C) (n : ℕ) : (Canon.tensorPow X n ⟶ Y) ≃ₗ[ℂ] (BraidRep.tensorPow X n ⟶ Y) :=
  Linear.homCongr ℂ (eqToIso (BraidRep.tensorPow_eq X n).symm) (Iso.refl Y)

omit [BraidedCategory C] in
theorem powEquiv_apply (X Y : C) (n : ℕ) (f : Canon.tensorPow X n ⟶ Y) :
    powEquiv X Y n f = eqToHom (BraidRep.tensorPow_eq X n) ≫ f :=
  (Linear.homCongr_apply ℂ _ _ f).trans (Category.comp_id _)

/-- The braids act on the morphisms out of both tensor powers in the same way. -/
theorem homTensorPowRep_powEquiv (X Y : C) (n : ℕ) (b : Braid.BraidGroup n)
    (f : Canon.tensorPow X n ⟶ Y) :
    homTensorPowRep ℂ X Y n b (powEquiv X Y n f) =
      powEquiv X Y n (Canon.homBraidRep ℂ X n Y (Bridge.Braid.groupEquiv n b) f) := by
  rw [powEquiv_apply, powEquiv_apply]
  exact HomTensorPowRep.homTensorPowRep_eq ℂ X Y n b f

/-- **Non-abelian anyons** are the same in both senses. -/
theorem isNonAbelianAnyon_iff (X : C) : Canon.IsNonAbelianAnyon X ↔ Anyon.IsNonAbelian X := by
  refine exists_congr fun n => exists_congr fun Y => ?_
  have h (b b' : Braid.BraidGroup n) :
      Canon.homBraidRep ℂ X n Y (Bridge.Braid.groupEquiv n b * Bridge.Braid.groupEquiv n b') =
          Canon.homBraidRep ℂ X n Y (Bridge.Braid.groupEquiv n b' * Bridge.Braid.groupEquiv n b) ↔
        Commute (homTensorPowRep ℂ X Y n b) (homTensorPowRep ℂ X Y n b') := by
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
    refine ⟨fun h => LinearMap.ext fun f => ?_, fun h => LinearMap.ext fun f => ?_⟩
    · obtain ⟨f, rfl⟩ := (powEquiv X Y n).surjective f
      rw [homTensorPowRep_powEquiv, homTensorPowRep_powEquiv, h]
    · apply (powEquiv X Y n).injective
      rw [← homTensorPowRep_powEquiv, ← homTensorPowRep_powEquiv, h]
  refine ((Bridge.Braid.groupEquiv n).surjective.exists.trans <| exists_congr fun b =>
    (Bridge.Braid.groupEquiv n).surjective.exists.trans <| exists_congr fun b' => ?_)
  exact and_congr_right fun _ => not_congr (h b b')

/-- The bit strings of length `m` are numbered by the coordinates of `ℂ^(2^m)`. -/
noncomputable def qubitEquiv (m : ℕ) :
    EuclideanSpace ℂ (Fin (2 ^ m)) ≃ₗᵢ[ℂ] Quantum.QubitSpace (Fin m) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (Fintype.equivFinOfCardEq (by simp [ZMod.card])).symm

section

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Simulating qubits** has the same meaning in both senses. -/
theorem simulatesQubits_iff (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (m : ℕ) :
    Canon.SimulatesQubits ρ m ↔ Anyon.Simulates ρ m := by
  constructor
  · rintro ⟨V, hV⟩
    refine ⟨V.comp (qubitEquiv m).symm.toLinearIsometry, fun U ε hε => ?_⟩
    obtain ⟨g, z, hz, h⟩ := hV ((qubitEquiv m).trans (U.trans (qubitEquiv m).symm)) ε hε
    exact ⟨g, z, hz, fun x => by simpa using h ((qubitEquiv m).symm x)⟩
  · rintro ⟨V, hV⟩
    refine ⟨V.comp (qubitEquiv m).toLinearIsometry, fun U ε hε => ?_⟩
    obtain ⟨g, z, hz, h⟩ := hV ((qubitEquiv m).symm.trans (U.trans (qubitEquiv m))) ε hε
    exact ⟨g, z, hz, fun x => by simpa using h (qubitEquiv m x)⟩

/-- Only the operators of the representation matter. -/
theorem simulates_comp_iff {G' : Type*} [Group G'] (e : G' ≃* G) (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (m : ℕ) :
    Anyon.Simulates (ρ.comp e.toMonoidHom) m ↔ Anyon.Simulates ρ m :=
  exists_congr fun V => forall_congr' fun U => forall_congr' fun ε => forall_congr' fun _ =>
    (e.surjective.exists (p := fun g => ∃ z : ℂ, ‖z‖ = 1 ∧
      ∀ x, ‖ρ g (V x) - z • V (U x)‖ ≤ ε * ‖x‖)).symm

end

section

variable (U : Canon.UnitaryStructure C) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **The states of anyons.** A unitary representation is the braid group action on the morphisms
`X^{⊗n} ⟶ Y` for a unitary structure exactly when it is the official space of states for the dagger
of this structure. -/
theorem isUnitaryHomRep_iff (X Y : C) (n : ℕ) (ρ : Canon.BraidGroup n →* (H ≃ₗᵢ[ℂ] H)) :
    letI := UnitaryFusion.daggerCategory U.toMonoidalUnitaryStructure
    Canon.IsUnitaryHomRep U X Y n ρ ↔
      Anyon.IsStateSpace X Y n (ρ.comp (Bridge.Braid.groupEquiv n).toMonoidHom) := by
  let := UnitaryFusion.daggerCategory U.toMonoidalUnitaryStructure
  have hd (f g : Canon.tensorPow X n ⟶ Y) :
      TensorCat.DaggerCategory.dagger (powEquiv X Y n f) ≫ powEquiv X Y n g =
        TensorCat.DaggerCategory.dagger f ≫ g := by
    have h {V W : C} (h : V = W) (f g : W ⟶ Y) :
        TensorCat.DaggerCategory.dagger (eqToHom h ≫ f) ≫ eqToHom h ≫ g =
          TensorCat.DaggerCategory.dagger f ≫ g := by
      subst h
      simp
    rw [powEquiv_apply, powEquiv_apply, h]
  constructor
  · rintro ⟨c, L, hc, hL, hρ⟩
    refine ⟨c, L.trans (powEquiv X Y n), hc, fun x y => (hd _ _).trans (hL x y), fun b x => ?_⟩
    exact (congrArg (powEquiv X Y n) (hρ _ x)).trans (homTensorPowRep_powEquiv X Y n b _).symm
  · rintro ⟨c, L, hc, hL, hρ⟩
    refine ⟨c, L.trans (powEquiv X Y n).symm, hc, fun x y => ?_, fun b x => ?_⟩
    · refine (hd _ _).symm.trans (Eq.trans ?_ (hL x y))
      simp
    · obtain ⟨b, rfl⟩ := (Bridge.Braid.groupEquiv n).surjective b
      apply (powEquiv X Y n).injective
      rw [← homTensorPowRep_powEquiv]
      simpa using hρ b x

end

/-- **Computationally universal anyons** are the same in both senses, for a unitary structure and
its dagger. -/
theorem isComputationallyUniversalAnyon_iff (U : Canon.UnitaryStructure C) (X : C) :
    letI := UnitaryFusion.daggerCategory U.toMonoidalUnitaryStructure
    Canon.IsComputationallyUniversalAnyon U X ↔ Anyon.IsComputationallyUniversal X := by
  refine forall_congr' fun m => exists_congr fun n => exists_congr fun Y => exists_congr fun d => ?_
  constructor
  · rintro ⟨ρ, hY, hρ, hm⟩
    exact ⟨_, hY, (isUnitaryHomRep_iff U X Y n ρ).1 hρ,
      (simulates_comp_iff _ ρ m).2 ((simulatesQubits_iff ρ m).1 hm)⟩
  · rintro ⟨ρ, hY, hρ, hm⟩
    have h : (ρ.comp (Bridge.Braid.groupEquiv n).symm.toMonoidHom).comp
        (Bridge.Braid.groupEquiv n).toMonoidHom = ρ := by
      ext
      simp
    refine ⟨ρ.comp (Bridge.Braid.groupEquiv n).symm.toMonoidHom, hY,
      (isUnitaryHomRep_iff U X Y n _).2 (h.symm ▸ hρ),
      (simulatesQubits_iff _ m).2 ((simulates_comp_iff _ ρ m).2 hm)⟩

end Published3.Links.BraidingComputation
